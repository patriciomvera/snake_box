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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100066027552796) (lf 90119) (lf 90119)) (lf 3288719403) (lf 99740291233316286277107722) (lf 134706483585203)) (node (node (lf 5570453523) (lf 117659958689846) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 8043744303020015894674) (lf 3326211)) (node (node (lf 12550627467) (lf 15369683030) (lf 12550627467) (lf 12550627467)) (lf 33539064487979) (lf 8389369941) (lf 3227973)) (node (lf 127005875364007) (lf 12953559217) (lf 8121032777) (lf 3473779))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 3288719377) (lf 6241787981) (lf 139104933028083)) (node (node (lf 954862087519248530) (lf 15369453626) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957927) (lf 5839151175) (lf 3178789)) (node (node (lf 8117414155484147122316) (lf 15705350250) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 846779546229620890) (lf 1135028616763703452) (lf 3424599)) (node (lf 11879653513) (lf 1745091) (lf 1630362445917470762) (lf 3359103))) (node (node (node (lf 900812294652559497) (lf 1335397) (lf 900812294652559497) (lf 900812294652559497)) (lf 797232803100295312) (lf 14027448523) (lf 1693419988130267192)) (node (node (lf 12282159251) (lf 136352327729216) (lf 12282159251) (lf 12282159251)) (lf 31339772715033) (lf 8120885321) (lf 3457327)) (node (node (lf 811043) (lf 138555109113976) (lf 811043) (lf 811043)) (lf 68723839311901) (lf 8929260084949279064226) (lf 3162467)) (node (lf 90068884532266470469812234) (lf 98531217821732469624815622) (lf 68726792478765) (lf 13087408144))) (node (node (node (lf 918828892453732493) (lf 13087653934) (lf 918828892453732493) (lf 918828892453732493)) (lf 133603213615283) (lf 1728595) (lf 139104664395965)) (node (node (lf 32437539397643) (lf 16241942642) (lf 32437539397643) (lf 32437539397643)) (lf 101717107875993) (lf 12765570287405265141786) (lf 3440955)) (node (lf 1368103) (lf 139101174472877) (lf 1612345848116297798) (lf 3457387)) (node (lf 7315234859) (lf 860233) (lf 7315726417) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 120410282221707) (lf 134156727763122)) (node (node (lf 14161191059) (lf 126456051843126) (lf 14161191059) (lf 14161191059)) (lf 12685090997) (lf 696403) (lf 3482023)) (node (node (lf 120409073868939) (lf 136353804124246) (lf 120409073868939) (lf 120409073868939)) (lf 1414163272303001642) (lf 8389369885) (lf 3162439)) (node (lf 8486322021408760414342) (lf 581699) (lf 136904835915945) (lf 3342709))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 15906480331) (lf 139104664576181)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 118211661586583) (lf 3309861)) (node (node (lf 1286289) (lf 16644874360) (lf 1286289) (lf 1286289)) (lf 35738222026797) (lf 778327) (lf 3391835)) (node (lf 15637749897) (lf 1876173) (lf 15906726059) (lf 3473791))) (node (node (node (lf 614411) (lf 15704342563) (lf 614411) (lf 614411)) (lf 32439284441139) (lf 5436465229) (lf 16712106168)) (node (node (lf 14429642887) (lf 14362001475) (lf 14429642887) (lf 14429642887)) (lf 66524816023605) (lf 991305) (lf 3277107)) (node (lf 1859747) (lf 95509714830349899516968988) (lf 860261) (lf 3359079)) (node (lf 129205167038635) (lf 118210990497927) (lf 139104127639757) (lf 9664503824))) (node (node (node (lf 5301985297) (lf 11677769774) (lf 5301985297) (lf 5301985297)) (lf 133603213598867) (lf 63228026216531) (lf 139104597278908)) (node (node (lf 10404368996933625331722) (lf 16913031292) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 136902151184565) (lf 120410684874907) (lf 3277117)) (node (lf 30239724199943) (lf 7084401006900703232156) (lf 15638257891) (lf 3244397)) (node (lf 7315365933) (lf 15638077641) (lf 202317388120144) (lf 117657945423896)))) (node (node (node (node (lf 1597579) (lf 10469810204) (lf 1597579) (lf 1597579)) (lf 96768768688294) (lf 8634058124478226456770) (lf 66528306159669)) (node (node (lf 12013756563) (lf 138550679928886) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 696341) (lf 3211535)) (node (node (lf 51131384569869) (lf 126458467762266) (lf 51131384569869) (lf 51131384569869)) (lf 103916399648939) (lf 121510733455517) (lf 3162443)) (node (lf 3825606697) (lf 1630403) (lf 1049465172316979368) (lf 3424633))) (node (node (node (lf 13356032135) (lf 1597603) (lf 13356032135) (lf 13356032135)) (lf 91880723694654925561987088) (lf 15906611405) (lf 9298276040563618513076)) (node (node (lf 100615582834835) (lf 113262583201856) (lf 100615582834835) (lf 100615582834835)) (lf 100617260679318) (lf 118211594469526) (lf 3326247)) (node (node (lf 1581201) (lf 133056342933606) (lf 1581201) (lf 1581201)) (lf 68723570860085) (lf 193520355475536) (lf 3318163)) (node (lf 58827026571307) (lf 47834058006599) (lf 15772442795) (lf 85771570872336))) (node (node (node (lf 11476770955) (lf 16643981347) (lf 11476770955) (lf 11476770955)) (lf 63225878470707) (lf 5436465169) (lf 2072701)) (node (node (lf 1253401) (lf 1876035) (lf 1253401) (lf 1253401)) (lf 94300641405253634983526424) (lf 1794139) (lf 3424567)) (node (lf 1482915) (lf 139101174472891) (lf 1908965) (lf 3506535)) (node (lf 6862972516324592599178) (lf 8486466157489772093634) (lf 1135037413527748780) (lf 136349106503696))) (node (node (node (lf 1187857) (lf 133052584837166) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 102157552558725185994768402) (lf 3129438)) (node (node (lf 14698127515) (lf 15369617486) (lf 14698127515) (lf 14698127515)) (lf 136902151184537) (lf 120960977551514) (lf 3408193)) (node (lf 88858040197222780681601030) (lf 9298023808193998979228) (lf 15504007367) (lf 3408241)) (node (lf 15906218155) (lf 50033081294923) (lf 1990771) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 133051376877596) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 1679437) (lf 68727597867061)) (node (node (lf 29139004497941) (lf 113262180548666) (lf 29139004497941) (lf 29139004497941)) (lf 1396146674501828646) (lf 16443482325) (lf 3522835)) (node (node (lf 14832345243) (lf 138553095848026) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 139103053717661) (lf 3457359)) (node (lf 12416524455) (lf 630857) (lf 59930565173291) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 14362632278) (lf 110511187370119) (lf 110511187370119)) (lf 97318524493969) (lf 44535523139655) (lf 2039929)) (node (node (lf 14429659287) (lf 15369502784) (lf 14429659287) (lf 14429659287)) (lf 66524279136309) (lf 8120885333) (lf 3309867)) (node (node (lf 105563586494608) (lf 136355146301546) (lf 105563586494608) (lf 105563586494608)) (lf 35738221977629) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 58827026554891) (lf 56630687948871) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 909820593553113227) (lf 100067235512366) (lf 909820593553113227) (lf 909820593553113227)) (lf 92487031319405306755432466) (lf 663569) (lf 1711436585663037532)) (node (node (lf 12416393367) (lf 15436636262) (lf 12416393367) (lf 12416393367)) (lf 136901614297269) (lf 50033349713947) (lf 3277113)) (node (lf 1482925) (lf 139100906021037) (lf 57731273482311) (lf 3342697)) (node (lf 8633913991695749628042) (lf 598087) (lf 1892559) (lf 10939990040))) (node (node (node (lf 3422740499) (lf 105565330604086) (lf 3422740499) (lf 3422740499)) (lf 3825639445) (lf 133605361377491) (lf 3227907)) (node (node (lf 120407060603019) (lf 136353267253326) (lf 120407060603019) (lf 120407060603019)) (lf 9150418326558640242840) (lf 6241869901) (lf 3522881)) (node (lf 96218610196615) (lf 175926223011896) (lf 1908841) (lf 3506545)) (node (lf 15906349229) (lf 50033081278475) (lf 1666395641519816786) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102265050841116) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719399) (lf 120410416455883) (lf 133605898215603)) (node (node (lf 82814444134824463330082835) (lf 119858981978166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685058227) (lf 8929188018558074372242) (lf 3350935)) (node (node (lf 14698111115) (lf 126458199326806) (lf 14698111115) (lf 14698111115)) (lf 33539064487963) (lf 6241820701) (lf 3260741)) (node (lf 127005875298439) (lf 12953526449) (lf 8121032745) (lf 3539315))) (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 7315529805) (lf 136905641320661)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 5839151127) (lf 3195173)) (node (node (lf 1269911) (lf 16241279077) (lf 1269911) (lf 1269911)) (lf 102816283967642) (lf 1135028616763637916) (lf 3490135)) (node (lf 15637815465) (lf 1679561) (lf 1630362445917274154) (lf 3383707))) (node (node (node (lf 1138699) (lf 1876131) (lf 1138699) (lf 1138699)) (lf 864788446912544912) (lf 13893198023) (lf 136905641238713)) (node (node (lf 14429642899) (lf 138551351017536) (lf 14429642899) (lf 14429642899)) (lf 66524279136297) (lf 8120885273) (lf 3522863)) (node (lf 1368227) (lf 68723570810909) (lf 8929278099347788546210) (lf 3260771)) (node (lf 102816082665643) (lf 118211393167559) (lf 8389501005) (lf 113259361976336))) (node (node (node (lf 3154255883) (lf 113261375242286) (lf 3154255883) (lf 3154255883)) (lf 102816619585683) (lf 50033618231379) (lf 139104127525053)) (node (node (lf 50031738724379) (lf 16643981379) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 121510733439179) (lf 3473723)) (node (lf 30239724216359) (lf 139101174472861) (lf 1612345848116297766) (lf 3506539)) (node (lf 4094042157) (lf 14027399367) (lf 7315726385) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 113260167282716) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 129207314800843) (lf 133605831098546)) (node (node (lf 10403111059) (lf 128655075131446) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 7852433491) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 138552827412566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414163272303001626) (lf 68725718556701) (lf 3211591)) (node (lf 1384489) (lf 614467) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 4362477609) (lf 13758980237) (lf 139104933028053)) (node (node (lf 47832446984211) (lf 138550948364346) (lf 47832446984211) (lf 47832446984211)) (lf 101167352135846) (lf 14430126278) (lf 3326245)) (node (node (lf 1581213) (lf 16912449637) (lf 1581213) (lf 1581213)) (lf 35738222026781) (lf 778319) (lf 3473755)) (node (lf 8560118009301034123400) (lf 1876181) (lf 130307900334251) (lf 3506559))) (node (node (node (lf 2885902347) (lf 15704809578) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 5436465229) (lf 136905574121656)) (node (node (lf 14429905047) (lf 14362894422) (lf 14429905047) (lf 14429905047)) (lf 35737953443865) (lf 598041) (lf 3391797)) (node (lf 10773348927599370633250) (lf 106115557187765) (lf 893029) (lf 3408231)) (node (lf 102816082649227) (lf 127008023109831) (lf 139104127639725) (lf 126453501706256))) (node (node (node (lf 5301985291) (lf 15369355310) (lf 5301985291) (lf 5301985291)) (lf 6863008549520194945170) (lf 50033618214931) (lf 139104060407996)) (node (node (lf 10537361555) (lf 117661569302606) (lf 10537361555) (lf 10537361555)) (lf 136901614280857) (lf 120960977617098) (lf 3326269)) (node (lf 56628540203047) (lf 9298023808194401697948) (lf 128108608643271) (lf 3342701)) (node (lf 11879686315) (lf 15638012041) (lf 202317388120112) (lf 119856968712216)))) (node (node (node (node (lf 1335443) (lf 15369207836) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 8043708269824413548682) (lf 68727329415253)) (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 7852499029) (lf 3244303)) (node (node (lf 10478164998020038606868) (lf 128657491050586) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 103916399648923) (lf 139103053766861) (lf 3244363)) (node (lf 7046832169) (lf 1663171) (lf 1117020815994978472) (lf 3449251))) (node (node (node (lf 891803995751907463) (lf 13825064995) (lf 891803995751907463) (lf 891803995751907463)) (lf 106114751783085) (lf 14832738445) (lf 9150688575524852891828)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 1515577) (lf 14430027926) (lf 3162411)) (node (node (lf 10537345169) (lf 136354877866086) (lf 10537345169) (lf 10537345169)) (lf 33539064438813) (lf 1859683) (lf 3375457)) (node (lf 58827831877675) (lf 56630151028807) (lf 15772246187) (lf 9663963152))) (node (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (lf 63225610002451) (lf 5436465169) (lf 68727329366109)) (node (node (lf 1677910025) (lf 1597541) (lf 1677910025) (lf 1677910025)) (lf 94300641436780481642561560) (lf 51133398278219) (lf 3473719)) (node (lf 1417385) (lf 103916399665309) (lf 1941733) (lf 3539303)) (node (lf 8633913991695816810658) (lf 8486430125394151096454) (lf 1925351) (lf 138548129792016))) (node (node (node (lf 10035389090457605734408) (lf 136351119769646) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4094074931) (lf 120410953392339) (lf 3162371)) (node (node (lf 102814874558611) (lf 126457662455886) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 120410617757850) (lf 3440961)) (node (lf 88859811084653856798556166) (lf 1581121) (lf 15504007335) (lf 3441009)) (node (lf 12685025453) (lf 58829174317131) (lf 64329148555315) (lf 128653061865496)))) (node (node (node (node (lf 188423) (lf 136349911810076) (lf 188423) (lf 188423)) (lf 3288719401) (lf 5436448843) (lf 112434528969722038816768052)) (node (node (lf 10182981059645284720658) (lf 117660227125306) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146674501828630) (lf 14832803989) (lf 3277077)) (node (node (lf 14832345237) (lf 15435874405) (lf 14832345237) (lf 14832345237)) (lf 103366643826858) (lf 139103053652125) (lf 3490127)) (node (lf 11342766217) (lf 11953940565911115726914) (lf 59930564976683) (lf 3391869))) (node (node (node (lf 900803498022609030) (lf 14630469667) (lf 900803498022609030) (lf 900803498022609030)) (lf 106114751783057) (lf 5436465227) (lf 8121131113)) (node (node (lf 100615582834823) (lf 126456722931776) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558569) (lf 712777) (lf 3359023)) (node (node (lf 319523) (lf 138554169589866) (lf 319523) (lf 319523)) (lf 68723839311925) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 58827831861259) (lf 56630151012359) (lf 8389501035) (lf 102264245534736))) (node (node (node (lf 86321394720907) (lf 102266258800686) (lf 86321394720907) (lf 86321394720907)) (lf 102816619602099) (lf 114912858316945) (lf 1711436585663037500)) (node (node (lf 828746454143238280) (lf 15704342595) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288719529) (lf 12765570287955625001034) (lf 3326265)) (node (lf 1876141) (lf 139100906021021) (lf 57731273482279) (lf 3359083)) (node (lf 1417261) (lf 7047028807) (lf 1892527) (lf 95667712540696))) (node (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 120410953375891) (lf 3260675)) (node (node (lf 120409073885339) (lf 138552290541646) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433495704) (lf 8389369947) (lf 3547567)) (node (lf 100616656707719) (lf 175926223011888) (lf 8121032807) (lf 3539313)) (node (lf 15906218125) (lf 58829174300683) (lf 1666395641519816754) (lf 10469269532))))) (node (node (node (node (node (lf 1138823) (lf 105563585773596) (lf 1138823) (lf 1138823)) (lf 3154468903) (lf 113813212455051) (lf 134156727894226)) (node (node (lf 10403094675) (lf 12214640694) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 8929206032956583854226) (lf 3416479)) (node (node (lf 14698373275) (lf 128657222615126) (lf 14698373275) (lf 14698373275)) (lf 33539064422427) (lf 8389369933) (lf 3293509)) (node (lf 6715398561535624495238) (lf 106115490054320) (lf 108807751456828358694338600) (lf 3277173))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 4362477613) (lf 7315628109) (lf 136905641320629)) (node (node (lf 30238247673875) (lf 128655343566906) (lf 30238247673875) (lf 30238247673875)) (lf 101717107859607) (lf 5839052823) (lf 3227941)) (node (node (lf 1261718) (lf 16242221170) (lf 1261718) (lf 1261718)) (lf 1548349) (lf 1135028616360984732) (lf 3211609)) (node (lf 12416524425) (lf 1745097) (lf 1630361895557480490) (lf 3408255))) (node (node (node (lf 221195) (lf 15435874339) (lf 221195) (lf 221195)) (lf 864788446912512144) (lf 114363102478534) (lf 16712106216)) (node (node (lf 118209782145171) (lf 13825065027) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136281) (lf 991317) (lf 3309873)) (node (lf 1400995) (lf 95507501207548606221221916) (lf 1876069) (lf 3309923)) (node (lf 96218878664843) (lf 113812943986823) (lf 8389500973) (lf 117657408552976))) (node (node (node (lf 3154255879) (lf 117659421818926) (lf 3154255879) (lf 3154255879)) (lf 133603213631667) (lf 63227757764691) (lf 139104597410012)) (node (node (lf 50031738707987) (lf 16644595832) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297241) (lf 121510733439131) (lf 3506491)) (node (lf 56628003282983) (lf 139100905971869) (lf 1612345848116068390) (lf 3539307)) (node (lf 3288702989) (lf 15638012103) (lf 7315529777) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 117658213859356) (lf 1204363) (lf 1204363)) (lf 11879702695) (lf 120410416439435) (lf 2007157)) (node (node (lf 12013723795) (lf 133053121708086) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 761941) (lf 3547567)) (node (node (lf 1286173) (lf 14630559834) (lf 1286173) (lf 1286173)) (lf 1414163272302936090) (lf 105181121517887267174711324) (lf 3293511)) (node (lf 3288670247) (lf 680003) (lf 136904835670185) (lf 3375481))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (lf 3288670225) (lf 14832771277) (lf 139104933028021)) (node (node (lf 47832446984199) (lf 12885450816) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135830) (lf 118211594469526) (lf 3162407)) (node (node (lf 1253521) (lf 16913309820) (lf 1253521) (lf 1253521)) (lf 68723839311931) (lf 6376087631) (lf 3490139)) (node (lf 1400875) (lf 1026937276964864194) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 5033385995) (lf 16241279011) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 5436465225) (lf 16712007864)) (node (node (lf 118209782145159) (lf 14630469699) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023593) (lf 991257) (lf 3359031)) (node (lf 1384611) (lf 106115557187757) (lf 958565) (lf 3424615)) (node (lf 129205167055019) (lf 118211393151111) (lf 1135037413930598604) (lf 128652524994576))) (node (node (node (lf 1216014781417340934) (lf 126455514972206) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 8929043885775664726162) (lf 63227757748243) (lf 1139544861982818492)) (node (node (lf 10537361547) (lf 119860592590926) (lf 10537361547) (lf 10537361547)) (lf 106115288604825) (lf 990912328639266970) (lf 3350935)) (node (lf 56628003266567) (lf 9298023808194401632412) (lf 15638257863) (lf 3285391)) (node (lf 12684992683) (lf 1044949476249747592) (lf 202317387923504) (lf 10201374744)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 35737416622125) (lf 8634004080183119200394) (lf 68727329415221)) (node (node (lf 14161436819) (lf 12482797626) (lf 14161436819) (lf 14161436819)) (lf 31339772796967) (lf 14832804051) (lf 3326223)) (node (node (lf 10478164998020038606860) (lf 133055537627226) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 103916399583387) (lf 121510733389981) (lf 3359055)) (node (lf 7046897705) (lf 1728707) (lf 1925227) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 13825761358) (lf 92918464454791) (lf 92918464454791)) (lf 97318524526737) (lf 15906480269) (lf 9298262528114529304756)) (node (node (lf 10268893319) (lf 119859653066816) (lf 10268893319) (lf 10268893319)) (lf 35737953558581) (lf 118211594469526) (lf 3195179)) (node (node (lf 12953297049) (lf 138553901154406) (lf 12953297049) (lf 12953297049)) (lf 68723570860077) (lf 63229100089443) (lf 3408225)) (node (lf 32438747488267) (lf 56630687899719) (lf 129207851638955) (lf 10939924496))) (node (node (node (lf 13624369291) (lf 16912449571) (lf 13624369291) (lf 13624369291)) (lf 63225878437907) (lf 663629) (lf 68727329366077)) (node (node (lf 3825410071) (lf 1876163) (lf 3825410071) (lf 3825410071)) (lf 106115288719541) (lf 51133398278171) (lf 3522871)) (node (lf 1482921) (lf 139100906021045) (lf 2007269) (lf 3211625)) (node (lf 8633859947400709554314) (lf 8486466154191170060422) (lf 1925327) (lf 85772107743256))) (node (node (node (lf 936845489248239752) (lf 138550143057966) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852171315) (lf 133605092925651) (lf 3187075)) (node (node (lf 120407060603027) (lf 128656685744206) (lf 120407060603027) (lf 120407060603027)) (lf 7084382990303170461848) (lf 1810525) (lf 3473729)) (node (lf 88859811120682653817520134) (lf 35738222010417) (lf 15503777959) (lf 3457393)) (node (lf 11879686285) (lf 58829979623499) (lf 64329148424243) (lf 133051108442136)))) (node (node (node (node (lf 319495) (lf 138548935098396) (lf 319495) (lf 319495)) (lf 35737416622097) (lf 6241755211) (lf 112434676543674628493180980)) (node (node (lf 954848893111279762) (lf 119859250413626) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501730326) (lf 16443416725) (lf 3277083)) (node (node (lf 12684861581) (lf 15436914790) (lf 12684861581) (lf 12684861581)) (lf 103366643826842) (lf 1135028616763703500) (lf 3162451)) (node (lf 15637749927) (lf 1646787) (lf 58830516477995) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 14631067738) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751733905) (lf 5302214727) (lf 8121131065)) (node (node (lf 118207768879239) (lf 128655746220096) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558553) (lf 991319) (lf 3408175)) (node (node (lf 352291) (lf 136355683172466) (lf 352291) (lf 352291)) (lf 35738221912093) (lf 133606435250403) (lf 3514795)) (node (lf 90067113590792198824411146) (lf 56630687883271) (lf 7315742797) (lf 105562780467216))) (node (node (node (lf 918820095555379338) (lf 105564793733166) (lf 918820095555379338) (lf 918820095555379338)) (lf 100617462112403) (lf 114912858284177) (lf 1711436585662906428)) (node (node (lf 1269787) (lf 15705071722) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 12765570287955625000986) (lf 3359035)) (node (lf 1876149) (lf 139101174472885) (lf 57731273252903) (lf 3391851)) (node (lf 3288703019) (lf 663625) (lf 1695919) (lf 100065759117336))) (node (node (node (lf 3422773267) (lf 13087719478) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 133605092909203) (lf 3285391)) (node (node (lf 12550627475) (lf 119861129461846) (lf 12550627475) (lf 12550627475)) (lf 9150449853405299277976) (lf 6241869853) (lf 3178821)) (node (lf 127005875314855) (lf 175926222979120) (lf 7047274569) (lf 3391859)) (node (lf 8707709976289488486540) (lf 58829979607051) (lf 1666395641519685682) (lf 10940022812))))) (node (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 129207314784459) (lf 134156727894194)) (node (node (lf 12013707411) (lf 15369420854) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 8929206034056095482002) (lf 3449251)) (node (node (lf 120409073868947) (lf 133055269191766) (lf 120409073868947) (lf 120409073868947)) (lf 32439015923739) (lf 6241755165) (lf 3342661)) (node (lf 8486285992611741450374) (lf 1597507) (lf 136904835915977) (lf 3309941))) (node (node (node (lf 10134560903) (lf 12482723875) (lf 10134560903) (lf 10134560903)) (lf 3288702993) (lf 14832738507) (lf 139104664576213)) (node (node (lf 30238247673863) (lf 133053390143546) (lf 30238247673863) (lf 30238247673863)) (lf 100617327796375) (lf 12617996332616565440534) (lf 3260709)) (node (node (lf 1286297) (lf 16643981413) (lf 1286297) (lf 1286297)) (lf 35738222026805) (lf 778331) (lf 3359067)) (node (lf 15637881001) (lf 1745101) (lf 15906726115) (lf 3441023))) (node (node (node (lf 352267) (lf 15436374118) (lf 352267) (lf 352267)) (lf 1466419) (lf 1712209) (lf 136905574121656)) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (lf 35737953542169) (lf 696345) (lf 3162419)) (node (lf 1466531) (lf 95509714816837451367415836) (lf 827491) (lf 3342691)) (node (lf 102815948431499) (lf 127008023060679) (lf 110016824868412175078228012) (lf 119856431841296))) (node (node (node (lf 5301739527) (lf 119858445107246) (lf 5301739527) (lf 5301739527)) (lf 133602945163411) (lf 63228026200147) (lf 139104597409980)) (node (node (lf 50031738707979) (lf 16912449603) (lf 50031738707979) (lf 50031738707979)) (lf 106115288703129) (lf 121510733373595) (lf 3522875)) (node (lf 56628540153895) (lf 139100905906333) (lf 1612345298024710182) (lf 3178861)) (node (lf 7315267629) (lf 13490512009) (lf 7047094321) (lf 113259898847256)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (lf 11745452199) (lf 129207314768011) (lf 68727597867123)) (node (node (lf 14161207443) (lf 136351656640566) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 958549) (lf 3383707)) (node (node (lf 51131384569883) (lf 15369715802) (lf 51131384569883) (lf 51131384569883)) (lf 1414162721943142426) (lf 139103053766869) (lf 3342663)) (node (lf 3825541159) (lf 811075) (lf 1117020816129425608) (lf 3408249))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (lf 4362477585) (lf 15906513101) (lf 136905641074869)) (node (node (lf 10268893331) (lf 13087801408) (lf 10268893331) (lf 10268893331)) (lf 101167352037526) (lf 14430126230) (lf 3309863)) (node (node (lf 1581209) (lf 128658296356966) (lf 1581209) (lf 1581209)) (lf 33539064504349) (lf 761937) (lf 3244381)) (node (lf 32438747504683) (lf 1630279) (lf 15772442827) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 16241680498) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 663631) (lf 136905574121656)) (node (node (lf 7896026202252887867526) (lf 14631329882) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524816023577) (lf 12691900401952093700120) (lf 3408183)) (node (lf 1417379) (lf 106115557187741) (lf 1876195) (lf 3457383)) (node (lf 129205167022219) (lf 127008023044231) (lf 1067481769849749676) (lf 133050571571216))) (node (node (node (lf 9961593105863934033926) (lf 128654538260526) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 8929061900174174208146) (lf 63228026183699) (lf 1139544861982818492)) (node (node (lf 12550643867) (lf 13825253454) (lf 12550643867) (lf 12550643867)) (lf 136902151184553) (lf 120960977617050) (lf 3375425)) (node (lf 56628540137479) (lf 9298010295745849426076) (lf 15638257831) (lf 3375473)) (node (lf 11611234445) (lf 1663051) (lf 202317119488048) (lf 15369175064)))) (node (node (node (node (lf 873787397950750854) (lf 128653330300956) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288719405) (lf 8634058123378647646346) (lf 68727597867093)) (node (node (lf 15944596496403) (lf 13087752250) (lf 15944596496403) (lf 15944596496403)) (lf 31339772796951) (lf 16443416787) (lf 3457297)) (node (node (lf 10537361557) (lf 136354072559706) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 139103053766813) (lf 3440975)) (node (lf 11879653543) (lf 1859779) (lf 59930565173323) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 14362001443) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783081) (lf 1695823) (lf 9298276040562678857908)) (node (node (lf 12282175639) (lf 12885729344) (lf 12282175639) (lf 12282175639)) (lf 31339772813337) (lf 712789) (lf 3244331)) (node (node (lf 12953297041) (lf 133056611369066) (lf 12953297041) (lf 12953297041)) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 58827831894059) (lf 56629748359175) (lf 1062978719843958954) (lf 95667175669776))) (node (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 663625) (lf 68726792364093)) (node (node (lf 3825410069) (lf 15435874371) (lf 3825410069) (lf 3825410069)) (lf 101717107974297) (lf 51133398212635) (lf 3211577)) (node (lf 1876137) (lf 103916399599773) (lf 1892455) (lf 3309929)) (node (lf 8633913990596238000266) (lf 1646665) (lf 1925295) (lf 10200834072))) (node (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 4094107701) (lf 133605361361107) (lf 3195139)) (node (node (lf 102814874558603) (lf 133054732320846) (lf 102814874558603) (lf 102814874558603)) (lf 9150449853405433594008) (lf 6241869909) (lf 3506497)) (node (lf 100617059377319) (lf 1441187618913452080) (lf 1044962122311188646) (lf 3482023)) (node (lf 15906250925) (lf 58829979639883) (lf 63228563054643) (lf 136349643374616)))) (node (node (node (node (lf 581639) (lf 11677319203) (lf 581639) (lf 581639)) (lf 4362477615) (lf 7315497035) (lf 112434676557187076642734132)) (node (node (lf 954862087250813074) (lf 12483076154) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146124410372118) (lf 1761367) (lf 3522845)) (node (node (lf 14832607389) (lf 15704342629) (lf 14832607389) (lf 14832607389)) (lf 103366643761306) (lf 995415378645057692) (lf 3277139)) (node (lf 12416589993) (lf 1679555) (lf 1630362445917470794) (lf 3506557))) (node (node (node (lf 900812294652502150) (lf 1876003) (lf 900812294652502150) (lf 900812294652502150)) (lf 864788446912544936) (lf 12322848423588720623686) (lf 8121032761)) (node (node (lf 118209782161559) (lf 133053792796736) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 712729) (lf 3440943)) (node (node (lf 417827) (lf 138554706460786) (lf 417827) (lf 417827)) (lf 68723839311917) (lf 8634112179769926238370) (lf 3539297)) (node (lf 90068884478223274941366282) (lf 98530627489893313900199942) (lf 7315742765) (lf 9664225296))) (node (node (node (lf 918828891648401546) (lf 11677491246) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945179827) (lf 114912656949392) (lf 1711436585126035516)) (node (node (lf 32437539397651) (lf 16241279043) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184567) (lf 12765570287955624935450) (lf 3391803)) (node (lf 1026919682631073954) (lf 106115557073053) (lf 56631493189671) (lf 3441003)) (node (lf 4094009387) (lf 7047094345) (lf 128658297176238) (lf 102264782405656))) (node (node (node (lf 5570256915) (lf 113261912113206) (lf 5570256915) (lf 5570256915)) (lf 93091568025198314593337364) (lf 133605361344659) (lf 3293443)) (node (node (lf 14698111123) (lf 14362124374) (lf 14698111123) (lf 14698111123)) (lf 1531963) (lf 68725718605853) (lf 3195205)) (node (lf 100617059360903) (lf 12953559225) (lf 7047274537) (lf 3424627)) (node (lf 1433647) (lf 99739700883462732043010058) (lf 1666395090623021106) (lf 95667980976156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171a4a1c4790955 0x8bc42e49458a96 0x87c3de49478442 0x10fa4a4c9470f6e) (w 0x2536227894b8a56 0x253e1c4838f0ac1 0x254609d81410ac5 0x1d224a9c3af0955)) (q (w 0x1e4c35f49558f46 0x256626687f092af 0x1e8c377495b8af6 0x1be634686f892bb) (w 0x1e424acc9591265 0x8bc1be47918f26 0x25863d186ba92bf 0x258e34787a10ce1))) (q (q (w 0x19c439987a30f41 0x259e3d186dc92cb 0x1aa24b4c4590f95 0xe6c0a587050e62) (w 0x25b6344874e92d7 0x257435d496f8ace 0x25c615982ac8d77 0x1e844b9c7a30edd)) (q (w 0x25de33885ef12eb 0x116e22d845d0759 0x1a944bcc78b0ed1 0x1c024bdc14b0b8e) (w 0x171e1cd85c712f2 0xdf24bcc16b040d 0x1eac338497d843e 0x19c434687ac8f57)))) (q (q (q (w 0x260605e84b292ff 0x260e293852911f9 0x261644d84bd1151 0xdf44c3c63f0bdd) (w 0x5a4c4c6ef0ede 0x1b1a4c5c14704d2 0x52c12b86a10f2a 0x1b1e065812484af)) (q (w 0xdda4c6c2bf0531 0xa2c31b498f865a 0x1864198865a9323 0x86c2c185ea9327) (w 0x265e1f184b2932b 0x12ca3a4c9730e91 0xa0413549738aea 0x7b40f886669333))) (q (q (w 0x26764b386ee9337 0x57a4cfc6210c11 0x20e400b49a185ce 0x1cf439d49a39196) (w 0x14c44d3c6f7134b 0x1c663bb87189353 0x1b4238dc73d0e35 0x1e8c39349ab8d0e)) (q (w 0x1b924d7c733135b 0x1e7436f468b8d16 0x1a2e345872c9363 0x20f6467883d002d) (w 0xdea4d9c9ad0f31 0x23a400b49b59352 0x20b400b49b790ae 0x20a400b49b9915e))))) (q (q (q (q (w 0x1db43534829912e 0x26e04d814b0d36 0x1b5234dc7a70ce1 0xbb44d047a792fe) (w 0x25fe20688b0912f 0x2686289840309e1 0xa724ddc6890d81 0x14a445949bd8566)) (q (w 0x27062948864937f 0x270e45885dd10b9 0x5a421c843002d 0x13aa4e2c0ff0206) (w 0x243a4e3c393072a 0x149c48c49c98a4e 0x27363d186cc9397 0x274614e89cf8dde))) (q (q (w 0x274e2a985550cc9 0x5a390c7930e41 0x1ea2412c87d104a 0x19c436089d58eee) (w 0x1b0e34686c28d83 0x22cc44082bf1211 0x6060c082b093af 0x223a4ecc5130759)) (q (w 0x1e6a4edc881097a 0x6740af49dd8f3a 0x1b5c3cb86a293bf 0xb9415646a38296) (w 0x24b442b88968daf 0x57a4f0c34d06a2 0x24b442b88750466 0x96433e86c893c7)))) (q (q (q (w 0x8dc43a42598d4e 0x20e40af467d93c6 0x1bf41cd46c99202 0x5140a3831a9073) (w 0x154c2aa866693c7 0x225e4f1889713cb 0x215e496885702bd 0xb9e17382ed112e)) (q (w 0xbb60a586830d55 0xc6a341c6210c91 0x1aae1a6838503d6 0x19342aa862513bd) (w 0x181a44bc1430c92 0x278e2a789df8aaa 0x20f24f3c3510639 0x41409249e98a4e))) (q (q (w 0x27b6294889a93d7 0x27be0a181470561 0x41408080fd1079 0x27ce080812493e3) (w 0x27d61c883950969 0x181a4fbc9b10d9d 0x1e8c38a49f98c42 0x1ca63ce87288e2b)) (q (w 0x1b424fdc6210c89 0xacc324495792ae 0xf561c883d493fb 0x24424ffc40d09d5) (w 0x2072500c93108d2 0x1e82501c32d0656 0x1e86338837b12ba 0xcac40a495d8682)))))) (q (q (q (q (q (w 0xcac4534a059146 0x11a445f4a079032 0xd0443a4a09916a 0xd0449d4a0b8ffe) (w 0x15ec2b24a0d902e 0x28463a485ee941f 0x1a8e49386a305a1 0x284e4108861002d)) (q (w 0x27be4fa89ef002d 0x20d64638835002d 0x1812142c2850141 0x61a50ac54f0aaa) (w 0x96c18d41878286 0x15543234a178696 0x98c1564a198aa2 0x1a243ba4a1b8162))) (q (q (w 0x219425e8872943b 0xe941d3845e943f 0x1d6e3d1875a9443 0x1e8e19b81b70619) (w 0xbde17d815505ed 0xbee0a9815905f1 0x13ca511c21d06f9 0x1e4c3bf4a2588c2)) (q (w 0x289e34687828eff 0x28a6441816b1221 0x28ae3be879d0d9d 0x5a516c42d0a49) (w 0xc72517c0c90186 0x1e3a518c2810512 0x2674185478f93ba 0x1e543394a3386f2)))) (q (q (q (w 0x52c00186a1146b 0x6c60d881b9146f 0xa6a0dcc79d0ef9 0xa7a3bec5fb1456) (w 0x1f9a51cc5fb1456 0x28f64588a3b825e 0x28fe49c82bf1179 0xa520c2470551)) (q (w 0x1d2a339c6750ce6 0x27743b846759362 0x17f2522c65f1487 0x12542924a478c1e) (w 0xaf415f87f69493 0x26764ce830c9497 0x21ca1b7c36f0709 0x23da526c8a9036e))) (q (q (w 0x14ac43f4a4f8a56 0x294e29588f894a3 0x13ba52ac52b11f5 0x14ac4764a57820a) (w 0x5ac14e4a598a4e 0x2976128830e94b7 0x1972346c68d0dcd 0xcdc32e46e78c1e)) (q (w 0x30c0924a5f8a12 0x298e051812494c3 0x159a532c0c10249 0x153c2a04a6782d6) (w 0x259c3cc45418292 0x29ae284865894d3 0xa62536c6890da5 0x14a44754a6f8ab6))))) (q (q (q (q (w 0x29ce15f837c94e3 0x29d622c82210bdd 0x199253bc6890de9 0xcac5194a798c1a) (w 0x1dd653b87749467 0x29de30683250cd1 0x49253dc2511465 0xafc4724a7d811e)) (q (w 0x143c4ec4a7f915e 0x2a0629588c693b3 0xa6a538c52b14e1 0x29e2541c379139e) (w 0x276253cc5f90b72 0x1ddc3b04a858786 0x29b6536874e950f 0x2972544c5670532))) (q (q (w 0x6dc545c5670cea 0xc2a546c53502d6 0x6dc2d14a8f84a2 0x1d763ce875c9523) (w 0x1fa2549c52b1069 0xa4c4eb82c5025e 0x2a5e24b8482952b 0xc2254cc5b90cd5)) (q (w 0x1b4414c4a9b8d1a 0x14ac44c4a9d8d0e 0x3f4293889c953f 0x149c4884aa181fe) (w 0x2a9624c866a9547 0x2a9e1c9839509e5 0x28f2554c52b11e5 0x294c15f82c50a56)))) (q (q (q (w 0x1c763ca871c947b 0x1bf4388c7950e21 0x19a2555c39b07fe 0x16ec32f4aad86a2) (w 0x24c08189b8955f 0x2302558c4eb09e2 0xb40924ab3858a 0x2ade4e28124956b)) (q (w 0x12ca55cc0910249 0x1a43de4abb8062 0x2afe23c84f2957b 0x1d32560c5bb0bd9) (w 0x149c45a474d8f26 0x2b0e19b88048f27 0x2b1601680310969 0x17fa563c0310889))) (q (q (w 0xa7c29a86d5144e 0x2b262548124944f 0x22d2565c0ff0249 0x25fe293852b12fe) (w 0x81c2b185990bd5 0x2b3e03488b0959b 0x81a568c3cd0969 0x2b4e14e895792ae)) (q (w 0xbf256ac2470561 0x12cc4df4ad782a6 0x1934145863495b3 0x13940924adb8c8a) (w 0x81c2ad85a095bb 0x1dbc35e87610bd6 0x1b8c34786850d12 0x16ec18686dd0dbe))))))) (q (q (q (q (q (q (w 0xda2342c1b7066e 0x54c12146dd8506 0xf3455b4243848a 0x149c29588b51162) (w 0x20b44578ad9137e 0x1b7e0648ab0848b 0x145c56d84cd1181 0xeb41f4845d0272)) (q (w 0x12a424a8445085a 0x2afc05c87e11172 0x28bc4bf86df0206 0x14ac458882d115e) (w 0x25fc08184f3048a 0x91441688af145e 0x1b7e1238322848b 0x1d8645d85351179))) (q (q (w 0x28ba4bfc9f70535 0x167a416c82d115e 0x15e432649f794f2 0x2b32558c2b314f3) (w 0x1a243b786bf0e9e 0x1b44369868f0d0e 0xb142bd829d0d9a 0xa0417a468782d6)) (q (w 0x91612287928d13 0x191432481a70b21 0x17bc3a485648d7f 0x1d2611086868da3) (w 0x168a122c245137d 0x6640c34793950e 0xac455bc2ad137f 0x1f943ec8016959b)))) (q (q (q (w 0x1f9624a84aa8fb3 0x25fe52e825112fd 0x2b6634787990cbd 0xe6c0018a350df9) (w 0x176c2eb853e8dfb 0x9241278a36946b 0x5ac508856295bf 0xa3431b4a118af6)) (q (w 0x53400b4ae18cc2 0x19142aa8ada829b 0x2b96299860695c7 0x191a573c2650561) (w 0x9941914ae98af2 0x2bb61a6831e95d7 0x19aa577c2b11101 0x1a1c48b4af1864a))) (q (q (w 0x219c3f589111226 0x23f4071880c95e7 0x24c40b5887095eb 0x1b3414d829d04a2) (w 0x1a3e1be86ef0d1e 0x1b360b58957053d 0x19124abc16b0fe1 0xa341b84af78b1a)) (q (w 0x153c29f4af98cc2 0x2bee29588f48a7f 0x148a57ec52b10c5 0x1de2290c521074e) (w 0x11e425745238e7a 0x144c20384f08ef3 0x2c0624c860495ff 0x1922581c47709de))))) (q (q (q (q (w 0xdf20d3c645034e 0x21d24e7c29b139e 0x9640a54b058cd2 0x13cc21384ee84b3) (w 0x2c26132860a960f 0x1e92585c25d0559 0x19c426d8b0d8e52 0x2c4629384fb161f)) (q (w 0x13bc27580550829 0x2c561a083789627 0x2c5e14386010c65 0x17fa58cc1050639) (w 0x1c9a183c5a5060e 0xc8a393c4db15b2 0x16d608284f30b6a 0x1bf256cc5bb0b3d))) (q (q (w 0xc6a231c46b08c6 0x104a235c287051a 0x2c6e1c983ad08e6 0x2c76232824b12d5) (w 0x1cea58fc3cb0969 0x8ac2f545238a46 0x2c8e13286069643 0x2c962be84570bd1)) (q (w 0xa6a590c5831641 0xc9418f47a78f4e 0x2ca622785e8964f 0x61a595c1cf15d5) (w 0x1e943384b2d832e 0x21d41ad87fe965f 0x2c14598c4fb09fa 0x1e745974b0589f6)))) (q (q (q (w 0x2cd632c8b338f36 0x1e92582c4f51609 0xe6a3cdc79b0f3a 0x27543a747078e0e) (w 0x1d3e2bd85610ce2 0x1c8a3d2c4470a61 0x1e6c32f47238e7a 0x1a343d6479b8ce2)) (q (w 0x2cde338830f13ab 0xcdc1858a690cbd 0x208443089c494d3 0x1b5637d86d4938b) (w 0x2ce6255802f095d 0x197a59dc3370615 0x1cee39d873d0f3e 0x1e7e59c83d30955))) (q (q (w 0xaba59ec44f0a61 0x193259fc031005e 0x113c2f64b4185c6 0xab401681869687) (w 0x17544314b458556 0x25d64ba8670968f 0xaaa5a4c57b0ac1 0x23c1564b4b85b6)) (q (w 0x1c06380839a969b 0x290e2f48a430cb1 0xaba5a7c28d0639 0x18843324b5185be) (w 0x2d56399853096a7 0x20864308821145d 0x1934517c19d0b21 0x1afc306865c96af)))))) (q (q (q (q (q (w 0x1c16382839a96b3 0x18da5adc5330c09 0x2d76302860b050e 0x19c25afc1e70b8d) (w 0xdec42e47a98f52 0x1cb639e872c96c3 0x19c239ec10909e5 0x1d3c43649d593aa)) (q (w 0x2d8e06e81248e9f 0x14c24eac9d50615 0x2c3426e4b6592ca 0xee421f4b0d8ce2) (w 0x2da61dc894c96cf 0x158a5b5c3cb0955 0x3242594b6d82c2 0x2dc615e837c96df))) (q (q (w 0x2dce156802d0555 0x15025bac2df0c91 0x21c1424541872e 0x14fe0a4853e850b) (w 0x612137c14704dd 0xe5424041858286 0x18ce2aa86328903 0x150a31ac5550c69)) (q (w 0xe441e845438292 0x9b60a3826c87a3 0x742242c3950909 0x5140e941d1828a) (w 0x75e0a281d683a7 0x104a0eac14503a9 0xe5424144138726 0x121e1ca84868907)))) (q (q (q (w 0xf4a0c4c1430311 0x155431843d38722 0x9ae0a3826a8c63 0x18da4c8c5551321) (w 0x5140ec46378aaa 0x105e1c9841683b3 0x10522e7c5530b9d 0xe4c20844158726)) (q (w 0x163e2a8858e8823 0x164a2c8c5510b21 0x154c2e845938aa2 0x17362a985cc8ba3) (w 0x25224ccc1471331 0xe5454b4b7786e6 0x28d60a48a34952f 0x2b8258bc555162d))) (q (q (w 0x4f40df4ae18932 0x18762a6861c837f 0x10021e0c3890781 0xe2c1ff44018716) (w 0x70609e81c087ff 0x187a2c2c5490b09 0x153430d461f8a9a 0x5c609d81708c37)) (q (w 0x6f2238c38d08e1 0x4ec0ba41bd827a 0x5ce09d817282eb 0x14e21dfc389077d) (w 0x50429b45398282 0x14ee0a0853a8a6f 0x2422173c9e105cd 0x4fc12b49e1952a))))) (q (q (q (q (w 0x1a8e42886a284af 0x118a0d8c13d0361 0xe3458e4463871a 0x19fe33f8002952b) (w 0xa340c6810005 0x19e400146778cee 0xe33d80028cf3 0x52a041c6990105)) (q (w 0x1a940a5467b8d42 0x1a86353814a8d33 0x9fa0a5c6a90295 0x1bfc1cd427f8d96) (w 0xe6e381839a8d4b 0x9fa338c7ad0ce1 0x1ddc34b427f8f3a 0x1a7e37d869e8d2f))) (q (q (w 0x1d02041c6fb0105 0x1e5438446a78f2a 0x1ab63ca86ac8d53 0x1ad2359c7950d65) (w 0x1e5c33b46b58f2e 0x1a963cb86a48cef 0x1a6233cc78b0cf1 0x1e2c38046998f16)) (q (w 0x1bee3b687428d97 0x1a82001c76d0005 0x1db41cd46a18eda 0x1bfe398870c8737) (w 0x1c1233fc7310cfd 0x1bb434a47018e62 0x1ac637686b08d2b 0x1baa36dc6ed0db5)))) (q (q (q (w 0x1bb434046eb8dda 0x50e0a180168d03 0x5a0a8c151002d 0x51400b41498292) (w 0x51e0a38016828b 0x5a0a7c14f002d 0x210400b46ed905e 0x1c1642380168e07)) (q (w 0x5a384c84f002d 0x214c00b470d8ffa 0x1d0642580168e63 0x57a00bc7b5002d) (w 0x3c0af40098012 0x4e009815e801f 0x14e20afc83102bd 0xe3c29b4539871e))) (q (q (w 0x14ee1c7853a8a6f 0x14da29cc5470a71 0x151c29d45378a8e 0x1d0e46a88428a77) (w 0x150a3b6c3970a7d 0x153c51a45438a9e 0x1e2e24b8b168eef 0x5223cac55515c1)) (q (w 0xe1c3764149872e 0x1bb64698702870f 0x1c120afc8d502bd 0x2384384470391b2) (w 0x1c26404870c8e0b 0x1d02386c8e50e61 0x1f0400b473191ba 0x1d0609f8a94802f)))))))) (q (q (q (q (q (q (q (w 0x12e626084b90e01 0x2912260c3f716cd 0x38c59d47978b76 0x1eb615189988f3b) (w 0x17ac32d83750c81 0x258c50e89dd0f1a 0x51a3dac7a9165e 0x218a3fec00f0012)) (q (w 0xcac1bc4809888a 0x20c63948b2e905f 0x181a420c3f7161d 0x25aa421c481012a) (w 0x31c596484787ba 0x752425c2ad0556 0x23c566484f80a6 0x7b40ea4853800e))) (q (q (w 0x24c469c323063a 0x258c37748d5801a 0x28d61d7844491bb 0x17b254ac9750bd9) (w 0x10242784ae18eea 0x2c5e36a829a961f 0x182a580c4951601 0x218a58ec607092e)) (q (w 0x15c42554b2d8bb2 0x2b6454387a89677 0x7e42e74b6790de 0xc725bdc66916f3) (w 0xcfc1764b7d81de 0x31c060814896ff 0x2e0e4ba85e89703 0xdea5adc46116b5)))) (q (q (q (w 0x23741be4ae195c2 0x2e1e377837a970b 0x3c00980091425 0x2e2e23086089713) (w 0x42a5c6c0cb0965 0x6cc4b54b8f800e 0x2b961238ae49723 0x1e6e43785bb0f35)) (q (w 0xab25c9c83109bd 0x25c25cac2670182 0xd443354971848e 0x2a562dd8a94972f) (w 0x2e6606e846109dd 0x1c9a5cdcb330cb9 0x12aa393c5bb07ee 0x1cb43a84b9d8ada))) (q (q (w 0x237646e8378973f 0xe125d0c3371735 0x18342fc4ba38566 0x2e9e3808756974b) (w 0x21b25c6c3af1719 0x17644364ba98ba6 0x2eb608284f09757 0x12bc59c808b1425)) (q (w 0x13ac2778055175f 0x23725d9c4731763 0x7c51b4bb58656 0x17142e1896a976f) (w 0x2eee2dd85e89773 0x18ac5decb7b0cc9 0x2f063158664977f 0xacc5e1c60d0c91))))) (q (q (q (q (w 0x2f1e58a865d178b 0x17ba5e4c32d0f41 0x19325e5c37d0eea 0x2544294bcd85be) (w 0x2f3e146863290a7 0x2f4606e82470639 0x19aa5e9c3af0969 0x12aa5e7c665179e)) (q (w 0x2f5e1d78bd588c2 0x21ac5c44bd989b6 0x13d4598866a9713 0x2f6e00f83c09663) (w 0xde442e4bdd929a 0x7c340870e97bf 0x25345ee846f008a 0x12ba387c4db09be))) (q (q (w 0x2f8e2308be18172 0x2f9628c851b0759 0x2f6a183c30709c1 0x14bc352843f0e16) (w 0x6443204be78992 0x19625f4c5830bde 0x25244c44beb8b76 0x1f6c09a813310ba)) (q (w 0x14c427e84cd0ffe 0x2f665ec894c97db 0x2fb25f7c18d0295 0x113c3d58963134a) (w 0x23c2424bed90e6 0x1ffa5f8c4b30956 0x2e42594bf3824e 0x1d3c5fbc3af17eb)))) (q (q (q (w 0x2fee1be885c97f3 0x26025edcbdb087d 0x2fc2594bfd879e 0x3006314860697ff) (w 0x300e210841d087d 0x10fc024801b0d01 0x301e2148414980b 0x2e22604c0f109dd)) (q (w 0x1cbc2864c0b86ca 0x1184302450d8d96 0x17e404084708e5f 0x103c5d74c0d8bf6) (w 0x284a607c4eb09de 0x13ac278847b01f2 0x10fc024840081f3 0x13d423c8c089823))) (q (q (w 0x2602604c5090ffe 0x103c1d68a13078e 0x304e4358861080e 0x2f9c1f78bfd01f1) (w 0x127c42f886910da 0x13d426687db098a 0x260423d8a1297fb 0x3e260ac40f181e)) (q (w 0xebc2598c15017a 0x2ff429a886f1822 0x21a436587130a5e 0x1f6c26484c510be) (w 0x141443384f5099a 0x1c6c60685090ffe 0x1c7434d87ab0efe 0x21a4282860f1072)))))) (q (q (q (q (q (w 0x1314264849f10be 0x304400083c097fb 0x2f9c38587130802 0x131426486a50d96) (w 0x260407c40018a5e 0x141c60187ff075e 0x303c23d8c130002 0x127c42f88690b2a)) (q (w 0x21b45d984cd0fb6 0x2712000c4f510ce 0x13c405c84b3079e 0x217c4348be707de) (w 0x1f6c262849f09ea 0x21b43d5871b099a 0x52c12681bc81f3 0x11c0ee85fd0d6a))) (q (q (w 0x18ec2c1870b0dfe 0x17b45ed85a308c2 0x109420e8b130bd2 0x443780f90832) (w 0x10dc40f886910c2 0x1dfc29784c9093e 0x1c6c597875d0d36 0x21cc3d48a1d0f56)) (q (w 0x2fb443384f5143e 0x17bc2128b5e8003 0x6f62bd80f98bd2 0x21cc42f88690b2a) (w 0x10061d784b28783 0x1ad6212841d0b3d 0x17a42f785bf17dd 0x3034308863b0ac6)))) (q (q (q (w 0x1ad438088390e3a 0x41e0886f0a6a 0x1d343bf875d143a 0x2ff434d8b2f0f52) (w 0x127c40f885f10d2 0x13142648bed143e 0x2ec2000c8730a5e 0x443843c188f2)) (q (w 0x219c27a8a1f0782 0xbb43ac400197da 0x2ec60f681d08dff 0x2d925d9c60f17d5) (w 0x13c2000c44f0002 0xa1406d4be7881e 0xc8c1ac81d4850b 0x2fbe1a8831e97db))) (q (q (w 0x9b25fec3cf0965 0x304e18f8c0f8506 0x3dc18f4c158646 0xdf260cc1cf182f) (w 0x2cc5094c1b8dde 0x24c24140b3817a 0x24415640bd89e2 0x8ac166898e983b)) (q (w 0x235604a88d4983f 0xdda610c2250295 0x185c5dc82cd0456 0x308e32f865d0c32) (w 0x112c612c5c30bd1 0x30a623085fc984f 0x10542784c2b848e 0x30be13282aa985b))))) (q (q (q (q (w 0x1e22618c3591711 0x2fcc3ed4c3385da 0x269429884bf0a12 0x2fce43a844f0f56) (w 0x144628a85110759 0x145634c86b7037d 0x2dba35bc0c917f9 0x103c58d8a130792)) (q (w 0x13c423d84071637 0x14243ff80f109de 0x113c3d589a50a62 0x101e43a843710d6) (w 0x13d461ac44f16c9 0x2fcc4328407186f 0x30443888838880f 0x12ec1dc841d0e23))) (q (q (w 0x2fce246844f16d2 0x13c457f847b1635 0x17f258dc86b09de 0x1c4c306867904aa) (w 0x253460886bf0092 0x12cc23083af0792 0x32459c850710b6 0x3c400c87ff020a)) (q (w 0x2fcc4328b1b138a 0x1c644d2844f0a62 0x1a6c3d487ab0efe 0x21a443585d310da) (w 0x21c421b881f10be 0x30dc000859510ce 0x1612203c867080e 0x14042828b1b974e)))) (q (q (q (w 0x17b4298819307c2 0x1eac50e89a50bd2 0xb7c1c24ba78f52 0x113c2dd8ba69873) (w 0x18e442f88690aae 0x2e9e43a886f0002 0x2f1a329c6530b3d 0x2cbc4ee88751416)) (q (w 0x2f1e3ff86710df2 0x4a45e3813110b9 0x422887b70a5e 0xfbc32985f8978f) (w 0x3c427784f108c2 0x14c2329c5090ffe 0x26943298bc7978e 0x2cbc3d5877f0eba))) (q (q (w 0x2e9c43685350d36 0x194e43a886f10ce 0x142419b873b0a61 0x2e9e09487fe8e77) (w 0x194e203865310e1 0x13c423083ef13ed 0x16f42f649f789de 0x4a4095850d1292)) (q (w 0x30ee42f8869021a 0x2a5c3ed80d90c91 0x1aa45ee849f097e 0x30ec3ff85071072) (w 0x25341ec8125011e 0x21a427784f107de 0x219c246855710be 0xabc140826e97bb))))))) (q (q (q (q (q (q (w 0x31c0c18c3b8562 0x64c1f0896a987b 0x19ac2dc85e90bda 0xc2c1928333065e) (w 0x141c61e885904a2 0x3fc078885b0ffe 0x2f7406e8105138a 0x28744d28531091a)) (q (w 0x1ea43d589b10e32 0x207c42f8869165e 0x4433865110e2 0x12cc1dc886497bb) (w 0xac40b080310ace 0x91c1288859018e 0xc2c53b85fa987f 0x4144e2885b187e))) (q (q (w 0x26c43ae89f701ba 0x1a6c597874d0efe 0x113c5ee886d0a6a 0x194c433886f10e2) (w 0x26945e34407880e 0xbc43ed46538f56 0xacc1be4bc790ba 0x101e61b840697bb)) (q (w 0x2b6a61bc0cd17f9 0x18d43244c3f8932 0x2f605e84ea9883 0x2e22621c2891711) (w 0x1914326862d05e6 0x12ec3ed80f90af2 0x21a4298848d097e 0x1932622c65110be)))) (q (q (q (w 0xcb41bc4c4785e2 0x2c6e0c98b1a9893 0xdea07ac0f509dd 0xa940c24c4b865a) (w 0x12cc2bb802d0332 0x29061598a40989b 0x313e31682d90c8d 0xf1c626cc4d0c99)) (q (w 0x172c1ac866a98a3 0x18b41aa866898a7 0xc7c048826c98ab 0x15e42f44c578636) (w 0x316e2e9854098b3 0x31761d283e915b5 0x197a62fc3ef0179 0x1dfc2fc4c618bca))) (q (q (w 0x13ec61a4c638d36 0x319e43a840718cb 0xac2634c03f00e9 0x31b60628c6b84c6) (w 0x1922637c5790ac9 0xa3431a4c7185b2 0x172c1b3866a98e7 0x19a40d38c0a98eb)) (q (w 0x313c1718b889817 0x172c2f485790c9a 0x16245a04c778b72 0x9cc53785fa98f3) (w 0x217411283790296 0x15e432682b305de 0x17b42f488590e02 0x21a42dc8c77164a))))) (q (q (q (q (w 0x29be0c5881f10be 0x135c35981bf0619 0x25144a6876707f2 0x15e407c85e90766) (w 0xdec15982250c9a 0x13e442f886906f2 0xd8c42e844f09ee 0x2cc4335885b064a)) (q (w 0x18b45c4844f14de 0x1ffc63a8c0b0c1a 0x13d427c84f709fa 0x319c00086510b2a) (w 0x1c6c4b1876f0dde 0x1a6c3bf89ab0f56 0x21c42038b2f1362 0x2d5207cc5d310da))) (q (q (w 0x3e64b180f9089e 0x13720dfc0a316c5 0x55431a4a6f8d16 0x3943404c0b8b22) (w 0xec42708707008a 0x2e221d8c01f08d2 0x2fc25c4c36506ce 0x21945c4866f0c56)) (q (w 0x1ffc598885b0762 0x21a427a84f709fa 0x1344438881f10be 0xf6438743b1875e) (w 0x16f41d8884108d2 0x113c4a685e90b72 0x207c42f85570b12 0x15e463383f70002)))) (q (q (q (w 0x1cb438d89630ede 0x101c07c886f0f56 0x11bc340470f90e2 0x1c1c42d83070376) (w 0x21a427c84f71662 0x16e42d2881f10be 0x2f5442043078b3e 0xeec1d98865060e)) (q (w 0x14d42b083af0772 0x1dfc3ae870f10da 0x1a6c597872d0e9a 0x21bc1fb88710f56) (w 0x15e4633840701f2 0x17a41ed8b1a8e1f 0x16e4227894d0bda 0x155c31c885f10d2))) (q (q (w 0xec40cc85769637 0x193458d894d075e 0x2f7a1d8c4f709f2 0xc04128885905be) (w 0x193430682b30bf6 0x16e4598885b0c8a 0x21b429a859f0b4a 0x1cb43bf875d0762)) (q (w 0x2cbc377876f0e36 0x21c44b187ab0d36 0x21bc1fb88610a86 0x4633840701f2) (w 0x2f6443243b18e1e 0x210438d872d08d2 0x21bc1fb88710f56 0x3e61d8840701f2)))))) (q (q (q (q (q (w 0x13d427e8c750ffd 0x101e3128c708763 0x2f62387c1f90cd1 0x13aa58dc715135a) (w 0xeb2598c4310852 0x12fc3ed4bd9885a 0xc72633c2e517bf 0x113c5dd4c7184ca)) (q (w 0x189413086089777 0x3196632887498eb 0x2ea263bc5bb10dd 0xcec1bc4ba98772) (w 0x174c5f9886c98f7 0x217c4348bbb10de 0x1c6c4b1876f10ea 0x13d41e088650f56))) (q (q (w 0x3e463288670ca6 0x12ec3654bf38af2 0x16545d48c110e26 0xbb2365c85f10d2) (w 0x196c42e81e30676 0x1914326860d05e2 0x12fc38381930fb6 0x2eec2dd83e10bda)) (q (w 0x21a422786cb10de 0x1e643b7881f10be 0x14043d5871b12c6 0xf0443288750a0a) (w 0x219c000865309ea 0x194e5f980f918ca 0x2d4c333835b0a3d 0xa2461846cb8c42)))) (q (q (q (w 0x19a40fc8c429753 0x192461a84f516a6 0x3e43298621034e 0x210c30240018002) (w 0x194e1a6838481f3 0x2aaa421c0e3174d 0x1684309804f809e 0x14d42b04ba78cb2)) (q (w 0x6344b54bf3875e 0x106c0ef86130c2a 0x19642f58b250bd2 0x16ec5b385630b42) (w 0x21bc436879b0a6a 0x1d343ae85d50bb2 0x1a6c597876f0f32 0x207c42f886912c6))) (q (q (w 0x15e4438800110c6 0x30c631786489823 0x31da608cc1110e9 0x258c3cc86590baa) (w 0x183443a800110c6 0x1afa608cc110c8a 0x2162621c3a50c56 0xb7c3408c6582de)) (q (w 0xdf42cf885d07fa 0x1c1c29885e70bc2 0x17e4159846708de 0x15f420c860d0c9a) (w 0x159c1d686bf0af2 0x2fc41d783c30ac2 0x21bc43685351886 0x1dfc3ae85d50bb2))))) (q (q (q (q (w 0x2cbc37787330e9a 0x21ac43089630d36 0x218c40f885f10d2 0x304443884d10002) (w 0x15e41de85609823 0x183403e86450ce6 0x31de29a85f90bfe 0x17e42ff82750c3d)) (q (w 0xfd463b883898fb 0x17542ec886f10da 0x1dfc26d84dd009a 0x12ec25b872d0e9a) (w 0x217c43487ab0d36 0x11a40008863103e 0xbc45fd43f590e2 0x172c3334bfb8566))) (q (q (w 0x30441fa886498ef 0x2cb60008b2c87eb 0x2e9a5dfcbbf0759 0x217c4348b670b76) (w 0x1d744b187990002 0x20825d3c86f165e 0xebc2598445081a 0x219400088630ac2)) (q (w 0x13aa410c69b0e9a 0x17e423084ab150a 0x19142cf860d07de 0x21d441085790bc2) (w 0x111c22a8457174e 0x1ccc3bf875d0a62 0x14d44b1869b165e 0x218443285d510de)))) (q (q (q (w 0x219c000886310d6 0x2f041d6482190e2 0xc945b04bc193b2 0x2d5433382f10bca) (w 0x2d562dc86ef0c92 0x2e9c322841b18b1 0x16ec32c8b250c1a 0x1e643b7853516ce)) (q (w 0x2d86437886d12c6 0x20261d780011011 0x2d564b18b5517bd 0xaac42c81670e81) (w 0x190c2fc85fb048e 0x16f42df8b550c1a 0x58440483ef0b3e 0x15e42b08563076a))) (q (q (w 0x1dfc3a6853510d2 0x21c4597875d0d36 0x12fc1be8bc6876b 0x1ccc37785310bce) (w 0x20242b082b312c6 0x2162321c69b0e9a 0x15842bf874118ce 0x16f42df83d70942)) (q (w 0xfbc201859f075a 0x18342fc85fb0c86 0x310c1da86450c9a 0x21ac4308b6110ea) (w 0x1dfc3a6853510d2 0x21bc597875d0d36 0x219c43688210baa 0x1e94438800110c6))))))))) (q (q (q (q (q (q (q (q (w 0xfd459689630e66 0xfd6159864a876b 0x183432746438c1a 0x144628884f08e83) (w 0x1e961d283c317e1 0x2fe2404c001168d 0x1f6c438886d0a6a 0x21bc50f8873099a)) (q (w 0x2d1e352870a9043 0xed44048b2d1041 0x20861d2851e876b 0x2d56112822b05d9) (w 0x186a5b0c27104ad 0x2d4a5d3c7010f0e 0x188420184e316f6 0x2f1e619861a96f7))) (q (q (w 0x2f7e13e848f174d 0x2fe623e80c5095d 0x304623a86230c09 0x2f7e32f8bdf0cb1) (w 0x1e142bf81e30d41 0x115430d85e90bda 0x19645ef848f04fa 0x1e6c3b78799164a)) (q (w 0x202443785bb12c6 0x21a443a8b2d10da 0xed42f8881f10be 0x2dec26d886698cf) (w 0x1eac396844507de 0x1814230800110c6 0x1afc29f83e507d2 0x18843228809165a)))) (q (q (q (w 0x21ac430887318ce 0xf2c5fa4b7b876a 0x13343ed800110c6 0xefa633c639143e) (w 0x1c2c0c68565003e 0x186438086a50296 0x17ac32c845503c6 0x1dbc3cc874d0bd2)) (q (w 0x16ec4b1869b0f36 0x21a443a880910de 0x12f4264881f10be 0x21b42bd8001098a) (w 0xefa3cdcb7b18ce 0x1d3c63fc563004a 0x2f8423084db0b2e 0x17a42de86a50e16))) (q (q (w 0x21b42bd885f10d2 0x1eac39689630ede 0x3206000869b0e9a 0x10c2b2816f00dd) (w 0x2fc05983af10b2 0x1112037c4af0956 0x136c06e83ef1592 0x1a54037846109ba)) (q (w 0x111c22c84550e0e 0x12f442f88691902 0x21b4404886f0af6 0x1eac39684c9098a) (w 0x13343ed869b0e9a 0x44318639143e 0x2a141e0406f98ce 0x2ce43588611286))))) (q (q (q (q (w 0x1e6c059806f10cd 0x218c5bd8639143e 0x12ba037c3b50002 0x161c32240b388fa) (w 0x1684592804e876b 0x1ea45b3875d143a 0x217c4348535165e 0x2eac43785bb0002)) (q (w 0x140400088631012 0x21c403784fb0a0a 0x6ec2d2404f90ea 0x219c604804e8377) (w 0x1e6e037887509f6 0x252207ac47f01e9 0x17b462383ed08ba 0x258c2dd876f18b2))) (q (q (w 0x284c1d683c50072 0x1034201847710de 0x218427884ef0816 0x4431887510d6) (w 0x287c25f87db01e2 0x1e6c43280f50a5e 0x142443387ff009e 0x1bc27a887509f6)) (q (w 0x24c0458b1e809f 0x14bc26481bc8f37 0xc1c0658c64950b 0x17e423084d3095e) (w 0x15e41f086450c1a 0x1d3c2b0856710e6 0x1cb429a804f00de 0x2cbc0dc875d0f56)))) (q (q (q (w 0xc1e436869b0e9a 0x158c2bd8bd518f9 0x1aa43c383bf004a 0xebc1ec88390e02) (w 0x194442f8869060e 0x1bc27b84f9009e 0x6e429a800110ca 0x21b434d874d165e)) (q (w 0x218c404886f0bb2 0xc1e43388710002 0xdec27088431291 0x258c3d586ef0e5a) (w 0xbcc32644d390ba 0x1dbc62248098b12 0x16541d889630e66 0x31f21d8c06f009e))) (q (q (w 0x21bc29a8b2f0372 0x1e1c596886d0762 0x12f450f84bb0e02 0xc1c24f84690a5e) (w 0x21a443384f909ee 0x13c328806f10be 0x27fc5d7430790e2 0x210e63f85608763)) (q (w 0xf0c3a786bf10e5 0x17e4222860d075e 0x21ac1d8846109d2 0x19323a7c00110c6) (w 0x15842bc85e317f6 0xfbc63e859f0942 0x1c043ed80bd0f0e 0x12f425d84bf1886)))))) (q (q (q (q (q (w 0x21a44358865143e 0x21c429a865110be 0x10bc5bc4ac990da 0x17e430686690cca) (w 0x2b241d8874f08c2 0x6e43a686b513ee 0x2cbc34d86ef0eba 0x1754437853512c6)) (q (w 0xc1c596886d091a 0x13d4000886310e2 0x5c2183c04f00de 0xb8c32343b18afe) (w 0x2554421474f8b12 0x12f4542853b0ede 0xbb2421c57b0992 0x62c42e86410592))) (q (q (w 0x19945c483630c1a 0x17a42dc85bf0cd6 0x1a6c4b187910ede 0x440f857b1086) (w 0xc1c2f8865109ea 0x14bc27e87ff009e 0x1aa4353886d0e0e 0x21a442f84c91072)) (q (w 0x210e03784f909ee 0x134c4d884d70615 0x216c2308247165e 0x1814303832506c6) (w 0xc1c27a8669160a 0x1bc27e87ff009e 0x21ca269c8610a7e 0xc1c02786211086)))) (q (q (q (w 0x21861d385ce9087 0x17542ec884309a5 0x6433800110c6 0xc1c03784f50781) (w 0x148c2f740018002 0x2ea40fc83688783 0x19a45c482eb05e2 0x2d4c0d386490fb6)) (q (w 0x219450f84bf0c42 0x13d402783070002 0x15ec2f7400180de 0x1be4c5831c809f) (w 0x12aa183c68b0619 0xaaa1b4c4790786 0x18b432444d3848e 0x27de31486689087))) (q (q (w 0x2c5a50fc68d0619 0x17e442d878304a2 0x48c230826d063a 0x265c25580a30186) (w 0xf8e42c887107c6 0x191a4cbc1f70ccd 0x3041374a85851a 0x2ee2564c2ab055e)) (q (w 0x137230bc6190c2e 0x12fc4324b0581c6 0xb40478142962f 0x2cb60648124963f) (w 0x7025b3c3cd0965 0x182a5bcc67b0d66 0x4a43dc45b58b6a 0x2e260e5831e96f7))))) (q (q (q (q (w 0x124413c80770135 0x13740c881e501ae 0xde41bd81150226 0x1ccc37c869f135a) (w 0x137203bc32b0e7e 0xb3c447409b97c6 0x44e05c87dc81af 0x45627d89a91895)) (q (w 0x223c4ed84cd0225 0x79619b865e8227 0x9e62c085831771 0x2b02248c1cf0645) (w 0xb2463d469f8eea 0xc9c163837893b7 0x85410c814a9753 0x2eae08284f2842b))) (q (q (w 0x2ebe18f82830645 0x2e1e4b1832b170d 0x221c009800f1049 0x2fee16682ec97ab) (w 0x4925eac00917a9 0x13aa604c0ff015e 0xc6a622c4f10126 0x3f44124c4784c2)) (q (w 0x221c5ea4c598202 0x3196134831c97ab 0x181a633c19d0311 0x196263dc2610c4a) (w 0xfcc2d14c7f8c76 0x320e034887e9903 0x321618d810103a9 0xc6a5adcb5b15b1)))) (q (q (q (w 0x13ba643c31f0122 0x30fc3224c8993b2 0x2b6c60586be987f 0x302e2dc85a095b7) (w 0x1c4a645c28704d9 0x28ac14e47138d32 0x193430682b30bf2 0x2c7c2594a2b8c8a)) (q (w 0x29b42b34b1f8956 0x2b2e0618aca94db 0x2a0a4cec99d06f5 0xa0c1b84a83857a) (w 0x2a0a647c1f3191b 0xa9c1914c918656 0x273e15e89ce9927 0x51a64ac9d106f9))) (q (q (w 0x12545ec4c97811a 0x9aa5ecc4f309e2 0x32663058605050e 0xde264dc5c10cb5) (w 0x274619582bd13a2 0x182a64ec2130421 0xa1c3054c9f88f2 0x29c2650c4790c0a)) (q (w 0x77c51b4ca39672 0x19a41e489d8994b 0x17ec230860d096a 0x182a653c5350bfe) (w 0x32a623c8ca104d6 0x324158877904dd 0x329c2dd8a549957 0x1b84543877f0b42))))))) (q (q (q (q (q (q (w 0x14d41288a5d0dc6 0x2bec0eb8a4f03da 0x176c2eb8ca91552 0xa4c54088f10eee) (w 0x226406e8007000a 0x23ac0648125020a 0x6b42958a590a52 0xcac1c28244995b)) (q (w 0xa6418582b3064a 0x17fc3c186d50d1a 0x5841068ac508c2 0x139454c4ac584a2) (w 0x11646518a1d0bda 0x4c465387c30f02 0xcac19b824511f6 0x226454088f1064a))) (q (q (w 0x494078880b020a 0x296429488eb0192 0x328a653c2130a56 0x1b843bf85ff08c2) (w 0x2b141088ca70616 0x2bec527853504a2 0x175c6568ca91552 0x226440587770bb6)) (q (w 0x49406e810501e2 0x14ac47580070192 0xa4c5408a590a52 0xacc5e18a3c958b) (w 0x26ac3bf829b0bf6 0x8dc316800e9947 0x1df41228a3d0466 0x199c405860d1922)))) (q (q (q (w 0x167c47d85b90a2e 0x13cc27783ef15b2 0x328c3af80b90fce 0x20d408181250146) (w 0x14d452c8ac51596 0x176c55485d715f6 0x14ac478852911d6 0x17bc22c87c28efb)) (q (w 0x193412285790262 0xa6c1598a3d057a 0x11842ff87830daa 0xc9410882130efa) (w 0x1f9c187830b035a 0x328c37087730172 0x20d408181250146 0x14d452c8ac51596))) (q (q (w 0x176c55485d715f6 0x3246295852911d6 0x19fc2f782270295 0x202c3e180df08b2) (w 0x9142bc812b0262 0xadc15e816f0c9a 0xa7c1598a3d0582 0x17fc3c186d50536)) (q (w 0x20cc46288ef08c2 0x23ac05c87e70146 0x9123c1c52b0a52 0xc143be8a830702) (w 0xfbc02b85a50422 0x10c648878309e6 0x1dcc3af80b90fce 0x40c09280a31946))))) (q (q (q (q (w 0x29645628acb106a 0x2aa42eb8afb0a6a 0x14ac29488eb0bb6 0x1df60e58c148ebf) (w 0x1df444c82510ebd 0x23ac56588350206 0xa4c52c85290a56 0x10523afca4f158a)) (q (w 0x414583898b0b6a 0x47c57c86048b6b 0xc7c3bb81f30702 0x13bc2da81cb0422) (w 0x16d623c8105157e 0x1e0e00687771951 0x1e0c54980c3095d 0x1d7c2da84790526))) (q (q (w 0x23ac52c8a81158a 0x2a4a2dac5290a56 0x1d7e52c810301fe 0x1a7e117869f1895) (w 0x14ac4758acb0285 0x16d45408a590a52 0x13345294783958a 0x22c44e8880a9923)) (q (w 0x32424e8c1310252 0x94451c860d0c8e 0x62452785350332 0x176c6548aa918ce) (w 0x2a0452c8afb0eee 0x1f9c44c800d0526 0x28c29488eb0172 0x16d40b08783024a)))) (q (q (q (w 0x175c2958ac50ebe 0x14943bb8b028b6b 0x2a0c08f824506a2 0x91c19284ef160e) (w 0x1df4191831f08f2 0x2e43f385b50396 0x1e0c00681250146 0x23ac1498ac50ebe)) (q (w 0x2a0452c85290a56 0xabc1408caa8b6b 0x4143af817f0562 0x32c52c8acb024a) (w 0x14ac47585b514a2 0x32522dac5dd0a52 0x29b414f4783857a 0x30c41e4a6d8a6a))) (q (q (w 0x6d433f4ac58192 0x1a341bb830d042a 0x1d4c12782490df2 0x8560b585671512) (w 0xc7c191834b04d9 0x174621885d09513 0x1f62633c4590f89 0x2aa264ac7e90186)) (q (w 0x14cc1d783cf042a 0x293c23c8ca9096a 0xcac528801914f6 0x29ee1e383ac842b) (w 0x2a2a651c16b0e05 0x175439881b70a6a 0x11842ff4a8b82d6 0xebc37084b50efe)))))) (q (q (q (q (q (w 0x6dc29a8a8b14ba 0x17542ec87310e06 0x1c144f7882504a2 0x52441489ef1952) (w 0x41408180ff138a 0x142453449c581ba 0x29a613782ac94bb 0x30ec0c381550332)) (q (w 0x220c2008a8c9517 0x17644898aa31516 0x219c06e85f10baa 0x27a40808527113a) (w 0x329e2da8123138a 0x1b42655c1230965 0x1f1c2bd84590442 0x9143108131122e))) (q (q (w 0x91c19589cb0c0e 0x6dc187830d0f46 0x1e8e2da852710ce 0x1f1c656c1310489) (w 0x81c657c221043e 0xebc3d186e31376 0x2a8c0db816b1956 0x17542ec89130a7e)) (q (w 0x219c09189f501ba 0x3b440785b50a4e 0x48c4e28527113a 0x1f1a655c1010b6a) (w 0x91450e813114ea 0xacc1878a330dc6 0x37415882af048e 0x1592519c5270246)))) (q (q (q (w 0x28cc0b087a30cea 0x149c43381b701ba 0x188435f46758b6a 0xf0c33a857b122e) (w 0x1a144e589c9075e 0x219c55180dd195e 0x14fc25985b50a4e 0x220c2ea85d91226)) (q (w 0x227465389151956 0x3b44fa8527101e 0x48c4e289e90202 0x59451b46758b6a) (w 0x1754489468582da 0x24524e5c5270f47 0x1654546853f0c16 0x149c43388831396))) (q (q (w 0x2a8c56684b5075e 0x1e6c55080910126 0x3742da89c50cea 0x147a29fc12313ea) (w 0x19d633486670862 0x14fe0918b670a7d 0x1b7a3cdc2210f75 0x1b7e103829f035a)) (q (w 0x6c24e2c4470889 0x24a2519c20700ca 0x16ec4894a8d9432 0x18342bc8a430baa) (w 0x142422c86490c9a 0x4ac098880f0f8e 0x2b043d14aa18a4e 0xacc14e86d3143a))))) (q (q (q (q (w 0x4c43e384591542 0x2e43f58783048a 0x245c29380a3195e 0x24643f5816b099a) (w 0x2e429385b510ce 0x19ea3d1c53f024a 0x19740e083430d66 0x18c322860d14be)) (q (w 0x15242bc857f0b8a 0x277453a8ac10bda 0x4f436986cf143a 0x5ac22c8ad3053a) (w 0xe245a383be8687 0x152c2e180650d67 0x18342bc8a430da2 0x132c26386490c9a))) (q (q (w 0xd0c1598a4388b2 0x2a2442d4a5f82d6 0x168432f81ad066e 0x1dbc3b8875b13ba) (w 0x16ec29a8ac10ee3 0x103455f887110de 0x10dc24f8a5f1426 0x13c252fc5d508b2)) (q (w 0x1dc42f48579187e 0x16ec55f88710a6a 0x21ac509886f081a 0x4e42ea8a5f0442) (w 0x30c05185b5021a 0x116403880c90172 0x52c2e285ec8ee3 0x59c37a867f143a)))) (q (q (q (w 0x21c4125825302de 0x273c15e878312be 0x10341228947157e 0x207c509812b0086) (w 0x207e434885f0ffe 0x1dec52186d51379 0x4ac2ea88171582 0x5ac1108783048a)) (q (w 0x16d422c8771103e 0x30c0518437093e 0x2a243dd47718192 0x2eda40fc1ad036e) (w 0x85c10d827104a6 0x81c14f829d0ace 0x1d7435e86cf0e96 0x1f3c29a881f0b42))) (q (q (w 0x10343e68abf0b76 0x1ecc00b85d50086 0x5ac09887bf0f92 0x207e10f87828e97) (w 0x21a60b5874b048a 0x2abc19181cf10dd 0x944378885b13ba 0x2a0c4388b15048e)) (q (w 0x1ffc5058abf057a 0x4c4094840d048a 0x1dc443487b71426 0x32406180a30b6a) (w 0x1fcc2dc85b68ee3 0x81c557865f035a 0x1bbc378896113ba 0x1b323dbc21f06f6)))))))) (q (q (q (q (q (q (q (w 0xc7c18e81ad048e 0x1edc192832d0fbe 0x158a3dbc16b043e 0x25543ffc64d0af2) (w 0xd0c29a876f0566 0x116411087f31582 0x4ac3a587d50baa 0x15043fa87b7048a)) (q (w 0x1f6c206816b157e 0x127c2da8771192a 0x2e406180a30aae 0x8843c143438192) (w 0x914509816b10d2 0x10343ec87090256 0xd0c27a850909e2 0x30c05186c70b6a))) (q (q (w 0x14fc09280c90172 0x28b422243438f46 0x1d2e27984a908e6 0x13c440f82450256) (w 0x1fe43b8c40d02d6 0x28c2da89b710ea 0x49406480b90186 0x21ca42dc7a30a7e)) (q (w 0x16d438687f70ee2 0x32405c80c30146 0xd0c3d1853f024a 0x1d2c278434390b6) (w 0x1cc43a480168e97 0x102c2068a130fb2 0x16d409581310e96 0x32405c80c30146)))) (q (q (q (w 0xd0c3d1853f024a 0x1dc626687d88e93 0x1ede0b5881f0f6d 0x13d43db84cd0fb5) (w 0x1db43b8840d09e2 0xd0c3a482450baa 0x2e406487a310b6 0x16d409280a30186)) (q (w 0x2b6a1a1c5570a7e 0x12a4239844518ba 0x155c266888f09e6 0x220c2068abf110e) (w 0x32441287dd0a4e 0x1b1c1a180c30172 0xd0e29f81250a7e 0x16f42638aab0b49))) (q (q (w 0x2a1c43b85ed036e 0x9b43c0831d143a 0x183431686610bf2 0x2234442887b0c8a) (w 0x21f444389d907ae 0x1ee411081131106 0x111422383e908ba 0x276423084a90a6a)) (q (w 0x2afc27884f3111a 0x1754021840d1116 0x2e406488250fba 0x149c44181250186) (w 0x16d443e888710b2 0xd0c29f86c7086e 0x6b45448a4c8e93 0x9444f388a88ee3))))) (q (q (q (q (w 0x24f43b886cd048e 0x13343e847718d0e 0x28aa3b8c7710442 0x88456947818a6a) (w 0x1e0445387cf036e 0x1984159826d063a 0x1dc4322864d0c5a 0x6e42fe477182d6)) (q (w 0x229436782510f03 0xacc136831d053a 0x1934306862d0cc2 0x24dc26689390c8a) (w 0x4c422f83e90ee2 0x5ac2da881f048a 0x1fdc1108a1088bf 0xfa422e8a2b0f5e))) (q (q (w 0x1fcc3fa89d90a6a 0x26840b5845f0fde 0xacc1f1445f888e 0x1934306862d0cc2) (w 0xfa426688730c8a 0x21c443789d90a6a 0x16d422f886b0fb6 0x175405c80c30146)) (q (w 0x13cc23084a9088a 0x1b1c2068abf09e2 0x443a483430a7e 0x149c6578af287c7) (w 0x117e2ca85570b6a 0x28ca3b8cc430909 0x1d4c12582530d86 0x1b442b38a390afe)))) (q (q (q (w 0x12ac35f83af0c1a 0x14d40b585570f4a 0x28c2ab89150ee2 0x19a2368c8cd121a) (w 0x19241d1837f0a3e 0x310c09586210d7e 0x149c36847539392 0x81a368c9c90186)) (q (w 0x116436847718d86 0x1f1a368c3430e92 0x1d4c36847a38a4e 0xd0c05c855708be) (w 0x91409887a30442 0x1d24051816b103e 0xd0e1f189cb07c6 0x219a22fc5270fd5))) (q (q (w 0xf8c22f83430a4e 0x1b321a1c0b90b6a 0x1cc43828251036e 0x175465488290442) (w 0x325c0988323002e 0x207c5538245028a 0x5244f487d902d6 0x2e406483431426)) (q (w 0x1b1c2da80a30186 0xa621a1c7490a7e 0xd0c09243e384a2 0x176448e43438a7e) (w 0x29d4266858488bf 0x37c33b8a1d0eaa 0x25fc0b481630da6 0x9441108ad30536)))))) (q (q (q (q (q (w 0xb1432689328da3 0x4ac40a47498566 0x6dc34786d1048a 0x884498884511ae) (w 0x91c4e7468f90da 0x4ac08f8245063a 0x9b414386668da3 0xd440e3831d0b9e)) (q (w 0x1b443a581391512 0x8843a4868f1146 0xf5c1f4845d0f96 0x12a4222842d17b2) (w 0x13c42ea84f3125e 0x1fc4021840d157e 0x1c0c46c888910da 0x28c05c80c90bb2))) (q (q (w 0x1b1c2da81251596 0x14fe1a1845f0a7e 0x2a8a347c21f16e1 0xd0e1a1853f0bb2) (w 0x28da29fc6bb040d 0x23c235dc38f0a8e 0xf9425946d18a56 0x1d2e3bc8c3a8e93)) (q (w 0x2c7a3a9c5b50bbd 0x29643a58a810062 0x49408281030ebe 0x29523a5c34314b2) (w 0x1d562dc85c914ba 0x1d543358bb10b6d 0x12cc1e483ad15b6 0x11cc27286d11502)))) (q (q (q (w 0x11e42a08a4f04a2 0x3c4405875f0ea6 0x294425784e901ba 0x40c29588990e96) (w 0xd0c52c8125020a 0x28ec12245418b6a 0x294c51e8215099a 0x16d457e85570a82)) (q (w 0x202c41988c511de 0x226406e875f01e2 0x296409281050a56 0x8561a1874b14a2) (w 0x1d7c10a8bfd1551 0x29645658343024a 0xf1c4a142158686 0x91c3048499075a))) (q (q (w 0x1b445408a3d0536 0x13bc0658a510146 0x48c1a18a59160e 0x26643254541842a) (w 0xf1c1d684990c12 0x1b542a089430ad6 0x14cc3b685a50eca 0x32c3688a811952)) (q (w 0xbfc1f78b0709de 0x2bec2da8afd036e 0x2a4c09184f3081e 0x296410a80c30192) (w 0x14ac3f345418686 0x2a1c2dd85a28e97 0x12644fe829b0da6 0xf1c64483ad14aa))))) (q (q (q (q (w 0x6dc09180a314b2 0x293c12885b515fa 0x12ac10a80cb14a2 0xf1e1a18a810da2) (w 0xf1c554816b14d9 0x16d457e84ab075e 0x294452782510146 0x32441a182150196)) (q (w 0x13bc05c874b0a82 0x103c57d83ef160e 0x324549812309e6 0xd0c52c82150186) (w 0x250c2b8876c878f 0x9141a885251602 0xc9408f826d1506 0xc8c18f82470506))) (q (q (w 0x103c02b83c7153e 0x296427984ef160e 0x32c52881230146 0x1d2c06180c91526) (w 0xf1e1a182150172 0x2954367860f0f01 0x294c51e86670536 0x28c2bb85870b9e)) (q (w 0x12a423080cb14a2 0x11e42a18a4f042a 0xf1c23986d1075a 0x15061a18a8114b2) (w 0x164a3a9c16b144d 0x15dc2a083a30c92 0x2bec2a187531552 0xa1c0c2831f039e)))) (q (q (q (w 0x5540ac82830502 0x2bf4540824704da 0x294409180a30b6a 0x30c0648a930196) (w 0x293c10a84a908c2 0xd0c52c83c708f2 0xd443738a548a83 0x27743778379048a)) (q (w 0x1d5619286cf139a 0x27641aa858b001d 0x1b9c3c786408b17 0x15e42c58a550c1e) (w 0x1d5414e81610aee 0x2a0452c8a53147a 0x162e27a83250da2 0x69c144837f05e9))) (q (q (w 0x1984639475f8c92 0x1d5452d8aa88ecb 0x2bf45298a3d0b16 0x1d943af84f50b6a) (w 0x15c0e3854309e2 0x1504191831d039e 0x48c05c80a31502 0x32454980cb14a2)) (q (w 0x11cc10a84a90186 0x29641e38479149e 0xd8403045418686 0x6b452a80590a26) (w 0x26c44ee83090dce 0x294c51e829b0d9e 0x13d427187650ebe 0x914098812b14b2))))))) (q (q (q (q (q (w 0x293c12883251506 0x1d7a2c5c74b14a2 0xa6c2fe8a3d0c1a 0xc2437089ab0efe) (w 0x13c42078afb036e 0x2bf452c83250b16 0x293c12884610b6a 0x161c626458b94a2)) (q (w 0x19545e78a548eab 0x168c18485fd0b72 0x1b3c54389b10372 0x1d5451e829b0da6) (w 0x150c0db87531552 0x102420783ad15f6 0x2bf454084f107de 0x48c05186d10b6a))) (q (q (w 0x118406180c91526 0x2a7c12884730952 0xf1c23c8a4f0a82 0x8540658a5114b2) (w 0x7ec02c47538686 0x144c2e741fb83e2 0x6e42fe860f14aa 0x28c51e829b0d9e)) (q (w 0x150454f825108c2 0x293c52980cb14a2 0x1d4c27181fb08f2 0x3245498a59078e) (w 0x85409180c30686 0x18429589d08eab 0x16a4554805902d6 0x199c0fd87550ba6)))) (q (q (q (w 0x162c3a585b515fa 0x30c0648a9308e6 0x183427180b90246 0x183c52a85170a26) (w 0xa6c36781b90bfa 0x94423080a3147a 0x32c5288541153e 0x11e45278a53042a)) (q (w 0x1d4c1a18a59078e 0x1d561968a828a27 0x1dfc14d8bc50bf9 0x14ac40547659356) (w 0x1640d68309066e 0x91409585250866 0x2aa23aaca550eaa 0xacc0b5864d0b0e))) (q (q (w 0x16d457e829b053e 0xba434782448f1f 0x69c33381fb001e 0x6e42fe860d0c92) (w 0x1d544ec878f0d9e 0x144c3b286f30dc2 0x9442c5875309c6 0x11cc5278541153e)) (q (w 0x29641e3846108f2 0x1b442da8afd1502 0x32c52881230146 0x1d2c06180c91526) (w 0x8561a182150172 0x163a1a1c60f0c81 0x87462543c78e92 0x8542da89c08a27))))) (q (q (q (w 0x188424184f28a83 0x40c206866b0932 0x7640f6899b001a 0x3fc53e458b83a6) (w 0x1b4631086048d9f 0x1b86078851709e1 0x1bce06380c11345 0xc723a5c1ad00b1)) (q (w 0x1754538475397da 0x17643b64755842a 0x47c57c86070ecb 0x12542418265063a) (w 0x103439e81c709e2 0x41409280c10de6 0x1e8e2ec89028f1f 0x1bbc4b0820702d6))) (w 0x3dbc32506f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(39,1657391190238691376),(55,73449401725068866288173190),(59,58654213787730314096025697240844836890),(65,130869245464505973024653331),(77,104580016185719544928231450),(89,133605092409491),(94,8929215044004330766538),(107,9150404751430072582169),(122,1094495670428213395),(124,9003105606939157643476),(137,136351656894518),(138,37782400260714570023657520),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110310195234),(166,873791246241448070),(167,873793445264703622),(168,873797843311214726),(175,107214464712872),(184,10846928735012546469894),(185,10847144907794660253702),(186,10847144912192706764806),(192,1040432131183337622),(194,819750800968704134),(195,1035923583082487942),(196,1035927981128999046),(211,16712106153),(216,2170465435547780508135207559380998),(220,3416435),(221,13355924648406880313355),(222,500916249595990120877827675837286534676546),(223,221207),(224,10994736881380184383498),(232,837765199746654346),(233,1053944579064430763),(234,1053937981860438154),(235,1053944578930204810),(236,1053944579064422538),(242,14020088505352482938909),(253,1067464173972308107),(266,1761375),(289,105564995960976),(290,12885680192),(299,282280554095039643588122443794),(300,2312442300355490579888528234397714),(309,837769598330101906),(310,1089971177462849682),(311,1089973376486105234),(316,2535600814893068716180202670424098),(319,126034796609696959604080660),(322,64079857647624576849592456),(371,7121285487298574753916),(374,15089887040847405711394),(379,1116998273120780440),(381,1116994424628682904),(387,1562782060006162458),(417,13872514559911175979064),(436,1094495120404373705),(439,623980117333645621126086623388),(451,80273610948675),(461,14794739153262386675778),(472,88859922021831174867181574),(474,136905574113481),(479,12027664488512367419398),(480,194070782279728),(483,1117020816129319062),(488,1035945575865450695),(489,1035941177416278150),(490,1035945575462789254),(497,11437499272096421175334),(506,136905574121529),(511,12175256455500821782538),(512,14429634631),(515,136905506611381),(520,1053962173398221003),(521,981897982156300426),(522,1053955576194228362),(523,1053962173263995018),(557,8412670175645416308881),(559,15369625702),(561,2028466291749516060052333485178886),(565,134702725243050),(568,12470404365078758055954),(576,981902380739747986),(577,1089988771796639890),(578,1089990970819895442),(579,1089990970954113170),(584,1058448728715903115),(604,14942407690241069121602),(608,826976288808761382545797021775),(617,101167352037427),(646,2515266406971510306941989988876316),(648,68916852301775236653883546),(649,11806479192865622056977),(650,2150183021712667094620374800023562),(656,138553297944732),(657,3023201),(667,194620672491619),(668,194621209362531),(669,194621209395299),(671,1445681871819456550),(672,778286),(673,133056612294850),(706,13282196222757367775272),(709,42041886271067702530303195123021103275),(711,136355080093896),(712,128108541313192),(713,136355079848104),(730,1433695),(739,2515288693821595292415957181939756),(742,138554371817676),(743,130307833036972),(744,138554371711148),(779,2535600817311067929355453626384418),(781,13724918087124272185396),(782,13724936101522781667380),(783,13724936103172250435636),(792,1135043461982863540),(793,1117027414004367540),(794,1135041812513849524),(795,1135043461982617780),(801,136904767873081),(809,869297544769175725),(824,3539038),(825,14351864145614343323654),(826,9335151499467107565724),(827,14499438098204019736582),(828,14647012050793696149510),(829,14315123789751604543522),(830,9298028306845622304814),(831,14942159955973048975366),(832,15089733908562725388294),(833,139104933011640),(834,17115838850114959986196219847254360074),(835,299613832073013721411117850646),(836,7084382990303103352984),(837,2842939),(838,3547451),(839,1441187618577834009),(842,3350799),(843,3481873),(844,14647165183078376472610),(845,3440734),(847,4612167947572344217617),(848,14794739135668052885538),(849,614054529363309102598229131288),(850,14499591248083033849922),(851,3187043),(852,3187015),(853,869297544769192109),(854,3186983),(856,3350823),(857,247614002861602096447494873094),(858,1630361895557636173),(859,15503908999),(861,245127845437653925773738852358),(863,1121530463070748872),(864,2482270),(865,3547439),(867,14429905050),(868,963869287847886934),(869,626472924476854018960980017339),(870,31131869222131182101413910),(871,14698569875),(872,1139547611231699154),(874,3547447),(875,1121496924475826326),(877,3350841),(878,7084401006900636123292),(879,6288294749438710112992674367979542),(880,139102919409821),(883,14020088512500852293692),(885,3350845),(886,80273610948709),(889,963870935705796694),(892,3547457),(893,3285347),(894,2028448957264014187361744988487686),(895,13318999609771288756258),(896,14942313105852063088706),(897,1035908187906162790),(898,1089951383434608754),(899,15052993570294320398402),(900,702641815480746012),(902,1116972981198831736),(903,1139544862049927341),(904,3724368744495445259213762556098501381221564482),(905,12212194965348715659298),(906,3383631),(908,3481935),(909,3514703),(910,3187027),(912,3449175),(913,3514711),(915,309517352055422027111600873532),(916,3416411),(918,3514715),(919,134156727894099),(920,1053922586415644778),(925,4612172458869559615517),(926,986403780672577675),(928,136904768422005),(929,125903880405126),(932,128107534688406),(933,909811796520558635),(934,3449191),(935,1121530463137489065),(937,76473192009122789901680778),(938,1925215),(941,3383659),(942,3416427),(943,1121530460318908568),(944,8634112159971199967296),(946,15705333967),(950,15705358563),(952,1950085030084952102),(954,3023169),(955,15235301551),(956,133605361377430),(958,73146911988719982226849931),(959,3449203),(960,1878064824006098994),(961,2398324453952576495638),(965,136355885244595),(967,4746626129676867041987184293142614),(968,3449209),(969,1914089222441615402),(970,136355885326525),(971,1661896989157851196),(973,837748699420827695),(974,11585118278274758623261),(975,8486470663288825381058),(976,51681409073200),(977,117661636542550),(978,1089990971021189321),(979,423369154989801494),(980,3473502),(981,3506270),(982,837771247530205330),(986,37783396497499936804028481),(987,4340948219482639727694642130837546),(1004,684627416971264024),(1010,121510465020102),(1022,68915929865480813025755282),(1023,13208990254245236981798),(1028,136904701190297),(1039,2398324453402820681750),(1040,995415378108162204),(1042,819735405792378934),(1044,837749804301860922),(1046,968379483135492160),(1047,1441187618846343197),(1048,2842718),(1050,927821796849270862),(1052,14315123807345938333762),(1054,981864992377716826),(1056,3948026620722459328591),(1057,139104932528309),(1059,2028448958775319035842518483009570),(1061,8486331036855090684078),(1063,1053937981860438171),(1065,1035943925054292115),(1067,1135006073687965820),(1072,130307833110700),(1099,1121529910227468455),(1129,8633918497494601515146),(1130,1053958323832209555),(1134,51681409073208),(1185,133605361377478),(1186,13429788191944845393964),(1188,105564794388529),(1189,1504246261309063238),(1190,183623744045126),(1191,196819561537603),(1192,196819561537571),(1193,14430126151),(1195,8486186851289478258712),(1196,136354878128230),(1197,126454038732905),(1198,563001634830286877),(1200,3383599),(1201,3383390),(1202,2891870),(1203,3383611),(1204,126453501706321),(1205,2028448957264014187371642338213922),(1206,3481959),(1207,1914086473058533414),(1208,100615380738099),(1209,127008022782102),(1210,3022942),(1211,57180913532976),(1212,11142297321521979711530),(1213,2515288693821595256373964144181282),(1214,175926222979119),(1216,118210788794503),(1217,14631485535),(1218,136353804664890),(1219,1657391188694999088),(1220,1855549572299366448),(1221,8965991420966902775942),(1222,11437526296992653131814),(1223,11806479192865622130736),(1224,1135043461982617785),(1225,14020088512500382261301),(1226,1657391190573965353),(1227,1139544858761240749),(1228,837771247731761298),(1229,139104596893867),(1230,2398346977998698528794),(1231,1139547611231568050),(1232,1139531116141191322),(1233,963850593868234838),(1234,3514721),(1235,2892097),(1236,176477925245008),(1237,3449143),(1238,3383643),(1239,2892123),(1240,3416379),(1241,3121499),(1242,3468402261007941468208),(1243,1134987379708313724),(1244,864771402066083904),(1245,3481903),(1247,1035929630799093894),(1249,105558351282222),(1250,113813011087441),(1251,14765744323),(1254,3383607),(1257,16980418780),(1258,423371354281492506),(1259,9150548936445525671993),(1260,9335079443522806939842),(1261,1441220608355999797),(1262,3416445),(1263,133606032556210),(1264,1117010361103884343),(1265,16309330098),(1266,16980418748),(1267,1139516821147631770),(1269,14698373270),(1270,117660227199034),(1271,7932924192900087103622),(1272,102814740168794),(1273,12550586507),(1274,14430003350),(1275,1139544311153000629),(1276,1139547611231699122),(1277,139104933011688),(1278,16712106041),(1279,990912328639307915),(1280,8929260079443331440723),(1281,1134992872366907451),(1282,8486340029205837258813),(1283,8929061886975671803965),(1284,8929206021953145167936),(1286,9298212941231439749181),(1287,1612355193964904486),(1289,783706608773414958),(1290,16309330130),(1291,869297544702107818),(1292,16711983288),(1293,842274297670213779),(1294,3481969),(1295,1950091627960025114),(1296,14295900304),(1297,1441187618644942865),(1298,120410080493651),(1300,8486484158686758821927),(1303,1049465172316979367),(1304,102816753819802),(1306,114363102478407),(1311,9150639008432972570679),(1312,824250001340702771),(1314,1661896989224960060),(1315,13651153631026661179442),(1316,1135028616293875868),(1317,1116976274834137143),(1318,9150422825756194070571),(1323,120960977617083),(1328,14429667475),(1329,1261591),(1330,12282183827),(1331,13208332681418425950255),(1332,73146875104243433853862034),(1333,1711436585663037469),(1335,11621872155385632800794),(1336,14362984543),(1337,1441218405574565936),(1338,202317119217681),(1339,139102985822269),(1340,16711614569),(1341,69823878766432928203858114),(1343,1116999922856960055),(1346,1121523863249158325),(1347,3481963),(1348,73147133372170714242826386),(1349,599232499111764944048062873734),(1350,15369437304),(1351,11585073225236054728730),(1352,13355929156954310008879),(1354,563008783602286640),(1355,1103514963975757970),(1356,139102986403949),(1357,1950091627960090666),(1358,1896046233139953702),(1362,1139545411738575036),(1363,14698438810),(1366,1139544860908855483),(1367,1711436585058926652),(1368,16710967353),(1369,9150449786876590481433),(1370,11208441991),(1371,69519986937908557633470598),(1372,12013715603),(1373,118208708395143),(1374,864770298594459695),(1375,1094495120404332698),(1376,1657393389530382384),(1377,7084252354570109820987),(1378,981902926401323098),(1379,936862535503896711),(1380,8929061902373466046630),(1381,14698602643),(1382,8486326530506415587462),(1383,927847080649941009),(1384,968389382498336903),(1385,16926990832651539952484374),(1386,100616455241779),(1387,9150449853405299318936),(1388,1630371791766306890),(1389,76171514204267914326606024),(1390,121510733439126),(1391,16616688732438838669006218255830958086),(1392,486432744583692336),(1393,1135044011537268948),(1394,134156726853683),(1395,1094477526070509718),(1396,136905573728361),(1397,1094477526070542490),(1398,869297544030929050),(1399,7896008195550892179510),(1400,139104060407869),(1402,8043744272225300602907),(1403,136905573867689),(1404,9039899997201130422428),(1407,1139539913039519898),(1408,133605831188693),(1409,1094498968963555482),(1410,104575551798932480008347677),(1411,120410617782426),(1412,1094498968359362743),(1413,828762948898046099),(1414,423388948615282714),(1415,990912328303329419),(1416,68725584314442),(1417,70730278001252019864174786),(1418,1441220604597829661),(1419,117659421491225),(1420,120409141239986),(1421,124829523398551106010865738),(1422,133605831123122),(1423,968382784556294282),(1424,1657391190574112809),(1425,1099011914909311159),(1426,202317388111945),(1427,102815746965565),(1428,202317388120143),(1429,8966176068551893532811),(1430,14429667463),(1431,3407966),(1432,130306826453197),(1433,3121246),(1434,563013732344250460),(1435,423370803921633306),(1436,14430126215),(1437,127008828481746),(1438,193520355475535),(1439,109413756493959),(1440,136904768413865),(1441,202317387915312),(1442,8486331036855090659496),(1444,1612355193965133894),(1445,869295345343209638),(1446,950360688727310483),(1447,1103484725191131290),(1448,1121502422369616022),(1449,1139547611231781084),(1450,15089887047994768236578),(1451,9187514501979400765607),(1452,940909693975689224170446225468),(1453,109416789780675346681192522),(1454,76171477315282266889027794),(1455,2515288693821595292415957181939761),(1456,282280554205729115229634494482),(1457,1228827),(1458,6308986960),(1459,118211392749703),(1460,1504258906229694538),(1461,127008023134415),(1462,1612380482799722594),(1463,14430027911),(1465,101167352135815),(1466,136905573802167),(1467,95667175825457),(1468,2150183023526277184971203076702218),(1469,100066094661648),(1470,103366643826845),(1471,1012672734756945604285477224482),(1472,124806851911818),(1473,59380607991888),(1474,51681409040432),(1475,423374103060545565),(1476,846779546028163211),(1477,134156727500883),(1478,14429904967),(1479,8043618171440365387911),(1480,145657470096019569166547312004427082432546),(1481,423388948615217178),(1482,133603012305043),(1483,1139540462862344379),(1484,120960976576539),(1485,563013731404709948),(1486,128108608544978),(1487,2941275),(1488,4612208487667383885853),(1489,106115489988665),(1490,1666466560019808338),(1491,2434178864865468816033824912195636),(1492,1441187618846318617),(1493,120410617757883),(1494,120960977551547),(1495,102816485294234),(1497,14020088512500852416604),(1498,423374103060611101),(1500,2535571101611267883558907536539682),(1501,1657393389530579023),(1502,1139544861848600780),(1503,626472924144776597936163848386),(1504,626472924218563573681246240962),(1505,16711614581),(1507,2434178864865468816020628893401122),(1508,563001634830377008),(1509,468418346074177584),(1510,136904768495799),(1512,103366642786331),(1513,118211594076231),(1514,819754099772031030),(1515,14429085767),(1516,68916852333301533960061082),(1517,6775131975356348764950071230414920),(1518,175934276116528),(1519,63140865398124028221031242143631999042),(1520,14430126233),(1521,14429659219),(1522,9335079443521531822237),(1523,1058466873409224843),(1524,13873608934620693921833),(1525,1711436585663029340),(1527,1139516821147566234),(1528,1089990971021230278),(1529,13208765036330985783399),(1530,14430027929),(1531,14429659207),(1532,133605092679827),(1533,1012671525831125987457279295522),(1534,127008022642823),(1535,118210789040281),(1536,1139544311555596466),(1537,12322848430735546228806),(1538,67963555842068352477073370509482319890),(1539,1067481768373346442),(1540,14698094739),(1541,1630433364417462314),(1542,916177787583101432530488442964),(1543,1089975025887764626),(1544,1121529913046393045),(1545,73146911988722182323912850),(1546,8929066404872709161106),(1547,846779545692643467),(1548,1058449279075721355),(1549,226503757856816),(1550,828762947153215635),(1551,11806479223652350386217),(1552,122105197422654854925713442),(1553,517282369375258673271751436169384236122146),(1554,1657393389329055821),(1555,1657393389329047629),(1556,1666447868389384242),(1557,1666447872617250931),(1558,70730278001249820706291850),(1559,1094477526137757862),(1560,136903493353653),(1561,13761721467540317995042),(1562,6308986959),(1563,127008022913159),(1564,1121502422705299632),(1565,8929061901822569136274),(1566,8929264565456209068167),(1568,9298280542511964815540),(1569,1139547610359300309),(1570,120960977551507),(1571,1094478076094881962),(1572,1441220604597854264),(1573,1441220604597854256),(1575,1139547610493149365),(1576,75264192600716640523985070),(1577,1139539913106481325),(1578,1139547609687875765),(1579,8929070911221921120426),(1580,842273196279382070),(1581,16242270435),(1583,8929215044004330766411),(1584,14020088496555651727409),(1585,522480785271013458),(1586,1094478076094660755),(1587,117657408553041),(1588,515043509127709528072547041414),(1589,842273746773524627),(1590,968376736504135827),(1591,1612416766616059942),(1592,1094478076094898330),(1594,1121529911972421813),(1595,1139544861915447469),(1596,136904701305001),(1597,1121529913046163637),(1598,921139219441970303187357958226),(1599,14020088512500382638172),(1600,13355929156954645700650),(1601,927841582420713489),(1602,70729097265498520043225243),(1603,103366643761299),(1604,76472970792326687394119834),(1605,1103514961828012178),(1606,9298023808193931870364),(1607,9298023808193931911324),(1609,6899906535768877908119),(1610,5608490317826732245016),(1611,873796744135131270),(1612,8966135548799832473746),(1613,14020088509751536091181),(1614,96218677297201),(1615,1094498968963571890),(1616,1094498968963571893),(1617,69518621698681120282239015),(1618,16616688737389691836617105506075492358),(1620,73450582456316567458594962),(1622,9731563584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c42cc6cd0f45 0x1e3c44087b7063a 0xdcc08281250146 0x49405188588f1f) (w 0x125427847b7820a 0x103442cc73d0906 0x216e44086f304ca 0xc8c123808d0f6e)) (q (w 0x1e3e08281250f1e 0xd4448587971581 0x120c132831d064a 0x1cf427884f5092a) (w 0x41406086f3081a 0x1400680ce8f2f 0x8542ec8a708f6f 0xc8c35581d490d3))) (q (q (w 0x1b3456982470566 0x22043db87a302d6 0x4c43e284590f2e 0x16d43c78245025e) (w 0x1d54482854114e2 0x41409280a30a52 0x2b023c7c2151306 0x1f14485879788b2)) (q (w 0xdec122813117de 0x1b4c4e68a1d0dde 0x1b4e18f83250a52 0x234369829f10b5) (w 0x6b41028323048e 0x24142a08a710f1e 0x49405185290eaa 0x81610a8983020a)))) (q (q (q (w 0x88410f8cad0f89 0x1e3e26689088da7 0xd840fa838505be 0x4ac219852500c2) (w 0x14a4098812f0fd2 0x162c3c74061842a 0x2b0419b8a4483eb 0x7ec0fa890b0b76)) (q (w 0x1254030805903a6 0x103427984f109ea 0x260c53885b50de6 0x1504369820513da) (w 0x4bc3f4812b101a 0x14a409887c508b2 0x1862ca8125042a 0x2b4c48482b30d05))) (q (q (w 0x240c292816b0d0e 0xbc22285d9085a 0x1b3c24a80cf0906 0x260c53884f309e2) (w 0x28c09787e90256 0x8144f681b7024a 0x18444085410da6 0x168a0e9c2150a52)) (q (w 0x19fc3ae814b0b7e 0x93c12486bd0582 0x5ac366820715a6 0x74c1f788691206) (w 0x20dc0db80611102 0x8144f688ff1192 0x19409787e90da6 0x14a409887c500c6))))) (q (q (q (q (w 0x4940518541042a 0x1962ea890480c3 0x8542948a7100c2 0x5840b58aee80c3) (w 0x7d6263870683a7 0x15fc2be85bd05da 0x25843b78a750bda 0xcbc19981d3040e)) (q (w 0x20dc187830d048e 0x116429488ff1192 0x2d4444041d3836e 0x15ec0b0816b1212) (w 0x28744dd8a75040e 0x176448181d30dc6 0x48c0328529036e 0x1fa43e2806101ba))) (q (q (w 0x4ac0978131101a 0x1b4c10289ed14e2 0x18610a85410a52 0x259c18681b700c9) (w 0x2034195837b0dde 0x260c53880dd01e2 0x14a4369820513da 0x18412282150a82)) (q (w 0x15e42bb890280cb 0x17bc0b085330ab6 0x1d6c50e82070b4a 0x74e37786f512c2) (w 0x4e20fdc6f30249 0x1b40748071021a 0xc05b86910d3a 0x11403e88810cee)))) (q (q (q (w 0xc34184801d02d6 0x1bbc4b08967040e 0x260c268852b06f6 0x85446488370a82) (w 0x1a3c4404003848a 0x110c22c81fb03a6 0x1fa43e283ef081a 0x242c09381290dc2)) (q (w 0xc195832d101a 0x6dc2ec81251206 0x9140328755120a 0x1b4c10289ed00c2) (w 0x8544c18a710a52 0x58426940038a82 0x1b0c34682070612 0xaac0638c9680c3))) (q (q (w 0x12542414065855e 0x74e0b0820681d3 0x8160a9819706dd 0xaac063818702aa) (w 0x2dc0924215855a 0x9241988308848b 0x30455c82ac86df 0x6dc29a85a08887)) (q (w 0x15060b08ad489a7 0x196a1eac3e507a9 0x14d42fd458b8b76 0x19de3108b228b6b) (w 0x1ff42e583590ccd 0x19144cc82810aa2 0xe5404a8649034e 0x1a1e31086070c0a)))))) (q (q (q (q (q (w 0x22ea1e8c3d10065 0x2e417a46918d1e 0x113c10f88b08d3b 0xc7a35ec5e90bd6) (w 0x2a6c33846cd820a 0x1c123aac32d0da7 0x1e8e492800f0012 0x216e2dc84f5172d)) (q (w 0x21a611b82330011 0x21ae11b82330ff9 0x20a2436c1ed03ad 0x21be450800f0012) (w 0x62243ac1050645 0x2c4a0c4c2110bb6 0x4c43748d98bba 0x251e080831e90df))) (q (q (w 0x255627284950909 0x257e33384990c65 0x244b3c0131371 0x25fe45c81c30396) (w 0x22e4004800f12cd 0x5fc05d82b092cf 0x181c58e89909307 0x2bc07e81249323)) (q (w 0x3f408089b8937b 0x21762ed885c9383 0x272645d83b91165 0x18224e5c2890635) (w 0x257c62949cd8126 0x4924afc3590b96 0x8b40a549cf862e 0xd6462b49d18e02)))) (q (q (q (w 0x27b624a848093d3 0x173a505caa50c65 0x19a43338a118862 0x173a515c99b144f) (w 0x12643358a2d83e2 0x1992515ca2b074e 0xa044e5470f8e1e 0x67c0cc82109397)) (q (w 0x18c650586309467 0x282e27d84fd1039 0x49c5f084790215 0xb5c003898304de) (w 0x28de3bb86069307 0x28e640d84cd0fa9 0x28ee48b84cd0fd5 0x200a51ec0691131))) (q (q (w 0x1d1c29c4a4389fa 0xfdc21f4a4585da 0x13cc5838414887f 0x2cb45658144882b) (w 0x293e0e58105154e 0xac2528c0cb13dd 0x1a43dc4a5382fe 0x2966136831c94ab)) (q (w 0x12ba52dcc970249 0x1b1a52ec3a7090a 0x28c452c4a5f8202 0x29b62d8876c94b3) (w 0x282c40785091231 0x1f1c03488ec94e3 0x2a060828b2c94fb 0x24da541c0690f99))))) (q (q (q (q (w 0x9b41914a938c1e 0x2a7e31086669537 0x118a550c5351111 0x272a1f8c3f907e2) (w 0x73450843f98416 0xc6a231c6690cce 0x8dc0af4a1186aa 0x2a963068b8a9547)) (q (w 0x8424e6c9cd18c9 0x8e611c8aa982f2 0x192431a83a516ad 0x9dc21088469557) (w 0x19642f481e30322 0x1212423c5eb0cb6 0x15ec2f54ab98c42 0xe1256ac21f15a7))) (q (q (w 0xd543334aef86a2 0x1dfc2ff4af38c5a 0x2bf61778aee95f7 0x137a5a3c2ef0c8d) (w 0x1c1e94b5187ee 0x2e0a5abc48517e2 0xd943344b718b76 0x2e2e0db85a09707)) (q (w 0x19aa5d8c9910559 0x5641b64bb789ea 0xb7c329436b86d6 0x2f1616f82aa86db) (w 0x2e125e7c5d90b21 0x25bc3d44bed857a 0x38c5c9496f8a6a 0x30fe0b885629727)))) (q (q (q (w 0x31363ec84c30e19 0x1fda62ec14300c9 0x1fa2639c4bd097e 0x2541374c91899a) (w 0x2422653c2870c02 0x32b66398cab9922 0x23aa657c3f71275 0xaaa658c7e7097e)) (q (w 0x27bc4d14cb3850e 0x12ac1f2879e996b 0x32e625f87f2996f 0x182a65dc4bf0fe9) (w 0xd841c24cbd8eda 0x6b41084cbf8466 0x330e07e8cb49983 0x331606586c70202))) (q (q (w 0x331e25583e50c99 0x1912664c64d1959 0x29c2665c5550aa2 0x17b2666c4f509de) (w 0x1dbc667c4f51532 0x334e227887e99a3 0x150a4dac32b1369 0xe5c3bb4543872e)) (q (w 0x255604989548eef 0x1bca517c551145d 0x12f464846f38196 0x1ff600987fc9923) (w 0x1302529c0cd14a5 0xc00044c18a5a 0x7ee36381fa99ab 0x257a35dc1410d75))))))) (q (q (q (q (q (q (w 0x271c589495f82b2 0x2c4e50a8b5c938f 0x30f25aec3ab1885 0x15345d34c3d800e) (w 0x2f665538bd8974f 0x2ee246cc5d711b1 0x149c08a4bb98a96 0x9e62a48278822b)) (q (w 0x1a1230bc54b0c2d 0x57c3fe46858276 0x14ae2958b3c8ffb 0x1df24e6c2691399) (w 0x14b4420477d801a 0x260e00289829083 0x194a03bc0e300ed 0x139c20b4b3d85f6))) (q (q (w 0x22844374c4380aa 0x2c7431b860690df 0x33660bf8c3a99af 0x25aa436c86d0421) (w 0x14d42b14cdb83d2 0x2e3e0028b8e99bb 0x1ee266fc2fb0709 0x5c2670c13108b2)) (q (w 0xd741c24171804a 0xb541c24ce385aa 0x4400a89b899cb 0x2c2e0608b0a99cf) (w 0x33a6406873b1215 0x61a675c09104dd 0x12ca676c26f000e 0x3ac0924cef87a6)))) (q (q (q (w 0x33ce049860a99e3 0x99c4b381c5029d 0x33aa0e2cce704be 0x339e09282ad050e) (w 0x2502675cb0b0025 0x161267ac9350af6 0x15cc30346ff8dfe 0x1c0638a6899ef)) (q (w 0x5fc0a14a69830e 0x15ec49e4cf980ca 0x15ec49c4cfb9262 0x4c3814cfd925e) (w 0x8dc1198869001e 0x3c009870c99ff 0x3072680c9290012 0x177447c4c1d8182))) (q (q (w 0x268c37989f49a07 0xfdc2704d058016 0x34261fb85a49a0f 0xfa685c497095d) (w 0x5dc154403f87d6 0x3436045831c8553 0x56450b884f0639 0x2fc156484f8696)) (q (w 0x264613289909a1f 0x24b2688c4690bf1 0x344e49489250c1e 0x1c344db860f0f45) (w 0x344c004800f0026 0x173402e81fc9a2b 0x844150831a80bb 0x52268bc1c30b9b))))) (q (q (q (q (w 0x153c004800f0026 0x346612d87fc8a9f 0x194a68dc0130285 0x125c31a4d1d8466) (w 0x206c27f89169a3f 0x285c10483849a43 0x1a8437442098696 0xbbc11b83849a47)) (q (w 0x349e2bd86409a4b 0x2ce2694c4790c09 0x103c39e4d2b88f2 0xc7c1ab8d189a5b) (w 0x316c2db4d2f8646 0x316e132831a8b6f 0x994617802d0559 0x5ec68c82ac9a63))) (q (q (w 0x2d54383402d805a 0x18c631886669a67 0xd340e48c5b12bd 0x18c4430863292bf) (w 0x34d61458861944e 0x192269bc1c30421 0xfa43264d398c56 0xf161e284449a77)) (q (w 0x18d6132825b0c69 0x34f643081f70c61 0x1b9a69fc0c50559 0x2a9432e46e79666) (w 0x1cb43cc8aa589ba 0x19326a0c7ab12c6 0xa6a6a1c2ef0b12 0xba42a74d4584a2)))) (q (q (q (w 0x153a5a3c647168e 0xc726a3c2d905c6 0x2d3c5914d4986aa 0x14c02b8abe969f) (w 0x353617a86489a97 0x325624f80c91929 0x353e06080c70fb1 0x1fbc00780130fb1)) (q (w 0x18223f7c7ef0012 0x243984d5191aa 0x354e4908013001e 0x5126aac1c3190d) (w 0x335a6abc0130012 0x356616f82db0a9e 0x356e479816b10fd 0x191a6aec0691069))) (q (q (w 0x28f43dd4d5f8c42 0x35861a8831a947b 0x23da6b1c3510ccd 0x222a6b2c7cf00d2) (w 0x20f26b3c877036e 0x206a6b4c70909fa 0x243814d6b8256 0x35b648e800f0026)) (q (w 0x19c23d1c0130f45 0xf944a147718ee2 0x51c2068cb69adf 0x250c304856b011a) (w 0xeb424c8b011a56 0x2a9c3bc8abf1ade 0x35c623c84ef160e 0x329610380471949)))))) (q (q (q (q (q (w 0x26342b1860d15c9 0x1e444d5874d0c82 0x2b961308c00931b 0xdea6b9c1c918b5) (w 0x2d40924d75843e 0x35e6127829e9aef 0x2e126bdc5bb1715 0xe845894b85857e)) (q (w 0x316a6bec397072a 0x18226bfc34d038e 0x16c40ea4d8184ca 0x56456b4d838eee) (w 0x114e2298a9495af 0x1c02183c30709bd 0xcec5bf4d858a02 0x309622a8c2496ff))) (q (q (w 0x361e26284c90e01 0x18746c4cb550f11 0xde432084c504fa 0x17a42de8d869b17) (w 0x2d926c3c7a9143a 0x14043834c6198c2 0x362430d4d8d8a0a 0x14146c24d8984f6)) (q (w 0x363e05d82ae9b0b 0x29126c8c5f11591 0x5d230cc60f0c32 0x5ca0bac207003a) (w 0x7844a240218042 0x5ce2f785eb08aa 0x25f4194832717f5 0xbb25fdc21f06f6)))) (q (q (q (w 0x1714161c2c30572 0x19ec35681749b27 0x2fec262870682eb 0x36561668bb897f7) (w 0x158a6cbcd190555 0x5c62bd8b4902e2 0x182a2e3c4250b8d 0x16825a6c267169a)) (q (w 0x13ec2984d99950e 0x367609887c49b37 0xd3c55785091019 0x4ac4064d9f864a) (w 0x16ec6cc87a89b43 0x287e50f86709b47 0x1e646d2c00312c5 0x12026d4c65b1b4f))) (q (q (w 0x2d926d5c60b163a 0x36b6406850908a2 0x2a964ee87291549 0x8426d7cd850295) (w 0x14245b24db182c2 0x19226d9c00308b2 0x36de3128db585d2 0x20326cdc4591b35)) (q (w 0x4c409587c51b66 0x116434f89049b73 0x4b43e28dbb8bae 0xaf446e4dbd9166) (w 0x22040018dbd0fd2 0x36e444d88b3065a 0xd941b386c891bb 0x14c42dc8bb69b7b))))) (q (q (q (q (w 0x1bdc50e89a50bda 0xc0c3d34bb78dea 0x36fe27e8b048607 0x19ea6e0c48b0c3d) (w 0x176c48146ad8d5a 0x7e436e4dc38a6a 0x30a63068c288dbb 0x188451b4dc589de)) (q (w 0x1f141178bec9b8f 0x49c3f481290006 0x17b26e4c8b31102 0x8bc5c34dcb88b2) (w 0x22cc44d8dc9101a 0x373609687c50006 0x2d4a6e7c0030ce1 0x373a36ecdc70dba))) (q (q (w 0x37461bc8dc78df2 0x37343f48dd3857a 0x3724406832b1102 0x19a26e4c8b31136) (w 0x37457a877f1b8a 0x19a257ac9d50d36 0x9444ea4dc58c42 0x37562ee88ea9b9b)) (q (w 0x37246ebc12f1955 0x36d63168db49bb3 0x376e11b82330d92 0x2d926eec45916c9) (w 0x5bc14f4ddf89fa 0x1a042ed80a71206 0x94454780e101be 0x141c3418707120e)))) (q (q (q (w 0x26c44d584cb098e 0x2324597869b16ca 0x1f1422c883711fe 0x4bc17781310fd2) (w 0xd841b186c9101a 0x1ca6f0c32506ba 0x141c088832f13a2 0x34c34b84cb098e)) (q (w 0x1e9c3d48b6515ea 0x203441b88ff1192 0x3714483825108b2 0x1f1436487e903b6) (w 0x4ac09782b305d2 0x37841c281311a4a 0x37646ed88810006 0x226c46e890b1b92))) (q (q (w 0x34e1b086c880e7 0x1f12088cae90bdd 0x13d400181311bba 0x1ce6e480730d2f) (w 0x1fa246ec21f1791 0xde43e282bd025a 0x19c437c832d0a26 0x220444d80031216)) (q (w 0x144e459807310ca 0x158a4e8c5bb0bd5 0x36e44854ae98a76 0x6dc36945138a26) (w 0x2bd603488ea8da7 0x27e448282470da5 0x15e42b185330d0e 0x1d340b586210c8e)))))))) (q (q (q (q (q (q (q (w 0x357a6edc8810d36 0x81a6f0c5790566 0x174c4824de3843e 0x37042ff4de58da6) (w 0x1e2429b8dc18bf6 0x19ec17686a71bcf 0x37ae29e86869bd3 0x23f42d185171531)) (q (w 0x34a6f6c0e7009a 0x6fc14f40d386ba 0x14dc30885fa9bdf 0x3672308c7450296) (w 0x6c56f406380c6 0x23fc464829d00c6 0x172c3b64df1906e 0x1b241238a9f13f2))) (q (q (w 0xba4177829901a6 0x5ac2ab8ddb0566 0x376e44086710daa 0x241c1288def151d) (w 0x19c44d886d51bb6 0x2a3e440816b165e 0xd840698589168d 0x12541da83ac81a7)) (q (w 0x34c3348a9f0862 0x232c48089f90c12 0x2a7a1dac6211206 0x14cc0698b8b0b72) (w 0x2c045df40d38c42 0x19a25a3c3a5074e 0x357c1ae858713b2 0x25407c899904d6)))) (q (q (q (w 0x2a1c0698605168e 0x240412383090dc6 0x24140db86211196 0x219444d85131bd6) (w 0x2a3c48183b500e6 0x219428980031b92 0xed66ec889b00e6 0xed448382511bc9)) (q (w 0x220444d8a8f1206 0x376403988650006 0x81a1dacdc90a26 0x1872371c1e3035e) (w 0x19fc3208787098a 0x6c6f880630326 0x81c1098ba3053a 0x2324124824f0602))) (q (q (w 0x17c41928651106e 0x5ac37187911212 0x16542bd8ae880c7 0x6fc59b4a8f8be2) (w 0x2a3c48281b71747 0xa6414f82c30e8e 0x1b543a686e300c6 0x2424338869b0d86)) (q (w 0x5ac001883711fe 0xba417786c880c7 0x14cc2b185791abe 0x9aa547c6870b96) (w 0x18140ac8ddb812a 0x1db42e7c5cf13f2 0x10c434d874d151e 0x18c3108a9f1b8a))))) (q (q (q (q (w 0x372400185131136 0x5ac2ab83b5064a 0x18e03988651102 0x19c436a89e107c5) (w 0x1d9c35483be93c3 0x17bc0b9844f08ae 0x29416941738aca 0x15fc3508ca50db2)) (q (w 0x9dc0b5801b02e6 0xa7c5d181b70402 0x1d343b786e307c6 0x1a6c4b186c30daa) (w 0x9444f086390ce2 0x23240b58063120e 0x220444d883711fe 0x144c328807310ca))) (q (q (w 0xed46e483730006 0x3846f6880c80c7 0x1ba406f834881c3 0x27e4069890482e7) (w 0x91c12889071bd6 0x34c2e742019102 0x2a7c6e289050862 0x219444d8deb0c42)) (q (w 0x144c1da832500e6 0x18c4818dd91b92 0xb4e3a38de681a7 0x113c22c801b00d9) (w 0xbb40c881950bde 0x6dc0da82d30d2a 0xa6414f82771746 0x6e441b88ff0dc6)))) (q (q (q (w 0x19c436a86c3165e 0x36821a4c9630ede 0x20dc47f82ed0666 0x173e1ef85848667) (w 0x78c0f485ed0bd6 0x1a840b986ba8d2b 0xb4c6e080e10d2a 0x9dc19987590f12)) (q (w 0x23fc59b81bf0606 0xdcc3288881106e 0x1dbc0dc8639064a 0x2cbc3ae820112c6) (w 0x1ec6a240e19206 0x14dc3a3868104ee 0x37a413e85fb0bfa 0x3840db81b5035e))) (q (q (w 0x241c1a4816902c6 0x6e436a820101a6 0x232459786710eba 0x220444d883711fe) (w 0x240c1da80030ca2 0x1cc43280630c72 0x18e6e485131bb2 0x1f12039c2211b39)) (q (w 0x133a069c8eb00d2 0xc22070c6a50e4a 0xc5e44173836e 0xc2403e8b60836b) (w 0x4a4406407d861a 0x80646e8864837f 0x113c2dd812919d1 0x36ec47589050f8a)))))) (q (q (q (q (q (w 0x242c00185dd0bae 0x242c00182011136 0x6fc3e242019136 0xc0e29a8da285a7) (w 0x2aaa100c2011165 0x199a186c649050e 0x17fa199c28b0512 0xc943d043498a6a)) (q (w 0x133e6c5837c876b 0x268a289c6ef0f1a 0x1ab40b846958162 0x14d41158225064e) (w 0x144c3a6837d06f2 0x15ec4b1869b0dde 0xa4c41b88ff1206 0x5c644d890900c6))) (q (q (w 0x18c56481610ffd 0x144e481869b0e9a 0x187235dc25f1801 0x2fea30ec641091e) (w 0x1b664c4845508ae 0x1b62371c21f0f41 0x1b6610f89630dde 0xbb412a87891b81)) (q (w 0x81c0c780490d0a 0x6e44dd837d0b4a 0x2cbc3d486ef0eba 0x2324483853512c6) (w 0x1260db883711fe 0x2d1c6e2851701f1 0x203402486e98c42 0x1e84194832b064e)))) (q (q (q (w 0x232c48089030eda 0x241410f86390ca2 0x1c962bd89768093 0x14d4597875d0b49) (w 0x258c6688b648ecf 0x87c22787a1064a 0x175c2ea886511d6 0xb246c38c208fff)) (q (w 0x113c2bd87a1059a 0x177448188eb02e2 0x23fc46488650bb6 0x1b624bbc909106e) (w 0x1b6641b88ff1192 0x25de4bb889b1212 0x113c4b183751311 0x176c2ee88eb02e2))) (q (q (w 0x5c64bb890910ca 0x226c48480030db1 0x1ffc482865102e2 0x18b408841718006) (w 0x258c6e1876f0a26 0xdf41598683120e 0x44622783b5176e 0xb8c0bb86831591)) (q (w 0xd960318dbd06ca 0xed66e1862d0a25 0x1b7415989070c92 0x2d9437784f506f2) (w 0x176c48288cb12c6 0x23ac1b28325089e 0xc3ff81710bba 0x241a1b2c2011166))))) (q (q (q (q (w 0x371433482b3076a 0x2d9437784f506f2 0x240437443b592c6 0x2c9438345139196) (w 0x1ad43358b550b72 0x1d7427a848d064e 0x2cbc5b283b50ede 0x232448389631b86)) (q (w 0x240c44d883711fe 0xde46f08b28876b 0x1cfc39c86f9143a 0x13d4406852b0656) (w 0x2a7c6e285130b72 0x113c0888365076a 0x1ddc2ed85dd11d6 0xc3ff89051136))) (q (q (w 0x446459820102e2 0xc08886e310c9 0x226a1b2c3251166 0x74c56440498092) (w 0x19a431686c103a7 0x1b0c0e943b5843e 0x14ac2c3873f189e 0x1a0c1da84f517ca)) (q (w 0x25f419582b3101a 0x87c2278bb706f6 0xd9402485d911d6 0x5c40888865036e) (w 0x232c48087ff120a 0x22cc00180631136 0xa2415540498402 0x49c3f441118506)))) (q (q (q (w 0xfdc5484171901a 0x8060bb8ac883a7 0x245a1b2c2bf1001 0x305a1dac94109f6) (w 0x7b41b845138396 0x129a360c31d0646 0xd1a36cc389071a 0xd0440543479a46)) (q (w 0x1ba61dc8a668dbb 0x1f0a3ffcbc30bf9 0x14c24bbc459089e 0x126431a49e188b2) (w 0x258c3778a22951f 0x2a4625f87e09447 0x35e52580d70fb9 0x292e5258ab30fc1))) (q (q (w 0x355a559cacf0f79 0x3e25a3c15f001e 0x28c36b40f98c42 0x2e8e3ba85ea96c3) (w 0xb34164833d0295 0xcf610f897d06f6 0x1e8a5dbca151249 0xafc3dc47a3924a)) (q (w 0x16b46034bfb8fa2 0x87c5a145ad80ae 0x3c0a182aa9687 0x148c2954c078012) (w 0x148c5944c179686 0x12740504c218a56 0xf04295449d810a 0x13ec3e34c4f889e))))))) (q (q (q (q (q (q (w 0x269c4be4cd18fa6 0x140c38349a78a56 0x210446d4ce98a0e 0x202a691c38d119a) (w 0x91c4ea4d5780d2 0x355e6ab87b09b0f 0x362e47680e31015 0x137a6ddc17d1591)) (q (w 0x2cbc5b287290836 0x5246d54dbd89f2 0x3c68c8d489b93 0x37865bf8d8c9bb3) (w 0x301a6f2c2870ff9 0x13e44b54c078ffa 0x293652689389bcf 0x35ca6f6c00507a5))) (q (q (w 0xd9c54f4def86b2 0xf7c5d343678b96 0x37c610f8b84974f 0x19226f9c27b0cb5) (w 0x5843b846358c6a 0x1db40c181489beb 0xbac31286489bef 0x37e61dc85668c4b)) (q (w 0x23d26fdc2610639 0xd4c3644dfd8b76 0x23ec03487d286a7 0xd961b2881a9bff) (w 0x380643f82bf11f1 0x2f565ea82bf1a01 0x1c22701c2b505d9 0x381600780090026)))) (q (q (q (w 0x19fa703c5170cd5 0x33ac60340e781ce 0x39e07280e6980f 0x1bf2704c3590ff9) (w 0x13f4402446588ca 0x26ce4d986588dfb 0x3372705c1eb168d 0xd444304e0d82d6)) (q (w 0x1f146d6890a9c1f 0x24bc69389389b5b 0x228c69388a89c23 0xd841ae854e9c27) (w 0x22a40db89389c2b 0xd841ae8d009c2f 0x386e1ae8a269c33 0x57c6034e1d82b2))) (q (q (w 0x2fc1428d0e980f 0x5540ac8240850b 0x1f0e11087c29c3f 0x14aa710c1610355) (w 0x103c0a64e238a12 0x133447c4e258726 0x13344544e278fce 0x1f4426687ae9c53)) (q (w 0x38ae2988e2708a2 0x3582716c2d91085 0x279468c8e2f968e 0x1fe426689409c63) (w 0x38a671487de9c67 0x23ea71ac5091035 0xf1271bc80b0a12 0x13ec71943c5882e))))) (q (q (q (q (w 0x12fc4854e399c56 0x38d44a04e3b8ff2 0x388e71187d49c6b 0x389a71ec1a31799) (w 0x259471fc531089e 0x390625f87f092cb 0x28f2721c0ef063d 0x4445644a3d8262)) (q (w 0x23ec6fe865e9c8b 0x391e54687fc9bfb 0x2f32724c7fd13f1 0x39365e28e4b8ade) (w 0x177c7268ca716e9 0x2e765ce8bcc9c9b 0x356271cce391475 0x191a727c2d50ffa))) (q (q (w 0xabc257819d194e 0x11646684e51855a 0x356616a8d589ca7 0xb7c4c885730ed9) (w 0x395613282ad15ce 0x340272bc1b70ee1 0x6dc49d4e59899a 0x115c0fa4e5b9156)) (q (w 0x293418141f588aa 0x250449e89331272 0x30ec0188a8a8607 0x12bc2598e5d90a6) (w 0x36ee0aa8dba9cbf 0x1f4c3dd85bb09a5 0x213a269c7cd0f9e 0xe94620484f84b6)))) (q (q (q (w 0x2d1412d8bcd0b22 0xf2c2594c4185be 0x1ff40048acc9cc3 0x57c0048d1a9cc7) (w 0x265c5134d1b801e 0x31de1b08c76932f 0x399600283cd163d 0x18b4564819d14d1)) (q (w 0x2272534cbcd0c92 0x342c3194e679486 0xabc0cb8d189a17 0xd444f28aef055a) (w 0x398e16d8e629cd3 0x39ae6b9876d1321 0xaaa736c1f70481 0xa3461c4df59bea))) (q (q (w 0x37743e84e6f9c3e 0x2aac5644ddd9c6a 0x15ec53a4e719432 0x11d40cd828494eb) (w 0xa1605f84af055e 0x33b65a28ced1591 0x162a549c5bb1525 0x24d4498892f0c1e)) (q (w 0x39ce2dd8b348b17 0x30bc427857319ad 0x381273ac5d304ca 0x372c3e84e059026) (w 0x1408581fa9b97 0x12bc1578479030e 0x39de5ca849f0196 0x39e61c9840d18b9)))))) (q (q (q (q (q (w 0x38ac71985091471 0x17ba715c9630e66 0x197419283850426 0x1ce439a8a1d13ba) (w 0x329c0918ccd0a62 0x15e42b782ab055e 0x15be3068e3b1992 0x19242b78e4d1739)) (q (w 0x4ac2e985d912ee 0x11643d8456f83fe 0x393665c8904973b 0x32b40658973055d) (w 0x394473b456f8ade 0x12fc7114e518196 0x38ec4b18dad0e66 0x1f7c25f889a9b5b))) (q (q (w 0x39446d68cb09137 0x7fc2b7812b0baa 0x36b609585d51c56 0x2e72711c1ff0bbd) (w 0x20325d0c52f1742 0x1424728c7d5097e 0x19243068ba116ca 0x61a5d0ce3b1136)) (q (w 0x19246538ad1040a 0x388c5d080cb055e 0x7fc095821504be 0x1dc2102cdad0ade) (w 0x2e863e98e5b0442 0x28ec6df868b0f39 0x28e4257846108f2 0xabc0b08ba11c52)))) (q (q (q (w 0x91c1028cad0196 0x15bc0ff812b042a 0xa0c1c242059b5a 0x85673882151c3e) (w 0x28742668a750f5d 0x1a2e3d48ddd12b2 0x8140ff85d3042a 0x29d42694ba18256)) (q (w 0x1ea44ac8a1d150e 0x2e842b782150606 0x4c40ff82050256 0x31740c18064840b) (w 0x8160978204842b 0xb7c6be814f1c9d 0x38aa269c74305b6 0xb7416f812b0bb2))) (q (q (w 0xb74095868b040a 0x816098820505be 0x15be3e8806911f1 0xfa345c4271885) (w 0xa3c24e403f8352 0xa3e0ff89488353 0x353a24ec0b91929 0x15446b84ba1816e)) (q (w 0x32560088d049887 0x331267fc91d19fd 0x14b421f4cc5893e 0x34162938dbe887f) (w 0x2d3a686c08d1a19 0x149c6cd4b4f84b6 0x1bfe2a486fe8a4f 0x354230cc1410c31))))) (q (q (q (q (w 0x152c2e34d4f84d2 0x144655385108b8f 0x278209fc13f15bd 0x286455545298a52) (w 0xc3650c830c93c3 0x2d42555c0151929 0x153430c452d8a5a 0x82616a82088c33)) (q (w 0xc741a68897185d 0x29b466b489784ca 0xc8c1a588971cea 0x9941568123063a) (w 0xc740918e54912f 0x225c6ac837f1ae6 0x7ac576489784ca 0x392c6cb46538ca6))) (q (q (w 0x216462e4a6d9a86 0x2d465538e2515bf 0x1cd44ee8b591c75 0x25dc5a88a710a62) (w 0x2b7a5a8cccb0baa 0x2e6a56fcaa71cf2 0x38ec5acc6bf0c1a 0x2d442ef8adf14e2)) (q (w 0xabc19280c70182 0x38f40ce858d1872 0x2f343298a6d1882 0x4bc098812b1996) (w 0x29b60ff8205112e 0x345470285bb14d5 0x512535cd5310ae 0x32b256fc0c70182)))) (q (q (q (w 0x29b65368b51825e 0x120c24a83a71859 0xc346564b9b882a 0x225c09782ad055e) (w 0x29b40ff82050246 0xabc7258cac912f 0x29b4091812f112e 0x225c16f8b50912f)) (q (w 0x29b60078214912f 0x2f360658abb1989 0x31060658c2d855e 0xc5c02e8e590fdd) (w 0x3f45e68a5d0562 0x32c36381050202 0xb6c09781310256 0xdfc16f838305aa))) (q (q (w 0x1742ea8e2a80bb 0x4c40978c4105be 0x17644b82050256 0xc740c180fd09a5) (w 0xb7c1a68d7f1cd6 0x99457382ad1ab2 0x81444b80cb00ba 0x383c2d4863080bb)) (q (w 0x2fbc18e81eb04b6 0x383a102c05d06a2 0xd44427863103ee 0x1f1c27e87b089a7) (w 0x134c4af8e688fdf 0x2bbc0ff82050246 0x68c326420580ba 0x2fbc3298b4709a7))))))))) (q (q (q (q (q (q (q (q (w 0x194e577835113ca 0x8542db8ac70bbd 0xe7c213842d028e 0x7ac3358d390a3e) (w 0x39a415782ad03ee 0x48c082810101fa 0x2bbc1028e1f0ca6 0x4ac02e835103fe)) (q (w 0x7c45a342058262 0x81416f8cac8ca7 0x1ff47174205825e 0xb7c6dd8a68912f) (w 0x57c6758a6c94bb 0x226c72b8e4c82bf 0x57c1b083850426 0x28645648ced02c2))) (q (q (w 0x2d4452e812f05be 0x57e0ff805d040a 0xd861ae8e1f19c9 0xd840af85d314d1) (w 0xb7c10281ff0262 0x1db20afc05d16a2 0xb7c34142058b4e 0x57e02e815f16a2)) (q (w 0x12ba52ec1eb03a9 0x342c33486c712aa 0x29a61a883610196 0x27bc0c18e650bbd) (w 0x316c18e805301fa 0xd44534826515ce 0x4c424f8aab0196 0x340488a5a94d3)))) (q (q (q (w 0x26bc71f4a6d84de 0x2f3651d84fd1a0a 0x30f453689730561 0x32c25984af1cba) (w 0x4c41b0849f1556 0x7fc02e815f14d2 0x30f64188d0494db 0x12bc23084791476)) (q (w 0x29a45368a391c52 0x57c065805d03fe 0x39a2534c12f0256 0xd444f2895f1cc6) (w 0x29a42e98e5f12bf 0x57c065813106c2 0x245a536c1ff00ba 0x325648887c714ea))) (q (q (w 0x118451c8bcd1c51 0x257c5368779095e 0xd8453485d50ba6 0x57c065805d03fe) (w 0x257e09781310256 0x310413780910d8d 0xd8406582df055a 0x257c16f86830262)) (q (w 0x1760af805d03fe 0x34020afc3950c09 0x2b4a1b0c34d0696 0x151c522495f8b76) (w 0x16ec6bd89951326 0x1b6636c88c8948b 0x29a640a80e31221 0x1902536c263028d))))) (q (q (q (q (w 0x8246174bcd908e 0x12f4485420999ae 0x2db65b682aa9883 0x1aca675c05d0001) (w 0x29aa012c563004a 0xab4157825b02ee 0x345c53546b39a3a 0xb5416d838306fe)) (q (w 0x1e64065812b0d66 0xe0e6758b5112c6 0x354a359c3910955 0x8dc1098cff12be) (w 0x994104495f8466 0x175c3b683831322 0x25d44af420999d6 0x30ea1c1c1ff0cfa))) (q (q (w 0x2d4412e80cb041a 0xab212ec2090706 0x33ac12e83838196 0x114c681425d96a2) (w 0x9744a089390fa2 0x97667582130476 0xa9c04a8bd30ac9 0xa0c564826f02c2)) (q (w 0x1d342bd83830cfb 0x258c3cc858b0d36 0x19f45b6458b864a 0x33d429a869b0e9a) (w 0x19f649f893b126a 0x158c2bf857d12d5 0x1ad40d98e4502c2 0x197c2d086150c26)))) (q (q (q (w 0x1e644b68a870cb6 0x258c3d485bb0a6a 0x249c49988a91272 0x162c49e885111c6) (w 0x8241c283250cfa 0x1fd212ec25d16a2 0x1e34320860f099a 0x2e345a4458b92c6)) (q (w 0x162c49f893b0a6a 0x1d3416e8b510af6 0x256412e82b30d36 0x25aa2c5c25d05ba) (w 0x196c35a84930c2a 0x3032309c33703ca 0x20e40a5871d0c2a 0x131c5b286b51b0a))) (q (q (w 0x4dc3e8852708b2 0x15fc2be86131036 0x16ec49388e310a2 0x1e6439981db0a6a) (w 0x6e43d48a8712c6 0x10e46814613965e 0x167c3098b710ac2 0x16ec29a896d150e)) (q (w 0x24e41818d010f52 0x250449987f71152 0xb7416d858b127a 0x2d4424f825d05aa) (w 0x29c4557425d8412 0x4dc7294303864a 0x2abc2bd8b710606 0x196c3068d29064a)))))) (q (q (q (q (q (w 0x2b4c1098385064a 0xe0a181cb510b76 0x4bc719443984be 0x133409787f28b17) (w 0x19f626687f28c27 0x1e642c583030c25 0x9743b689630ede 0x291419a80608607)) (q (w 0x10e467f4061836e 0x17c410980610002 0x13ec4884061908a 0x2abc32d860d1a52) (w 0x1e640308385064a 0x19c44b18a1d150e 0x228c49787a90b76 0x1db45a88303126a))) (q (q (w 0x34a2030c25d0412 0xb7471443038c1a 0x1eba21cc20900c2 0x4de09b84cd08b2) (w 0x4dc53881e51471 0x18346948b710b76 0x258c3c687990c82 0x9743b68b510872)) (q (w 0x15ec03082dd0566 0x38cc03082dd0cfa 0xb744ac806105ba 0xc0c690406180c2) (w 0x206c19b81e50cb6 0x2d444b187990256 0x250449c85bb1152 0x8243b6825d00c2)))) (q (q (q (w 0x1842eb8cea80c3 0x4de0aa820080c3 0x8061af82330709 0x13aa104cbb9108d) (w 0x176c675425d88f2 0x2c4a030c0610607 0xb6c09b435f9602 0x34f41058a16826f)) (q (w 0x194c2e6443986a2 0x2bbc67282db0c62 0x175c1a889e50872 0x38c216dc06119d6) (w 0x300410781c31696 0x175c1328c5b0eda 0x1841a88ceb05b6 0x1b2425e8d0085b7))) (q (q (w 0x162e27e89168873 0x1fca309c13112ed 0x4bc25987f517e6 0x584507495f8196) (w 0x12cc1578975875e 0x257a50bc0bf05ba 0x1a6c3a684cd0af6 0x1e2c70d8d6c92bf)) (q (w 0xb7468784af197e 0x4dc4af8959017e 0x1846758b510bae 0x141c1cd495f85b6) (w 0x132c63e8b650f0a 0x1fdc2308459098e 0x4bc25787d11036 0x238c06581310256))))) (q (q (q (q (w 0x29ae59781b9124e 0xebc2ff85410acd 0x150625784b308c2 0x24f449c853514d5) (w 0x175c328895f1266 0x257e0308ceb16a2 0x4d41428cbf10dd 0x30fa535c7df05ba)) (q (w 0x1f4118859900ce 0x1abc362864117d2 0x19ac380860d064a 0x16e42de85bf0cca) (w 0x113c59484f50bde 0x1fcc3f68e271c7e 0x1d3450e8a17129e 0x1ea44d2868d0f22))) (q (q (w 0x29ac3d586710d36 0xa4c26684c50992 0x17c42eb81ff06e6 0x1f62bd80610bba) (w 0x343c1428cbf0ff9 0x24744ac82dd026a 0x21ac0d587fc826b 0xe4465f8d6f07ce)) (q (w 0x12bc15182a707a6 0x327c6958943142a 0x8c65fc86bb08f2 0x245c2278ddf1ad5) (w 0x1f62ee807d11f2 0xa1629589af0a59 0x1f216ec0e309fa 0x1aec2ee81350462)))) (q (q (q (w 0x175c3b682db12be 0xc0c0308ceb16a2 0x1f61318d3e80c3 0x1aca09ac1c3168d) (w 0x16ec6e54231872a 0x150216dc9411272 0x175c3b643038a6a 0x1fd42bd834287a7)) (q (w 0x13344ac8e330f1a 0x40c278434392c6 0x83c23543e7881a 0x28dc4c88cd7185e) (w 0x83e6be82650eee 0x2cac3b68b4f19ad 0x2adc573454184ca 0x10342ef459984ca))) (q (q (w 0x111c51a46af881e 0x98c0628acc8d67 0x1ed413b8d948d8b 0x1f8430786e30686) (w 0x256c3eb87e30fea 0x133426284c91c66 0x211a435c0610002 0x25443f687f30b76)) (q (w 0x13144ac8e33129e 0x1d3431f863d099a 0x1a6c1a1876f0f32 0x175c435434392c6) (w 0x32c56643438686 0x32b41a18265041e 0x2f244ed8b548687 0x28743778c250e0e))))))) (q (q (q (q (q (q (w 0x1f8c3f087a912c6 0x38cc4ad87ed0fae 0x133426284c91c52 0x31aa1a1c0610686) (w 0x25aa3f6ca1b137e 0x2c43f6484791ce 0x12bc6158acc8163 0x22fc459860f017e)) (q (w 0x236c5dc47ed9186 0x3064405486b9092 0x2574739886b0baa 0x211e42a884692b7) (w 0x17ac2a581e912b6 0x115431f863d059a 0xc9413b852f089e 0x87c371898912fa))) (q (q (w 0x132426284bd0fda 0x258c3b786ef0002 0x32d23f6cb2f0372 0x1fb44d1895b817e) (w 0xd0c03084bd0162 0x183c2dd8bcc8163 0x230c45f88bd0af6 0x22b445b882b1176)) (q (w 0x24c46998ad28fdb 0x2a4c612884d11be 0x13142a6863b0c1e 0x16ec3da495f8992) (w 0x240c482857b0f6b 0x33ec3da893692d7 0x2d546c68bb28f6b 0x343c159837d1c22)))) (q (q (q (w 0x5041c78547048e 0x11843da85f90bfa 0x257c4b580bf095e 0x1bbc26484bd13b6) (w 0x258c3cc878d0ede 0xc0a2fccb2f0372 0x24fc620893b017e 0x175c3f685f9126a)) (q (w 0x1e343b784c500c2 0x2cbc0dc89630f32 0xd0c058869b0e9a 0x83c05b85988163) (w 0x2902058c3430162 0x183c2fe864102c2 0x230c45f857b141e 0x209c5dc420f9176))) (q (q (w 0x7a4423832d112a 0x26242f584550a96 0x1b8c31f82cd0592 0x258c3b786ef12fa) (w 0xc0e10f84c9098a 0x12f402480bf1cbd 0x1ed6058834300c2 0x17e23f6c40b1889)) (q (w 0x25461d45f98bae 0x17e449a48478562 0x6e43a6820f141e 0x258c597869b0f1a) (w 0x58425983af08c2 0x12405f84af108e 0x2c41a18061097a 0x4b44bb420f8f6a))))) (q (q (q (q (w 0x5b407286728bf3 0x309450784dd1072 0x1eac50e896d0e5a 0x15ec3d4804309f6) (w 0x230c44989b9116a 0x22b445b882b1176 0x132426280010606 0x12cc1d7846117f2)) (q (w 0x12405f84af08f2 0xd0c058820f097a 0x21044e140e580c2 0x230c45a88bd09f6) (w 0x2d545ee430383fe 0x151c0b08707055e 0x25442b08a0f184a 0x1ed64ed857b129e))) (q (q (w 0x24bc19684fb155d 0x1d343da88a31222 0x1a6c377876f0f32 0xebc26484c512c6) (w 0x12f402480bf0966 0x113c21f47b580c2 0x1eac38d85dd11f6 0xc0c3da893b1232)) (q (w 0xebc23080e50bae 0x2fc25784790966 0x2c410784bd0092 0x31aa058c0610686) (w 0x198427840e5956e 0x1db402b8b231b56 0x83e595831d0646 0xc0e18f83591bb1)))) (q (q (q (w 0xd0e1918d4912fd 0x3762107c265041d 0x83a181c303038e 0x16e4336420f801a) (w 0x1ed60658cac8cdb 0xf0e1e189a10759 0x1b143ec87b513e5 0x512362c4cd195a)) (q (w 0x257e18f831d04c6 0x1a52122c2450d89 0x4046618695817e 0x91636284bd048a) (w 0x40407e80ef0e11 0x14fe29f837a8d8b 0x2a2a3dac0b70f69 0x152c66d496b8be2))) (q (q (w 0x253c4a882cd0592 0x1d344be8ad508aa 0x1b8c377876f1312 0x15ec10f89630d36) (w 0x87c4b18988929f 0x1ed63da812492ff 0x1c9422b84c5129d 0x165c0de494f843e)) (q (w 0x138426e852f0bd2 0x264626484c50af6 0x264445a84791515 0x12bc1d784610ac2) (w 0x1243f080bf0966 0x1cb43a684bd099a 0x258c3d5869b0ede 0x15ec45b88ad0ca2)))))) (q (q (q (q (q (w 0x264606e800d1176 0x268625e84af0091 0x26e44dfc08b0126 0x29bc48849919322) (w 0x91c3c58d29061e 0x24bc5668a8b036e 0x23cc23085d50eda 0x2fc227852f095e)) (q (w 0x12f44ac897f0092 0x374000894f1146 0x2c412287b51322 0x1c0a3c5c00d00c2) (w 0x1ed44c8894f137e 0x403080b1048a 0x1bcc4f742458f16 0x1a543ec478b81fe))) (q (q (w 0x13f4295494f8116 0x17c415984ce92ff 0x5842a38c3b055e 0x15ec4a88a0f1692) (w 0x201461e88b4899f 0x1d3426749919126 0x258c34d86ef0f1a 0x25a403b8530899f)) (q (w 0x2054488812d09fa 0x211448d88a312b2 0x11841d78991099e 0x12406589a10966) (w 0x4040768103097a 0x2c4328800d00c2 0x11d430440778f6a 0x12f463688b2899f)))) (q (q (q (w 0x26e4131834302ee 0x4c15982a88687 0x3524192835906f2 0x2404131895f0d2a) (w 0xaa64d188cb0fd2 0xde4159807d18b9 0xaa4118895f064a 0x1bbc1a184bd099a)) (q (w 0x211a03ec06112c6 0x2fe44d084b312ea 0x256c3ec42a9818a 0x133402482a90687) (w 0xaa634d874d097a 0x205411781330f95 0x1cb41598d0506fa 0x1eac69f89110dde))) (q (q (w 0x118404a847b12c6 0x256402480bf1342 0x22ec38188a3097a 0x18403e81338552) (w 0x1f603b82450162 0x5340a880d105f9 0x127c118834318ba 0x13344a78cb48163)) (q (w 0x1bf445a40d1897a 0x1dc07e80d0848b 0x18403b813300fa 0x1f61ad895e80ef) (w 0x22f445a8d071161 0x16841f7874a81a3 0x16c2dd853515b2 0x206c60c82db1272))))) (q (q (q (q (w 0x25743b7875d064a 0x24f44b18b2f0dc6 0x87c49989410a82 0x37042df8c3280b7) (w 0x24f449c85350b42 0x91c13281ad039e 0x25f418e831f04ee 0x1bbc3ae81b9064a)) (q (w 0x21444b18b2f0dc6 0x1944181818b124e 0x21cc499892900b6 0xacc0d68df480b7) (w 0x1bbc192897d0632 0x1c3413189630dc6 0x16e439821f00b6 0x379a099c8dd1281))) (q (q (w 0x2d94246857f0afa 0x258c3b784590bde 0xaa609487d08317 0x214448b818b8316) (w 0xc9c194892711c6 0x22a45c3881b0dc6 0x21cc03088c1043e 0x16942af877085b7)) (q (w 0x23e449c8a4d129a 0x13c41f7840d081e 0x1d7440d82db0a2e 0x1eac5978b870e36) (w 0x1844608873043e 0x21cc49981331152 0x184460805b1152 0x21440c5413380ee)))) (q (q (q (w 0xc9c194892711c6 0x22a45c3881b0dc6 0x1844608873043e 0x24e452687668317) (w 0x24245b488f90816 0x3d41f7847b127a 0x245c28b8c4509de 0x1c6c40d89410316)) (q (w 0x87c3d58b8711ba 0x22a403088c110e6 0x24cc02d81330e1a 0x16e03080771182) (w 0x5dc1818d2f1c69 0x177447c852b0422 0x258c3d087330426 0x2304494831f064a))) (q (q (w 0x16c0e5807700c2 0x3d4532870c81eb 0x9c469940f580ee 0x36f44ea84570912) (w 0x38c6ef8d0506f2 0x258c377832b170e 0x3182099c7ab0e5a 0x1e645e4832d09f6)) (q (w 0x49c656418b92c6 0x22a448b81331036 0x1b1c42888e3124e 0x18403b88c101ea) (w 0x16e2ee805a84e3 0xfbc5b486c70091 0xde216dc4f509e2 0xb6c29543439be6)))))))) (q (q (q (q (q (q (q (w 0x1c6c138805b11f2 0x1844b187ab0e66 0x16e03b80f51266 0x3d6133847f0c15) (w 0x206a138c10100b5 0x214448b813301da 0x40c454892711c6 0x184460805b04e2)) (q (w 0x3f4386427180ee 0xb6e02d807704e2 0x214409980eb1035 0x245c454892711c6) (w 0x9c438680611182 0x3fc03b82db00b6 0x16c03b82710e1a 0x3f4080870c80b7))) (q (q (w 0x12141d28cee80ef 0x39613180e481d7 0x2052138c4690691 0x25bc45e42db89fa) (w 0x1fd21a4c8bb117e 0x3ac2574489824e 0x145e09387f881d7 0x216216bc2d70559)) (q (w 0x1b344af8057001a 0x2e244af4541954e 0x1bf60a387528d2b 0x20123a5c9c91161) (w 0x1e2a3b3c8c30a12 0x2c44d1478b8206 0x1e2e24f878a8163 0x11923dac09119e5)))) (q (q (q (w 0x25c4185446588da 0x11b637b86e506f2 0x5ca372c0c70249 0x40c09248739406) (w 0x256e06584ae929f 0xbf2267c627099d 0x98c3a9495f9466 0x21624bac10712e3)) (q (w 0x13aa42cc00d0212 0x1e2c09244eb8812 0x2dc17e478b8196 0x50c0a38c5d0562) (w 0x1b1a4c8c151029a 0x40c58749a18126 0x13ae27589c6937f 0x5a4e4c40d10b1))) (q (q (w 0x16ec43549d59aba 0x276e527832290d7 0x2f9a50ac0c30165 0xd045574a178206) (w 0x250c1188a7a9437 0x29061e68b6e946b 0x19240d386890c0d 0x55c17a8a188d13)) (q (w 0x286c4854a4d82ba 0x12ca50dc80d120a 0x5464c456d8ada 0x9fa535c397072a) (w 0x27a04cc0990492 0x292c43c40898112 0x23ec2968918813f 0x2abc48942499276))))) (q (q (q (q (w 0x14c6001853084ff 0x1eea537c12b0a41 0xc4184a7b8252 0x38c19b83069517) (w 0x2aba183c3f70006 0x1e642d1852d060a 0x1eac4b18a870e5a 0xfdc00185bb0f52)) (q (w 0x22d4196827e860b 0x2a4e0648c9684ff 0x2ade0018d871a81 0x2c3e1d183a50a39) (w 0x2d2e03481290f79 0x133409280b90fc1 0x2db6299835e969f 0x37f25c4c43d0ac1))) (q (q (w 0x22f25c6c8b1065a 0xc1440b4bc9860a 0x1c9e0018726860b 0x9fa5e6c5db0001) (w 0x25dc5b2427f9666 0x13246114b338006 0x197c2a588491272 0x2f24196865f0b76)) (q (w 0x1be44ee8b8d1a46 0x2f260018671165e 0x2f225e9c3af087d 0xc27a827f09ea) (w 0xcdc0718ab684ff 0x9fe537827e9793 0x113c739863b16e1 0x132430b463b8006)))) (q (q (q (w 0x2f725f3c84517bb 0xe2c5f3857b12a2 0xc3cf846109b6 0x254460f8b4e92a3) (w 0x2adc32f865d01ba 0x277439486710df2 0xc34d874d165e 0x2ee432a8be88ce3)) (q (w 0x113c2648b29098a 0x22c445688bb0af6 0x19c419683311056 0xc4b1876f0f1a) (w 0x2304001818a8663 0x13d458785d30662 0x11f4135418b84fe 0x1484095818a84d7))) (q (q (w 0x197413b86408317 0x158c0c686171772 0x131441c86a70a76 0x113c59484c90bde) (w 0x1dbc3c6874d184e 0x2cbc4b1869b13ba 0x23342ca85f109ea 0x15ec476883b121a)) (q (w 0x245c13f85d31222 0x2cca0c5c0030316 0x27745c683050252 0xc27a8b2f1792) (w 0xc5ac427f8ba6 0xcb429588b0860b 0x125428e83a9060a 0x1eac4d284f50f3e)))))) (q (q (q (q (q (w 0xc0c5827f161e 0x16ec4d9852c8317 0xc1666586be84ff 0x18120c5ca6f0315) (w 0x9aa198c6450ad6 0x1924302860705d2 0x87c5e6461796ea 0x19c619884aa8cbb)) (q (w 0x2d92353c9a50a55 0x20ee27a86bf8006 0x62c4768951889e 0x26ce0018b1a8317) (w 0x62e0c5895111f5 0x2372397c72f1081 0x113c47648dd8006 0x2ade1fb8ad894df))) (q (q (w 0xc4208b05102d 0x12bc0658c989637 0x1ca458d4b4f942a 0x2ed258dc003165e) (w 0x23e440587e7059e 0x26025acc0031162 0x1e9c43c49818792 0x12ca5c6c003013e)) (q (w 0x1b1c065810b1bda 0x210433e89388217 0x22c4099880a8cfb 0x23bc462883311da) (w 0xc4b24bb58006 0x2f842308b1a92cb 0x26d258dcbb512ca 0x22d4407844f0cba)))) (q (q (q (w 0x19760018bb51636 0x26d64768d051015 0x1eac39489a50a56 0x1db45a78461165e) (w 0xc17f84f50cba 0xc0938e3e8cbb 0xc27a87ab134a 0x182a32ec65d1637)) (q (w 0x2ed62578c99011a 0xc6c5809b16b1 0x1eac39489a50a56 0x26e00184f5165e) (w 0x1bda410c3a31041 0xcac15f83790d4e 0x245c45a880f1106 0x2854085809b11da))) (q (q (w 0x174c41082ff09ea 0x17ba04dcb1b0cba 0x15ec2628b2916be 0x201c40a84c9089e) (w 0x2c144da881b1022 0x258c3d5876f0e5a 0x87c1bb465d8006 0x15b6065856c960b)) (q (w 0x19d425982890d39 0x26644fc84cf0ad6 0x69c32286830ada 0x181a267ca150c42) (w 0x133c3b6810b1332 0x20843418621142a 0x42e0c5809b05fe 0x32dc303847d0f59))))) (q (q (q (q (w 0x2f942c387490eda 0x332c34182ff0216 0x62c04d86210c8a 0xbd42d383328217) (w 0xc12267c0cb0d0e 0x174c2b6c6211042 0x1d245fa84ce8b4f 0x42c2d38be507ca)) (q (w 0x19140d38ccb0d06 0x26e0c5809b0c42 0x42e2558571169d 0x1812267c1311665) (w 0x176c3b68a3704d6 0x1a76095809a84d7 0x26d2085c10b0f3d 0x28ea3d6c0031062))) (q (q (w 0x11843d6812f0cfa 0x26c17f84f50216 0x29f2085c69d1042 0x147c20c865d0262) (w 0x174c3cf8461092a 0x165432884f51042 0x26c08585d70002 0x26c09580030316)) (q (w 0x15ac3f283ac8217 0x2a7c3b684310b0e 0xba42a78e1518ee 0x332c32281a70c2e) (w 0x26c08586210d06 0x1b1a04dc18b05fe 0x35c1be410b81ba 0x38745ba826a8317)))) (q (q (q (w 0x2aac535426b8c42 0x26e24f82ff0136 0x23ea218c0030f41 0x18345ad456b8dba) (w 0x2cbc73988410eba 0x2aec2cc461787ee 0xc30b465d95ce 0x12ac2b8835e8c2f)) (q (w 0x1f2c0b587b886bf 0x9840e187fc8d3b 0x1be289806e8dbb 0xc723d0c12d0f75) (w 0x210236ec31f0dba 0x22644528e2917c6 0x1f964c588d28f5b 0x20c60c180cd15cd))) (q (q (w 0x31c402980f30289 0x20c46624a1598b6 0x2c6e0948ab29577 0x2adc32c8b210c31) (w 0x26b450e8a870f32 0x1c9c26d833f0e56 0x186600185bb07ee 0x1dbc3cc8c7f1775)) (q (w 0x2ada32cc5bb0eb6 0x1864230865916da 0x229445588931152 0x18662ab84f51132) (w 0x2df232cc0f30291 0x18641af8603023e 0x389a1afc09b0a42 0x2c4c23081270cfa))))))) (q (q (q (q (q (w 0x148427a835f1602 0x1866353876286bf 0x262c07981450635 0x2ada037c51300de) (w 0x226445288ab0c32 0x3de07b865881e7 0x3cc59d860316f9 0x13d404d85210a66)) (q (w 0x351c0be82aa81e7 0x47c079451384ca 0x16ec60b40f38a42 0x22ac44980010c07) (w 0x18660018899114a 0x1f9c4bb89a90d1d 0x21fc00181270252 0x285232cc8631162))) (q (q (w 0x13d408f86591062 0x81c1598e208cb3 0x1cfc37c86c306fa 0x2d1c2c489770a62) (w 0x262c0d681c7157a 0xc7c121828f0076 0x3bc0938129063a 0x313a01dc0030002)) (q (w 0x31ec01d467d843e 0xea427a86190cb2 0x2cb201dc11f0d6e 0xec28e461981de) (w 0x2c3c2ed80f31602 0xee290809b06be 0x16ec2ed8c1710cd 0x23b448c88b51226)))) (q (q (q (w 0x148409584f50076 0x1cac50e8bba8077 0x228c1fb857b09b6 0x226445288ab1152) (w 0x1ba079c00309ea 0x3cc1afc619023e 0x26c2908b1308c2 0x177c01d876d1602)) (q (w 0x49c51d40f38076 0x185a079c52101e6 0x22ac44c88a509ea 0x19660e581448c2f) (w 0x148404d835f0c2d 0x2f7a1afc03b0bbe 0x2cbc5b889dd0afa 0x113c2dd890d119a))) (q (q (w 0x13d428e84190006 0x23b431c8b010be2 0xd7c48889131232 0xee01d876d01e6) (w 0x1e7a079c2bf1319 0x13d4295435f892a 0x258c39988990833 0x343228ec0030136)) (q (w 0x18640928145023e 0xc7a30bc1cf01de 0x185e30b80ef023e 0x1482393c2bd134d) (w 0xee01d851d0c2e 0x126463a81a71a99 0x29f4433451d892a 0x185e27a87ac8a43))))) (q (q (q (w 0x1cbe452876d0e5d 0x1a0c15989a71799 0x1cbc001889309ea 0xec27a86170c42) (w 0x185e04d8899113a 0x26c27a87ad1139 0x9ac51e80008e5f 0x1cbc001809b0076)) (q (w 0x3cc3b9426b8c2e 0x113c2bd821f0bde 0x22642eb800102d6 0x174c45188931152) (w 0x9ac43b80030136 0x4c43cd40f38136 0x175c000857b189e 0x228c454889909ea))) (q (w 0x9ac001809b0ba6 0x16e461040f381e6 0x1a0c32283330af2 0x2f941b38af70a9e) (w 0x188445084f50ada 0x9ac0798deb0d0e 0x3ce01d809b1132 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(1,95),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,10847144907794660253719),(18,487301631484064890391735115939970007236679),(22,68915671629080378624761991),(29,76171292748756839694975170),(31,128103306305670),(36,117660630597718),(39,1657391190238691376),(45,1117019163707097182),(46,106115153772591),(48,136352395354206),(49,117660227911766),(50,873799495061913738),(55,73449401725068867697614982),(57,963876428901130287),(59,1116995522328051832),(62,626456299680560257235109888134),(65,130869245464505973024653331),(68,954879131560116373),(76,8458052024947925037261734990290969),(77,8966113035201688485947),(79,9150449851754151936057),(88,74960485190070318719352918),(89,133605092409491),(94,8929215044004330766538),(104,7018293144695921616952871096942618),(105,963883579619328047),(107,1116992773347090489),(112,297135835747199956538173702168),(114,69520134534379144305860742),(115,122407096840672632358789126),(116,1089992620221554834),(117,599232500292500697545736077446),(121,601705660287977325182844354742),(122,1094498968963309715),(123,1022419930287661190),(124,76473745663672971553325268),(133,14429904923),(136,103916131229862),(137,136351656894518),(138,4612095889978306289712),(153,247616420971441693494062891037),(154,8412557569709665771688),(155,8929093428670369226921),(159,2028404386284037923462673126735878),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110310195234),(166,873791246241448070),(167,873793445264703622),(168,873797843311214726),(175,134156727894211),(184,117653515763736),(185,11585037196439035723823),(186,411078048925814595148352666896638757109794),(192,1040432131183337622),(194,819750800968704134),(195,1035923583082487942),(196,6715407572583371309190),(197,11807033199947460124720),(211,16712106153),(212,134700644655253),(216,2170465435547780508135207559380998),(218,68723839295536),(220,3416435),(221,13355924648406880313355),(222,500916249595990120877827675837286534676546),(223,117657475661852),(224,10994736881380184383498),(226,4929100957977402469016370397888576),(232,837765199746654346),(233,109411771653779054783848495),(234,1053937981860438154),(235,1053944578930204810),(236,1053944579064422538),(242,14020088505352482938909),(250,1837523628984909849),(253,100615649837142),(256,869295894897729693),(258,15906685155),(260,34714767393885933318021882538747938401839449702434),(263,626471110608410154864590667915),(266,8523269561548874596490),(280,1761475),(284,788223404620783751),(289,105564995960976),(290,981890282352779328),(292,856730678146176996341057290266),(299,282280554095039643588122443794),(300,2312442300355490579888528234397714),(302,1094495670428688586),(310,1089971177462849682),(311,1089973376486105234),(312,111829881547431942942285874),(316,309521583849251543470790049826),(319,37783211989518006096617498),(322,481935743771074586),(327,105562780344367),(340,136349978918928),(353,123617129618052973334986786),(361,117653515763728),(363,824258249557745814),(365,1035913683048046683),(366,481935193209790493),(371,7121285487298574753916),(374,15089887040847405711394),(379,1116998273120780440),(381,1116994424628682904),(385,76472970648196653763477643),(386,136905574105288),(387,309517351981630540618521722909),(390,76171514204267911373545639),(408,9187577560622601748679),(414,1000352270272718893990199705629),(417,114859759342606277121900597),(419,2515266397298923014271456770277404),(420,599233709660938525574489964582),(425,64684505060910222651138134),(431,69521389057112788866498754),(432,9150454359204419666040),(434,9150404801458388541468),(435,9335174031210683146397),(436,1094495120404373705),(437,1135012671898730652),(438,9187347846252058771629),(439,11585118260682304167978),(449,118209849516210),(451,80273610948675),(461,14794739153262386675778),(472,88859922021831174867181574),(474,1135043460169924701),(479,12027664488512367419398),(480,194070782279728),(481,5132014196578408429393584810639514),(482,579421832517504857892526833799),(483,1117020816129319062),(488,569517103203583678677785837703),(489,15436898479),(490,1049465171377447046),(497,11437499272096421175334),(499,120960977592459),(504,2028466291749516073564784185065478),(506,136905574121529),(508,842274847292006575),(511,12175256455500821782538),(512,14429634631),(515,136905506611381),(520,1053962173398221003),(521,981897982156300426),(522,8634062630277010899082),(523,1053962173263995018),(524,23624130639),(536,4362567728),(540,1117010367413059752),(543,12322906976431257542726),(545,12349530259),(553,4612167955269865046033),(557,8412670175645416308881),(559,15369625702),(561,76473560948512811589664939),(562,19109680895795185690677187267669344262),(565,134702725243050),(566,129361814882671981649944602),(568,12470404365078758055954),(576,981902380739747986),(577,1089988771796639890),(578,1089990970819895442),(579,1089990970954113170),(580,133051443986456),(584,1058448728715903115),(590,118207634554904),(604,14942407690241069121602),(608,100949254004974105169363023),(615,13826007132),(617,136901547139241),(629,8634067138824709456011),(646,2515266406971510306941989988876316),(648,8412701696994047139994),(649,616567590331079147607972741289),(650,2150183021712667094620374800023562),(651,138549002207256),(654,616567589962081218488046108824),(656,981897980142551130),(657,3023201),(659,193522435842065),(660,193520221216785),(661,23623073871),(662,12765628834750780792858),(664,23623073872),(667,194620672491619),(668,194621209362531),(669,194621209395299),(671,2398346971951317467174),(672,599229175598801197092744413318),(673,16242262243),(679,124806650757288),(693,9298086840439994327101),(694,76473745663675170777940124),(695,1117005966950203439),(706,13282196222757367775272),(709,1117012562409136157),(711,136355080093896),(712,128108541313192),(713,136355079848104),(716,73450729886136376067539078),(723,76473745663677919557009564),(726,130305953980587),(730,13651113095330943262770),(731,1090000867967975594),(739,307042076882487431396084695084),(742,56826413437437686773571754),(743,13282196222757367849000),(744,138554371711148),(764,13825679441),(769,4612167954170353557551),(776,549957784193497929607120731413282958934050),(777,13826007121),(779,4929204956426936753499416722669754),(780,118210050629767),(781,13724918087124272185396),(782,931043344219167655751412285492),(783,13724936103172250435636),(786,136905506594969),(792,9335169527061367193780),(793,1117027414004367540),(794,76171514069136283052466355),(795,1135043461982617780),(797,563016481056194639),(801,136904767873081),(809,1067478468093370536),(812,7158178969948368552070),(814,73450730012239365261344918),(822,1139544860908814445),(824,9187577560622601789650),(825,14351864145614343323654),(826,9335151499467107565724),(827,9335174031210079281335),(828,14647012050793696149510),(829,14315123789751604543522),(830,468424944083542063),(831,14942159955973048975366),(832,15089733908562725388294),(833,139104933011640),(834,2089335797133173826439968242941962),(835,9335174031210683580598),(836,75264635376617603538010264),(837,128657693171867),(838,3547451),(839,1441187618577834009),(840,96722551936191447609761817),(842,58639839069354977142194310),(843,121510397747286),(844,14647165183078376472610),(845,3440734),(846,8486322008206566809616),(847,4612167947572344217617),(848,14794739135668052885538),(849,614054529363309102598229131288),(850,14499591248083033849922),(851,28790456399),(852,3187015),(853,869297544769192109),(854,10884029392041627942946),(855,1035948324442980491),(856,3350823),(857,113813010128967),(858,1630361895557636173),(859,15503908999),(861,1139544311555612853),(862,13577731485333833187375),(863,753744),(864,76169411027718040785748122),(865,3547439),(866,102814740168732),(867,14429905050),(868,963869287847886934),(869,626472924476854018960980017339),(870,120409141239978),(871,14698569875),(872,1139547611231699154),(873,3948026603128125538351),(874,3547447),(875,1121496924475826326),(876,1540348726613663766),(877,3350841),(878,73450656103665879947215002),(879,6288294749438710112992674367979542),(880,139102919409821),(881,51681409073199),(882,12282183815),(883,4612231017210527318076),(884,108202661326189092844003375),(885,3350845),(886,80273610948709),(889,100615448510550),(892,3547457),(893,3285347),(894,5132029044302060292531397067882630),(895,297137347494716228791800496162),(896,14942313105852063088706),(897,1035908187906162790),(898,1089951383434608754),(899,15052993570294320398402),(900,702641815480746012),(902,1116972981198831736),(903,139104597278893),(904,3724368744495445259213762556098501381221564482),(905,12212194965348715659298),(906,3383631),(908,3481935),(909,3514703),(910,3187027),(912,3449175),(913,3514711),(914,544992186069549104),(915,3394556729670939041817),(916,3416411),(918,3514715),(920,1053922586415644778),(925,4612172458869559615517),(926,986403780672577675),(928,136904768422005),(929,125903880405126),(932,128107534688406),(933,8486466157489234174016),(934,3449191),(935,1121530463137489065),(937,76473192009122789901680778),(938,4612109392530448465962),(942,3416427),(943,1121530460318908568),(944,8634112159971199967296),(946,15705333967),(947,1135012669683376192),(950,15705358563),(952,423364756406353958),(954,3023169),(955,1859759),(956,133605361377430),(958,8929066404873044705419),(959,3449203),(960,1878064824006098994),(961,2398324453952576495638),(965,120410953146502),(967,136353803845657),(968,3449209),(969,1914089222441615402),(970,136355885326525),(971,1657393389530120209),(974,11585118278274758623261),(975,8486470663288825381058),(976,102264849514512),(977,1089970077414260850),(978,1089990971021189321),(979,423369154989801494),(980,3473502),(981,3506270),(986,133605830647955),(987,963870386017198219),(993,927820693310414895),(1004,684627416971264024),(1010,601709588411321238805166506118),(1014,1058466873409659027),(1015,981870490338172944),(1022,1026919683100868776),(1023,13651712112015071395890),(1028,136904701190297),(1039,2398324453402820681750),(1040,121510666248348),(1042,819735405792378934),(1044,837749804301860922),(1046,968379483135492160),(1047,1441187618846343197),(1048,8966158069546815512711),(1050,927821796849270862),(1052,14315123807345938333762),(1053,1810512),(1054,981864992377716826),(1056,481935743771099215),(1057,139104932528309),(1059,8929174493463661822102),(1061,8486331036855090684078),(1063,8633945524040772264110),(1065,1035943925054292115),(1067,1135006073687965820),(1068,8929210537655118815371),(1069,1139516821147066461),(1070,127006478434350),(1072,76473708765685620539818156),(1076,8412584591307564245127),(1077,70726772624412777812230184),(1078,70729134154481968390389898),(1079,837768498281513018),(1081,777502512753720606170252984367),(1082,120409074057386),(1099,76472970675220451356410024),(1101,117660227665978),(1129,8633918497494601515146),(1130,1053958323832209555),(1132,8117553796213009563823),(1134,68723839295535),(1185,133605361377478),(1186,13429788191944845393964),(1187,103366643761291),(1188,105564794388529),(1189,1504246261309063238),(1190,183623744045126),(1191,14698070155),(1192,1810511),(1193,14430126151),(1194,133055739748507),(1195,8486186851289478258712),(1196,136354878128230),(1197,14430126263),(1198,563001634830286877),(1199,74960485199096212155089048),(1200,3383599),(1202,136353267515484),(1203,864790096045736000),(1204,126453501706321),(1205,569508639874179046496250413171),(1206,3481959),(1207,4243233078744483151910),(1208,626468388938756412872705859722),(1209,127008022782102),(1210,626468390119366052937771147402),(1211,13825605713),(1212,11142297321521979711530),(1213,2515288693821595256373964144181282),(1214,175926222979119),(1215,193520154042397),(1216,118210990121095),(1217,532370438769445160685260710023),(1218,136353804664890),(1219,1657391188694999088),(1220,1855549572299366448),(1221,8965991420966902775942),(1223,11806479192865622130736),(1224,74960559017599351705911430),(1225,14020088512500382261301),(1226,1657391190573965353),(1227,1139544861848338609),(1228,837771247731761298),(1229,139104596893867),(1230,2398346977998698528794),(1231,1139547611231568050),(1232,118211661455507),(1233,963850593868234838),(1234,3514721),(1235,414374600789917743),(1237,3449143),(1238,3383643),(1239,2892123),(1240,3416379),(1241,15237978929387616723018),(1242,104580127104908851625443387),(1243,1134987379708313724),(1244,864771402066083904),(1245,3481903),(1246,12550611091),(1247,120960977576075),(1248,864793943195304000),(1249,105558351282222),(1250,113813011087441),(1251,8634067138824709456076),(1252,8929210537655454359691),(1253,102816753819818),(1254,1099011912359174291),(1255,102816351084694),(1256,1657393389530578992),(1257,16980418780),(1258,7600716163088030679087),(1259,9150548936445525671993),(1260,9335079443522806939842),(1261,8080642281020952273050),(1262,3416445),(1263,133606032556210),(1264,76171514204267911373553831),(1265,16309330098),(1266,16980418748),(1267,1139516821147631770),(1268,76473487157030168680571050),(1269,14698373270),(1270,995415378779332754),(1271,7932924192900087103622),(1272,102814740168794),(1273,12550586507),(1274,14430003350),(1275,1139544311153000629),(1276,1139547611231699122),(1277,139104933011688),(1278,16712106041),(1279,990912328639307915),(1280,8929260079443331440723),(1281,1134992872366907451),(1282,8486340029205837258813),(1283,8929061886975671803965),(1284,8929206021953145167936),(1285,138548934844507),(1286,9298212941231439749181),(1287,1612355193964904486),(1288,1139513522210095274),(1289,783706608773414958),(1291,129207382007947),(1292,16711983288),(1293,940910600817564813145750028353),(1294,3481969),(1295,423371354281426970),(1296,14295900304),(1297,423374102859210769),(1298,120410080493651),(1299,1139544861848338604),(1300,8486484158686758821927),(1301,1139539362880913579),(1302,130307833036971),(1303,128108541313191),(1304,102816753819802),(1305,101716571013289),(1306,73450766964291902170104012),(1307,1099011912761753775),(1308,136349912072220),(1309,136354072821850),(1310,927847638593126447),(1311,9150639008432972570679),(1312,14430101639),(1313,837755298839748666),(1314,4237642543515028428393852107909265964690407458),(1315,13651153631026661179442),(1316,1135028616293875868),(1317,1116998270905163831),(1318,1121522214183026840),(1319,986406528444915883),(1320,968374534997622918),(1321,968374537145409671),(1322,819734302320672815),(1323,120960977617083),(1324,73146948904731627220058258),(1325,873796744336457862),(1326,1053939631262097546),(1327,118210050842763),(1328,14429667475),(1329,1261591),(1330,12282183827),(1331,13208332681418425950255),(1332,8486484144393913065499),(1333,133603750527158),(1334,7158178974346951868550),(1335,119860592590929),(1336,138553096110173),(1337,1441218405574565936),(1338,1657391190238421009),(1339,139102985822269),(1340,16711614569),(1341,102265117949968),(1342,981897978128842799),(1343,1116999922856960055),(1344,120410953179271),(1345,1053921484756082735),(1346,1121523863249158325),(1347,3481963),(1348,73147133372170714242826386),(1349,347),(1350,15369437304),(1351,9298262516566905512115),(1352,105563317526592),(1353,968380584526274698),(1354,563008783602286640),(1355,1103514963975757970),(1356,139102986403949),(1357,73146911988722732079726738),(1358,1896046233139953702),(1359,1139547611231781052),(1360,8486321992267675230262),(1361,7195099482442733838508),(1362,8458366497383650343857979038072858),(1363,14698438810),(1364,792729753094529159),(1365,13087727702),(1366,1139544860908855483),(1367,1711436585058926652),(1368,16710967353),(1369,927847086018789423),(1370,11208441991),(1371,13356005718149586182223),(1372,76473745672675772358877330),(1373,1094501717473976503),(1375,1094495120404332698),(1376,1657393389530382384),(1377,7084252354570109820987),(1378,981902926401323098),(1379,936862535503896711),(1380,8929061902373466046630),(1381,14698602643),(1382,8486326530506415587462),(1383,927847080649941009),(1384,968389382498336903),(1385,1657391190574424112),(1386,13577348633185682464815),(1387,1116998273120706712),(1388,1630371791766306890),(1389,76171514204267914326606024),(1390,121510733439126),(1391,873798944500670602),(1392,486432744583692336),(1393,1135044011537268948),(1394,1139544311555645621),(1395,1094477526070509718),(1396,108211921663782136115421222),(1397,1094477526070542490),(1398,869297544030929050),(1399,1139516821147680944),(1400,139104060407869),(1401,1139547610761617589),(1402,963883575726694417),(1403,136905573867689),(1404,9039899997201130422428),(1405,1896078671618916402),(1406,9335174003719671251113),(1407,1139539913039519898),(1408,133605831188693),(1409,1094498968963555482),(1410,1441187618913452079),(1411,120410617782426),(1412,1094498968359362743),(1413,101167352160403),(1414,423388948615282714),(1416,68725584314442),(1418,1441220604597829661),(1419,117659421491225),(1420,120409141239986),(1421,927847086891204655),(1422,133605831123122),(1423,968382784556294282),(1425,1099011914909311159),(1426,202317388111945),(1427,102815746965565),(1428,202317388120143),(1429,8966176068551893532811),(1430,14429667463),(1431,3407966),(1432,130306826453197),(1434,563013732344250460),(1435,423370803921633306),(1436,14430126215),(1438,74960522101592658407694488),(1439,109413756493959),(1440,136904768413865),(1441,1657384041802375215),(1442,8486331036855090659496),(1443,1026919682631098536),(1444,1612355193965133894),(1445,864777445420040239),(1446,1094498966614499475),(1448,16644751553),(1449,1139547611231781084),(1450,15089887047994768236578),(1451,599232500292500700848365093064),(1454,139104932905173),(1456,1121496924475826199),(1457,1228827),(1458,6308986960),(1459,118211392749703),(1460,1504258906229694538),(1461,127008023134415),(1463,14430027911),(1464,563008784273490000),(1465,101167352135815),(1466,136905573802167),(1467,95667175825457),(1468,2150183023526277184971203076702218),(1469,100066094661648),(1470,103366643826845),(1471,123617277192009961460531234),(1472,124806851911818),(1473,1139544860908757149),(1474,544987236320862256),(1475,423374103060545565),(1476,13208337187768711635019),(1477,13355929156955920621615),(1478,74960485185570012660121622),(1479,981886983818403975),(1480,145657470096019569166547312004427082432546),(1481,3468402267055859392541),(1482,133603012305043),(1483,1139540462862344379),(1484,120960976576539),(1485,599233709255209296722970951818),(1486,85771571306524),(1487,2941275),(1488,100615448510488),(1489,176478864867376),(1490,1666466560019808338),(1491,2434178864865653283477311055216692),(1492,1441187618846318617),(1493,120410617757883),(1494,120960977551547),(1495,102816485294234),(1496,76171477315281164491440278),(1497,14020088512500852416604),(1498,8966135551550222188726),(1499,15369650290),(1500,309517956149306867213540851746),(1501,1657393389530579023),(1502,1139544861848600780),(1503,626472924144776597936163848386),(1504,626472924218563573681246240962),(1505,16711614581),(1506,1121502422369714342),(1507,2434178864865468816020628893401122),(1509,468418346074177584),(1511,128106997809320),(1512,103366642786331),(1513,12323321316393806856271),(1514,74960116241692341310070841),(1515,14429085767),(1516,8412701700842472407194),(1517,6775131975356348764950071230414920),(1519,63140865398124028221031242143631999042),(1520,14430126233),(1522,9335079443521531822237),(1524,13873608934620693921833),(1525,1711436585663029340),(1526,423374102792110105),(1527,1139516821147566234),(1528,1089990971021230278),(1531,14429659207),(1532,133605092679827),(1533,9150404794861318774800),(1534,127008022642823),(1535,118210789040281),(1536,1139544311555596466),(1537,12322848430735546228806),(1538,67963555842068352477073370509482319890),(1539,8412544060560386654376),(1540,14698094739),(1541,1630433364417462314),(1542,916177787583101432530488442964),(1543,1089975025887764626),(1544,1121529913046393045),(1545,73146911988722182323912850),(1546,8929066404872709161106),(1547,486439342593024047),(1549,226503757856816),(1550,101167351947411),(1556,1666466566462398514),(1558,968376736571383958),(1559,1094477526137757862),(1560,136903493353653),(1562,6308986959),(1563,127008022913159),(1564,1121502422705299632),(1565,8929061901822569136274),(1568,138552827412601),(1569,1094502817254269082),(1570,120960977551507),(1571,1094478076094881962),(1572,1441220604597854264),(1573,1441220604597854256),(1574,9150269687976908865623),(1575,57180779307056),(1576,75264192600716640523985070),(1577,1139539913106481325),(1578,1139547609687875765),(1579,8929070911221921120426),(1580,842273196279382070),(1581,1094478076094898346),(1582,7158165463545855164550),(1583,8929215044004330766411),(1585,522480785271013458),(1586,1094478076094660755),(1587,117657408553041),(1588,515043509127709528072547041414),(1590,968376736504135827),(1591,1612416766616059942),(1592,1094478076094898330),(1593,16644243543),(1594,1121529911972421813),(1595,1139544861915488429),(1596,136904701305001),(1597,1121529913046163637),(1598,921139219441970303187357958226),(1600,13355929156954645700650),(1601,927841582420713489),(1602,70729097265498520043225243),(1603,103366643761299),(1604,76472970792326687394119834),(1605,1103514961828012178),(1606,9298023808193931870364),(1607,9298023808193931911324),(1608,14362542201),(1609,6899906535768877908119),(1610,111230326025554214737625135),(1611,873796744135131270),(1613,14020088509751536091181),(1614,96218677297201),(1615,1094498968963571890),(1616,1094498968963571893),(1617,69518621698681120282239015),(1618,3367548648892260790728930442054176270729756678),(1619,134704335896755),(1620,73450582456316567458594962),(1621,136353804386390),(1622,16644751512),(1623,9298212923638247186507),(1624,117661569843278),(1625,1103483076057931942),(1627,8597218684474540802242),(1628,128653061865559),(1629,133051108442199),(1630,1094503367748239538),(1631,1139516820946280621),(1632,96768768655403),(1635,1121514518809747640),(1636,127557711626392),(1637,2040037),(1638,1135022565288525917),(1639,13577943152316289515568),(1640,1135026962529230864),(1641,113261912137782),(1642,1425454),(1643,9298276039463032750258),(1644,73146875099735434166681735),(1646,13208386729564038815782),(1647,74960522106096258035064984),(1648,106115086557238),(1649,1139516820879220912),(1651,9039994569494434865302),(1652,15052993575241854238749),(1654,599232499111769452597506064552),(1656,10537320595),(1658,1135043460975263849),(1659,1099011915244781735),(1660,7158165463547801387146),(1661,1117025763930816617),(1662,1117021365884239977),(1664,1116991675178483832),(1665,136351186878542),(1666,1558295504352665629),(1668,13355924648408021327914),(1670,103366643605651),(1672,13651113095330339184727),(1673,1135043461781430389),(1676,8412557571359201657000),(1677,1026919682631073959),(1678,869297544769167533),(1679,1135041812513841332),(1682,1121502422705234089),(1683,1693419988130259000),(1684,1099011914909573335),(1685,133605361377415),(1686,1058466323049701515),(1688,1094477526137757831),(1690,626472622319213121990771024044),(1691,842269899086995622),(1693,136903225057464),(1697,136904701386921),(1698,11437499272096421175318),(1699,1121521114201645228),(1701,1094495120404078731),(1703,9003105611335123452051),(1706,846779546028318867),(1707,927827294809350172),(1709,8486430115490425069607),(1711,1139547611231748280),(1712,1139516821147631786),(1713,1139544861982597307),(1714,1089984369185931311),(1715,8633913996085943459883),(1716,8043483057952845250653),(1718,1035926881885814886),(1721,8966176069101918019757),(1722,175926223011887),(1723,10336018567),(1724,11437247068317056942099),(1725,13356005718149585920047),(1728,1099011913835569335),(1729,124806113878154),(1730,14942425704639981224002),(1732,2434178864865468816027776591470626),(1733,8043708243427744768027),(1734,15053106169082238533698),(1735,828762947891437703),(1736,6863017558368784269427),(1737,1012672735531907035205695103010),(1740,1914089222441812010),(1742,117660696887312),(1743,940899114509532887178367819862),(1744,117660696887324),(1745,563008783870836778),(1746,413),(1747,381),(1748,68727262249020),(1749,8966135553199758000274),(1751,2535548816574497813501294384840738),(1752,96768768688167),(1753,8388845585),(1754,139104932602037),(1755,136905506693301),(1756,117660697206870),(1758,51683154042906),(1760,921139219441970303187357696050),(1761,7895994656711577985110),(1762,1139547611231649980),(1763,321),(1764,73450287285873046319087750),(1766,4243174508307478405146),(1767,432),(1768,4362567736),(1769,35738154885145),(1770,117659488927822),(1771,136353804722262),(1773,950361788171845811),(1775,51683154067485),(1776,2535548816574497813508442351271970),(1777,1360122824748253222),(1778,1103507265045233832),(1780,4125806661722910743014263376384913609589063714),(1783,9335147005211651268781),(1784,544987236320862255),(1787,8634098644228005576842),(1788,13208332681419566997542),(1789,1094478076094881946),(1790,114857251076358489888112700),(1791,1135020365459718191),(1792,9150512902143969075257),(1793,1012665177679264895597375979554),(1795,1139540462795194525),(1796,76472970657206052846985384),(1797,1026919682966642856),(1798,108203104088588605979025455),(1800,113648177682804466787369016),(1801,113648177664765879021682744),(1803,9150639005135377129515),(1804,9335169500120178032760),(1806,1139544861848379573),(1807,99517682008208),(1809,128658297176111),(1811,136353267515470),(1812,136351925338170),(1814,139104932520117),(1817,138555109343356),(1819,1135020366264770638),(1820,871585959134110393705593700446),(1821,138552827641980),(1823,12987624833859011199068),(1824,126454038577239),(1825,103366643761309),(1827,6789212565475876470904),(1828,626472924476817994559859818664),(1830,128657222991978),(1832,117658214400028),(1838,599232500034174211926862971030),(1840,127008023109782),(1843,981886983817895994),(1846,1067450430144184464),(1847,75264672044902129350328464),(1848,623997044361362731071933178036),(1849,563013732277141596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e12135c0030d35 0x17e45b243338006 0x30d234dc0031c4e 0x254434d472f8006) (w 0x4b42b7469b89ea 0x19f62bd867c8eb7 0x133a3b9c57b189d 0x265c59e44cf89ea)) (q (w 0x1cca3cdc351144e 0xc58647ad9b4a 0x219e0cf868290c7 0x1474310875f0ce9) (w 0x147601d869b01e6 0xd7c4fc8e090ce9 0x1a6c31080f30eda 0x39224a8c8210076))) (q (q (w 0x19d41ac89638a9e 0xbac4a88671092a 0x14746658683034e 0xec34d862101e6) (w 0xd640d3854e8a3b 0x20841af867506aa 0x147434380f30ba6 0x147634d803b0c42)) (q (w 0x19d418284950ce1 0x3cc28e83511042 0x147601d869b0c42 0x1db434480d90e91) (w 0x188432285870d06 0x16ac4e5854e8ce3 0x2bdc33886870b96 0x27945f286210d06)))) (q (q (q (w 0x4645f7467186b6 0x2bdc33882e90ca6 0x1b2c4f28be50d06 0x147428d851906b6) (w 0xec079869b0c42 0x14ac4d9873281e7 0x227444c83f709ea 0x316a28cc09b114a)) (q (w 0x146228dcc7100a6 0x2c228ec0f31576 0x2c8c52987950a36 0x127c28e876d0bbe) (w 0x2fe4079851904ca 0x19f445140b181e6 0x13d42eb80010ba6 0x224c45488990162))) (q (q (w 0x1972000c0030136 0x2c42e985d70196 0x182000c0f30002 0x3cc00080618006) (w 0x42d386168003 0x101c43740b18076 0x18841b38be515ee 0x26c30b80b11142)) (q (w 0x26e01d800101e6 0xd541ac85130a9d 0x19dc41881490a36 0x2c63108d8108fa) (w 0x1db46f78d470d05 0x26a058c6770162 0x431080b116ea 0x6118803b01e6))))) (q (q (q (q (w 0x43cf835f16ad 0x26e00184de8077 0x136a058c00309b9 0xc25340f38006) (w 0xd9e00184e086bf 0x1e9a203c00312b9 0xc59744a78006 0x137600187aa89b7)) (q (w 0x2f6a26fc0030f51 0xc60244e18006 0x14660018b368a27 0x1cea28ec0031805) (w 0xc38845a78006 0x194e00187548c2f 0x2dc232ec0031725 0xc4b746718006))) (q (q (w 0x1a260018c628cfb 0x2cd2365c00317d9 0xc37347118006 0x114e00184528dcf) (w 0x1b4a39dc0031b45 0xc54a46d38006 0x1e560018aa48eab 0x1dc23d3c0031bbd)) (q (w 0xc6de47718006 0x1eae0018a1e8f53 0x2e1a418c0031c7d 0xc6f8486f8006) (w 0x1b8e00186e292a3 0x1724aec0031b99 0xc739405d8006 0x26360018e3892df)))) (q (q (q (w 0x16a36cc0030db1 0xc511405b8006 0xd260018348932f 0x1c92068c00301a1) (w 0xc09947258006 0x4ce156888c8007 0x57a4d4c2e91861 0x104019415f872e)) (q (w 0x224c19b81728067 0x10646188bd100a 0x315a1cbc3b906bd 0x26ce577835105d2) (w 0x26cc17489e50269 0x4d6577835115fa 0x285626384cb0e0d 0x192250fc5db19a9))) (q (q (w 0x17b2511c2d91966 0x1ccc3b78531084a 0x3345b34a9588aa 0x2aee53c85ea954b) (w 0x112622484f90a61 0x72c0848c930421 0x1d263a48590957b 0xd0a586c18f040d)) (q (w 0xd0e6c682ed16fe 0x1bfa587c853095d 0x2c340ba4b13832a 0xf9451782ae82eb) (w 0xf9617284b30c9a 0x2c3605a80af0e09 0x197a248c1010921 0x6dc28c465f9b4e)))))) (q (q (q (q (q (w 0x2cbe1a08d749643 0x2dfa599c1e305d9 0x2cd61be8379031a 0x2b3e3de85d5159d) (w 0xc8a59bc12d0fc1 0x1052131c2630116 0x2cf60838b3b811e 0x36ac1b8811f09e1)) (q (w 0x31c4132876d041e 0x11142ea868a841f 0x2d5e0648c2c969f 0x323464781530311) (w 0x2d6623488628313 0x1b225adc46906cd 0x104a5afc04918aa 0x1d7c3344413884e))) (q (q (w 0xbcc1758b468ebf 0x2d964e58c5685d7 0x21e25b6c359063d 0x27a5b8c7e10152) (w 0xd6c6e2409f81ae 0x2e162eb8cd496eb 0x232a5c3c2b3198d 0x15c54d48cb8462)) (q (w 0x5400b4a9b801a 0x369460d4b938022 0xc0e08083029793 0xd7a5e6c4690161) (w 0x31c61d4bdb88d2 0x1dfc1354bdd800e 0x1dba5f3c5fb17c7 0x2fce2f78bed9b4a)))) (q (q (q (w 0x261a5face011161 0x2fe626f8bc9143a 0xd7a601c4ff0f29 0x1b546e74c058e46) (w 0x306e30686889833 0x136a60fc21f1791 0x87421847818f02 0x102e20584f29843)) (q (w 0xd4a3c9c79309bd 0xa24542435386ae 0x242c1ac8a9e950b 0xdf2611c5b90b76) (w 0x15e41598c231746 0x69c32286490d92 0x5540ac823e9747 0x242c5ba880c984b))) (q (q (w 0x2dd627a84fb09fa 0x308c4858af30d91 0xe12611c5b90b76 0x2a1c26f4c2785d2) (w 0x30b62ed81d49857 0x56418e831b00a6 0x18c63d853d04c2 0x14c2b48a8480a7)) (q (w 0x2f1a029c06318f6 0x286c32d82b50a16 0x1be43cc822b162a 0x242c6e78da50862) (w 0x308c0ed8359101a 0x20dc47f86c906a6 0x241419286390be2 0xd4e0a9834d1166))))) (q (q (q (q (w 0x36a2285c6e31165 0x242c3068bc78b76 0xc9417783510c8e 0xd4c36485890a16) (w 0x176c43285d3120a 0x14c0318881064a 0x142e159864c86a7 0x287c2c4821f1792)) (q (w 0x17644754c319166 0x8f448287c508a6 0xe142e9890b0426 0x162461882ef1abe) (w 0x11646ce423d86a6 0x219403984538eaa 0x242c34b8dc49863 0x174c1a989051862))) (q (q (w 0x17ac3ac85ce86a7 0xcec50e82bb05da 0x1d5437184df1792 0x18845d145cf843e) (w 0x241461185cf1216 0xd4c459821f0ba6 0x20dc47f806310ca 0x76c31c85571102)) (q (w 0x176c029823d0d92 0x219211ecb5100a7 0x8f445985db12a2 0x14e02989091102) (w 0x1b211ec21f0d95 0x19e427e8693134e 0x11c40688fd00e2 0x81c07781050272)))) (q (q (q (w 0x29c0528961024a 0xaf43c186ef0146 0x232441b87e90d1e 0x25f2036c21f06e6) (w 0x1cfc34186f913ae 0x13d43aa85311216 0x17544e483e7120a 0x41409280b51346)) (q (w 0x1a447587a711fa 0x203409687c508b2 0x87c0368127137a 0x2194440816b06e6) (w 0x1b5436f406d80c6 0x2e5c48540718d86 0x17b427a85090b72 0x1c439f877b0a62))) (q (q (w 0x4c43e2822108b2 0x4ac092880d0146 0x13f46d04071820a 0x36743d684590a62) (w 0x22cc03880a591fa 0x22040b5806300da 0x7d4298406d90ca 0x382c6a1878e80e3)) (q (w 0xd443f48e1f18ae 0x2404098812f15de 0x18c036890300a6 0x1f142ec8af4814f) (w 0x219411e87e9025a 0x240c44080a71166 0x1b2c0b8406d80da 0x29e432821f165e))))))) (q (q (q (q (q (q (w 0x22ca0b8c4fb0a55 0x373c37c80a71b72 0x1b6440806d1216 0x14c2053c09504d9) (w 0x307c43241f588b2 0x22ca103c06d0566 0xd4e6558207025e 0x7ac0fb8a9f16c9)) (q (w 0x18c41d8b968b9f 0x14c2b68dc48cf3 0x19e40f889b30d9a 0x1f142e7812b08b2) (w 0xbbc17486c90262 0x81c459835106a6 0xa62103c06d00c6 0x1cc3b843539832))) (q (q (w 0x4bc648407390ca 0x80e10188648adb 0x2d1c0e484531209 0x15b448482ef05d2) (w 0x240c029820316ca 0x2194480888102d6 0x18c103890b00da 0xd4a039c0730407)) (q (w 0xacc440831b048e 0x6b4101806300da 0x1ce036837f00e6 0xacc0398c1f1165) (w 0x962036c86500da 0xa6414e827300f2 0x89437c86d506f2 0x1ce5e48dcf0456)))) (q (q (q (w 0x220441b88ff0566 0x80e03188b305fe 0xbfc41b88ff00e5 0x242c2bc8bba80e7) (w 0x36943b786830c9a 0x17742eb88eb120a 0x241c101807313ae 0x22cc031806d1102)) (q (w 0x80e2eb806c80e7 0x183432d83751575 0x80c48285bb0c92 0x1dbc45989d70566) (w 0x81e4858da50f32 0x240a177c5dd00d9 0x25145af867d1012 0x2d54335876b06b2))) (q (q (w 0x2ca42f785b903ce 0x113c07083e107b2 0x140c28382ef11d6 0x20dc47f806309ea) (w 0x1dbc15a82bf1192 0x1cc6d282070ca2 0x22cc44082bd0fd2 0x14ac6ea41e793ae)) (q (w 0x3694399806d03ce 0xaf43f48127101a 0x2a720f3c8b31102 0x8ac1a3826b04e6) (w 0x1bbc1bc837d03c6 0x20dc47f810d1b4a 0x26a103c65105fe 0x119c38042ef89fa))))) (q (q (q (q (w 0x1ea429880b108ae 0xd1e26d872909fa 0xfdc68485f706cd 0x4141a388fc86a7) (w 0xa64123831d01ba 0x8ac0a5826b1356 0xdf419281e30672 0x23fc377873306f2)) (q (w 0x81c40688c9106e 0x2204459807303ce 0xb4a039cda500c6 0x1bbc5e48b15045e) (w 0x79c039890b1b4a 0xd4458c40739166 0x13f448588fd03cf 0x7d46ce42078a12))) (q (q (w 0x216c2f64207840e 0x2032169c45903ea 0xa64123812b040e 0x26ac039888100c6) (w 0x81e26e89a504d6 0x18b422c89871211 0x8dc11d86c90f8a 0xd445778a270426)) (q (w 0x2b021a3c2b31a3a 0xe14109823b18ce 0x24141a3890b1b3e 0x28743cc82070566) (w 0x18c03684df1b4a 0x2dd435f407380e6 0x349436e810511fa 0x367a103cdd71202)))) (q (q (q (w 0x8ee1a8890b1b4e 0x1ce03685d700e5 0x29603181050149 0x81e031820700d9) (w 0x4d4692862d1c15 0x36cc4858cad144e 0x70c1018901040e 0x4ac406812f063e)) (q (w 0x29409887c508b2 0x2d1a052c06d00c6 0x289c14388611a4a 0x8ec05242078386) (w 0x296101890500c6 0x203448585091435 0x240c29a8dc08407 0x1b243418809120e))) (q (q (w 0x80c328835906aa 0x2d543f48789024e 0xaf415f82b5052a 0xde41bd82b313ae) (w 0x20dc47f8063064a 0x165445980731102 0x9ac3bf87990dde 0x18342da423b814a)) (q (w 0x54c4048a271206 0x370c48343478b2a 0x2f242f2853086ff 0xd1c335829509ea) (w 0x70c2d086c90b72 0x1b44408c57035a 0x137c54388b300e6 0x294031826b0efe)))))) (q (q (q (q (q (w 0x18b45134347920e 0xdfc1a3445382b2 0xd1e2ca845300da 0x273424084e50db9) (w 0x1db43028b5d05e6 0x14c3418dc50c42 0x16540368901068e 0x115435f405380c6)) (q (w 0x52c176870119d2 0x89426284c90672 0x275c19983790456 0x232441b88ff1212) (w 0x18e05288b31102 0xbb403884cb19d1 0xde411582250672 0x14c3f482bd0d96))) (q (q (w 0x232441b88ff00c6 0x1bbc05288b31102 0x14e0df823b0e66 0x8bc22c8ccf03e9) (w 0x29445980530f8a 0x14e11d876f0e66 0xd0a031c22f0f2d 0x8ac11280710996)) (q (w 0x1fa415e86cb166a 0x242c10185bb024e 0x232441b88ff00a6 0x29445980731102) (w 0x1e6439986ef0b2a 0x175c48240539b4a 0x1372029c06d00a6 0x4bc17d406d8e36)))) (q (q (q (w 0x1ce1fb879280e3 0x1202052cc850639 0x6fe24a84e50126 0x342101c4fb0d7d) (w 0xfdc1b3423b9412 0x220c43f888b08d2 0x12dc25d870685e7 0xd0e03684c08673)) (q (w 0xd1e226844b0e0d 0x19d21bfc13114a9 0x142435f444b9442 0xbbe07182ee889b) (w 0x1052260c22f0861 0xcb432f45038d9e 0x173e30787108adb 0x16a32fce1f0709))) (q (q (w 0x273c15846798bb6 0x1a5e61585a48d27 0x1b2624881cf1825 0x1f4236ec2510a31) (w 0x236a162c7af058a 0x1b7e1c5838f0b3e 0x15b432d84930c35 0x1c466d28799065a)) (q (w 0x1dc2394c7751685 0x1d664538937036e 0x3408388d50829 0x1dae0988d64820f) (w 0x36a394c7291ae9 0x1c52d40398072 0x1dee1ad8e428eeb 0x251a3c7c35b16f9))))) (q (q (q (q (w 0xaf414e4793839e 0x13c452484f28f2f 0x16441d286348f5b 0x14d45f346358c9a) (w 0x202622787548fd3 0x1bcc41bc4bf1741 0x23cc13888ea90b7 0x218647688f711ea)) (q (w 0x1922432c3250dc5 0x347c3244881951e 0x251e25f87ae9203 0x2f6a4c3c21f1581) (w 0x7bc0ea49b38772 0x16d448941ef80ea 0x101a4e6c9150b6b 0x14bc4b749cf843a))) (q (q (w 0xa3c2f749d78ce2 0x1014222844708b6 0xc0c5ae858d075a 0x1dbc00889d71c76) (w 0xf542bc8e4d1b4a 0x2f0c3268551000a 0x216c05b82a300ba 0x2c5c3ed49d78196)) (q (w 0x177405b80cb13ae 0x2eec71d47db8bb2 0x15e45f68cb11c9a 0x177c63c83030c9a) (w 0x216c3ed80b70196 0x134c3fe47db8546 0x84434a84d383e6 0xa8c12d87db0396)))) (q (q (q (w 0x4040088005054e 0x1f6e1518a1910b6 0x17f62fe84691399 0x1e4a4e6c6e31161) (w 0x1ffa4ebccd510ca 0x22d4234826b0efe 0x1ffe4eb88bf1166 0x1ffc4ebc05d19a9)) (q (w 0x99412387db0bae 0x1f6e42d80cb0546 0xc0c480888114ad 0x96c50c86af18f2) (w 0x99406588590546 0x2af2357c85b0fb6 0x150450c86af09a6 0x99406581010fb6))) (q (q (w 0x216c00282a304b6 0x150624b848489a7 0x176c10881a30c69 0x72c15382a30c9a) (w 0x87c461463590b6 0x1f6e2a086488d5f 0x1fcc3fc821f13a1 0x21661098bc88fff)) (q (w 0x32c216bc25f05ad 0x2a34603485b889e 0x2b22440c63905be 0x2c4a480c19710ce) (w 0x28c45a349d187be 0x2b1c1574a098332 0x83e02b820e9437 0x177447d8bc711e9)))))))) (q (q (q (q (q (q (q (w 0x32fc1c283250bae 0x18341438e470466 0xabc156864902ee 0x288603082df0c72) (w 0x288406580b71961 0x33b2510c9d70bba 0x3872518c5d90d06 0x174c4254a498c5a)) (q (w 0x338c12d82d5109e 0xb5626982ae84b7 0x12d2425c2df178a 0xf2e1e5847d018a) (w 0x213e018802f15cd 0x295613181ed1a19 0x7b4504854f13bd 0xa240cc826515d6))) (q (q (w 0x5241ca8b0893bf 0x316c6868a09828a 0x29546c18b08951f 0x98e0068263011e) (w 0xab415889df18e1 0x15cc2cc49df84ca 0xac44ef87b50eee 0x98e132800704c6)) (q (w 0x202c601810511d9 0x37bc1ab86f111f6 0x87c192854f06ee 0x16c44588c5b1396) (w 0x15cc66a876d0baa 0x6641598a210eee 0x37413282b1055a 0x4146d547b593be)))) (q (q (q (w 0x213c4ef82630966 0x4040a149cb84ca 0xac44ef82631396 0x9943da8b09072a) (w 0x31c0658dc88f6b 0xd5c3608101020a 0x994510815906b2 0x33dc0c349cb84c6)) (q (w 0xa34088815f146e 0x1244107428d82aa 0x3352107caeb04ca 0x28842ed85d9139a) (w 0x83c50449cd864a 0x4146e4420f95d6 0xa344e6820f0202 0x99451080c70196))) (q (q (w 0x83e3da89cb04c6 0x83c28d80c7151d 0x5846f1420f8f6a 0x9c445a42638562) (w 0x22f445d88b3117e 0x22ec3f488be84e3 0xb9401c428d917a 0x1ed608289da8073)) (q (w 0x1b923f4c15913d1 0xb5415549cb820a 0xb5600689748557 0x25d61d284731911) (w 0x27360bd82e30555 0x2a3a4edcd0d0249 0x8c458f49e98a36 0x39600380e494ab))))) (q (q (q (q (w 0xc1a275c9ff09d5 0x3459e430789fe 0x25c6006897093ff 0x1e7a4bac3ab12e9) (w 0x8c465b479f8462 0xf0e1c883c2951f 0x145204cc32f0131 0x15454d432f827a)) (q (w 0xee118803a8a2b 0x1b22232c38d08c9 0x332c56d46c9801a 0x81e0e682069537) (w 0x26254ec63900b5 0x3145874099856e 0xe605d80389577 0x335205fc0bf07c9))) (q (q (w 0x6fc30443e58bba 0x2af61a8831d155a 0x153e1ac83550a9d 0x1aaa050c1170141) (w 0x10a4335411785f6 0x2b2619a8c9a8d57 0x154c49280010cc9 0xd744fb49258aaa)) (q (w 0xd444f2889686bb 0x27de0b082aa912f 0x55403082df1201 0x220644080609203) (w 0x32fc4408683026d 0x18209bc06105be 0xd2c4404adb9c5a 0xdb6030836d1872)))) (q (q (q (w 0x2b6e65f8adb1101 0x338c577813713ad 0x2b6a09bc06105be 0x4dc480806105be) (w 0x2a34181490193ae 0xb7c15581970c72 0x2b6e4808061026e 0x60c56d805d1425)) (q (w 0x83412d8e0b190e 0xaac0cb8639151a 0xd4409b806105be 0x139c209405d9202) (w 0x1742ef85b70f26 0x2fbc62d81f7172e 0x83412d8e0b1102 0x24041558351032e))) (q (q (w 0x2a345108437026e 0x17603082df0c72 0x39c209bc5d713ad 0x176c02e82df1446) (w 0x836030884b13ae 0x21a412dc86d1871 0xb7c31c8a8d026e 0x275c1068db71096)) (q (w 0x212c12d413780c2 0x8cc551425b80c2 0x4dc2eb8c5d04b6 0xabc046820d1b6e) (w 0x275c03082df178a 0x18416f8b4c826f 0x96e2dd85a6841b 0x20a438484e7889e)))))) (q (q (q (q (q (w 0x347410689b70e62 0x28846db88810402 0x5dc02e806105be 0x176c3b6813702fe) (w 0xe7454d420193ae 0x27843178b0b0286 0xb7c324805d0402 0x4dc0bf80610bb6)) (q (w 0x4de4eb85d713ae 0x12bc0a1cca70c91 0x18416f80cb055a 0x38ec2268e508403) (w 0x1744bb812f041b 0x4ac1008a21086e 0xc641c0836c8403 0x27cc0e5863502ee))) (q (q (w 0x18416f82ab00ba 0x177a18cc1370202 0xc6473789e11656 0x80415586490202) (w 0x18416f8a21086e 0x176098813700ba 0x17602e85db13ad 0x1e040dc85fd1401)) (q (w 0x38ec27d87ea80c3 0x4de24f8531097e 0x22a2100c6230661 0x1ba167c7df059e) (w 0x4543e3406f86b6 0xb7e3dd87bd0fa6 0xc6623e82690c15 0x1ff2198ccaf1231)))) (q (q (q (w 0x27e46e28b5303f2 0xe061178bf886db 0x23042d3c4cd0fc1 0x37140fc8b528bfb) (w 0x18d615f8c488c5f 0x23ea16fc97705bd 0x1b2c3f3484b89f6 0xd04455486d90fe)) (q (w 0x2e0a440ca031006 0x212c47649018c52 0x2d54165837c9097 0x38438087070296) (w 0x13c407484f293af 0x11141d7856481d3 0x111c4bc816b0bce 0x40c07f89b88bcf))) (q (q (w 0x12402e80529403 0x280e22788b08093 0x325c04581490c15 0x2ce420784af09de) (w 0xe2509c25d08f2 0xfac06d40a18142 0x10741c5861687d7 0x2ddc2184a219296)) (q (w 0x12c0ee832e951b 0xe0a0eec30b0612 0x34c42cc4aa38566 0x12f469580488b33) (w 0x11f41e58cbc95b7 0x29cc49c43cb84ce 0x230223ec8bd1116 0x69a027c8bb009e))))) (q (q (q (q (w 0xcac45841a78c42 0x6dc47a4a739016 0x8ee545823a95eb 0x22d2585c1b70f55) (w 0x258a587c7eb057a 0x87c2f64b15834e 0x2d645e88780962f 0x942b04b1f88d2)) (q (w 0x2cd655f8000804b 0x35e2154c2a91035 0x108c2cf4b3d8156 0x63c2b1441b8836) (w 0xa244b1459f832a 0x371434181a71996 0x230452583788513 0x229429a88a29497))) (q (q (w 0x2a86550888a9687 0x13d404c860d0e1d 0x4ac40c8ce905da 0x11640fa85ed045a) (w 0x136c59281310f9e 0x229c6d287330ede 0x237c44687f51262 0x76c3f48923109a)) (q (w 0x139408c86748133 0x125404a8999063e 0x18bc31086d113f2 0x16e417a82fb0132) (w 0x7c40a98159040a 0x6dc4bc409983f2 0xa263178288845b 0x37ea17dc57b1c19)))) (q (q (q (w 0xd2c623470f8696 0x1ff44338afc9333 0x1ff63108abd1332 0x1912433c2e51b1d) (w 0x15ec46084a11836 0x58466e867d0af2 0x22fc45e85351166 0x2af602e84df12da)) (q (w 0x17432682e51521 0x2b643c4861e969b 0x11140ed83ef05da 0xc1457b845d12ce) (w 0x17fc3068275091e 0x5941d784a10d12 0x2d342bc8cdd0ac2 0x20ac45b86391446))) (q (q (w 0x22ec45e85351386 0x2a1c4b688bf0bb2 0x175426d81b909be 0x23020edc05d086e) (w 0x1740ed84a1897a 0x17542ec88bb157a 0x2c820edc05d1166 0x31c158824716c6)) (q (w 0x13d414488c09447 0x230c35f841715b6 0x1d42dd85e50856 0x1dc41f782130b46) (w 0x6dc0b08029158e 0x2a1c4e18893117a 0x288c21b85d509be 0x175445e89c31126))))))) (q (q (q (q (q (q (w 0x2af602e8437041e 0x38c563c1291009 0x2c8406e8bd9116a 0x110422d8b1d048e) (w 0x22f43b68abd08ba 0x22e42ea85d91386 0x10dc1078893115e 0x1744dc81db00ba)) (q (w 0x11761478ac083b7 0xa3c3b881611445 0x22f4449805d036e 0x26e421b89c300ba) (w 0x26e245cc5d500ba 0x1740ed88b91396 0x288e1228b589387 0x22d437280dd01de))) (q (q (w 0x10dc10788bf1166 0x22e44dc89c300ba 0xffa0edc05d03b6 0x152c20f81e90e26) (w 0x7be52e81ee87ff 0x33540f78b270dc5 0x24d41a08814883f 0x11140178a1a8e27)) (q (w 0xe8c1f483c49173 0x27342c843c5800a 0xf162ea83c50b1e 0x24344918d1111fd) (w 0xf121f4c54d0a8e 0x242a1e2c9cb0bb2 0x163e3e2880d139e 0x2d6c48c8407101d)))) (q (q (q (w 0x1741478bc8880f 0xacc002800703b6 0x18426d459187ca 0x6c4605866680c3) (w 0x3bc306846f0b1e 0x9dc2fd85ff0dca 0x1b8c29a859f064a 0x232447e8905132e)) (q (w 0x76c00c87c51206 0x25b466a8005000e 0x6e41f484df150e 0x272c2ec85dd09b6) (w 0x22e200cc437041e 0xc94334868b0896 0x112e37280ef0dc6 0x1c9432a86471281))) (q (q (w 0xfbc45c84470bda 0x37437184070e26 0x183422586e501de 0x16441e2801900c2) (w 0x1c0ed8b7719aa 0x1dbc26e872d000a 0x272c2ec85dd1b4a 0x12e200cc437041e)) (q (w 0x24f456a833d0b7a 0x1b9407788190c9a 0x237c4988907126e 0x16441e28019109a) (w 0x1400381db19aa 0x36943b78dcf0df2 0x177426d81b907d2 0x272c21b820f0bb2))))) (q (q (q (q (w 0x641238b728033 0x2f2200cc5d50b22 0x4b4656433d96ee 0x2d3c35543c58032) (w 0x116c222841f082e 0xc3432483590c56 0x1c0ed800b0baa 0x272c59f8019000a)) (q (w 0xaac01680291a62 0x661e289cd168a 0x76c014cc1f19a9 0x641598005000e) (w 0x332c1e240198bb2 0xe200cc5dd0032 0x2c1d685250236 0x34ec5e7864c8073))) (q (q (w 0x7f4093836a8237 0x140ec805d0486 0x10ac214812d0032 0x346c08d88b90baa) (w 0x19241438a311432 0x219c0bd80bb055a 0x7f617285dd0032 0x105c050803909dd)) (q (w 0x46c45c81fd075a 0xa1c51889e10c46 0xab450c8649194e 0x219c0c1817b0baa) (w 0x1c00580bb05ca 0xe62ee8019000a 0x36943b784bf0ffd 0x19242bc82871462)))) (q (q (q (w 0x1400381db0c9a 0x175466a80190092 0x17642ee8b450072 0xe415980288073) (w 0x1774002800703b6 0x5ec17180648053 0xa6002800b0052 0x307a01cc00719b1)) (q (w 0x50c15640658566 0xa601480cd15a2 0x1940148aa50031 0x76a014c5dd19aa) (w 0x140038029154a 0x2860668ad08053 0x36ac049808f13bd 0x102a05dc2651612))) (q (q (w 0x15b208dc08f0116 0x50e0da86bf0bca 0x8220fec21f17f1 0x82616482cd0c7e) (w 0x196c2f682771665 0x17416188008487 0x90c40285c50587 0x14bc6c6820917d2)) (q (w 0x1dbc3c687990992 0x201c3fd88111b4a 0x2012121c5010c1e 0x200c44083350586) (w 0xb0e32887fb1022 0x291c14d807b08e1 0xbb402e82731002 0x1d545bf81e3100a)))))) (q (q (q (q (q (w 0x1dfc6068537178e 0x160c6e7826b0daa 0x36943c686411a4e 0x361441c87450e3a) (w 0x12f4264852f1b1a 0x282c28085050486 0x194440387fb1022 0x18420f1c81b0c1e)) (q (w 0x349c2c1827904e6 0x90e2e2860f0c82 0x9dc16182ff0689 0x1c0437582430412) (w 0x1dfc2e285c30e0e 0x1b9c2e7876f0f32 0x1fec4088da504d6 0x1e34307896f100e))) (q (q (w 0x206c26284c91b4a 0x30c38641e383c6 0x8bc45e42098192 0x11d43cf42438f9a) (w 0x1c544a54279874a 0x3b409242c38e66 0x30c081814881db 0x11e43bc8b070192)) (q (w 0xd1611787d2861b 0x12aa1b5c9af01e5 0x14c2100c3ad0402 0x1e2438843c18782) (w 0x194c5aa85f3078b 0x2a1c2dd836f0b42 0x2f1c6e7868d09be 0x2d541e243e9865a)))) (q (q (q (w 0x17cc5d385ea878b 0xdbc2d0865307d2 0x1a3426f8a87143a 0xcb45e384931b9e) (w 0xfa62dd856d0842 0x10841f483df1721 0x263c3aa85eb0576 0x373c37c84df143a)) (q (w 0x15b41968bc70926 0xf8438343df8b76 0x2f1c249892711c6 0x22a42dd856d065a) (w 0x1ad429a86fe87d3 0x137c54383e90732 0x16ec1e28b550ada 0x8ac42882251152))) (q (q (w 0xd1c6814399924e 0x2d5466a83990ce2 0x238c42883df043e 0xcb45e38493124e) (w 0x22a449c85bb0ada 0xd1c15a8c48868f 0xd1e4548dcf0df2 0x3f41ccc08d0249)) (q (w 0xa04098865e87bf 0xf7c02e8c0f04da 0xfa60b5893087bf 0x7d4203c1310f9d) (w 0x24fa20fc4dd134a 0x13f4284891503ce 0x10ae095881883cf 0x79e1ef841f03ce))))) (q (q (q (q (w 0xf7e43884370ed5 0x107e1ef85d511ed 0x8842ec83e90eb1 0x23dc20f805d111a) (w 0x101c43881e707be 0x1fd411e887083cf 0x378a11ec1e7117e 0xca40ef88a713ee)) (q (w 0x26ec3778a9513ae 0x137c6d282b3058e 0x213410f8c1f0dc6 0x22fc438892311be) (w 0x24f426584c703ce 0x22343fa8cbb099a 0x112450a423d847a 0x2f22163c4dd134a))) (q (q (w 0x206210cc2190596 0x4b411e43df824e 0x22fc1a083de87d3 0x1f3a11ec23d03ce) (w 0x22fc43883e91842 0x8f611e83df83ce 0xc9411e8a99127d 0x1dbc58b84f507be)) (q (w 0x1f3c22c8da50d7e 0x21c40f388bf07d2 0x25ea11ec5d703cf 0x26433543df8846) (w 0x1f3c22c86bf09ea 0x1e8c65f82f10262 0xc94692805d08a6 0x26611e855703ce)))) (q (q (q (w 0xfa611781290f9d 0x32ec48344079792 0x112e58680c9083f 0x107a237c5dd03cd) (w 0x2c3422587050186 0xc8c269805a883f 0x3400285db182a 0x79c20f81cb0202)) (q (w 0x112e64e8430883f 0x11c6382808b1675 0x1eaa23ac44f0899 0x10aa25cc8bf065a) (w 0x10ae25c87ab066e 0x91c05182970265 0x33ec2f741338566 0x10ac04c893e852f))) (q (q (w 0xaf420340999262 0x281c24482ff140e 0x26617f8099117e 0x4cc12b822b1791) (w 0x17445f892300f2 0xfa445f4133911a 0x241a1f4c88d00ba 0x95c0658081072e)) (q (w 0x2f2415982cb055a 0x49c3fa813307d2 0x9ac1948a070e42 0x264446805d117e) (w 0xbfc47b892304e6 0x1eac498846f048e 0x2f4c5f840818a32 0x176c2ee8b5d11ee))))))))) (q (q (q (q (q (q (q (q (w 0x241c49e84d103ce 0x49c3fa8cbb099a 0x24fc40c823d126e 0x137c38c84fb09fa) (w 0xc466040998d7e 0x40c45387050102 0x13c406e81e7175a 0xebc4a683ef188a)) (q (w 0x1afc27a84df0e32 0x2ca2040c099122a 0x16f428e86b50ab2 0x25c12780828267) (w 0x11c4021867301be 0x143406580c9111a 0xf641dd80e11072 0x123449188df109a))) (q (q (w 0x241c47b89150ca2 0x10e20f88a70146 0x13c4064810308e1 0x1184021894d07de) (w 0x241c04084b30956 0x4cc31c84f51b9e 0x176c49885dd11ee 0x24dc0f38099122a)) (q (w 0x137c38c8a870d7e 0x2da2021cda50ede 0x23dc021849f18be 0x176c2ee893116ba) (w 0x13d426f871903ce 0x10e04c89150d7e 0x2532040c5971711 0x33ec594808117ee)))) (q (q (q (w 0x1dbc135874d1262 0x241c26f87191b4a 0x24f426687f5097a 0x10c49b81e70bb6) (w 0x2062ee88f68087 0x3742021c1e70086 0x2d545bf8bc704f6 0xe9c24b88d88107)) (q (w 0x79c470864515c6 0x15e404c891509ea 0x10c49f86710d7e 0x13342444097926e) (w 0x113440c8097127a 0x10e11e8043127e 0x1dbc0f385db052d 0x25e02182131b4a))) (q (q (w 0x1e8c2f782e914f1 0x1dbc0f38233046e 0x25c02182131b4a 0x19342bc85ee8133) (w 0x22fc5e482b30426 0x10c10980970132 0x202021cda50ede 0x10e02181e7089e)) (q (w 0x176c157817f1539 0x1744e086c68103 0x26602e885c812f 0x1dc206fc0e31009) (w 0x137c4b68cdd0bc6 0x79e02e879a8267 0x2ada11ec06d087d 0x34a4000424f8a6a))))) (q (q (q (q (w 0x20e212bc5dd0eee 0x10a139c4f709f2 0x327c02142978d0e 0x1b745cc87808597) (w 0x1ccc169439784a2 0x34d451342d38ede 0x289c3108cac8777 0x175c1c2865105ce)) (q (w 0x6fc36842e786a2 0x180455643e99b8a 0xfa40384407837e 0x1ddc17381c315da) (w 0x1c61a8838500ba 0x225c4cc862908c5 0xd4403882370466 0xd442eb8a2680e3))) (q (q (w 0x8cc105846a8467 0xeea119c237112e 0xe1409a8b65039a 0x1c41a8805d0466) (w 0x4d40e187e8826b 0x296a038c05d00e2 0x279c52c8007002a 0xd440f58385038e)) (q (w 0x1faa09ac05d0fd2 0x41458f81cd897e 0x18340298043026a 0xbc44cd8b9709ea) (w 0xe140ac81f10c62 0xd4402e87e903d6 0x7ac3108cde826b 0x7ae1a8805d1336)))) (q (q (q (w 0x2bbc0fb8a9f1959 0x7de1a88135025e 0x5242b885730065 0x1b3408081231042) (w 0x46464381530262 0x1b4463b876d15da 0x7dc17c8dc50c42 0x7ac576831b080e)) (q (w 0x5640a98135025e 0x1ff2019c35100ba 0x2a7c51386870b56 0xd444f2805d0c42) (w 0x21404e41198066 0xba414840858936 0x67c0d1864e813b 0x27409ac89715fa))) (q (q (w 0xd44095831d010a 0x2bbc0988e6c810b 0x21409a81550502 0x3452d40859ac6) (w 0x322c18b8398813b 0x17541e88144826b 0x147c41085d3073e 0x2c6424880fd0246)) (q (w 0x68409a831d014a 0x225c62b8afd032e 0x4ac042862d0932 0xcc038835100ba) (w 0x16a405240858232 0x315c5cb80710066 0x46402e808518aa 0xc5c4ed403386a2)))))) (q (q (q (q (q (w 0x315462b80331916 0x17408c8085155a 0x29d43f8403386a2 0x32b2038c7f70f5e) (w 0xa7a019c12f0066 0x15546f2408594c6 0x2160b580848233 0x29209ac60b0085)) (q (w 0x4fc184419786a2 0x14cc2fb8134827f 0x18a470e41a188c2 0x7de4cf804283d7) (w 0x2302119c00116a5 0x4b409787d10982 0x8dc6d842918f6e 0x1b5404f829f06c2))) (q (q (w 0xa4405c8dcf094e 0xc8c1238aeb111e 0x27cc051831f064a 0x21a45548360846f) (w 0x5e422542919252 0x2ad410841799182 0x5e468041f383e6 0x8dc4c5829103e6)) (q (w 0xc8c5d7831f064a 0x1b94607417991ca 0x7ce18f800702f2 0x8de0f988e514b5) (w 0x8dc0f986790ef9 0x21d20bcc32302f2 0x10a0f9c415012a 0x15ac6fe40b38166)))) (q (q (q (w 0x94415a81dc846f 0x1a46ad41918322 0x31bc32641dd8d3a 0xb9e23c80428523) (w 0x10a137c5f104dd 0x984021425f84be 0xba6314804284c3 0x10a178c6070085)) (q (w 0x182402142f98c0a 0xe1629e804286c3 0x10a1ddc5f10c65 0x17c42a143d19316) (w 0x9b62f8826c87d3 0x10a203c5f10909 0x189c021441f8c42 0x112e23b80428857))) (q (q (w 0x121a231c5f10905 0x11fc021446b8be2 0x11c6300804288df 0x10a132c2650085) (w 0x9a402144778c46 0x99e133804284d3 0x2a5a23ccabf0085 0x17c4571447f8be2)) (q (w 0x121658180428907 0x10a243cb2b0085 0x2b9c021448996a6 0x126e2f88bf08933) (w 0x10a25ccb950085 0x2c7402145059602 0x147e60880428a33 0x2f229bc9430085))))) (q (q (q (q (w 0xda402140bd8be2 0x14f62f887a486d3 0x10a2a1cca90085 0x17c461d45599942) (w 0x160e33b80428adb 0x2a222c7c5f11535 0x17c43be45918be2 0x170e2f889548b3f)) (q (w 0x10a2e2c5f113c1 0x27e402145cf98ca 0x17ce51b80428bcb 0x10a2fbccd70085) (w 0x34ac02141c5838a 0x181669480428c03 0x10a303c5f11a25 0x2c8c02146099a62))) (q (q (w 0x184662d80428c17 0x10a310cc2f0085 0x17c46734623953e 0x18a660080428c4f) (w 0x10a316c5f10c61 0x31d402146319abe 0x193e6a580428c67 0x10a32acd730085)) (q (w 0x1de4021465f9886 0x1a1e57280428cef 0x16da345cd4f0085 0x371402145b78be2) (w 0x1a0e34180428d57 0x10a35dc6bb0085 0x1e5402146e79b56 0x1bfe5d880428dd7)))) (q (q (q (w 0x3972382c5f119d9 0x17c41a447118be2 0x3d607a80428693 0x3aa38ac5f1108d) (w 0x17c44e440eb8be2 0x600080428eb3 0x10a3b5cbb50085 0x146c021425d84ba)) (q (w 0x1de66f780428a37 0x10a3beca350085 0x1f94021479594d6 0x1e962f88bdc8f47) (w 0x2e6a3d5caeb0085 0x17c462b47c58be2 0x3e607c80428f9f 0x10a368c6d10085))) (q (q (w 0x27ec021415f82be 0x14562f885148fcb 0x81a3f4c5f11a3d 0x17c436442078be2) (w 0x83e10780428d93 0x1f6a138c5f104e1 0x17c443047db8be2 0xa362f8828c8feb)) (q (w 0x10a3fdca090085 0x27a402147fd93be 0x20662f88c149023 0x1502423c9e30085) (w 0x213c02145418be2 0x3a62f880e8909b 0x8ea317c62f0085 0x1bc021423b8be2))))))) (q (q (q (q (q (q (w 0x213e4b1804280df 0x10a42ecb150085 0x2cd402148619426 0xd761ae804290cf) (w 0x10a438c9010085 0x69c021436d86da 0xf2e1e58042834f 0x10a18cc3190085)) (q (w 0x1c3c02145998b32 0x80610080428e1f 0xe2030c5f100c1 0xa2402140398be2) (w 0x29e2f880a68513 0x10a13cc2790085 0x2ec021430d861a 0x95e12b80428177))) (q (q (w 0x10a0f5c1eb0085 0x189402142338466 0x10e16b80428be3 0x25e216bcbfb0f79) (w 0x1d5c0a5858503c2 0x17bc21283e10e02 0x214450e89bb162e 0x109610f892711c6)) (q (w 0x36c0cd812d0079 0xa840468087000e 0xf404383ea807b 0xb94716864d04de) (w 0x140188a54807b 0x10fc11787c68337 0x3744506856b0543 0x1c6c39680d11792)))) (q (q (q (w 0x29c435f43eb89ba 0x2cb408286190b0b 0x225a312c5dd12ee 0x279469288691a6e) (w 0xc123abc3511b6a 0x4e44c08b5d1572 0x41430c80070eae 0x18940cd85db165a)) (q (w 0x10fc51d46259672 0x2bbc1598e271c22 0x18342a082e910d2 0x1c6c538879b13a6) (w 0x369426e86bf0f1a 0x12bc1d783c90076 0x1c02e812f0966 0x175c2ed80c90c32))) (q (q (w 0x17744bb8b2d020a 0xa845e4403b8c4a 0xac06d82b31c22 0x25dc30681a90966) (w 0x137438d8da50f1a 0xe9c20385f28543 0x175c3348bbd0626 0x380469388f885d3)) (q (w 0x12cc1d782a111e6 0x118406882e90c1a 0x177406e800b000e 0x13743968da50f1a) (w 0x29c427a85d70bb6 0x17744bb86bf1672 0xba41d783ea8543 0x170c2a084610966))))) (q (q (q (q (w 0xabc24c8be10566 0x189401d81390542 0x1864005800712ee 0x175c2ee80c901ba) (w 0xee0cd8b2d020a 0x294c140831712bd 0x216410842a1855e 0x12bc203868685d3)) (q (w 0x1c4f28a2b0012 0xc4c53889648627 0xc4c01a81aa8627 0xba410581c3062a) (w 0xa8417b809f0bfa 0x176c3bb8619078e 0x2cb408285d70bba 0xec098812d0336))) (q (q (w 0x150459c40358192 0x6ae0038a270bca 0x29bc257846110c5 0x6ac2ee8a710d7e) (w 0x1ddc06e81c3062a 0x2a1400441ab8bae 0xc6c11c82350e92 0x41430c81ab0422)) (q (w 0x29340cd85db165a 0xec09680350262 0xfe432341ab8192 0x8d43a481190012) (w 0x6ac18b82110472 0x66c2ed8b2d149a 0x32401d8131025a 0x2f244b34119806a)))) (q (q (q (w 0xc5c1088213046a 0x294c4e682b305b2 0x4c401a8119055e 0x324596819b0076) (w 0xee1dd8674806b 0x72c103823107a1 0x2fbc1a889e513ce 0x196418f4119806a)) (q (w 0x167c0f9419b8b9e 0x175c02e8a4f0b22 0x4c44bb812b0b0a 0x149452b41ab8232) (w 0x11e417381470812 0x161401a87b5154e 0x4ac13c876d0632 0x4c44bb81ab0bb6))) (q (q (w 0x4662ee81190bae 0xea0d5c4ff0509 0x5145a383a11a4a 0x1d0c02e87cf0386) (w 0x48c4fa403b86a2 0x26dc01d815103e7 0x27c436280dd0356 0x175c398810501de)) (q (w 0xd408085dd106a 0x46201dc11901fa 0x13fc13f41ab83e6 0x358417889b70c1a) (w 0xec0d58659028e 0x52439885dd106a 0x3f408086c513e2 0xd42eb811901ba)))))) (q (q (q (q (q (w 0x118454583668077 0x20d41fb80dd026a 0x17742eb873113e2 0x40401a81470292) (w 0x374c62c411981fa 0x270407580cb093a 0xc9408c81050bba 0xd407e81010076)) (q (w 0x19640a3831b0bb6 0x466080803501fa 0xc942578dd30939 0x4641ca89c10636) (w 0x3f40808a5118b2 0x129a0d5c03b006a 0x7ce051849d057a 0x31640d58247095e))) (q (q (w 0x27045288119072a 0x40401a80fd0076 0x1cb454383528357 0xaf426e84df094e) (w 0x27d409a80a3093a 0x3740d581ad062e 0x1cc44f888351382 0xe540a485dd0bae)) (q (w 0x4045288c590232 0x46601d803501fa 0x1a5c29a85db0e05 0x4641fb8819035a) (w 0xd42ee88350526 0x20f452788188357 0xa4c08c80350356 0x81e17384148357)))) (q (q (q (w 0x91c0a381f313e9 0x4d41ca814483e7 0x4640d581f30646 0xd40a4803b1372) (w 0x6ac2eb87308357 0x6ae08c8a61006a 0x20920f9c0c30165 0xd40d58a6114a2)) (q (w 0x198412b41ab8232 0xb9c52b811f0312 0x1b1c2cf803b006a 0x6ac0e5831f0646) (w 0x10c45c6420b8232 0x68e10981a30c9a 0xa7c43c84c10f71 0x8440b0826b1356))) (q (q (w 0xea40078a330346 0xd5c02c85dd0822 0xec0c48129023a 0x2ebc4f980b90146) (w 0xc9419182470416 0x1b1c2eb81cb063e 0xd601a81190356 0x1a0c04f8dd11719)) (q (w 0x1774492800f1466 0x167c05c80a30076 0xc8c123820b175e 0xd6436389f3064a) (w 0x6ac0e5831f006a 0x114435f40358232 0x35c5e441199162 0x47627a8af081af))))) (q (q (q (q (w 0x68e26f85351b31 0x22f445883071009 0x229433e88a28357 0x5cc13e87808417) (w 0x5ce6e7868d049a 0x3372108cd051035 0x27442f542318af6 0x4b43e342358bda)) (q (w 0x228c70688768473 0x9441464257914a 0x383443c427990f2 0x9fe3c28dc084fb) (w 0x9f645d827d1179 0x2d62142c2511641 0xc94218428d81c6 0xba66e383768543))) (q (q (w 0x137a17bc1951bc1 0x8b4499430792da 0xc1c2b143139152 0x846108891686a7) (w 0x1afc25e858b1035 0x37e06f88b486af 0xdde37b89a50a61 0xa7403c827504b1)) (q (w 0xec01942598532 0xa6c01082988077 0x9d62ea80008043 0x150c165808d0ced) (w 0x113c1618530811b 0x14dc1b483af10fe 0x2c1c1d684f507de 0x21f424284ef08f2)))) (q (q (q (w 0xa6e443876d05ce 0xb0e04682e714ad 0x1df44128d2d0535 0x9a41738b070c02) (w 0xa6e443808d0596 0xa6a1b4c1050119 0xa6e16183690a0a 0x15430080ff1049)) (q (w 0xb0e173825d09de 0x46c1b4c1031049 0xb9c5b5876d0816 0x46e33b86010536) (w 0x16bc433808b06d1 0x19dc08d85710eda 0xa6c16186010a6e 0x200c23a88988117))) (q (q (w 0x13f4146411b9156 0xa363ea87eb0fbe 0x37a214dc1010b3d 0x26bc29842c38652) (w 0x87610e886e86d3 0x13721ddc2bf06f1 0x4bc3db43c7980a 0x38ea1fcc9f307d7)) (q (w 0x1f12204ce4d12de 0x2c3c14e440b8d9e 0x1e5c3fc44119106 0x40c41444859122) (w 0x2b0c46144c181fe 0x369c55744ff9102 0x16be2dd81a28a87 0x3742174c2b305d1)))))))) (q (q (q (q (q (q (q (w 0x376c5db45c38566 0x259a2f9c15d108e 0x56c0ae81570862 0xe606680388c33) (w 0x186666a821f0c31 0x56c0ae815712ce 0x23c2312c9e5064a 0x13d431285dd0e5e)) (q (w 0x2c946c6462593a6 0x20fc2a285bb0106 0x55c4b3822b11a2 0x2482323c15b02ba) (w 0x312c66a86470bae 0x22844b3814311ba 0x56c0ab862510ae 0x3694377876f02ba))) (q (q (w 0x5740ad81571ada 0x215c19686190bb6 0x5740ab89670c4a 0x180a30cc8a102b6) (w 0xd430c460389f6 0x2f545528a9c8c33 0x23c432585d91252 0xacc2a885550a56)) (q (w 0x5740ab8967183e 0x33546d2873302b6 0x115c17b45518c32 0x151432b8b170bd6) (w 0x1b8c10f88d1107e 0x5740ab8967183e 0x33546d2876f02b6 0x24b217bc5510c32)))) (q (q (q (w 0x154427a82f70cde 0x186466a86e3064a 0x55c4b385530aaa 0x48217bc15b02ba) (w 0x49c02b805f0112 0x1b340948a57175a 0xeac1d4815b02ba 0x8bc2f6405f81f6)) (q (w 0x332c21c408988b2 0xbdc0ad815702ba 0x24843698cd481f7 0x17cc12885d50bba) (w 0x228407d805d110e 0xbdc20c88f085ef 0x274c6d283250e66 0x56c07d889713ca))) (q (q (w 0x96217bc15702ba 0x5ac31e8ad3042e 0x25bc2dd8bb3132a 0x17542ee892119aa) (w 0x23c4665892908be 0x221c41f85450a56 0x55c17b885700ba 0x3ec17f815d02b6)) (q (w 0x36943cc876f0e66 0x13ec12ccdcf0daa 0x56c0ab82f710ae 0xd3c02f42ff82ba) (w 0x96427a85091026 0x215c07d82ff121e 0x5740ad815705ee 0x14d46bd83e480bf))))) (q (q (q (q (w 0x137c54385f308be 0x17c17b88a110ae 0x57407d805d02b6 0x2b246d7425982ae) (w 0x181c31d89930b02 0x234441f85451252 0x2ca440481930f32 0x36943b7825911e2)) (q (w 0x17402f85f31142 0xbdc42b85bb01f6 0x332c0ae815b02ae 0x64c2ea89208327) (w 0x18fc5dc8b2884b3 0x221c468883f0572 0x5740ad8857098a 0x1dbc3c68be902ae))) (q (q (w 0x17cc17b86071b4a 0x113c07d805d00be 0x24a4264825911e2 0x174c48e41579996) (w 0x36943c681571a4e 0x248466589290c0e 0x17402f85f30326 0x11aa02fc2f701f6)) (q (w 0x3ee21b820f0eb2 0x17920abc36b0a61 0x16c3b686830546 0x57622d844482b7) (w 0x5720c9cc1f1125 0x564136415d80be 0x96640c88d303aa 0x224a15ccc411281)))) (q (q (q (w 0x2f7a17bc4ff1102 0x16ec28484bd0f32 0x1efc3e487d31b4a 0x11643e6845508b2) (w 0x334429842ff973a 0x9ac1288afa869f 0x1cc438188290a6a 0x1f8426188c086d7)) (q (w 0x12407d86f28753 0x230a07dc0cb011e 0x201445e889304b6 0x111c41d83e684b7) (w 0x125c182805a8757 0x17641d58481074a 0xeae06580c7011e 0x3ee1d5883701f5))) (q (q (w 0xeae1d284970609 0x102222fc08f0902 0xf540ad86450c1a 0xf9c074844509ea) (w 0x16c22f840d0206 0x32c06380b70bb2 0x3ee07d85d5011e 0x3ec0ed806518b9)) (q (w 0x23c1ca85dd19aa 0x334207dc0cb018e 0xf56538815b8252 0xf9e23080a3078d) (w 0x207a204c4e313d9 0x20943818cd502d6 0x20b42ec849d0bba 0x32407d808f0146)))))) (q (q (q (q (q (w 0x23c3ed86828987 0x138c24288c289c7 0x1044159809f1622 0x104623080a3053a) (w 0x10440b586910fe1 0x27c27188908823 0x220c60f8b110566 0x26ac230841110f2)) (q (w 0xf946d286ef04d6 0x149a208c5d901f6 0x1042242cac10a46 0x10461f784c3081a) (w 0x230c3fc816b0f05 0x22f2261c891126a 0x1d5444587f30d96 0x12fc3ff87e089c7))) (q (q (w 0xfb42bc8da50ede 0xe5423183ad0512 0x32b41d5805f00a6 0x10242ee844119aa) (w 0x23c0678027005e 0xeae07d84110bb2 0x100e1d384030901 0x104420185d50755)) (q (w 0xc1465643ab811e 0x10461d284970bb2 0x8842bc82ff17e5 0x33544a3828907da) (w 0xf5c65685dd0882 0x4c42088463075a 0xbc01385d50256 0x14c06784090806)))) (q (q (q (w 0xeac07d808f072a 0x234c1b5402780be 0x176454985dd104a 0xe54173840d09d2) (w 0x32407d808f08c2 0xa242668e18805f 0x10a458889b70cd6 0x53420b8ac5084e)) (q (w 0x23c2308395093a 0xbfe01780c907de 0x1c2108c2111151 0x2462038c211099a) (w 0x29c4079891312de 0xc8c30680710512 0x1374396876d05e2 0x3ca038cda50ede))) (q (q (w 0xa7c514816b05b6 0x13743968071048e 0x7d2038c26b1356 0x1ee4441880109fa) (w 0x33544d280710423 0x20842ec85dd09ba 0x15c1d681310256 0x28c17f8055080a)) (q (w 0xfbc07d8461072a 0x9c01784a90936 0x28ea02ac05f0756 0x2ef41828a7101e6) (w 0x4ac2ec84dd0e5a 0xe941d38497092a 0xfbc230802f00aa 0x9e2ea80270756))))) (q (q (q (q (w 0x29c4297868306ad 0x3cc3248916805f 0x137439684bd005e 0x49c06c805307de) (w 0x125c23580fb08c2 0x23c01380b90902 0x26e410e8016805f 0x21d4414812f025a)) (q (w 0x325c2ee8cd5028a 0x2d4017840d072a 0x1c2202ac027011e 0xbc2068055024e) (w 0x9e0478027016a 0x1114017c4470d7d 0x15627a80270952 0x14c1e386b30d7d))) (q (q (w 0x3ec23080a300aa 0x15601384f109ea 0xbc421c841f136d 0x1cc4142844d0596) (w 0x1c240a7814d02a2 0xe5464b88250982 0x335407880dd011e 0x111c08281030bba)) (q (w 0x17642ea876d088a 0x1c607d8055004e 0x111c65682890419 0x11fc1d2830481e7) (w 0x2d465680f308c6 0x11142ec80710192 0x3c42728027011e 0xf1c029405580aa)))) (q (q (q (w 0x28c02a83af0952 0xf9a02ac0fb08c2 0x3ec2548053075e 0xa3c27184c280e3) (w 0x29c409481270256 0xb12079ccd50d7e 0x116a0a7c131025e 0xa74123869d0a32)) (q (w 0x1db4110814f094e 0x17c13589ab0baa 0x384c5348b0a829f 0xc941b187250c7e) (w 0x19ac5cb83130c1a 0x2fcc2dc8cfd0cca 0x111c2ea814f0bda 0x36943b7826b0f22))) (q (q (w 0x1b8a0a7cdcf0d86 0x17b402785b915e2 0x25240948244809f 0x33540a7804f043e) (w 0x1afc27a8da50ede 0x13d41448113088e 0x111c07983950d7e 0x17742ec85d5088a)) (q (w 0x3ec02a802700e2 0x28c079404f8146 0x2ef407d85d90bba 0x12541d385410baa) (w 0x23c02a804f080e 0x9e0138071138a 0x19f2027c4590909 0x2094381873102d6))))))) (q (q (q (w 0x190430782b880ab 0x3ce0ee877080e3 0x276207dc05f0759 0x17c009411380be) (w 0x3e02f800e8027 0x2f02004c05f0011 0x17c5df414f80be 0x77602f8be482a3)) (q (w 0xb210ec05f1a31 0x17c5a3402d80be 0xb6e02f8510858b 0x1df217fc05f0785) (w 0x17c175436380be 0xc0e02f830285d7 0x346a1d5c05f08b5 0x17c42743ad80be))) (q (q (w 0xf9e02f885c8787 0x8021b6c05f06d9 0x124c6c4405f80be 0x2f1c2a18dd10862) (w 0xfb627a82888403 0x56416c802d0555 0x33540db8696805b 0xb6644a838f0716)) (w 0x100e5b580271cc1 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,30226503095060458000105501),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,963884132261617799),(16,767611684168065468537604784168),(18,59485062437019639940397353020015870024),(19,14161666199),(20,136903090692231),(22,1121499123834855559),(23,1712220),(25,139102583791803),(26,14429937839),(28,7932937721842857205875),(29,139101174456495),(30,5132066180085239663282941448077427),(31,128103306305670),(32,6369300608055669179713394143805487),(33,824258247879999602),(36,14362820694),(39,563008783400697873),(41,14362787926),(42,4746653354684074017435684610555951),(45,136354878382214),(46,1581239),(47,616563962963247941515067539570),(48,70730646931578211273465906),(49,1657393389530259473),(50,12415672367),(54,335),(55,76471716269595242729095282),(56,931007081019790585770514645048),(57,486447589735653418),(59,1116995522328051832),(62,626456299680560257235109888134),(64,828762948495392889),(65,1012672735015357649503190843426),(66,11437674936671077285935),(68,202317387800593),(69,986406528108871734),(70,8338914727845095194738),(75,968376736503873600),(76,127005874454574),(77,1558296054712582170),(78,873796744336531590),(79,1116998272919207993),(80,968389382498607239),(82,8633923006042299809964),(83,950359589014364275),(88,1558296054712647706),(89,118207567519858),(93,8338910223695779127410),(94,8117553798412569755763),(95,1121522765482352793),(104,856725237389638869256136818714),(105,963883579619328047),(107,1116992773347090480),(111,8043645193032022056987),(112,297135835747199956538173702168),(114,8486344547653704138899),(115,122407096840672632358789126),(116,8080637785666051260531),(117,569518312461471699435135221875),(118,10537320587),(121,69520835506133846121111594),(122,1017933924591100018),(123,1022419930287661190),(124,76473745587107379573063794),(125,116561924391106),(131,8634062628076712738963),(133,14429904923),(136,103916131229862),(137,1139532216458084546),(138,4612095889978306289712),(139,74960522101592658541912216),(140,927847082529128465),(141,1135020368278552634),(142,139104059367485),(153,34760639186070445586989094),(154,124258908258418),(155,12987642854854590390352),(159,427411269541433626037819477481425268195334),(161,68725651284027),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110310195234),(166,873791246241448070),(167,76473745632143924931395778),(168,76473745623137275432468674),(171,414381199000731722),(173,1135026963401646096),(174,7822351843439679127697),(175,16376160370),(184,193522435842127),(185,4243233067197262110767),(186,411078048925822023393198867443441444667426),(188,9150427329908933083256),(192,1040432131183337622),(194,819750800968704134),(195,1035923583082487942),(196,5111642646223766930734879345967238),(197,11807033199947460124720),(200,427413762655321143917864083924467887513646),(201,864793386929291311),(203,76473192036149335736828076),(205,58639839069350577686233202),(208,97863179329587),(209,517973337956999210),(211,139104932405362),(212,134700644655253),(213,4746593936584871744530098501935146),(216,2170465435547780508135207559380998),(218,68723839295536),(220,3416435),(221,13355924648406880313355),(222,500916249595990120877827675837286534676546),(223,121510397894811),(224,10994736881380184383498),(226,3894675784061386728966843488157760),(230,119856968712279),(232,837765199746654346),(233,109411771653779054783848495),(234,1053937981860438154),(235,1053944578930204810),(236,1053944579064422538),(237,7896138809285666750528),(238,1139532215182966941),(241,1116978477884399644),(242,14020088505352482938909),(243,76473708774692820130160792),(245,1139539361538678898),(247,70729835076710823032340616),(249,14429610098),(250,23623073809),(251,1139547609016713330),(253,100615649837142),(254,66525822722095),(256,309521281802273096545872609314),(257,8389353552),(258,15906685155),(259,70730241089747271422132338),(260,1117010915222438008),(261,70730646787462470421659686),(262,1135024764311765072),(263,102816619053134),(264,12987489712676319395894),(266,8523269561548874596490),(268,35737282355225),(270,842273747646120104),(278,91277847448039477437923375),(280,13208413755560050876454),(281,76473745632143375913828466),(282,7464223872398003729398358012690466),(283,940910600817528784348730998849),(284,119857035821072),(285,579421832443650278667359617050),(286,481935193277063238),(289,1053947875585507377),(290,981890282352779328),(292,856730678146176996341057290266),(295,109412398879115155631464527),(299,7261682063565781206096727329161263),(300,579412462383023506404341268595),(301,76170960576741527582801984),(302,990912328974811250),(303,100617462112370),(304,102816485367922),(305,91280651690958681792700458),(306,102816619585650),(307,100617327632498),(308,102816350888050),(309,420),(310,819754100241612915),(311,837768498751094899),(312,7505070978810781986962331767668786),(313,14315123812294747291714),(314,1058467423098429554),(316,579425458704555253046377447483),(318,7261682063566002567025611843829807),(319,990463861641951598581708652594),(322,4243233054552609906714),(324,139104932823154),(326,65893320060437822446428184),(327,105562780344367),(328,13208990254245236752422),(331,9335174026812032729202),(333,842273197621600371),(336,12684107824),(340,136347495137296),(341,1121499123901980838),(348,138555109851260),(353,276878198151856822737083150989925393887339331652485154),(354,98967590625448),(355,15052993574142812373017),(357,1017933926738837618),(359,9150422813657874776121),(361,15201256633557817098257),(362,76473192153242926384005267),(363,9150449851753615007760),(364,102266259202115),(365,986399382491603098),(366,481935193209790493),(367,623987673857924007600215949328),(371,120410953375858),(372,101709188137008),(373,1121498023584948377),(374,15089887040847405711394),(375,1558295503815794717),(376,134155586650226),(377,7018293144695921571928420030791706),(379,1135012671697158205),(380,134155586912370),(381,108203325485547936780050479),(383,76472638732920062094139546),(385,1139513522344231051),(386,136905574105288),(387,359),(390,1022437526366429298),(393,6125901788082387373775800200724527),(396,1017931725836279922),(407,262473513392659557448776220682),(408,9298212975317508284491),(409,66524816007216),(412,1837523629387644994),(414,95667175825464),(417,3948067152569081397327),(418,1134986279256596529),(419,74962034730071763123183671),(420,70730646814484068185931814),(423,12987642854854053462032),(425,57181517660198),(427,1117012564825006160),(430,1139531664957284466),(431,1540278906820018198),(432,134154512908402),(433,8523382168583935721586),(434,9150404801458388541468),(435,1558295504352788506),(436,23287529552),(437,4746653355892999837050313785360439),(438,76473745587108476802629746),(439,11585118260682304167978),(443,21542699088),(447,869294788942676015),(448,66525822722065),(449,118209849516210),(450,129208120270962),(451,80273610948675),(459,66499000275189672045895722),(460,12013748371),(461,14794739153262386675778),(468,1116998270905409600),(469,954878033860771985),(470,98967590600871),(472,88859922021831174867181574),(474,1135043460169924701),(477,1441218405574606903),(479,12027664488512367419398),(480,57180779315248),(481,9335173996571838972018),(482,20771621605574722358410737808524582946),(483,47834259308566),(485,8634044614227690414194),(488,7158178972145177116786),(489,15436898479),(490,138553095594000),(495,2515288693821595278891962281033762),(497,11437499272096421175334),(498,1695790),(499,1139547607003398258),(500,15705333875),(501,963876435344416907),(502,139104931954781),(504,2028466291749516073564784185065478),(506,136905574121529),(508,963876435680215179),(511,2211005499581924213504224828604426),(512,14429634631),(513,15503909071),(515,981901281160478835),(517,579422134970338705929202122867),(521,995415378242396298),(522,8634062630277010899082),(524,23624130639),(525,1630361895557537869),(527,139104933027954),(530,578521232267584154955698365980898077564968),(533,139104664330354),(536,4362567728),(543,12322906976431257542726),(545,12349530259),(548,193520154042445),(549,120410819158130),(550,8389263389),(553,1139547610627408053),(558,111228259602857261540180015),(559,9187514496482782371991),(561,963886882650996851),(562,2332724718724998253256490438705158),(566,129361814882671981649944602),(567,120410684416114),(568,134704335839346),(570,8389255197),(571,136905641074802),(572,986406529451376754),(574,96723216208178772049739824),(577,1135044010866016371),(579,8670811988389457387634),(580,1139547610761887858),(584,129205167079563),(588,842273746773524594),(589,981902930495455347),(590,118207634554904),(592,136352327458880),(595,30790016974870),(604,101167351881842),(615,14832746689),(617,1121499123834839191),(621,416),(622,428),(623,424),(624,827042477460455760500823244872),(627,563008782595481629),(629,1053963273782313099),(641,8634062628074497925258),(642,124259646742642),(645,16712007737),(646,2515266406971510306941989988876316),(649,8296332496021207130562548075782162),(650,7490220367124035100787),(651,138549002207256),(653,846779546564911218),(654,1504253408134668358),(655,1121520566459342962),(656,981897980142551130),(659,193522435842065),(660,193520221216785),(661,23623073871),(662,12765628834750780792858),(664,23623073872),(667,120410953269362),(668,194621209362531),(669,194621209395299),(670,981902930159935603),(671,2398346971951317467174),(673,68726658138172),(679,1139535512979595432),(684,1017933926738862194),(693,9298086840439994327101),(694,6863013045421294633075),(695,1117005966950203439),(705,9335174021861613166706),(706,138553096110160),(709,1117012562409136157),(711,9298280535914895179891),(712,58337570698438026057629811),(713,136355079848104),(716,69520134538887693346193522),(719,6899902034917157068915),(723,105563317805120),(726,130305953980587),(727,563013182521401386),(730,916146359274931756155043266610),(731,1062978718233084019),(737,12415672380),(738,76171514150199426809127027),(739,307042076882487431396084695084),(742,56826413437437686773571754),(743,846779544618819698),(744,138554371711148),(754,1139547610090455154),(755,7261850416460390495037289012781098),(760,136901345615986),(763,9298276030114096889970),(764,13825679441),(766,136352327991360),(768,120410952753266),(769,4612167953620597743663),(770,1099002568590942322),(772,842274297670066290),(773,1099002566443196530),(776,846779546565165170),(777,13826007121),(779,454634856505781752285016908601761049657410),(781,13724918087124272185396),(782,931043344219167655751412285492),(783,13724936103172250435636),(784,842274297670320242),(785,1139547610761625714),(787,9039742366815723110515),(788,1139534962686836850),(790,9335169523759611019379),(791,1139547609687761010),(792,1139547610493157490),(793,1121511768487010418),(794,11806479223652350386231),(795,1135043461982617780),(801,136904767873081),(807,986406527370879090),(809,562985691509047338),(810,8670816494190054449266),(812,7158178969948368552070),(814,414381198463688733),(815,1049459124130234482),(822,1139544860908814445),(824,68726658236496),(825,14351864145614343323654),(826,9335151499467107565724),(827,120410952876146),(828,136351724200070),(829,14315123789751604543522),(830,517972787932479526),(831,14942159955973048975366),(832,15089733908562725388294),(833,139104932528242),(834,2089335797133173826439968242941962),(836,63779392733266),(837,9003065053099081228402),(838,3547451),(839,1441187618577834009),(841,842273747109200022),(842,58639839069354977142194310),(843,58830449360938),(844,14647165183078376472610),(845,16644808910),(846,8486322008206566809616),(847,4612167947572344217617),(848,14794739135668052885538),(849,614054529363309102598229131288),(850,14499591248083033849922),(851,28790456399),(852,3187015),(853,1139547609687883890),(854,10884029392041627942946),(855,1135012667535532079),(856,3350823),(858,1630361895557636173),(859,15503908999),(861,1139534962821079154),(862,13577731485333833187375),(863,753744),(864,76169411027718040785748122),(865,3547439),(866,102814740168732),(867,14429905050),(868,8670811987839701573747),(869,35737819283481),(870,120409141239978),(872,1139547610090717298),(873,481918149437308975),(874,3547447),(875,1121496924475826326),(876,188030850195478),(877,3350841),(878,517946396431958042),(879,199027308986435),(880,139102919409821),(881,4362567727),(882,12282183815),(883,8338910223695174844530),(884,108202661326189092844003375),(885,1032495794575179479632694444058),(886,80273610948709),(889,100615448510550),(892,3547457),(893,3285347),(894,5132029044302060292531397067882630),(895,76171477238696330990370930),(896,14942313105852063088706),(897,1035908187906162790),(898,569508639911113083534869594227),(899,15052993570294320398402),(900,702641815480746012),(902,1116972981198831736),(903,869297544567668850),(904,569516196250901509626647462003),(905,9298194926832661831741),(906,7785363769252576936051),(908,3481935),(909,3514703),(910,3187027),(912,3449175),(913,3514711),(914,66527366348848),(915,3394556729670939041817),(916,486432194827878447),(918,3514715),(920,1053922586415644778),(925,68726658187306),(926,986403780672577675),(928,136904768422005),(932,1049465171444301974),(933,8486466157489234174016),(934,3449191),(935,1121530463137489065),(937,76473192009122789901680778),(938,68726658039856),(941,1117005967554183215),(942,3416427),(943,9335174031759432401048),(944,8634112159971199967296),(946,15705333967),(947,1135012669683376192),(949,8338896710697806643314),(950,15705358563),(952,26391433527334),(953,544992185935323184),(954,873796744336531594),(955,1859759),(956,9335110950026084720754),(957,139100771664029),(959,3449203),(960,63779392602162),(965,120410953146502),(967,139100771729565),(969,129205234262155),(970,107214867447922),(974,11585118278274758623261),(975,1035946125889749192),(976,102264849514512),(977,579414578187675272741955616882),(978,837770147146031219),(979,6107562013),(980,6107537434),(981,842273747041992818),(982,9298145413631751454874),(987,963870386017198219),(993,927820693310414895),(994,579422134970316159343226077299),(999,6936818044912748806259),(1004,684627416971264024),(1010,139104932921458),(1012,1135041810433212531),(1014,1058466873409659027),(1015,981870490338172944),(1018,7505070978810781986970028349177906),(1021,56524034345510701504708722),(1022,842273745968218226),(1028,68726658031664),(1032,6936818045460558168178),(1036,6899902032168378056819),(1042,819735405792378934),(1044,837749804301860922),(1046,968379483135492160),(1047,1441187618846343197),(1048,1585403422101930076),(1050,927821796849270862),(1052,14315123807345938333762),(1053,1810512),(1054,981864992377716826),(1056,481935743771099215),(1057,139104932528309),(1061,1135026966689980494),(1062,896319142465953906),(1065,1035943925054292115),(1069,117661569843281),(1072,8670960626972464005234),(1073,50583642456090),(1074,12684107823),(1077,70726772624412777812230184),(1078,7600878297068635430960),(1079,35738087718941),(1080,1139531664151781490),(1081,777502512753720606170252984367),(1082,120409074057386),(1099,9334921798841533825192),(1101,117660227665978),(1125,1597526),(1129,8633918497494601515146),(1130,1053958323832209555),(1134,68723839295535),(1186,13429788191944845393964),(1187,83572548100112),(1189,1504246261309063238),(1190,183623744045126),(1191,14698070155),(1192,66524816007215),(1193,14430126151),(1195,8486186851289478258712),(1196,136354878128230),(1197,14430126263),(1198,517946946456313882),(1200,3383599),(1202,136353267515484),(1204,126453501706321),(1205,569508639874179046496250413171),(1206,3481959),(1207,68727262240860),(1208,76473192009125538680750227),(1209,127008022782102),(1210,9335038907827223019674),(1211,13825605713),(1212,11142297321521979711530),(1214,175926222979119),(1215,193520154042397),(1217,532370438769445160685260710023),(1218,136353804664890),(1219,13577366647032892629039),(1220,1855549572299366448),(1222,106394770402113085169139856),(1224,74960559017599351705911430),(1229,139104596893867),(1230,2398346977998698528794),(1232,118211661455507),(1233,963850593868234838),(1234,3514721),(1235,414374600789917743),(1236,136903493427381),(1237,3449143),(1238,3383643),(1240,3416379),(1241,103367400792108542871592982),(1242,104580127104908851625443387),(1243,1134987379708313724),(1244,864771402066083904),(1245,3481903),(1246,12550611091),(1247,120960977576075),(1248,864793943195304000),(1251,8634067138824709456076),(1253,120409074098311),(1254,1121499123834757255),(1258,7600716163088030679087),(1261,103366643630227),(1262,3416445),(1267,1139516821147631770),(1269,14698373270),(1270,995415378779332754),(1271,7932924192900087103622),(1272,102814740168794),(1273,12550586507),(1278,16712106041),(1279,8634062628076712550547),(1280,986393881913376832),(1281,113262583226432),(1282,8486340029205837258813),(1286,9298212941231439749181),(1287,1612355193964904486),(1288,1139513522210095274),(1290,1837523628649365529),(1291,129207382007947),(1294,3481969),(1295,1892398),(1296,55497419007054343473973257905663180870),(1297,539799891323669417044549828634),(1298,120410080493651),(1299,1139544861848338604),(1300,8486484158686758821927),(1302,130307833036971),(1303,128108541313191),(1305,101716571013289),(1308,136349912072220),(1309,136354072821850),(1310,927847638593126447),(1311,9150639008432972570679),(1312,14430101639),(1313,837755298839748666),(1314,4237642543515028428393852107909265964690407458),(1316,1139547610627449013),(1317,96723216019005593306497079),(1320,968374534997622918),(1321,968374537145409671),(1323,120960977617083),(1325,873796744336457862),(1327,118210050842763),(1328,14429667475),(1329,1261591),(1330,12282183827),(1331,13208332681418425950255),(1334,7158178974346951868550),(1336,138553096110173),(1337,7600923335263932358715),(1338,1657391190238421009),(1339,139102985822269),(1340,16711614569),(1341,102265117949968),(1342,981897978128842799),(1343,1116999922856960055),(1344,120410953179271),(1345,1053921484756082735),(1347,3481963),(1350,95667175825468),(1351,1049465171444646094),(1352,105563317526592),(1353,968380584526274698),(1354,27649482800),(1358,126456119214201),(1360,8634112154473641828406),(1361,118209782366265),(1362,118211393020039),(1363,14698438810),(1365,13087727702),(1366,1139544860908855483),(1368,16710967353),(1369,927847086018789423),(1373,1035946124077547667),(1376,1657393389530382384),(1379,105562847576092),(1380,14020088509751536082989),(1381,14698602643),(1382,8486326530506415587462),(1383,1058451475212533807),(1385,1657391190574424112),(1387,1116998273120706712),(1388,1630371791766306890),(1390,121510733439126),(1391,873798944500670602),(1392,486432744583692336),(1396,108211921663782136115421222),(1401,1139547610761617589),(1402,8634004010904221769771),(1404,9039899997201130422428),(1407,1139539913039519898),(1410,1441187618913452079),(1411,120410617782426),(1413,481918149437284378),(1415,8043645190834743615543),(1417,297137347494716231541116469282),(1420,120409141239986),(1421,927847086891204655),(1424,481917599077490714),(1426,202317388111945),(1428,202317388120143),(1430,14429667463),(1431,1441220604597755933),(1432,130306826453197),(1435,105562847576088),(1436,14430126215),(1438,11437373171306787553299),(1439,109413756493959),(1440,136904768413865),(1441,8634112156672665083962),(1442,8486331036855090659496),(1444,1612355193965133894),(1445,864777445420040239),(1447,995409880751325339),(1450,15089887047994768236578),(1451,968376736571383943),(1452,517964540790104090),(1454,139104932905173),(1456,1121496924475826199),(1457,1228827),(1459,118211392749703),(1460,1504258906229694538),(1462,1139513521673158810),(1463,14430027911),(1464,7084369463005371957271),(1468,2150183023526277184971203076702218),(1469,100066094661648),(1471,123617277192009961460531234),(1472,124806851911818),(1474,1925166),(1475,1121514518809747513),(1477,13355929156955920621615),(1479,981886983818403975),(1481,107212048482320),(1486,85771571306524),(1487,2941275),(1490,1666466560019808338),(1492,1441187618846318617),(1493,120410617757883),(1494,120960977551547),(1495,102816485294234),(1500,309517956149306867213540851746),(1501,1657393389530579023),(1502,1139544861848600780),(1507,68727262240828),(1508,4362534960),(1509,468418346074177584),(1510,12765664863547799822362),(1515,14429085767),(1519,63140865398124028221031242143631999042),(1521,371),(1525,1711436585663029340),(1526,369),(1527,1139516821147566234),(1529,6979977264),(1530,9150512907648506642489),(1531,14429659207),(1533,9150404794861318774800),(1534,127008022642823),(1535,118210789040281),(1540,14698094739),(1542,916177787583101432530488442964),(1547,486439342593024047),(1548,311),(1550,101167351947411),(1551,4362534959),(1554,105565264421038),(1555,1121502422705283248),(1556,1666466566462398514),(1558,1053969317941829770),(1563,127008022913159),(1572,1441220604597854264),(1573,1441220604597854256),(1574,9150269687976908865623),(1576,75264192600716640523985070),(1577,1139539913106481325),(1578,1139547609687875765),(1580,842273196279382070),(1588,515043509127709528072547041414),(1590,968376736504135827),(1593,16644243543),(1596,136904701305001),(1598,921139219441970303187357958226),(1600,13355929156954645700650),(1601,927841582420713489),(1609,6899906535768877908119),(1610,111230326025554214737625135),(1611,873796744135131270),(1617,69518621698681120282239015),(1618,3367548648892260790728930442054176270729756678),(1622,16644751512),(1624,117661569843278),(1628,128653061865559),(1636,127557711626392),(1638,1135022565288525917),(1640,1135026962529230864),(1641,113261912137782),(1642,1425454),(1646,13208386729564038815782),(1648,106115086557238),(1656,10537320595),(1658,1135043460975263849),(1660,7158165463547801387146),(1662,1117021365884239977),(1666,1558295504352665629),(1670,103366643605651),(1683,1693419988130259000),(1686,1058466323049701515),(1697,136904701386921),(1698,11437499272096421175318),(1699,1121521114201645228),(1706,846779546028318867),(1707,927827294809350172),(1709,8486430115490425069607),(1712,1139516821147631786),(1715,8633913996085943459883),(1716,8043483057952845250653),(1722,175926223011887),(1723,10336018567),(1730,14942425704639981224002),(1733,8043708243427744768027),(1734,15053106169082238533698),(1736,6863017558368784269427),(1737,1012672735531907035205695103010),(1746,413),(1753,8388845585),(1760,921139219441970303187357696050),(1767,432),(1768,4362567736),(1769,35738154885145),(1773,950361788171845811),(1776,2535548816574497813508442351271970),(1777,1360122824748253222),(1780,4125806661722910743014263376384913609589063714),(1787,8634098644228005576842),(1788,13208332681419566997542),(1791,1135020365459718191),(1793,1012665177679264895597375979554),(1795,1139540462795194525),(1798,108203104088588605979025455),(1803,9150639005135377129515),(1806,1139544861848379573),(1809,128658297176111),(1811,136353267515470),(1812,136351925338170),(1814,139104932520117),(1817,138555109343356),(1819,1135020366264770638),(1821,138552827641980),(1824,126454038577239),(1830,128657222991978),(1832,117658214400028),(1843,981886983817895994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb462481911895 0xe2c5b183668323 0xc1c2b34405871a 0xe3c1c4816b060f) (w 0x10460ef8b788813 0x105e26f87191299 0x102446b85d9118a 0x102642f838b0712)) (q (w 0x105e1c58389082d 0x1022213c5d51189 0x175c36f44298bba 0x2a1c2b0894b0bc2) (w 0x9ac26f874d0e32 0x10241c7838b0712 0x10a646b8429118a 0x10a221ccbe30bfd))) (q (q (w 0x238a204c4090bb6 0xf1c214c7e316c2 0xe341c484bf097a 0x1106204887b04ca) (w 0x12fc25e84290db1 0xe244a687170e42 0x2324204887b0716 0x21ec132820f0853)) (q (w 0x177416c445b8812 0x105c46285d511b6 0x143c0a842d988b6 0x11ae173895a88b7) (w 0x11fe16c840910f6 0x55e1c6838b02ad 0x55c27d828911cd 0x10dc4668001089e)))) (q (q (q (w 0x11fc204887b041e 0xb9425f87e282af 0x2ec3b685730c42 0x21ec23f81571192) (w 0xba445641578812 0xc94204887b00ba 0x1a0c07b837085d3 0x2d14304815502a6)) (q (w 0x16c430887ab05d2 0x174c132847f0176 0x55c2eb885f043e 0x102443d805d115a) (w 0x21ec132838281ef 0x12ca174c0f70812 0x174c0c38031054a 0xb8c07b81570bae))) (q (q (w 0xc6204887b05d2 0x3dc01880cb0561 0xc6204887b04ca 0x2b6446b838511b5) (w 0x1cac4b68a871692 0x1ff437f80dd06ce 0xe341c7838b0712 0x238c204887b04ca)) (q (w 0x11fc46688e70062 0x21ec22088c90196 0x32c43d40f78812 0xf1c46441578812) (w 0x28c1c6838902ae 0xa962b9849882af 0xe1c1d683590a35 0x60c15283190d76))))) (q (q (q (q (w 0x994156819901ee 0x102443d81570932 0x1d4438d894c81ef 0xe2407b88d71692) (w 0xc4471838f0716 0x102443d82650852 0xc6204887b041e 0x1d8c396810b06cd)) (q (w 0x109c46d81b70b4a 0x22541c6838f0716 0xb6423f88cd0062 0x11b207bc40910f6) (w 0x37439688070656 0x32c363840501da 0xc444a805d115a 0x21ec16c847f119a))) (q (q (w 0x175c1e540318812 0x3b4018838681db 0x21ec01480f710be 0xc616c88c50812) (w 0x235c1b38b9f1691 0xe2436385d901ba 0x21ec1c6838f0716 0x231423f88cd0812)) (q (w 0x105c01888e305b2 0xe341c784388063 0x1b5c018c2470062 0x12fc47187e3016e) (w 0x3b6204887b097a 0x3de1c78389060d 0x21ec02e8c1f1159 0x235c0c0885f0812)))) (q (q (q (w 0xac4159816101ee 0x23240658031055a 0xc6204887b01da 0x3b601689cd0589) (w 0x2c2a07bc525138d 0x201406f865d023a 0x16e458d810b89a2 0xfdc0db843700e6)) (q (w 0x230c58d81aa823b 0x6dc2ca8437023a 0x230c1fb810a823b 0x10dc2ca81b70356) (w 0x1d8c39682ee8217 0xfdc08585b903a6 0x2734004410b900a 0x60611d88b282af))) (q (q (w 0x6ae06480c3136d 0x307a0e9c0c119e1 0x113c39242a597ea 0xac610f888f1112) (w 0x113c295848d0849 0x9dc15889510576 0x13744d284df183e 0xac61b982a50dc6)) (q (w 0x189a16cc40b0829 0xb40ab42e98182 0x55e22f86d0805b 0xbbe123860d05e1) (w 0x4ec0a08df91089 0xd9e7208902860f 0xdce1068451128d 0x8f21c1c4bd11f1)))))) (q (q (q (q (q (w 0xc4297827307b2 0x2410e8a1084e7 0xe1e0ff8acc870b 0xbf21c4c2b11709) (w 0x6c21c5c5e50c52 0xc433f41b18062 0xe3e0188680871b 0x14320dec0310379)) (q (w 0xc41cd43ad8062 0xf2e01887008737 0x1c1a202c0311071 0xc435244098062) (w 0x105e01886728817 0x2f7a212c0310a25 0xc430b44278062 0x10e60188bb88853))) (q (q (w 0x3612220c0310d09 0xc4652445f8062 0x11fe0188d8c88db 0x39a240c0310b8d) (w 0xc400140e78062 0x12160188a148007 0xce2070c03101c1 0xc416343398062)) (q (w 0x124e0188de0858f 0x173a018c031027d 0x174670413f81fa 0x125e02e8590892b) (w 0x260a1fcc05d07f1 0x1740e244a9806a 0x130602e8990838b 0x2c8208bc05d022d)))) (q (q (q (w 0x9c279425584aa 0x8bc5fd44c3929e 0x373c37c843106f2 0x224434f87b886f3) (w 0x138e445887910ee 0x1ee2206c40d0985 0x18d449c44c383ea 0x24ec44588bd114a)) (q (w 0x1036081840c89cb 0x232274c2e709dd 0x100450744ff8632 0x182440882ac8803) (w 0x1e9c48c450d84ca 0x143e2288127103a 0x10cc4db865900b1 0x4145d68d770f5a))) (q (q (w 0xce202ccc0911d2 0x374411182291c06 0x24ac49d886f07e6 0x1afa111c8ab10aa) (w 0x12ec25b8429083a 0x242c1dc894b1256 0x16417b82230b2a 0x252c1f7850f09a2)) (q (w 0x3354093881d0772 0x38ec09788c300d2 0x166036890b08a2 0xb94604810319f1) (w 0x12f44a08e3b024a 0x88e48588e90662 0x1a44a58cd50bae 0xee422880a300da))))) (q (q (q (q (w 0x8a602c88911216 0x335421485950445 0x19c4a5851d07e2 0x1b435f83c700d2) (w 0x38ec25d80b7096e 0xee402c88910452 0x114448588551256 0x109428e833880b3)) (q (w 0x17aa033c0ab094a 0x36943b8876f0ab6 0x2ae0fa87d280db 0x6ea059c0c10165) (w 0x12c18541bb87f6 0x69c3a442238612 0x105c33d42298fca 0xc2e12386ea8613))) (q (q (w 0x1b721f8c5bb00e5 0x174c0ec43f381ba 0x12fc3ec41d98bb6 0x231a212c127083b) (w 0x10946b488410bb2 0xe545d5883d08d2 0x7243988aab0726 0x10960a281d90ff6)) (q (w 0x752219cbab119d 0x109621285db0ba6 0x11a62e981591859 0x54c0c285930aed) (w 0x5242e985db03aa 0x10940a28391073a 0x19ac27a809a830b 0x1cb41fb81ed01ba)))) (q (q (q (w 0x137441a81d511a6 0x1cc451685d90bb6 0x614368826d0ba6 0xe7c1ca8149107a) (w 0x11a40ec8425028a 0x5141c983951756 0x28c14f418583b2 0x96403989f088d3)) (q (w 0x26dc39885bb106a 0x1054039883c84b3 0x16ec12c8135062e 0x174c2ed88350e62) (w 0x10940c289b70bb2 0xe540a481ad03b2 0x26ac0424073828a 0xfc441a408584d6))) (q (q (w 0x33542eb85dd0e62 0x616553883d010a 0x4320803314fd 0x36942bd866b0f1a) (w 0xe7c2eb85dd145a 0x2a9c17c860d0622 0x61447486d111ca 0x209409a8247062e)) (q (w 0x6b403987030ff6 0x6160a28149072a 0xc5c0c2808519a9 0x1fec09a8825048e) (w 0x1c0c0a283950292 0x4c4457418580e6 0x7662ea89d5043e 0x76439881330345))))))) (q (q (q (q (q (q (w 0x1c0c66a816b0ee2 0x7662d787308267 0x61403981ad0265 0x4b46264133828a) (w 0x1a43e08aab0b1e 0xe841ce85d5106a 0xc461fb843284b3 0x1c0c4db825903b1)) (q (w 0xb9420e88ca83b3 0x7b431681870556 0x7640ac815303e2 0x61466a813310fa) (w 0x7660d6814500e6 0x20f44d980a30d25 0x378c0b08bab1556 0x7640ea85d5106a))) (q (q (w 0x4cc43e805d1372 0x137426f87231376 0xe4c1ca81ad19aa 0x1cc3818185028a) (w 0x14d418886968267 0x175c2ee8731106a 0xe540d681850266 0x1cc38181450726)) (q (w 0x23a420c866a8267 0x6b46d285af0e66 0x177441a80730e06 0x5141cf8a2d0e62) (w 0x4cc2eb81d703da 0x23a43688678830b 0xe5409a82470ca6 0x6143ca8135038a)))) (q (q (q (w 0x6b42eb81d702a6 0x20a40a283950292 0x1b4402d41858266 0x91c4dc865311d2) (w 0x5243ca813500ba 0x25f20e2c829072a 0x36444dc81d98566 0x374042425980ba)) (q (w 0x96441282510dba 0x61c0e28da50dde 0x33540e8815902a6 0x6b40998829030a) (w 0x1ce0398703028a 0x2c4a042c2b31791 0xdf413b813387c2 0x17ea0a9c6ef06f6))) (q (q (w 0x7a40a941858ab6 0xd820e2c5ef0bda 0x2a4a0e8c28b0502 0x78c40e4259954e) (w 0x1004051829c83c7 0x117c0a5428182d6 0x5240a385f68623 0xd8617b895c862f)) (q (w 0x101a1a3c3471281 0x15ec35e40938126 0x96612c8874873b 0x2321cfc7a71225) (w 0x157c4a643a1806a 0x28c2ff83ef053e 0x40c092846109e2 0x141c21443f189d6))))) (q (q (q (q (w 0x3c42598817075e 0x134448f8b2d0192 0x100456587308803 0xd4452825107e2) (w 0x136c0dc84dd0e36 0x1afc27a8dcf0daa 0x24bc47a83a1089e 0x222c2ed85dd0eee)) (q (w 0x393426584c700ba 0x205a1d0c12f0fe6 0x23d4227839f0256 0xa421d0c5dd0742) (w 0xa7425582b3075e 0x1cc2148c0a3004e 0x12bc259847b079a 0x4c43e643cd881a))) (q (q (w 0x3694399852707e3 0x22940d784808803 0x131c26587710bda 0x11640fa822105a6) (w 0x100449d81310f9a 0x24bc0b5812f0fe6 0x1ccc44583a119aa 0x1742ec8da50ede)) (q (w 0x393414883cc835f 0x9ac3a681af1226 0x33540b58dcf0daa 0x222c097892f0742) (w 0x39320d7c05d0bb2 0x292428a42d3825e 0x13d449d84f109d2 0x1adc398852b08ea)))) (q (q (q (w 0x205c0828da50e66 0x23d402e81070256 0xf3616983a1035e 0x177a1f8c45107e1) (w 0xf361d081af079a 0x9441f180d5053d 0x1db4497808d02d6 0x4bc3f9805d1116)) (q (w 0x1b541e688a505a6 0x3561d08cd51b9e 0x2fcc21c82171bd1 0xadc32685791652) (w 0x9446a282b30582 0x40c09284e90146 0x13d456586b70e62 0x113c29584c70996))) (q (q (w 0x6e436a80d50aae 0x136c6e787330ede 0x222c48f88491b4a 0x18e409787f300ba) (w 0xe8466a81af11ea 0x3561e688a505a6 0x23d406a83f1073d 0x4a454140d5835e)) (q (w 0x6bc47a80d5102e 0x24e206ac3a119aa 0x4bc3f980d5099a 0x7400f867c81ab) (w 0x12c0268696803b 0x12e0e18cd4803f 0x44a026c3b906cd 0x6be14487e50b0e)))))) (q (q (q (q (q (w 0x1ba414f82470341 0xca41bd41a182d6 0x72c08481788373 0x1bbc0c841798e1a) (w 0x64626d89b11b4a 0x11941e341c391ba 0xb4e19682008583 0x24cc49c844f0685)) (q (w 0x222a1cfc8f9122e 0xe8634b8bc9147e 0x21dc40084e71115 0x14ac1c143cd90fe) (w 0x86356802087e3 0xe3e29d838f0e8d 0x26e35f843b0135 0x23ea200c4030091))) (q (q (w 0x226447c887f0c6a 0x11644c444079162 0x12f4200441d845e 0x113c0a985ee8803) (w 0x10965eb843e82a7 0x10ce2a4854b0bd5 0x22a21c6c38d0d71 0x1dbc0a944398666)) (q (w 0xc9c115802082a7 0x6e40a9443b8652 0x128402441538dde 0x15242a58b288373) (w 0xeee21d83ba88cb 0x18342d0853305e1 0x10ee0d98ac90b82 0x23ea23dc13b1bc5)))) (q (q (q (w 0xafc1a344a591ba 0x131426481bc89cf 0x14aa287c76f037b 0x6f6232844f037a) (w 0xccc15f89510775 0x246c422888904a2 0x9ac4d58da50dde 0x144602c87d28777)) (q (w 0x6ce0d985c10b41 0xae615c8bff1c65 0x1c405184610961 0x94415f84a70bfe) (w 0x2d241d782b91122 0x250449d853519ea 0x1d346d2878d126a 0xf7a038c26b0efe))) (q (q (w 0xdd456985ef03d2 0xae62bd82c9059a 0x307a164c3d90811 0x2a7215cc6e30572) (w 0x13f404d40cd819a 0x187204dc4dd0e5a 0xb2a166c2ed0f12 0x103417380a1028e)) (q (w 0x13ac0a340a181ea 0x13d443040f5826a 0x152c32d43df8a56 0x33404044a78a9a) (w 0x369428786be8103 0x16f421085e8819b 0x12c65f684648843 0x22621bec22b06f9))))) (q (q (q (q (w 0x4144450f889e 0xdf615d837c8a27 0x190a24dcb5d0935 0x19c45e38c490af2) (w 0xe941b14515865a 0xf4c36843638746 0x1db430080f487a7 0xb9c29583df09ea)) (q (w 0x1466547864481eb 0x1a0a28dc2e7083e 0x972291cc1f0566 0x64449d425d89ea) (w 0x194c49a4191923e 0x1dbc0e284308a5f 0x11845d241c59b4a 0x158a29dc79f060a))) (q (q (w 0x50442283e31562 0x9ac3a689ab0276 0x2ef459886648a83 0x17ec2ff860d08c2) (w 0x212439d88548a8b 0x1e022a8c13d0282 0x1cec44845538c1a 0x1556550888b1ace)) (q (w 0xe3a2adc455084d 0x1fa4182438f8282 0xe944d484af16ba 0x33741ed83be8acf) (w 0x82e45288a30416 0x92e129824b0361 0x19b2148c2910acd 0x135c3c085a30c1a)))) (q (q (q (w 0x136c3ae84f509aa 0x1a742938934877f 0x149c45543db82d6 0xc3a26ac89d0f76) (w 0x1a34126817309b2 0x39c12a41739b9e 0xff40b9814b0882 0x2a840d185a50b7e)) (q (w 0x136c3ae8823110a 0x5b6444816d02ca 0x1afa0b9c221009d 0x28820d1c9650bf2) (w 0x113c29583b908ca 0x20ea126c4bb096e 0x12f41da425592ee 0x11d4384430f87e2))) (q (q (w 0x921dac9b7106a 0x15ec27c84f70992 0x23bc47688f90a6a 0x96135874d11e6) (w 0x11842bc867118f9 0xff631c85190c8a 0x183434484251819 0xe6c38e878507fa)) (q (w 0x1ad429d83d7080a 0x2d0c287852b091a 0x13744d2871b113e 0x136c3ae826b0efe) (w 0x741604425893e 0x12ec033851d07f6 0x143c1dc8b690a56 0x269438d889f1146)))))))) (q (q (q (q (q (q (q (w 0x9ac3a6830709ba 0xfee35484e08583 0xe3c05681a1078d 0xee4374806b167a) (w 0x373c36a859502d6 0x20c2035c26b0e9a 0xc3405c89c709ea 0xc3604682e70cee)) (q (w 0x13744d28a710a55 0xfb61f686be871f 0xa32220c2031105 0x1f1a146c049097e) (w 0x94422c87d30f3a 0x26943468b9d09aa 0x29c426e8dcf0d7e 0x135e2018958896f))) (q (q (w 0x8b20f2c50903c9 0x33545c58e0d0bc6 0x373c36185350bba 0x136c3ae826b0e9a) (w 0x38a406a84d709b3 0x4bc656812f0baa 0x17d4011829e89f3 0x30340b58a670416)) (q (w 0x1c7c3c2870b18fa 0x102c4518b4307ca 0x226c26584030736 0x7d425f848d0a0e) (w 0x227c3ef87bb1006 0x13744d28651086e 0x1dfc3a68dcf0daa 0x8e31c84d104d6)))) (q (q (q (w 0x2b2c255846106d5 0x2a9c4ba8b2d05fe 0xf942ec828501ba 0x13641b3420b881a) (w 0x13e4011820b0bb2 0x4ac098812f01aa 0xa141f240238baa 0x38a451d8a3901c6)) (q (w 0x399c0fa87ba8417 0x20544b487a685ff 0x18342fd85351222 0x1dfc29e8403060a) (w 0xbfc128828d04d6 0x13744d280230416 0x4c409785d501aa 0x16ec0f240238256))) (q (q (w 0x1eec6d9880283cb 0x794384420b9156 0x10345658a41136e 0x1f4a146cda50f32) (w 0x2e7417fc45903ca 0x12dc105828d041a 0x3546d280230f32 0x4ac098812f0baa)) (q (w 0x157c15b83e28047 0x11843c085ff0c3e 0xe6c1d78785095a 0x1fdc10484cb0852) (w 0x28ec4ac8a17037a 0x1e9c28385d30962 0x38a451c8cad04a2 0x1c6c32885951c4e))))) (q (q (q (q (w 0x373c36a84dd134a 0x9ac3bf8da50ede 0x25dc35f848d09ea 0xebc5b788288413) (w 0x132c28384291596 0x200c521889b142e 0x227c44c8e670fbe 0xa3624684f50b2a)) (q (w 0x17b407981e10901 0x1dbc3f387c30996 0xa7a0f0c48d1b4a 0xc1605180c91946) (w 0x11843c0860d0ebd 0x2b2c66a8305095e 0x1b54097805d0bae 0xdae50b85d31b9e))) (q (q (w 0x124658824d06cd 0x26942ca84d106d6 0x174c27a8da50ede 0x1c6c104828d04a2) (w 0x4c44bb86bf09ba 0x826011812f0256 0x175c66a806903c1 0x1fbc328859500ba)) (q (w 0x4bc35f85d30412 0x8c09889770256 0x78c23a8e3283c3 0x12cc1e4858e83c7) (w 0x335418283b50ace 0x78c2e985d71596 0x1b5427a8e37142e 0x83425b8dcf0d7e)))) (q (q (q (w 0x4bc0f0811b04a2 0x8c09889770256 0xa1408786d283c3 0x2564104c5db19aa) (w 0xb7451d85450a6a 0x38a451c8e2704a2 0x1dfc06a812b025e 0x78435f84f504d6)) (q (w 0xa36011813112ee 0x151429a820911e5 0x202c12887a711da 0x1dfc06a812b1132) (w 0x78435f84f504d6 0x826011813112ee 0x13c2182c4251135 0x13841f7859d07e6))) (q (q (w 0x141c265840b0e16 0x14d472088150fe2 0x1dfc26e871b0a8a 0x94424684f504d6) (w 0x10fc1d7849a86d7 0x14621f9c80f1ca2 0x102e2ff860d08c2 0x12fc29a85b50092)) (q (w 0xfcc16e87eb1222 0x1c6c182825106d6 0x1afc135877f09ba 0xc166d2876f08ca) (w 0xdae2ed8a3d19a9 0x6dc3698a77072d 0xe5e12885db19aa 0x9cc25f84cb07f5)))))) (q (q (q (q (q (w 0x1c6c40787d507ee 0x1482139c6bf09ba 0xe5c13982dd0bb6 0x1194182855706d6) (w 0x1dbc06a812b025e 0x78435f84f51b4a 0xa34011813112ee 0xe9424142098412)) (q (w 0x19c429a85790a76 0xff2139c81d102a 0xe6c2fd87850c1a 0x1fe449a84cb0a6a) (w 0x1dfc139844d0a0e 0x78c106848d04d6 0xbb2139c6bf1c6e 0x1f4c1138485056e))) (q (q (w 0x19c45f984210ff2 0xacc0c7864d0af2 0x4940518d45053e 0x9cc35b83b50206) (w 0x12c42a881e31596 0x83425b8e3704a2 0x4bc35f82090236 0x35409889770256)) (q (w 0x36943b78dcf0daa 0xf7a011c1e10046 0x389c6568a3b0f2a 0x28e43d384dd134a) (w 0x25dc095812f00ba 0x40e01185d50262 0x81409882550911 0x17542e98103052e)))) (q (q (q (w 0x29c2081c02300ba 0x83435f84f510c2 0x4c409585d512ee 0x1743ca8103025e) (w 0x118468241038046 0x32b4046876b1476 0x38a451c84dd0e5a 0x4bc081876d00ba)) (q (w 0x28ea08dc0230256 0x32b451c82dd061a 0x13744d28e271c52 0x174097812b0bb2) (w 0x46c08180d50046 0x17946ed86d08237 0x7862b487e4831f 0x1740f5818f0eda))) (q (q (w 0x46e011811b0206 0x78e25f808d0091 0x3944293808d101d 0x2462102c81d0f62) (w 0x1e9c0f2820d011a 0x8146d2879905fe 0x82c102c4dd134a 0x1db409781310256)) (q (w 0x974407420980ba 0x149c0fa820d07de 0x20743d88b9d15b2 0x136c3ae84dd134a) (w 0x29c42b88536844f 0x89c17f820d0d7e 0x82c02e82050a66 0x4c40958da50f32))))) (q (q (q (q (w 0x8c08d8209025e 0x32c2011c10301aa 0x1144226410386e6 0x22ac3dd88031132) (w 0xf8c0c286408237 0xa020c2c2510c1e 0x373c13586d50e9a 0x8261288544840b)) (q (w 0x3352105c46109d9 0x5fc66a417782ee 0x7560ff81d482ff 0x8fa0e5c1cb19a9) (w 0x7fc120420d83fe 0x61e0ff8186844f 0x235211fc77719a9 0x7fc429424183fe))) (q (q (w 0x9760ff896a84ab 0x1d4a139c59f19a9 0x12a466a428183fe 0xade5198cd4851b) (w 0x335216eca5319a9 0x355466a42ff99f2 0xdae0ff868a860b 0x1c421b9c1ff0e09)) (q (w 0x173466a439783fe 0x3960ff80e4876b 0x1bf21f9c69519a9 0x7fc46943f783fe) (w 0xff60ff87a287f7 0x3352210c1ff1575 0x7fc4b841898312 0x2960ff80a48853)))) (q (q (q (w 0x3092083c1ff020d 0x7fc16a443f83fe 0x12060ff8a8c85ab 0xcf2242c1ff0b31) (w 0x7fc0f7433d83fe 0x1be0378cd483df 0x33520cbc1ff032d 0x66c66a449b8cb2)) (q (w 0xd601a8cd48337 0x335214dc29b19a9 0x5e466a403b8076 0x2060408cd482f3) (w 0x33520ffc1ff18a1 0xe466a43d387a6 0x1740f5818e8073 0x10ec12386d283d7))) (q (q (w 0x17546414335866a 0x222c09887b9170a 0x15221dc02300ba 0x7ac2ae8acb1482) (w 0x223c2f7877100a6 0x125453a8221097e 0x36943b783e51ace 0x1f7409887b9081a)) (q (w 0x1740118889025e 0x7ae21d85950eda 0x7ac44184590f4d 0x4c43dc812b1002) (w 0x7ae2ec805d0046 0x142419b85430875 0x4ac40081eb1122 0x7ae02e802310ee))))))) (q (q (q (q (q (q (w 0x31f42a285f51819 0x22c3c3871d1542 0x141c02983cb080a 0x132c25f84cd09ea) (w 0x9ac35f877f098e 0x1f740958801110a 0x114421d8595025e 0x4c43dc81eb10fe)) (q (w 0x1944268805d0046 0xcdc0348a1e866f 0x4c43dc81eb10fe 0x224219bc05d0046) (w 0x4ac4008337089a 0x1ee40f5887f08a2 0xcde02e80230262 0x38c27e83690a59))) (q (q (w 0x21fc22883371106 0x20043dc843b03d6 0x8c43b812b0262 0x280c066402380ba) (w 0x33601188b71176 0x334071c2930711 0x3362ea86510b2a 0x175406680e31181)) (q (w 0x1e8471440cd8046 0x224c4548da5083a 0xc9c16640e38046 0x37443c6822b044a) (w 0x7ae15f8da50666 0x14a166c12d06f1 0x1ef219bc3df049a 0x364c0c24369966e)))) (q (q (q (w 0x1dfc23f85e907be 0x22cc399878d0daa 0x9ac26486bf143a 0x22d425e8da51b9e) (w 0x22c42bd820309be 0x22bc45d8a031186 0x8c449882b116e 0x24d21c4c5d5019a)) (q (w 0x1ccc3b788fb037a 0x38c6e88da5065a 0x16542ea8389057e 0xa4c1664389819a) (w 0x1bbc5258941065a 0x23044a08da5065a 0x33401183891152 0xb3609385a6819b))) (q (q (w 0x349c1f182ef0531 0x373c36a8da50f1a 0x15ec0b585630a66 0x2a3a177c26b0e9a) (w 0xe2632686491852 0x1016144851b0001 0x2cf409e80ad08d9 0x2b60b58979053e)) (q (w 0x10ee29e8b5d01f5 0x228c4bc80470821 0x21146f44411904e 0x10441288329015a) (w 0x1b8c1be8c1f04ee 0x1b0c6d286ef043e 0x9ac3bf8dcf0daa 0xacc1c48052815b))))) (q (q (q (q (w 0x14ac14c829f00ce 0x22c4501825102d6 0x224c41588b71176 0x369439982930046) (w 0x137438d8dcf0daa 0x17ea033c26b0efe 0x1a62236c54d0a8e 0x251420887690a82)) (q (w 0x17ac2a581e90846 0x1944285857917e6 0x373c3618da50ede 0xdf460f8277043e) (w 0x19c6d286ef0dc6 0x22ec03588b080cf 0x148c035c0231126 0x1754033840500a6))) (q (q (w 0x3345c285950526 0x70403c838c80cf 0x11c00d813d03be 0x25e41f18299053a) (w 0x58c6f4401b82d6 0x94419483e3064e 0x2c1400d88a3108a 0x5ac1a9401b843e)) (q (w 0xdf415a8410808f 0x224c0c9821f0dc6 0x36943778023113e 0x1d0203ccdcf0d86) (w 0x11842b287810af2 0x28c25984af075e 0x1d346e786d5053e 0x5ac0b1c05304d6)))) (q (q (q (w 0x23741598935015a 0x11b431c8293183e 0x706128826b0efe 0x9340b1c2b302c5) (w 0x280c0b5820307c6 0xa4c45d88c31162 0x36943b7873304a2 0x137438d8dcf0daa)) (q (w 0x2e1403c85d50382 0x19c06685950046 0x7a61ef8052819b 0x165449a833711f5) (w 0x1c6c6d2876f0e66 0x22c214cc4d109ba 0xa4c3ca806b03d2 0x36943998023019a))) (q (q (w 0xa6446e85d5170a 0xa4c3ca80670baa 0x16545c28079019a 0x280c10188b480d7) (w 0x1a40ad40cd9186 0x2464001852b103a 0x1ccc42a892b11f6 0x33446e80cd1b4a)) (q (w 0x2e1403c806b0baa 0x19e03385950046 0x2014035c1270fc1 0x49c096811a80f3) (w 0x46608c87bc8237 0x56e093812d0ece 0xf8c194816705d9 0xb1c15e8dd31752)))))) (q (q (q (q (q (w 0x373c36a8da50dde 0x944135877f08da 0x6d436587f882cf 0x1e9c266807883d3) (w 0x1e64608a03116a 0xc9c0c6813b0041 0x37445e483e30652 0x1dfc2368dcf0daa)) (q (w 0x19a010c25104d6 0x100455940678ba6 0x280a0c6c0230252 0x201445a87a70802) (w 0x3c416d42998046 0x49409687b6853b 0xb6e10f85ea858f 0x1b742ff80dd1449))) (q (q (w 0xcde135877f04a2 0x224c287821f0389 0xad41614353904e 0xb0e60f86e306fa) (w 0x116a1a9c02306a5 0x2c94188438d874a 0xb0421280528623 0x19c45282931132)) (q (w 0x1512160c0e307ca 0x280c3b086bf09ea 0x24ba1efc26b0efe 0x1ccc49c88f5037a) (w 0x8220decda50ede 0x24ca104c26b0efe 0x1a6c10444018776 0xa4c0de84010a6a)))) (q (q (q (w 0x9441f283df0ca2 0x104601180670582 0x20bc1218129102d 0x14c1c482b31792) (w 0x1bbc47a892f049a 0x1c6c6d2876f0e66 0x1344135877f09ba 0x128c13d8d448713)) (q (w 0x14643c380531b82 0x1afc20d83dd0796 0x1184245860d09ea 0xa4c2ff85fb0412) (w 0x136c3ae8dcf0daa 0x9ac3bf825108da 0x1f2a104c6390ca2 0xaf411787f1025a))) (q (q (w 0x14d401088f302a6 0x18e46d282090282 0x8c1ef84110712 0xf9403382510526) (w 0x102c13841418582 0x1dfc03c876104f2 0xc9c184407984d6 0x4ec0b7807b044a)) (q (w 0xf8c6a28bc91ba2 0x9442368dcf0daa 0x1bbc1be826b0efe 0xecc11e407b9b4a) (w 0x18f415e891701c2 0x9422781bb00f6 0x17ec2ff848b08da 0x1ad4128826b0efe))))) (q (q (q (q (w 0x100429a84db0eba 0x12f41cf40258526 0x6f40d180250413 0x1fcc0938816804b) (w 0x24bc48981670006 0x944236884911ea 0x1fd20dec26b0efe 0x9c6135877f0a32)) (q (w 0x370425d83cb0f0d 0x1ec28c82b500a6 0x9c429581bb0d6a 0x17ec230848b0c1a) (w 0x1ccc14985350bfe 0x11b426d875d1b4a 0x18e4135877f04a2 0x8f427b82c884e3))) (q (q (w 0x113c2958b550892 0x23cc0a98911056a 0x1ccc13888450042 0x1dfc128846d1b4a) (w 0x940de863904d6 0x19441f2814100f2 0x94403382930046 0x3c41b040258582)) (q (w 0x82a03cc02301ba 0x14ac2ff83ef09ea 0x22c445e876115b2 0x1dfc6d287331186) (w 0x50626d875d04d6 0x1c42008185068d 0x36943c6829309ce 0x9ac3bf8dcf0daa)))) (q (q (q (w 0x27f403d407180ce 0x17fc26d875d0376 0x1dfc29a85fb0c1a 0xc4203dc25104d6) (w 0x6cc2dd81430c2a 0x14d42fd807b11f6 0x11b426d875d0ede 0xdf4135877f04a2)) (q (w 0x4ca03dcda50dde 0x54c15a8bbb044a 0x1ec01088f3126a 0x6446d2876f0aa2) (w 0xf940a080710c72 0x94011825100f2 0x145a010c2c100ce 0x23ec48c838f02ce))) (q (q (w 0xf540a14071926a 0x1dbc2a8807100c6 0xf9406681911b4a 0x19c01280230042) (w 0xaf43f840218582 0x22d412788bc804b 0x1c645d88c31162 0x6c4350825304fd)) (q (w 0xad46f181df003a 0x5ac2bd857f1aea 0x95c45288930326 0x209c44f88a31686) (w 0x369437782930046 0x1dfc3a68dcf0d86 0x1e6010806704d6 0x9f411685e31715))))))))) (q (q (q (q (q (q (q (q (w 0xa4c45d88bd0ec2 0x2b40b5816280f7 0x1bbc149892f0036 0x94423686d51b4a) (w 0x8403c807b0efe 0x9ac3a684db0eba 0x8c0338dcf0d86 0x1ec4a889390c72)) (q (w 0x136c3ae802100f2 0x373c361826b0e9a 0xf8a00dc02300ce 0x1b4c0b5822d06ea) (w 0x381c51440ad84a2 0x52c0b485b901ce 0x307c1be8de3046a 0x2b41dd8a05043e))) (q (q (w 0x11ec19283270652 0x6c0db82850da6 0x1e4128846d00f6 0x1dbc37782930046) (w 0x373c36a86c31b4a 0x1d74135877f0e9a 0x1944010806709b6 0x8c03d88928037)) (q (w 0x9ac3a68dcf0d86 0x8403384db0eba 0x111c222889880f3 0x261c1d783ef087a) (w 0x22944558a6715b2 0x36943b788a31686 0x136c3ae826b0e9a 0x6c03c802100ce)))) (q (q (q (w 0x8c0e084e480f7 0x19c6d286ef0526 0x1ec00d80790042 0x6dc056852e8267) (w 0x6c03d813304a2 0x1b0c36a802100f2 0x8650f801b9b9e 0x166c2cb83371169)) (q (w 0x2ca44a6823d07de 0x36943b783e107b2 0x11ea03cc4dd0e36 0x17641a9407b827a) (w 0xcfc11a40ad8aae 0x254405641338b76 0x8400d80231126 0xeb42de8c80815b))) (q (q (w 0x1e424683bf021e 0x17644588a030a56 0x1d746d287330036 0x9ac3bf846d09b6) (w 0xc9414281b70ca2 0x8c03388bd0da6 0x1e601080ad04a2 0xd92087c21f08f9)) (q (w 0x87c4be818b024e 0x1b8c1958da50dde 0x1bbc16141418526 0x1dfc128846d1b4a) (w 0x373c361807b04d6 0x1fc2a9866682c7 0x5a402285b9082e 0x25f46f1867b046a))))) (q (q (q (q (w 0x1dbc377821f06fa 0x9ac3bf846d1b4a 0x6dc6e786c300f6 0xca41938325050a) (w 0x18e40b182510da6 0x1e432885570282 0x6e05680210036 0x1163de845908b9)) (q (w 0x1046d2876f0252 0x230c1288dcf0d1a 0x2b401188bd0036 0x24ea020c02100ce) (w 0x1dfc128846d0386 0x49c0f4407984d6 0x194c357868d10e6 0x1e40118251036e))) (q (q (w 0x373c056801b0082 0x114a00dc02100ce 0x862f2818f0506 0x10600d80670526) (w 0x1fe0718079847e 0x2b64b7848f0c35 0x124c22b83e10ce1 0xcec5bf8789015a)) (q (w 0x209c07186390402 0xdf40118893113e 0x224c00d8da50dde 0x229403f88ab0046) (w 0x87c21c407f80ce 0x38e011889300fe 0x50601185231125 0x16e44d284190911)))) (q (q (q (w 0x58e6ba87290dee 0x188c27a85b9182d 0x58e0b183250d56 0x1fc00d814101c5) (w 0x1e64249842681c7 0x369422b84550576 0x87c3aa8c1f0dc6 0x22ac0a0c5bb12a2)) (q (w 0x227c413801b01c6 0x8c4498067114a 0x15ec0f5407f80fe 0x49c682880481c7) (w 0x1dac3f088b508c2 0x12f402984cd011a 0x24e20b3c0231182 0x247c4248cfd03d6))) (q (q (w 0x1f243d980e2830b 0x38e199822f0f96 0x38c09681291471 0x369437782bf105e) (w 0x38411786ca81c7 0x8f409483b30fa2 0x113c22484f71036 0x245c47c81a30006)) (q (w 0x38c493893310a2 0x1ccc029808d07ca 0x1cb40b381851b4a 0x1944149876d09ba) (w 0xe033801b00fe 0x49c154822f0315 0x4b452540e3821a 0x38c40d832b06f2)))))) (q (q (q (q (q (w 0x36943778293097a 0x59c001802300fe 0x1db400d807f0526 0xe03384dd0e5a) (w 0x283c04f8bf700a5 0x23040b582ef097a 0x9ac3a682931176 0x61410f831281c7)) (q (w 0x1fc00d80e312a2 0x19c6e786c30ca2 0x287c001c0230006 0x19dc206882c81c7) (w 0xa4c0c68299061a 0x13744d280030036 0x8c460806701c6 0x4342508052821b))) (q (q (w 0xffa086c0230526 0x2c841d0801f01ce 0x1d1c0b482950a72 0x54c6f182350296) (w 0x385c15a832905da 0x1b8c087837d124e 0x1ec10f8951183e 0x1bbc3b786c3021a)) (q (w 0xa4c0718da51b9e 0x8c03f801b00ce 0xfb2001c0030aae 0x1e4001401f9406) (w 0xc3b2804080f3 0x6c001801f00ce 0xc00d85230046 0x33d40f5400380f2)))) (q (q (q (w 0x139c1a38c491256 0x369437785510036 0x101a020c07f00ce 0x23041f2857b1776) (w 0x139402088bb1186 0xa4c6d286ef0ede 0x287c01180670006 0x168c1f785e680f3)) (q (w 0x15ec2dd8671073a 0x10445d88c31182 0x1d346e786c30ede 0x6dc26d875d04d6) (w 0x8c6d286ef09ca 0x1fc14980670006 0xcd4522404180f2 0x307a071c8c31182))) (q (q (w 0x1042ab80e309ce 0x1e643ae84e50aa2 0x369426d86ef0ede 0x1fc00d829300f2) (w 0x10601180670006 0x1f841f281e30199 0x1e640f28805024e 0x6c149876d1b4a)) (q (w 0x230c03388bd00fe 0x1e650f80230006 0x1a8422f87850159 0xdbc10d82170296) (w 0x1dbc346806d164a 0x22ec6d28dcf0e76 0x20ac02086390036 0xc46185bb116e))))) (q (q (q (q (w 0x22f403f8079036e 0xa72036c02300ce 0x13ec22f88b507ae 0x20141f78785015a) (w 0xdbc2d187450df6 0x1a343ae853903ca 0x373c26d873b0f32 0x6dc2dd88b71b4a)) (q (w 0x1fc00d806d0aae 0x19c45e80410c72 0x1e401180031186 0x5bc1db856480db) (w 0xc443585e3125e 0xf141698501065e 0x1a342a88143044a 0x6d4135874d1b9e))) (q (q (w 0xad43cc832d094e 0x36943778c490576 0x1f4c117837a8063 0x8c093812d05ee) (w 0x4a41a281e880f3 0xa4c046838f024e 0x1db4036807f0036 0xc1f288fb00ce)) (q (w 0x23403c8e3a811b 0xc6d286ef00da 0x24bc14a8ae880f3 0xb4c11185e30e8e) (w 0x154401883c516aa 0x9ac3a68dcf0d1a 0x1e6419684a7036a 0x36943778c49056a)))) (q (q (q (w 0x10431c806d00f2 0x19c00d807f0006 0x8b449a401b943e 0x1b0c10f88dd1276) (w 0x1b4001807f1b9e 0x14a018c0670036 0x23ec17684030672 0xc9c19482bb1256)) (q (w 0x307c46e8a9502a6 0xa4c6d285510dc6 0x10431c800300fe 0x87c018855700ce) (w 0x24ea001c01b00da 0x4b43de401b91ba 0x10601382288063 0x13ec1018b250ab5))) (q (q (w 0x22ac44e85bb00cf 0x1dbc44f88a51146 0x22d2036cda50f32 0x13e45e87bd009e) (w 0x138a03cc3a70719 0xc01187b908b2 0x4940948b8e80ff 0x29d402d87bd018e)) (q (w 0x23601188bb1182 0x972056c8dd0571 0x32c36383870122 0x1324262840881c7) (w 0x1dbc16d82ed0b7a 0x15ec0b283270652 0x1b8c10f87711b4a 0x359c44788891116))))))) (q (q (q (q (q (q (w 0x21e443b8823110a 0x17541f280230006 0x2294056892e81cf 0x1ec6d2876f123e) (w 0x39a056cdcf0d86 0x5843d2410d80b6 0x22f445d88c10462 0x9ac3a685d50046)) (q (w 0x91c131410f81ce 0x54e0db814b9642 0x17540568aa5130a 0x3741f28dcf0d86) (w 0x43c07380c7024a 0x52c49c4165821a 0x43c0b288a91c2e 0x434063812501ba))) (q (q (w 0x17541f28dcf0d86 0x91c590410f81ce 0x1b1c0a5c38701ba 0x52c09241658196) (w 0x52c05b83a88297 0x22f444981650092 0x39c1f280230baa 0x76c050808c82cf)) (q (w 0x1dbc0b38005000e 0xf9401188af1b4a 0x43c07385d50eda 0x2b605689388143) (w 0x307c20e87a1059d 0x1b0c0a98da51152 0x37406380ad1b9e 0x28408680c7024a)))) (q (q (q (w 0x28607385d507ca 0x282056c12d0fb9 0x3fc27740a18bb2 0x237444840e788de) (w 0xf94291806c81ff 0x4ca036c0a10c72 0x27b4144410d84ee 0x99c23781f6821f)) (q (w 0x5240a382f08267 0xa420681330293 0x522099c41f02be 0x2d7407c414982be) (w 0xb9434140f98266 0x54e09484d48267 0x36441b9819d1681 0x57e1f280a11c5a))) (q (q (w 0x22ac17b806314f5 0x1dbc2ea88a502be 0x87c1598da50862 0x8c43b88930326) (w 0x220a031c3e50006 0x20040b683ef0dc2 0x87c43787710d2e 0x2a842aa8d671116)) (q (w 0xf94001802310f2 0x12405b8a9082bf 0x8c45e81650296 0x59e05083e50052) (w 0x378c0db82e90e61 0xacc6c881610c92 0x38b4014840d183e 0xf946e786c302be))))) (q (q (q (q (w 0x38c02441698142 0x378c306830100c2 0xacc6c881610c92 0x38b40148c1f0dc6) (w 0xf946e786c302be 0x57c0b381690142 0x38ea071c0630baa 0x5940a580b711ba)) (q (w 0xa41f281670036 0x28403185d502be 0x84448406381c6 0x8c43c887711ba) (w 0x18c05083e50006 0x8a2010c5d50eda 0x38e05080f90196 0x230c0f28ac70089))) (q (q (w 0xf940118893117a 0x1b4206882881f3 0x1dbc3cc80f90052 0x1db407180a11b4a) (w 0x1b62ea802100c6 0x23740b281271c75 0xbdc014806d0036 0x1dbc3cc80f90dc6)) (q (w 0x38c1f280a11b4a 0x18c2ea876d0042 0x307c15984b90046 0x36943b7879901f2) (w 0x1db401080e307ca 0x85200dc0630baa 0x149c1b4402180ca 0x6a031c8b5097e)))) (q (q (q (w 0x244532401b8bb2 0x6c2e9840480cb 0x2462c381fe80db 0x118406e8a0101a1) (w 0xe406584af024a 0x21e426e872d0036 0xec2050c0230006 0xd242b086b1003a)) (q (w 0x284024874b0672 0x2e1445e87610d6a 0x136c35f874d0eba 0x280c04c88bb04d6) (w 0xc01188b710f2 0x2b43dc401d8036 0x223c6d2841d099a 0x15b2050c01d0006))) (q (q (w 0x16c003817f018e 0x2242050c0a1143e 0x11845c340ad8882 0x1e145aa8c7d1792) (w 0x384204839b1752 0x2a8435a853b07ae 0x222c44288230c72 0x3694377848d093e)) (q (w 0x1d74135877f10ee 0x287c00d800309b6 0x369435f86ef0a2a 0x2e1444588770142) (w 0xc00e801b19a6 0x1fc09483cc81a3 0x1fe00d80031122 0x220c05ec3ef0179)))))) (q (q (q (q (q (w 0x22245ae834316d2 0x13d428a8891143e 0x137435f86ef0e36 0x222c06880491b4a) (w 0x21dc43f8cd3170a 0x28400e801b0006 0x32c40938e3681a3 0x16409687d281c7)) (q (w 0x390202cc9350ff2 0x11341268815024e 0x12fc07180590406 0x36943b787330d7e) (w 0x38da07cc4dd0e36 0x25dc47d81430252 0x50e00d844f0a1e 0x12bc3c589a101d5))) (q (q (w 0x34406580390036 0xf46c84039943e 0x3ae17280b70dae 0x1afc65880e31c5a) (w 0x4b4658414b8036 0xe4068814b12ee 0x1faa0a5c0a10036 0xd9c1a18b69017a)) (q (w 0x38b45ae80eb1c9a 0x12426e871b143e 0x8ac04140bd889e 0x3e402c880908fe) (w 0x12fc25d84f5017a 0x113c183852b08ca 0x1ccc3b7874d0296 0x12450f8da504d6)))) (q (q (q (w 0x7400d8b850072 0x2fca00ec0d10142 0xe610f8c1f1562 0x7466981fd111e) (w 0xc01188790036 0x1c544b983968107 0x20c06584b3095e 0x2d2c12d40a1803a)) (q (w 0x6c57a8898817b 0x344539899c81a3 0x6c01188991b16 0x11844da889881d7) (w 0x26b44d284af0a56 0xbdc6ba86ef0dee 0x52e00d802314e2 0xabc01e81270ecd))) (q (q (w 0x1f8417280b70dae 0x280c25086bf097e 0x124041801b0046 0x6c1c1403d8142) (w 0x1a8a0afc0a10092 0x9dc4c284bf0652 0x1b8c0fe8bf3032a 0xc0af844f183e)) (q (w 0xf410f80a10092 0x21440e2415f803a 0x596227821f03fa 0xab40ce80b71991) (w 0x74c13783731b22 0x22642528a731c5a 0x307c159801b0046 0xb420b3c01d0dc6))))) (q (q (q (q (w 0x71419c857f0db6 0x2a542278bf3097e 0x10cc60f86e304ee 0x5a610f8da50ede) (w 0x155c2e980d102e9 0x5a444c81670652 0x1b0c13b843300f6 0x373c60f86e30ede)) (q (w 0x87c0af86391b4a 0xc0508049007a 0x76041801b003a 0x16c040828d0bf9) (w 0x21e404c86c71182 0x1d9a01ec0030046 0xfb435f80cd01e2 0x8c00d8a03003a))) (q (q (w 0x8c43c86c7007a 0xfb40ad403d8006 0x12f425f88c10fc2 0x8c501803d0092) (w 0x200201ec01d0036 0x334c3d3838116f6 0x7404588830036 0xc01e888f0006)) (q (w 0x287c00d84048103 0x740408b8500fe 0xbf40eb82b68103 0xbfc12f828d15ae) (w 0x145968b8505ba 0x2aac01180b300b6 0x29c2041ca1f093e 0x14ac07a83ed02a6)))) (q (q (q (w 0x127c55588990a1e 0x3694399801d0166 0x11ac04040998036 0x6d419840a1803a) (w 0x33444a6822f170a 0x29c42598129075e 0xa240a186bf1096 0x1c6c04c80a10002)) (q (w 0x20c065803d09ba 0x287c00e80810036 0xb4c1f688908103 0x12f444788851046) (w 0x21dc6698b851116 0xf400e801b0006 0x206a041c0810092 0x22a41cf832b01e2))) (q (q (w 0x2e1400d84bd1ba2 0x31c17f81250566 0x16c00280070016 0x20c0408049007a) (w 0x2b741b64099943e 0x28620f864905c6 0x43c05082a30c91 0xf4c3b682f1012a)) (q (w 0x2565c2841f1c5a 0x16428a811b0fbd 0x1afc07c84bf01c6 0xf46d281430dde) (w 0x26404a801b0092 0x287c00e80810106 0x4540b18890807b 0x22c10f88830562)))))))) (q (q (q (q (q (w 0x21e443b887f19a6 0x16600d80030046 0x369433b876f0119 0x2cfc25940818196) (w 0xf40658c1f0566 0x7402c805b0102 0xc2c3ce4081807a 0x4a440280df05ee)) (q (w 0x1cd434680690f7a 0x230c27d852b0e7e 0x22d408e88bd00da 0x8c44988b108d6) (w 0x7401e80590036 0x45447d406d8102 0x1a400d889911da 0x52c094897705be))) (q (q (w 0x1b410f846b080a 0x8c02c80cb0102 0x16600d803d003a 0xf425e875b1959) (w 0x164036c0490036 0x12fc03587668103 0x8c50183ed0d7e 0x164024801b003a)) (q (w 0x148c252406b8102 0x20e00e801b1132 0x373c361807b02d1 0x1ac041807b8006) (w 0x16402480810c72 0x19dc45a4059807a 0x1a43de81290216 0x21e406585d3117a)))) (q (q (q (w 0xc01188931162 0x7f4447406b8036 0x20600d800319a6 0x25dc094867701d5) (w 0x87c00d88f903fa 0x1ac04080cb0ba6 0x59402c801d007a 0x155c01e801d00d6)) (q (w 0x2c6c085408180b2 0x174c0b1807e8107 0x20400d800310fe 0x7401e805900d6) (w 0x21c43a783c280ff 0x237447d841f0c5e 0x87c00d889901d6 0x4a403482de811b))) (q (q (w 0x404681630296 0x1fc065846b0ba6 0x8c040806b043e 0x7402c801b007a) (w 0x1fe01181b900d7 0x174c05e88af035d 0x22c402c803d003a 0x1fc011801b1406)) (q (w 0x22c4041889280ff 0x22f2040c0230036 0x16401e80810ba6 0x1fc45a40598046) (w 0x1b2011c02300b2 0x58c07f405980d6 0x6c001887710fe 0x16401e8023003a))))) (q (q (q (q (w 0x23ec0998cb08007 0x7400d889911ba 0x16401e802300d6 0x16431c807b0006) (w 0xf403580490046 0x1fac4d987f08007 0x954074401b8fce 0x144449a401d89e6)) (q (w 0xf608786d08047 0xc8c13980a70829 0x222024c003175e 0x1f3421881f50cae) (w 0x36943b787330486 0x9840014059917a 0x1b61a5800280d7 0xa03dc3550005))) (q (q (w 0x73c001407f8392 0x20e1e880028103 0xa044c1090005 0x404001408d820a) (w 0x2660778002812b 0xa050c0fd0005 0xc7c00140a78636 0x2f619080028167)) (q (w 0xa068c31d0005 0xc8c00140df86b6 0x3ae132800281c7 0xa025c04b0005) (w 0xd4400140ef8396 0x3d61a6800281e3 0xa07cc2690005 0xd6400140fd838e)))) (q (q (q (w 0x40618a800281ff 0xa082c9f10005 0x12640014109890e 0x43e12080028217) (w 0xa08acc530005 0x3164001411b98aa 0x4ce2c18002823b 0xa0a1c73d0005)) (q (w 0x2fbc001414b892e 0x56e140800282a7 0xa0afc6cd0005 0x26f400141639382) (w 0x5a6579800282cf 0xa0b6c21d0005 0x182c001416f9a5a 0x616310800282eb))) (q (q (w 0xa0c5c6330005 0xc14001418d8caa 0x6466b08002831f 0xa0c9c36b0005) (w 0x3940014195876a 0x6761f9800281cb 0xa0d1c3f70005 0x1dc00141b193e6)) (w 0x1f603e800280ef 0xa0d9c6c50005 0x1b583ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,186),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,963884132261617799),(13,6937153602761000472082443011293206),(14,569518614656015118688978886703),(15,9335174010866831867968),(16,69822624243684439564492847),(17,9298194958721318092879),(18,8486186877129209618487),(19,14161666199),(20,136903090692231),(22,1121499123834781831),(23,1712220),(24,105563384446992),(25,139102583791803),(26,14429937710),(28,136894566899759),(29,139101174456366),(30,76473745587107379572523122),(31,128103306305670),(32,76473745605120128613736562),(33,824258247879999602),(34,111228259602857261540048943),(35,468430992672481327),(36,579422134675060176569446064174),(37,11611234350),(38,8486466127795373858887),(39,70730204092642245766283312),(41,14362787926),(42,4746653354684074017435684610555951),(44,1053947875585663082),(45,136354878382214),(46,1581239),(47,616563962963247941515067539570),(48,70730646931578211273465906),(49,12987489718171796693056),(50,12282388627),(51,7708226811039908395986871307239515),(53,12148170866),(54,12953559221),(55,76471716269585345580777518),(56,7342856269032351456755148588474432),(57,94018043199622),(59,136349844815992),(60,9335174026261807407298),(61,16980091061),(62,76471716251570948413669510),(63,15772000427),(64,15771984011),(65,873796743262683250),(66,12415672368),(68,14698111115),(69,986406528108871734),(70,1794203),(72,9187519004480523280431),(73,981901281160552563),(74,1269899),(75,968376736503873600),(76,1286299),(77,50033080901658),(78,873796744336531590),(79,1116998272919207993),(80,1269907),(82,8633923006042299793455),(83,12617924778),(85,1585405616964206684),(86,1135026965079261238),(88,1558296054712647706),(89,12617859226),(93,8338910223695779127410),(94,103366039781530),(95,1121522765482352793),(102,1135026966690791488),(104,12617924762),(105,963883579619328047),(106,15705055338),(107,1116992773347090480),(111,16980091037),(112,36271464324609369694601240),(113,11946770586),(114,1035928529676689455),(115,120960977100914),(116,8080637785666051260531),(117,12282388594),(118,9187320822454533054599),(119,11476754478),(120,16980123837),(121,69520835506133846121111594),(122,12953559213),(123,623992510040907897224212086940),(124,12013690994),(125,116561924391106),(126,11611234443),(127,16980091053),(128,12684976283),(129,76170222770012481041596503),(130,10402971738),(131,8634062628076712517679),(132,1058446528081911922),(133,100616455241842),(134,61147023404444538569972634036977664034),(135,128657021624367),(136,103916131229862),(137,1139532216458084546),(138,139103993299117),(139,9150454358104304099480),(140,927847086019018816),(141,139104932823221),(142,100065961099318),(153,1139547610090496114),(154,124258908258418),(155,12987642854854590390352),(159,103366643572850),(160,309519468155257713130660552738),(161,120410617757835),(162,873792345753075846),(163,873796743799586950),(164,1098958582689349746),(165,869288196906827891),(166,873791246241448070),(167,76473745632143924931395778),(168,76473745623137275432468674),(169,139101174317210),(171,626472923997193637048391753842),(173,9335106441476708581423),(174,7822351843439679127697),(175,14698381482),(177,105563519238208),(178,1116948787983032367),(179,1253523),(180,139104932954293),(182,100617327837352),(183,129207314825355),(184,193522435842127),(185,563008783400689681),(186,134155586691186),(187,100616656707630),(188,74961481332264697276071982),(191,100616522227758),(192,579421832738861276574572347418),(194,101167352037490),(195,1035920284480225327),(196,5111642646223766930732129627193390),(197,136903292002418),(198,1058449278807416946),(199,103365704048686),(200,139101174382762),(201,1099006961804787759),(202,6936809038262981443630),(203,76473192036149335736811567),(205,58639839069339031471800366),(206,7158183477944901484590),(208,7261870192064704909931283600498710),(209,626468389196880210121209200687),(211,139104932405362),(212,134700644655253),(213,1135025313731919996),(215,9335174024612539809906),(216,1228939),(217,10402971676),(218,9335169528160744644760),(223,121510397894811),(226,4427677988837111758882),(230,119856968712279),(232,115461137539186),(233,12282208403),(234,1053936882281431087),(236,175934276116527),(238,1139532215182966941),(240,1139547610426400882),(247,70729835063185730029289519),(249,14429610098),(250,23623073809),(253,100615649837142),(254,66525822722095),(256,309521281802273096545872609314),(257,8389353552),(258,7932644943878626402351),(259,70730241089747271422132338),(260,9150639029331210911831),(262,864788446778294319),(263,102816619053134),(264,12987489712676319395894),(266,8523269561548874596490),(268,35737282355225),(275,797231703320035375),(280,13208413755560050876454),(281,76473745632143375913828466),(283,940910600817528784348730998849),(284,119857035821072),(285,579421832443650278667359617050),(287,1859630),(290,981890282352779328),(292,856730678146176996341057290266),(293,2332742053813524032056022133964806),(294,911230266709068449122500665423),(300,66196621566119241565003914),(305,91280651690958681792700458),(309,420),(310,819754100241612915),(314,1058467423098429554),(318,7261682063566002567025611843829807),(324,139104932823154),(327,105562780344367),(328,3992255382048850361422534414075076404018864166),(331,9335174026812032729202),(333,842273195205484590),(336,12684107824),(338,74961001739456566415335471),(341,1121499123901980838),(344,9150621001736144822319),(354,98967590625448),(355,963870386151366795),(357,1017933926738837618),(358,105563653349440),(362,76473192153242926383783983),(363,9150449851753615007760),(364,70730241085243671794761843),(365,1657384043480096815),(371,120410953375858),(373,1121498023584948377),(377,7018293144695921571928420030791706),(380,134155586912370),(381,108203325485547936780050479),(383,7158165463545855164462),(385,1139513522344231051),(391,12987642871351694966871),(395,623996740358795194363834056818),(396,1017931725836279922),(414,79169199734831),(420,70730646814484068185931814),(423,12987642854854053462032),(427,1117012564825006160),(430,1139531664957284466),(431,1540278906820018198),(433,1040451924875878514),(434,9150404801458388541468),(435,126458199736422),(443,21542699088),(447,869294788942676015),(449,136353266982990),(450,76471457997162163891142791),(453,626465971271593633750669525106),(460,12013748371),(468,1116998270905409600),(469,954878033860771985),(480,57180779315248),(481,9335173996571838972018),(483,47834259308566),(493,7140032171785137712140367245467687),(498,1695790),(499,1139547607003398258),(500,15705333875),(501,963876435344416907),(504,1585403422101438551),(506,136905574121529),(508,117660697714827),(509,8633918497493259206703),(510,579414578187585191953046585391),(514,9335174024062515658866),(518,14698537099),(521,995415378242396298),(522,8634062630277010899082),(527,139104933027954),(528,1035946124077326383),(531,7707625170669437038700102800736328),(532,76473192009125537338515503),(533,139104664330354),(541,5132066193384715113280602279264371),(543,105565264420911),(545,12349530259),(549,120410819158130),(553,1139547610627408053),(561,963886882650996851),(564,1396198901304148006),(568,134704335839346),(570,8389255197),(571,136905641074802),(572,986406529451376754),(573,1360122824748253219),(575,1837537374155546696),(576,79169199767599),(577,1135044010866016371),(578,69520134538887691735285807),(584,129205167079563),(589,7158178967747667476526),(590,118207634554904),(592,136352327458880),(608,9150458859502760444038),(609,1585367134056972342),(615,14832746689),(617,1121499123834839191),(619,1117010918980649062),(622,428),(623,424),(628,990912328974418034),(629,1053963273782313099),(639,8338914727844826472562),(641,8634062628074497925258),(642,124259646742642),(645,16712007737),(646,846779546632380530),(649,9335174017465445892210),(655,1121520566459342962),(657,1139547602573336623),(659,193522435842065),(660,193520221216785),(661,23623073871),(662,12765628834750780792858),(664,23623073872),(670,981902930159935603),(671,2398346971951317467174),(679,1139535512979595432),(684,1017933926738862194),(693,9298086840439994327101),(695,1117005966950203439),(706,138553096110160),(709,1117012562409136157),(711,9298280535914895179891),(726,130305953980587),(727,563013182521401386),(731,1062978718233084019),(737,12415672380),(738,76171514150199426809127027),(744,138554371711148),(754,1139547610090455154),(760,136901345615986),(766,136352327991360),(769,4612167953620597743663),(770,1099002568590942322),(777,13826007121),(785,1139547610761625714),(791,1139547609687761010),(792,1139547610493157490),(795,1135043461982617780),(807,986406527370879090),(815,1049459124130234482),(826,9335151499467107565724),(827,120410952876146),(830,517972787932479526),(833,139104932528242),(839,1441187618577834009),(851,28790456399),(853,1139547609687883890),(859,15503908999),(863,753744),(864,76169411027718040785748122),(865,3547439),(867,14429905050),(868,8670811987839701573747),(869,35737819283481),(872,1139547610090717298),(874,3547447),(875,1121496924475826326),(881,4362567727),(882,12282183815),(883,8338910223695174844530),(886,80273610948709),(889,100615448510550),(892,3547457),(900,702641815480746012),(902,1116972981198831736),(903,869297544567668850),(905,9298194926832661831741),(909,3514703),(912,3449175),(913,3514711),(914,66527366348848),(915,3394556729670939041817),(918,3514715),(934,3449191),(938,68726658039856),(944,8634112159971199967296),(950,15705358563),(952,26391433527334),(953,544992185935323184),(954,873796744336531594),(956,9335110950026084720754),(957,139100771664029),(967,139100771729565),(969,129205234262155),(979,6107562013),(980,6107537434),(982,9298145413631751454874),(987,963870386017198219),(994,579422134970316159343226077299),(999,6936818044912748806259),(1004,684627416971264024),(1014,1058466873409659027),(1015,981870490338172944),(1022,842273745968218226),(1032,6936818045460558168178),(1036,6899902032168378056819),(1042,819735405792378934),(1046,968379483135492160),(1048,1585403422101930076),(1050,927821796849270862),(1054,981864992377716826),(1057,139104932528309),(1062,896319142465953906),(1069,117661569843281),(1073,50583642456090),(1074,12684107823),(1078,7600878297068635430960),(1082,120409074057386),(1099,9334921798841533825192),(1192,66524816007215),(1193,14430126151),(1195,8486186851289478258712),(1196,136354878128230),(1200,3383599),(1204,126453501706321),(1207,68727262240860),(1211,13825605713),(1214,175926222979119),(1215,193520154042397),(1219,13577366647032892629039),(1222,106394770402113085169139856),(1229,139104596893867),(1233,963850593868234838),(1234,3514721),(1235,414374600789917743),(1237,3449143),(1238,3383643),(1243,1134987379708313724),(1244,864771402066083904),(1245,3481903),(1247,120960977576075),(1253,120409074098311),(1261,103366643630227),(1262,3416445),(1267,1139516821147631770),(1269,14698373270),(1270,995415378779332754),(1271,7932924192900087103622),(1279,8634062628076712550547),(1281,113262583226432),(1286,9298212941231439749181),(1291,129207382007947),(1294,3481969),(1295,1892398),(1297,539799891323669417044549828634),(1299,1139544861848338604),(1300,8486484158686758821927),(1303,128108541313191),(1308,136349912072220),(1309,136354072821850),(1312,14430101639),(1320,968374534997622918),(1323,120960977617083),(1325,873796744336457862),(1327,118210050842763),(1328,14429667475),(1329,1261591),(1331,13208332681418425950255),(1334,7158178974346951868550),(1336,138553096110173),(1340,16711614569),(1342,981897978128842799),(1344,120410953179271),(1347,3481963),(1352,105563317526592),(1358,126456119214201),(1361,118209782366265),(1362,118211393020039),(1366,1139544860908855483),(1369,927847086018789423),(1376,1657393389530382384),(1381,14698602643),(1383,1058451475212533807),(1391,873798944500670602),(1392,486432744583692336),(1404,9039899997201130422428),(1407,1139539913039519898),(1411,120410617782426),(1415,8043645190834743615543),(1420,120409141239986),(1430,14429667463),(1431,1441220604597755933),(1436,14430126215),(1440,136904768413865),(1447,995409880751325339),(1451,968376736571383943),(1452,517964540790104090),(1454,139104932905173),(1459,118211392749703),(1462,1139513521673158810),(1464,7084369463005371957271),(1471,123617277192009961460531234),(1472,124806851911818),(1474,1925166),(1481,107212048482320),(1493,120410617757883),(1494,120960977551547),(1502,1139544861848600780),(1508,4362534960),(1509,468418346074177584),(1510,12765664863547799822362),(1515,14429085767),(1525,1711436585663029340),(1534,127008022642823),(1535,118210789040281),(1548,311),(1550,101167351947411),(1551,4362534959),(1555,1121502422705283248),(1563,127008022913159),(1588,515043509127709528072547041414),(1590,968376736504135827),(1593,16644243543),(1596,136904701305001),(1609,6899906535768877908119),(1610,111230326025554214737625135),(1611,873796744135131270),(1622,16644751512),(1624,117661569843278),(1628,128653061865559),(1638,1135022565288525917),(1641,113261912137782),(1670,103366643605651),(1697,136904701386921),(1699,1121521114201645228),(1707,927827294809350172),(1709,8486430115490425069607),(1716,8043483057952845250653),(1722,175926223011887),(1723,10336018567),(1746,413),(1767,432),(1768,4362567736),(1769,35738154885145),(1777,1360122824748253222),(1787,8634098644228005576842),(1791,1135020365459718191),(1806,1139544861848379573),(1809,128658297176111),(1814,139104932520117),(1819,1135020366264770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577436 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa0dbc6c10005 0xff400141b987f6 0x6f663680028377 0xa0e0c7cf0005) (w 0x2ab400141c38922 0x72652b8002838f 0xa0e5c9ff0005 0x2d5c00141cf975a)) (q (w 0x76e214800283af 0xa0efc3030005 0x29400141e38ef6 0x41e0838002814b) (w 0xa0f2cd0d0005 0x1e4c00141e78d92 0x7ae5d5800283d3 0xa0fbc20f0005))) (q (q (w 0x45c00141ff8a9e 0x82e4e58002822f 0xa107c2ab0005 0x276c001421789a6) (w 0x8763fe80028437 0xa111c8110005 0x1e3c00142259032 0x8ae58c80028453)) (q (w 0xa116c8970005 0x2134001423585aa 0x90618c8002847b 0xa121c4850005) (w 0x279c001424f8e1e 0x2ee05d800284a3 0xa00cc0190005 0x297c00140338066)))) (q (q (q (w 0x25e04b800284a7 0xa12ac7790005 0x1bc001425790ea 0x96e4f5800280df) (w 0xa0cbc1970005 0x66c001425d8936 0xd601a80028337 0xa12fc3f90005)) (q (w 0xec00142618536 0x99653680028077 0xa076c0ed0005 0x324c001402d805a) (w 0x9a6540800284cf 0xa137cb6d0005 0x14340014271870a 0x4fe09f800284e7))) (q (q (w 0xa0bcc1790005 0x11d447a400384b2 0xc5a12cc93b102e 0xb9c27f85591672) (w 0x18dc28284ea84ef 0x156430282e704ee 0x9e607f827084ef 0x5de1718177041d)) (q (w 0x1c32011c02311f5 0x16bc448427b953a 0x334c056427f9112 0x12bc5ae8092815b) (w 0x11542dd84268127 0x972140c8851116 0x63a141c04b01da 0xb62009c01301fe))))) (q (q (q (q (w 0x2e14130808d07ca 0x13f45ac40ff806a 0x2e141048052831f 0x3fe07f83e5006a) (w 0x12f46568d7702f1 0x13d4073808d006a 0x1ccc01a805307e2 0x39e07f83e51b4a)) (q (w 0x5e601a8d771959 0x1bc1ab844f0705 0x3fc01a805302f2 0x14b2037c3e501ce) (w 0x23e440d80ff89fa 0x26425e89171272 0x1374396806f01ba 0xf94073803500a6))) (q (q (w 0xc3c029406f970a 0x39c0378da50e66 0x16a037c03507ca 0x16a073c06f0416) (w 0x3fc40641798dca 0x82648288fd11d6 0x63e476818f1015 0x1cb41048357089e)) (q (w 0x5fc0858b8509ba 0x254050827b018e 0xd40bc80dd0132 0x1be03780e707ca) (w 0x124130850304b9 0x1261f28b85011a 0x49c06c86830311 0x9740678257025e)))) (q (q (q (w 0x66c01a825b0396 0x2e140378049011a 0x134658404987ca 0x28c026c053078e) (w 0x35dc20a825b08c2 0xf945c28049000a 0x892024c08d006a 0x28c00d80af04ba)) (q (w 0x1c8c02984bf024a 0x1241f2803509ba 0x97c093818881b3 0x2bc12e86e70106) (w 0x23c09a4083806a 0x55c04180cf01f2 0x1bc06c819b024a 0x1245c2876d006a))) (q (q (w 0x6e25f801a8107 0xf4057c85b026d 0x35dc09280a30036 0x20c3998723000e) (w 0x2e143b68da509ba 0xd4029806f07ca 0x35a45e640838092 0x25404c80dd020a)) (q (w 0xdc06d40cf8142 0x25fc3f5403785d6 0x6a401b80d98faa 0x2642298a270012) (w 0xde0808da50e66 0x6e05180b50035 0x3740c7804b006d 0x33c00d84bf0132)))))) (q (q (q (q (q (w 0x14c26e87230e5a 0xa840e04037806a 0x13d43f7811b045e 0x36206dc9770d7e) (w 0x369439980db025a 0x1bc01d823b006e 0x12fc04c80dd031e 0x12404183e5170a)) (q (w 0x1faa01bc03500a6 0x1afc5ac84510472 0x63c25f803714e2 0x26406e804900a6) (w 0xde01a83e50106 0x1afc4bb812d10b5 0x1db401b803d14e2 0x12401a806f170a))) (q (q (w 0xf9404180a10132 0x3bc56f825a806f 0x85c0d882648077 0xee105803b04ae) (w 0x2cc071827904c9 0x77c71680130506 0x4e037803702ee 0x83c14182670249)) (q (w 0x1266e882b30886 0x2cc0ce804b01d9 0x1740388049064a 0x2ec1f284df150e) (w 0xec5c280350eda 0x4e009803700de 0x652024c44305fd 0x37445e483250426)))) (q (q (q (w 0xd45c283e50302 0x12e15980dd00ba 0xa0c025823f0175 0x4c04a80a10092) (w 0x1bc01b803b006a 0xd613f888a8027 0x2ca01bc0f50165 0x1f9a01dc325035a)) (q (w 0x4a024c56b1ba6 0x2dc414f4013943e 0x13f451d404b90f2 0x28a2037c6bf1472) (w 0xbec45e407187b6 0x20e45d88c110f2 0x15fc14f83bd0495 0x9f40b585af0cfa))) (q (q (w 0x22ec45b88c3117a 0x65c1438e1c81b3 0x5ac3b840e782b2 0x1b60368c2681db) (w 0x20aa077c1a106bd 0x16da07ac13d08f6 0x1742080c40f0102 0x20408080b303f2)) (q (w 0x16da08dca170112 0x1fc08a85cb0826 0x198c0594135805a 0x20450b80890202) (w 0x1fe03f826e8103 0x2d04107858d145d 0x15d425a408985c6 0x316062810f037a))))) (q (q (q (q (w 0x307c371876f0219 0x114a080c8f51b4a 0x15c071407b80f6 0xb6a086c41509e6) (w 0x1712087c5490a96 0xacc107818702aa 0x6e209ec013183e 0x55e009840d04ca)) (q (w 0x6b40a281e504c5 0x4c3718325014e 0x51411240a784ca 0x14c1348acb02ef) (w 0x15c0e74179811a 0x9a408982250346 0x5fe009808d020e 0x6cc41a844f0f4d))) (q (q (w 0x296c0ad4181820a 0x14aa0c4c013030f 0x1b8c0c7c8b1048a 0x3413680d1064a) (w 0x4c26e89a50312 0x2cb40c4c5d300f6 0x4c1f4809102fe 0xf3c0c0417f8ba6)) (q (w 0x25409180a10966 0x68a0bfc05302fe 0x23411a87c504d2 0x2ff452841818026) (w 0x307410a4195818a 0x13f44d382b303f6 0x23ac45988fd101a 0x77c3798181032a)))) (q (q (q (w 0x5fc2e9801318f2 0x5e6040817882ff 0x79c5308b2d02ed 0x58c34787d8832b) (w 0x66e0508095023a 0x66c0cec0c90125 0x6540968dcf0df2 0x4c0298e2302f2)) (q (w 0x24a0bcc12902fe 0x24e06586c704b6 0x23ac459844f0071 0x4a40bf81790126) (w 0x26fc07d40938026 0x41c03c81130346 0xfa404881890026 0x1e602985d30026))) (q (q (w 0x14003826d02b5 0x1ec00980790227 0x1e9c0d940798ba6 0x5fe35b8179820a) (w 0x4840a884350cd5 0x37c0ee826d010e 0x2440bf80790452 0x24c4bb801300a6)) (q (w 0x1e62e9807b07d2 0x34c0628c3714a1 0x174c03c8c7903be 0x89203cc0930026) (w 0x6740bc408794c2 0x3cc0d68087011a 0x21e4bb828f00a6 0x4e201cc0391165))))))) (q (q (q (q (q (q (w 0xe405f86c70132 0x24c4bb8079010e 0xb1c0d140398026 0x340c340798026) (w 0x4c089801300f2 0x32e407f87d4810f 0x307c3478b0f1962 0x23411d82f3025a)) (q (w 0x4c094808701ba 0x1be426e872d093e 0x120455940879b9e 0x24613680d1064a) (w 0x244006877502b5 0x71411d40938026 0x25dc04980dd011a 0x1b0c07a8087051e))) (q (q (w 0x49205fc0131b9e 0x4c0ad80c5842e 0x8ec0ec821481a7 0x60406980dd0142) (w 0x31e40ef85d30026 0x1ec6e786f9017e 0xe431c85570ba6 0x1bdc3538d5a817f)) (q (w 0xdec29f84f501a7 0x95c19281c9035a 0x87c64b81e5011e 0x4b454881250026) (w 0x79c05f803902ee 0x35d4069853e811f 0xc940e484f5043e 0x9b41d280d108c6)))) (q (q (q (w 0x6b42d68169029e 0x4b411280e91522 0x4c57f808f000e 0x23e05f8039093e) (w 0x1c8c0bb801b0249 0xc9410d401b89ba 0x6c0c78d7501a7 0x13746e789a50df2)) (q (w 0xe400981e7011e 0x21a047c129017e 0x1f52043c03900f6 0x356c51484bf0136) (w 0x26e6e786c31bc6 0x26c0d688430381 0x35d460f83250566 0x373c37c812d1522))) (q (q (w 0x21c04780dd011a 0x2fc01c80130252 0x8a40b38138810f 0x3ca047ca5b02ee) (w 0x1c04dc225035a 0x23e00981e7011e 0x2fc047807b0125 0x23e0098087051e)) (q (w 0x1afc0d680db0489 0x23c046809901e6 0x4c043828f12ee 0x16cc0714087817e) (w 0x4c040801d04ca 0x20606281c2803b 0x269436180a7031d 0x388c00e84dd1b9e))))) (q (q (q (q (w 0x204372808f8026 0x21c7118039093e 0x2060948013017e 0x13743968135019d) (w 0x23a049c095011a 0x12040c7407d80fa 0x1f40f4832501be 0x388c00e84dd134a)) (q (w 0x1fc016401d8026 0x388c0498081003a 0xe424f80bf010e 0x29840bb401d8026) (w 0x1c2203ec1e70073 0x1d203fc9b7165e 0x120c2c4803f041a 0x13c43d68473085a))) (q (q (w 0x113c024403f8286 0x33453880ad0d7e 0x15c07e8051007e 0xe4096800d044a) (w 0x2cb4094801d0026 0x11d4461403980a6 0xe640bb403f9162 0xb1c2e980130372)) (q (w 0x752024c039093e 0x894136808182b2 0x124043c0070372 0xe424f85d3058e) (w 0x296c0dc40398026 0x712047c0130093 0xa3c3b88ab30276 0x18e411281ad12ee)))) (q (q (q (w 0x4c047800d0aae 0x242049c5d30072 0x1400382250102 0x4c01c85d30126) (w 0x20606986e28073 0x4b453080531522 0x15ac12687128123 0x13744d2871b0dc6)) (q (w 0x6c2688da50ede 0x2cb402981291522 0x79c0488177025a 0xe400e80130b2a) (w 0x24671180128037 0x20d200dc0390036 0x24e41e89b702e2 0x2be02989a5015d))) (q (q (w 0x6b4112809d01c5 0x6c147803901e6 0xa3c04d409d8026 0xe400d809d000e) (w 0x11d441a401b8026 0x28404a81b3136e 0x1b8c295856a8073 0x29c406684dd134a)) (q (w 0x276046809b8132 0x6e00e80130036 0x8600980211371 0x3a40b08de30199) (w 0x6dc0d680570222 0x49410b80e301a2 0x46c02c40bf8252 0x1dbc06688c3008a)))))) (q (q (q (q (q (w 0x3f40b640c59b4a 0xdec19280b301a2 0x1be405f828f018a 0x843638dcf0d86) (w 0x4c00d801d18f2 0x25f401f88048043 0x3040e982ad0566 0x1b94010403f80ca)) (q (w 0x4c6e786f9007e 0x26e2010c01b003a 0x4f40624065814e 0x1b0c3638065017e) (w 0x846e786f9007e 0x1b94009801d0036 0x4c00e809d0036 0x13d43f688b48037))) (q (q (w 0x1140fa852700b2 0x1dbc26e89a50f7a 0x176400d401d9b4a 0x21e43b08a668043) (w 0x57437183af1176 0x10ec05c83a70272 0x6c20681250026 0xfe010826b0e9a)) (q (w 0x12043de824503e9 0x344192803f00f2 0x137413689a50452 0x89403d840d00ae) (w 0x6c00985d50346 0xd240138952807f 0x26e40b5812503ce 0x1f5202cc8bb10f2)))) (q (q (q (w 0x25f415e87f9165e 0xa3c038877080cb 0x2e401a80650252 0x4940f3840d035a) (w 0x26940098177044a 0x1e66e786f909ba 0x27603981470179 0x6c009807900b1)) (q (w 0x13a02cc03f0042 0x79c20682c7051e 0x1fa027c8c31372 0x11a03cc129058e) (w 0x29c429a84c314f2 0x1edc0938713141a 0x27409281e7081a 0x120419e83250566))) (q (q (w 0x373c4d286f900f2 0xfc02c804f09ba 0xfe010801b0026 0x3400985d5030d) (w 0x17545b880d8801b 0x230c43c801d025a 0x9ac3a68dcf0daa 0x2984029800d0102)) (q (w 0xfc010801b0026 0x6e403d826c801b 0x175401a401d8baa 0xcf40768024806b) (w 0xd40328129051e 0x1be411281ad1522 0x2d4029801d1b9e 0x140038125165a))))) (q (q (q (q (w 0x6c0098021001a 0x119c36580e0800f 0x1ea410f845716b2 0x5e43768d6910c6) (w 0x37408e810502c6 0x2340508099012a 0x7651188b4801b 0x19ac0f7802b169d)) (q (w 0x70431581f10756 0xc941598649014a 0x25400986e3183e 0x2842ea807b04da) (w 0x18414a84c28043 0x19ac306877109ea 0x7040f8899b035a 0x120419e8325014a))) (q (q (w 0x269400e8021051e 0x1ec2ec826d09ba 0x28404c80dd0baa 0x18e40068a4100a6) (w 0x6c003808d0026 0x24641a0880e8043 0x29c400e8b590dc6 0x6c52080530042)) (q (w 0x34046809901ba 0x1e0098639000e 0x76c0d1808903bd 0xa400985d50bb2) (w 0x55a006c01b000e 0x18c46140218baa 0x6b405e40259166 0x4940b082a71bc6)))) (q (q (q (w 0x307c19282b3041e 0x373c36180130dc6 0x1b1c26e89a5004a 0x6c00680290042) (w 0x2d644d1400d800e 0x2840828d6914a2 0x37404a808d0132 0x6c0038029001a)) (q (w 0x2e44d28830800f 0x73c09284dd09ea 0x5dc112805701d2 0xb34460400d800e) (w 0x594152401b831e 0x6c010c2b10aae 0x1c00684dd134a 0x1c639400d8026))) (q (q (w 0x2984029402582ce 0x32b2006c00d004a 0x3409280c9016a 0x1764041400d800e) (w 0x79c4168124804b 0x4c135874d004a 0x14a012c00d000e 0x1c4608025097a)) (q (w 0x2e404f8c1e804b 0x940038013024a 0x103404081768053 0x162c294402b8026) (w 0x8441b282d712a2 0x1edc14781271792 0x26940298125058e 0x86c04e403589ba)))))))) (q (q (q (q (q (q (q (w 0xac3718325006a 0x1c00980250052 0x31cc029400d801a 0x340928b2d016a) (w 0x840c7400d800e 0x58a010c4dd134a 0x9603b811d12a2 0x7600e8a4100a5)) (q (w 0xd9429881fd0b15 0xa626e89a5183e 0x4b4015c45905ad 0xa410f8c1f01ae) (w 0x2640108025003a 0x4c00680dd011a 0x12f4459400d800e 0x3400380971182))) (q (q (w 0x23e425e88ea803b 0x1b1c02d855702ca 0x7400680070026 0x1c2ec805a803b) (w 0x34372800d003a 0x280c12286be803b 0x9604281d68043 0x25dc0fe83571211)) (q (w 0x87c0128cad025a 0x25405084c10026 0x23404c8021001a 0x62010c007003a) (w 0x2842608021154a 0x1c006801d012a 0x360f38176800f 0xd9c25f81a10fb9)))) (q (q (q (w 0x1b54029804d1962 0x66135874d1b9e 0x4c2068c970371 0x861dc80ee803b) (w 0x40a012c05d00f9 0x14c019812b0262 0x94003803580ba 0x1c02e800d02ce)) (q (w 0x39c1368250801b 0x1b4162403f80ba 0x73a023cd43044e 0x52c0bb8057099e) (w 0x11a026c00700ba 0x1b4007404781fa 0x350c0238037044e 0x13744d2898c808f))) (q (q (w 0x134098808f008e 0x4bc0068013007e 0x25dc2c24047800e 0x11c0068090809b) (w 0x2ba027ca61008f 0x13740238167020e 0x4c006804f0066 0x36596800700ba)) (q (w 0x14c019812b0205 0x4c4097805d001a 0x64401c400d800e 0x2540038147028a) (w 0x67201cc00d0142 0x3401c86b7011a 0x1dbc3d38c94808f 0x25dc6ab80471b4a))))) (q (q (q (q (w 0x1adc04680130132 0x1c01c8131001a 0x340468099009a 0x73201cc0070262) (w 0x11e538812f16b2 0x26401c803300a6 0x17400680dd011a 0x94003400d800e)) (q (w 0x7412d4025965a 0x3c410d803e8073 0xe201fc0070026 0xa442c74039965a) (w 0x373c36a86bf12d2 0x29c429e826b0e9a 0x13744d2821100e2 0x8c43e8404f80ba))) (q (q (w 0x1c402784d703ea 0x13744d28a710422 0x17406a826b0e9a 0x4c2ec803f0072) (w 0x4ac0988025025e 0x32012c007001a 0x2f5c431403f8baa 0x3740828d6900aa)) (q (w 0x2340508099012a 0x9401f8a410bb2 0x34003805d0026 0x1741f58124801b) (w 0xfc0098049004b 0x940438007001a 0x1c02e8013007e 0x264023403f801a)))) (q (q (q (w 0x14c01f80dd011a 0x1c02e800d0066 0x2f2403482d6800f 0x2f2006c28f054a) (w 0x1ac0c585ab037e 0xa240ff82f50cce 0xa5c20f8683034e 0xaf401087f0807f)) (q (w 0x1d3439089ab0026 0x11e00381ae8043 0x13a200fc007003d 0x33404686bf09ea) (w 0x7e003801f1406 0x19dc024c24708d1 0x7c2fe404f8596 0x7c5488052803f))) (q (q (w 0x431780cc803f 0x25c10e802d011a 0x7e003801f0196 0x174c6a38b810485) (w 0x70c00982550266 0x872016c00701d6 0x3ac046825715be 0x12fc4594055800e)) (q (w 0x7e2fe87e1003e 0x5bc06480730005 0x23417381f30cee 0x209427d87268007) (w 0x32441e849d0356 0x21940f440598186 0x26c092405980b2 0x101400f801300b2)))))) (q (q (q (q (q (w 0x21b400380030ba6 0x166009801f043e 0x96c05180190025 0x25f200cc0590ba6) (w 0x373c39b86f90042 0x113c00980ad026e 0x32c404d8a63003e 0x14c01f80190ba6)) (q (w 0x66009800700b2 0x4c00f85d30561 0x67c03a40198032 0x16244bb8631034a) (w 0xf0c21a842f15c2 0x19a43178bbd064a 0x11c11980010b72 0x1c10f841f00f6))) (q (q (w 0xfd44d340218026 0x2c1c07d84f508ee 0xb9c1b184e90cbe 0xfe0038013011a) (w 0x26940948069069d 0x25f44d386f714e2 0xaf40564059889e 0x1fcc30187ea80c3)) (q (w 0xfc02c80610ff2 0x7c00c80210026 0x4a471b8236807f 0x277450e8ac112ee) (w 0x23d434786f10dea 0xfc3f3887f11f6 0x7c10f80190042 0x47c0af40218026)))) (q (q (q (w 0x81c583805701ee 0x234173847909d2 0x4c0108e22807f 0x148c00940218032) (w 0x186003801f00b3 0x113c25f87d70389 0x40447d4063843e 0x18e10f80631066)) (q (w 0x18403185571c45 0x7c31c802100a6 0x4a00cc0190026 0x27c00f8021983e) (w 0x193c10340198032 0x612030c08d02be 0x77c0be80638b86 0x10fc6344069800e))) (q (q (w 0xdc41d1842d02aa 0x5d43b680690a4a 0x112c08f813915f2 0x144192810d039e) (w 0x1408481ed00ae 0x23402a82570456 0x64075801f0026 0x6b46f14005800e)) (q (w 0x5ec377827112c2 0x27bc085897d02c2 0x4c0658aa30842 0x1c12a80eb0386) (w 0x27b433740518ba6 0x7fc14581d10b56 0x3940bd82fd04e2 0x2e0402d810b055a))))) (q (q (q (q (w 0xb42e980510176 0x7c00981c304aa 0x14003801901d6 0x37dc0cc838a805b) (w 0x6e408582ad0142 0x3ac00982530196 0x7fa028c0070032 0xacc0c2827302fa)) (q (w 0x14405d876d183e 0x6400f8013005a 0x269a016c005000e 0xab404c82b314e2) (w 0x4c0658051843a 0x15600381f701d6 0x7dc07580510025 0x64002802d000e))) (q (q (w 0x15cc0314051803e 0x2e0419281c30eda 0x2ec02880c70446 0x3ac00f802d00aa) (w 0x1600280070032 0x175400240198bb2 0x58c5b3803c803f 0x64c013812504b6)) (q (w 0x1c009841f0da2 0x91c025402d8eda 0x103402781b900a6 0x7dc43c8013011a) (w 0x12e0038005086e 0x1dbc45b800700cd 0x16ec45a8da50f32 0xb431c88c3117a)))) (q (q (q (w 0x3064025402d9176 0x21e445d802d02d6 0x1db4009843703ee 0x1c0028019003e) (w 0x12e0038058805b 0x13e15e8957053d 0x13c448896f1115 0x13d46e78c1f0daa)) (q (w 0x9c17c81c90c1a 0x6e409282470146 0x10dc0fb808d081a 0x12c003876d0026) (w 0x1400c801f005a 0x120401d8770809f 0x2640948071051e 0x1c21b81f700ca))) (q (q (w 0x13c6d287330dde 0x4c002802d0096 0x11fc140403b8032 0x261c16d8b7f0afa) (w 0x222c10c85bb0402 0xec3ee88891122 0x1e64361810f01ea 0x7dc6d28dcf0ede)) (q (w 0x1c0098639086e 0x1400c802d0096 0x814029401f803e 0x7dc43c809f0752) (w 0x23040038005086e 0x4c00c88bb003e 0x7c04f80208033 0x1c002843703ee))))))) (q (q (q (q (q (q (w 0x11c00040058032 0x65a000c0070d56 0x660028013022e 0xd8c1738b0700bd) (w 0x11c425a401f800e 0x6440a683c90246 0x10ac11680fb02a6 0xd7408a85c90b52)) (q (w 0x4fc33581e9038e 0xc00280f104ea 0x4c40264021800e 0x4ac00180210baa) (w 0x12010c005000e 0xb601085d5006a 0x62ec80f10001 0xda00fc08d003d))) (q (q (w 0x1adc0dd800f01fa 0x1c12780131a86 0xde3098530801f 0x118411080b10f8d) (w 0xf3c4bb84b51582 0x18340a481310192 0x28744ee824917d6 0x1ccc39c8735135a)) (q (w 0x37404a80a1006e 0x176406a8013001e 0x1c095801f14e2 0x176401a40018002) (w 0x6002802d0002 0x3c420f86050ce9 0xe401f400f8a3e 0x388a00fc007011a)))) (q (q (q (w 0xd601680130002 0x1afc4b784590fa5 0x49401382f90c1a 0x29c43b680d50262) (w 0x5a013c0070256 0x1afc22c8a410262 0x9c04a80070482 0x5e0958a710eda)) (q (w 0x147c007801f006a 0x1db400280070256 0xd9a00fc02d0002 0x91c051829f02d6) (w 0x23420681b9024a 0x400f826b1356 0x9e01a8013005a 0x6e403880490249))) (q (q (w 0xcc00980250262 0x149c3d7402580ba 0xa7c05487f90fd6 0x1b9c123813100e2) (w 0x26ac01380250142 0x14c6d2826b0e66 0x43b6801f0066 0x14016805d000e)) (q (w 0x333441840018026 0x23403082e701e2 0x4c44bb806e803f 0x3694399812b003e) (w 0x176400fc007000a 0xb4000801e804b 0x12bc0b58468803f 0x6d44ac824708e2))))) (q (q (q (q (w 0x4c13589ab0032 0x140168001004a 0x9dc00b4019800e 0x943b6801f0032) (w 0xb4000805d000e 0x60008cad000a 0x4c2ec837f10fd 0x5cc3dc401780ba)) (q (w 0x4c00788910262 0x1c095808b1106 0x1334447400f80ba 0x8406a876d001e) (w 0x1402e87dd002e 0x12fc029400f8002 0x17400087dd001e 0x172c3114001800a))) (q (q (w 0x17c40d383e703fe 0x1c14b8001000e 0x14241bb8b2e800b 0xf40208512801f) (w 0x1c2f286d101f2 0x1c05c8676802f 0x2d400e40198002 0x1ccc055401d84b6)) (q (w 0x7e3718da50682 0x176428981e10079 0x4c023841f0326 0x4b40224021800e) (w 0x22f44618da50ede 0x37fa012c0130002 0x25dc10f82590eaa 0x40968127004f)))) (q (q (q (w 0x35dc0dd402d8026 0x940168033881a 0x40038013011a 0xc2012c5d30042) (w 0x22f446188b502e6 0x4a016c0010026 0x49c096802d004e 0x942e980210002)) (q (w 0x7400640218bb2 0x6402984a1025a 0x842e98001011a 0x176400d40198026) (w 0x640108da50e66 0x4c096800c8033 0x4b4000400d8002 0x642ec800c8037))) (q (q (w 0x234019400d8042 0x6600080070026 0x143b68e23002e 0x23ca002c00d0026) (w 0x15ec27e89a50a56 0x25f45e58d570dee 0x13f43b94017857e 0x5c43f88011112)) (q (w 0x49c001856f14fa 0x25dc1478001000e 0x5e009800d1566 0x5c02984bd0add) (w 0x6c0098005002f 0x860938000803b 0x2aca00ec5d50039 0x1400d800d0562)))))) (q (q (q (q (w 0x116439240258026 0xa3c45d88c10f7a 0xcf40158028804f 0x6c0128019004e) (w 0x4c0028021003a 0x2b3c0094005801a 0x142c4be401d8036 0xf0439f85790df2)) (q (w 0xc53880130a62 0xa3c0038001024e 0x7400980050036 0x40938d568007) (w 0xc0118013001e 0x1400d8977003a 0x5a001c5d5001a 0x175400980030036))) (q (q (w 0xc00680908007 0x7c0a0881c801b 0x1c5388a0d0422 0x43c6d287330902) (w 0x8400984df143a 0xb426f89bb01ea 0x4c00d8003000a 0x1400c800c800b)) (q (w 0x374408c40038006 0x9540c68a71064a 0x60c5ff80bb0eda 0x1304004823d025a) (w 0x26405082b305c2 0x10c21b8095011a 0x42c10e82ad0dae 0xc07580b703ee)))) (q (q (q (w 0x2001c001000e 0x2c000c003025e 0x161ca80008007 0x2003c3910001) (w 0x5400040098022 0x361c980008017 0x24001800b00e5 0x24c0f18d68801f)) (q (w 0x2694463844f0d7e 0x2400781eb09ba 0x34002800b0006 0x78c47440118002) (w 0x35a401740139ad2 0x240f58129088a 0x1c008800b0006 0x1afa003c005001a))) (q (w 0x7ac46782030026 0x2c0018009001e 0x116400680050002 0xc00080071726) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  intro h7 h31 h44 h48 h55 h56 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3944,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u7 Z1132 7),Z1877,Z2948⟩,⟨⟨(R u1 Z426 1),Z4039,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),Z2112,Z3327⟩,⟨⟨(R u79 Z658 79),Z4117,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1452,(R u48 Z2341 48),Z3635⟩,⟨Z961,(R u80 Z1646 80),(R u56 Z2664 56),Z3839⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1192 56),(R u34 Z1916 34),Z2992⟩,⟨⟨(R Z510 u66 66),Z4058,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1369,(R u44 Z2172 44),Z3488⟩,⟨⟨Z722,Z4144,Z722,Z722⟩,(R Z1498 u125 125),(R Z2378 u112 112),Z3719⟩,⟨(R u82 Z1008 82),(R u98 Z1732 98),(R (R Z2722 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4003,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1231 u120 120),(R u119 Z1987 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4077,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1402,(R u44 Z2231 44),Z3540⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4167,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1516,Z2538,Z3765⟩,⟨Z1048,Z1770,Z2762,Z3905⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4021,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1268,Z2064,Z3222⟩,⟨⟨Z626,Z4098,Z626,Z626⟩,Z1428,(R Z2302 u61 61),Z3593⟩,⟨Z917,Z1541,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u18 Z1083 18),(R u44 (R u34 Z1813 34) 44),(R u56 Z2871 56),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,Z1887,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1325 82),(R u44 (R u34 Z2119 34) 44),Z3335⟩,⟨⟨Z664,Z4122,Z664,Z664⟩,(R (R Z1469 u31 31) u61 61),(R u48 Z2345 48),Z3642⟩,⟨Z967,(R u34 (R u1 Z1663 1) 34),Z2682,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,(R u98 Z1937 98),Z2998⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,(R Z1388 u95 95),Z2211,Z3495⟩,⟨⟨(R u80 (R u79 Z805 79) 80),Z4150,(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,Z1502,(R u63 (R u48 Z2388 48) 63),Z3735⟩,⟨(R u82 Z1012 82),(R u98 Z1740 98),(R u119 Z2730 119),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4007,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1236,(R u48 Z2013 48),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4081,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1407,(R u48 (R u44 Z2240 44) 48),Z3559⟩,⟨(R u82 (R u65 Z866 65) 82),Z1526,(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨Z1058,Z1781,Z2787,Z3910⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4026,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1280,Z2076,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z640 u15 15),Z4102,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1433,Z2320,Z3602⟩,⟨Z934,Z1547,(R u119 Z2621 119),Z3813⟩,⟨(R u18 Z1094 18),(R u98 Z1837 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3953,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1176 u71 71) u95 95),Z1899,Z2969⟩,⟨⟨(R u65 Z449 65),Z4049,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,(R u44 (R u34 Z2132 34) 44),Z3384⟩,⟨⟨Z691,Z4127,Z691,Z691⟩,Z1478,Z2362,Z3661⟩,⟨(R u18 Z981 18),(R u98 (R u65 Z1689 65) 98),(R Z2696 u120 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1203,(R u98 Z1948 98),Z3013⟩,⟨⟨Z541,Z4067,Z541,Z541⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2220 u108 108) u123 123),Z3506⟩,⟨⟨(R u80 (R u79 Z811 79) 80),Z4155,(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,Z1507,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3756⟩,⟨Z1027,Z1751,(R u119 Z2739 119),Z3896⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4013,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1248,(R u48 Z2020 48),Z3177⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,Z1418,Z2276,Z3575⟩,⟨(R u82 Z903 82),Z1530,(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨Z1070,Z1793,(R Z2805 u120 120),Z3916⟩⟩,⟨⟨⟨Z353,Z4031,Z353,Z353⟩,(R u18 Z1290 18),Z2086,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u79 Z648 79),Z4107,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1439,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z938,Z1552,(R u119 Z2632 119),Z3827⟩,⟨(R u82 Z1109 82),Z1854,Z2912,Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z3958,Z88,Z88⟩,Z1187,Z1905,Z2978⟩,⟨⟨Z471,Z4053,Z471,Z471⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2160 98),Z3410⟩,⟨⟨(R u80 Z701 80),Z4132,(R u80 Z701 80),(R u80 Z701 80)⟩,(R Z1494 u95 95),Z2374,Z3684⟩,⟨(R u82 Z998 82),(R u34 Z1719 34),Z2707,Z3873⟩⟩,⟨⟨⟨Z176,Z3996,Z176,Z176⟩,Z1214,Z1959,Z3071⟩,⟨⟨(R u79 Z545 79),Z4072,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1398,(R u44 Z2226 44),Z3524⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z4160,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,Z1512,Z2512,Z3761⟩,⟨Z1039,Z1763,Z2753,Z3901⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4017,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1260,(R u56 (R u48 Z2031 48) 56),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u80 Z597 80),Z4092,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1424,Z2294,Z3585⟩,⟨(R u82 Z910 82),Z1535,Z2597,Z3800⟩,⟨Z1075,(R u44 (R u34 Z1801 34) 44),(R u127 (R u119 Z2849 119) 127),Z3921⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4035,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1302 18),Z2102,Z3321⟩,⟨⟨Z653,Z4112,Z653,Z653⟩,Z1444,(R u48 Z2331 48),Z3619⟩,⟨Z949,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2647,Z3831⟩,⟨(R u82 Z1120 82),Z1867,(R (R Z2933 u59 59) u61 61),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3945,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u7 Z1135 7),Z1880,Z2958⟩,⟨⟨Z429,Z4040,Z429,Z429⟩,(R u82 Z1319 82),Z2114,Z3328⟩,⟨⟨(R u79 Z659 79),Z4118,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1453,(R u48 Z2342 48),Z3637⟩,⟨Z963,(R u80 Z1649 80),(R u56 Z2665 56),Z3841⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,(R u34 Z1917 34),Z2994⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,Z1370,(R u44 Z2174 44),Z3489⟩,⟨⟨(R u80 (R u79 Z751 79) 80),Z4147,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,(R (R Z1499 u95 95) u125 125),(R Z2379 u112 112),Z3722⟩,⟨(R u82 Z1009 82),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨Z194,Z4004,Z194,Z194⟩,(R Z1232 u120 120),(R u119 Z1996 119),Z3112⟩,⟨⟨(R u79 Z551 79),Z4078,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1403,(R u44 Z2233 44),Z3543⟩,⟨(R u82 (R u65 Z859 65) 82),Z1519,Z2539,Z3771⟩,⟨Z1051,Z1777,(R u56 Z2767 56),Z3906⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4022,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1273,Z2065,Z3223⟩,⟨⟨Z628,Z4099,Z628,Z628⟩,Z1429,Z2307,Z3594⟩,⟨Z922,Z1542,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R u18 Z1087 18),(R u98 Z1826 98),(R u56 Z2872 56),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u119 Z1159 119),Z1892,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4045,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R u34 Z2125 34),Z3337⟩,⟨⟨Z669,Z4123,Z669,Z669⟩,(R (R Z1470 u31 31) u61 61),Z2348,Z3644⟩,⟨Z970,(R u34 (R u1 Z1666 1) 34),Z2683,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1200 56),(R u98 Z1938 98),Z3003⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,(R (R Z1389 u95 95) u123 123),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3496⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4151,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,Z1503,(R u63 (R u48 Z2390 48) 63),Z3738⟩,⟨Z1021,(R u98 Z1742 98),Z2733,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4008,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,(R u56 Z2014 56),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u79 Z557 79),Z4082,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1411,(R u48 (R u44 Z2241 44) 48),Z3564⟩,⟨(R u18 (R Z900 u2 2) 18),Z1527,(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨Z1063,Z1789,Z2788,Z3912⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4027,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1282,Z2077,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u79 Z645 79),Z4103,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1436,(R (R Z2323 u111 111) u125 125),Z3604⟩,⟨Z935,Z1549,Z2623,Z3817⟩,⟨(R u82 Z1103 82),(R u98 Z1841 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z1900,Z2971⟩,⟨⟨(R u65 Z450 65),Z4050,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R u34 Z2134 34),Z3385⟩,⟨⟨(R Z694 u16 16),Z4128,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1479,Z2363,Z3665⟩,⟨(R u18 Z983 18),(R u98 (R u65 Z1692 65) 98),(R Z2699 u120 120),Z3861⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3993,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1210,(R u98 Z1949 98),Z3015⟩,⟨⟨Z542,Z4068,Z542,Z542⟩,Z1394,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3517⟩,⟨⟨(R u80 Z814 80),Z4156,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1508,Z2488,Z3758⟩,⟨Z1032,Z1752,(R u119 Z2742 119),Z3898⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4014,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1251,(R u56 Z2021 56),Z3194⟩,⟨⟨(R u44 Z574 44),Z4089,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1420,Z2281,Z3577⟩,⟨(R u82 Z906 82),Z1532,(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨Z1071,Z1795,(R u127 (R u119 Z2843 119) 127),Z3917⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4032,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u18 Z1293 18),Z2091,Z3317⟩,⟨⟨Z650,Z4108,Z650,Z650⟩,Z1440,(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z940,Z1606,(R u119 Z2633 119),Z3828⟩,⟨(R u82 Z1113 82),Z1855,Z2921,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u56 Z1189 56),(R u34 Z1906 34),Z2989⟩,⟨⟨(R Z483 u2 2),Z4054,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2161 98),Z3417⟩,⟨⟨(R u80 Z710 80),Z4141,(R u80 Z710 80),(R u80 Z710 80)⟩,(R (R Z1495 u95 95) u125 125),Z2375,Z3686⟩,⟨(R u82 Z999 82),(R u34 (R Z1729 u2 2) 34),Z2710,Z3874⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3997,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1216,(R u7 Z1962 7),(R u44 Z3085 44)⟩,⟨⟨Z546,Z4073,Z546,Z546⟩,Z1399,(R u48 (R u44 Z2228 44) 48),Z3536⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4161,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1513,Z2513,Z3762⟩,⟨Z1043,Z1765,(R u56 Z2755 56),Z3902⟩⟩,⟨⟨⟨Z275,Z4018,Z275,Z275⟩,Z1262,Z2041,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z615 u108 108),Z4093,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1425,(R Z2297 u61 61),Z3587⟩,⟨(R u82 Z912 82),Z1536,Z2598,Z3801⟩,⟨Z1076,(R u34 Z1802 34),(R u127 (R u119 Z2850 119) 127),Z3922⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4036,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),Z2103,Z3323⟩,⟨⟨Z654,Z4113,Z654,Z654⟩,Z1445,(R u48 Z2332 48),Z3620⟩,⟨Z951,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u56 Z2652 56),Z3832⟩,⟨(R u82 Z1121 82),Z1868,(R (R Z2934 u59 59) u61 61),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3946,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u7 Z1141 7),Z1882,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),Z2115,Z3331⟩,⟨⟨(R u79 Z660 79),Z4119,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1455,(R u48 Z2343 48),Z3639⟩,⟨Z964,(R (R Z1654 u95 95) u128 128),Z2671,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1197 56),(R u34 Z1922 34),Z2995⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,Z1375,(R u44 Z2179 44),Z3491⟩,⟨⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z4148,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,Z1500,(R Z2381 u112 112),Z3726⟩,⟨(R u82 Z1010 82),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4005,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1233 u120 120),(R (R Z2006 u71 71) u111 111),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z554,Z4079,Z554,Z554⟩,Z1404,(R u48 (R u44 Z2235 44) 48),Z3550⟩,⟨(R u82 (R u65 Z862 65) 82),Z1521,Z2541,Z3773⟩,⟨Z1052,Z1779,(R u56 Z2768 56),Z3907⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4023,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1274,Z2067,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z637,Z4100,Z637,Z637⟩,Z1430,Z2309,Z3595⟩,⟨Z924,Z1545,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R u18 Z1088 18),(R u98 Z1828 98),(R u56 Z2875 56),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3950,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1162 119),Z1893,Z2965⟩,⟨⟨(R u65 Z446 65),Z4047,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R u44 (R u34 Z2128 34) 44),Z3339⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,(R (R Z1471 u31 31) u61 61),Z2354,Z3649⟩,⟨(R u18 Z971 18),(R u34 (R u1 Z1668 1) 34),Z2693,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3988,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1201 56),(R u98 Z1942 98),Z3004⟩,⟨⟨Z532,Z4065,Z532,Z532⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2218 u108 108) u111 111),Z3498⟩,⟨⟨(R u80 (R u79 Z808 79) 80),Z4152,(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,Z1504,(R u63 Z2396 63),Z3739⟩,⟨Z1023,(R u98 (R Z1745 u66 66) 98),Z2736,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4011,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,(R u56 Z2017 56),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z558,Z4083,Z558,Z558⟩,Z1412,(R u48 (R u44 Z2242 44) 48),Z3572⟩,⟨(R u82 Z901 82),Z1528,(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨Z1064,Z1790,(R Z2800 u120 120),Z3913⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4028,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,Z1285,Z2080,(R Z3228 u125 125)⟩,⟨⟨(R u79 Z646 79),Z4104,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1437,(R Z2324 u111 111),Z3613⟩,⟨Z936,Z1550,(R u119 Z2626 119),Z3823⟩,⟨(R u82 Z1107 82),(R Z1850 u108 108),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1184,Z1901,Z2972⟩,⟨⟨(R u65 Z452 65),Z4051,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1343,(R u98 Z2148 98),Z3390⟩,⟨⟨(R Z695 u16 16),Z4130,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1481,Z2364,Z3680⟩,⟨(R u18 Z985 18),(R u98 (R u65 Z1694 65) 98),Z2700,Z3866⟩⟩,⟨⟨⟨Z173,Z3994,Z173,Z173⟩,Z1211,(R u98 Z1950 98),Z3016⟩,⟨⟨(R u79 Z543 79),Z4069,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1395,(R (R Z2222 u111 111) u123 123),Z3519⟩,⟨⟨(R u80 Z815 80),Z4157,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1509,Z2499,Z3759⟩,⟨Z1037,Z1754,Z2745,Z3899⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4015,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1254,(R u56 (R u48 Z2025 48) 56),Z3195⟩,⟨⟨(R u44 Z575 44),Z4090,(R u44 Z575 44),(R u44 Z575 44)⟩,Z1421,Z2283,Z3579⟩,⟨(R u82 Z907 82),Z1533,(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨Z1072,Z1796,(R u127 (R u119 Z2846 119) 127),Z3918⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4033,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1297 18),Z2093,Z3318⟩,⟨⟨Z651,Z4109,Z651,Z651⟩,Z1441,Z2329,Z3617⟩,⟨Z941,Z1617,(R u119 Z2639 119),Z3829⟩,⟨(R u82 Z1114 82),Z1860,Z2922,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1190,(R u34 Z1910 34),Z2990⟩,⟨⟨(R Z507 u66 66),Z4055,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2163 98),Z3446⟩,⟨⟨(R u80 Z711 80),Z4142,(R u80 Z711 80),(R u80 Z711 80)⟩,(R (R Z1496 u95 95) u125 125),(R Z2376 u112 112),Z3697⟩,⟨(R u82 Z1000 82),(R u98 Z1730 98),Z2719,Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1225,(R u7 Z1971 7),(R u44 Z3087 44)⟩,⟨⟨Z547,Z4074,Z547,Z547⟩,Z1400,(R u48 (R u44 Z2229 44) 48),Z3538⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4165,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1514,Z2525,Z3763⟩,⟨Z1044,Z1766,(R u56 Z2756 56),Z3903⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4019,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1264,Z2044,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z618,Z4094,Z618,Z618⟩,Z1426,(R Z2299 u61 61),Z3589⟩,⟨(R u82 Z914 82),Z1539,Z2604,Z3803⟩,⟨(R u18 Z1077 18),(R u44 (R u34 Z1810 34) 44),(R u127 (R u119 Z2852 119) 127),Z3923⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4037,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),Z2106,Z3324⟩,⟨⟨(R u79 Z656 79),Z4114,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1446,(R u48 Z2333 48),Z3632⟩,⟨Z952,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u56 Z2653 56),Z3835⟩,⟨Z1126,Z1872,(R (R Z2935 u59 59) u61 61),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),Z1886,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4043,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),Z2116,Z3333⟩,⟨⟨Z663,Z4121,Z663,Z663⟩,Z1464,(R u48 Z2344 48),Z3641⟩,⟨Z966,Z1659,Z2681,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1198 56),(R u98 Z1936 98),Z2997⟩,⟨⟨Z520,Z4062,Z520,Z520⟩,Z1381,(R Z2196 u59 59),Z3493⟩,⟨⟨(R u80 (R u79 Z804 79) 80),Z4149,(R u80 (R u79 Z804 79) 80),(R u80 (R u79 Z804 79) 80)⟩,Z1501,(R u63 (R u48 Z2385 48) 63),Z3733⟩,⟨(R u82 Z1011 82),(R u98 Z1739 98),(R u119 Z2727 119),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4006,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1235,Z2011,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u79 Z555 79),Z4080,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1406,(R u48 (R u44 Z2236 44) 48),Z3553⟩,⟨(R u82 (R u65 Z864 65) 82),Z1525,(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨Z1057,Z1780,Z2778,Z3908⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4024,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1277,Z2070,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z638,Z4101,Z638,Z638⟩,Z1432,Z2311,Z3596⟩,⟨Z926,Z1546,(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R u18 Z1089 18),(R u98 Z1829 98),(R u56 Z2878 56),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u119 Z1168 119),Z1898,Z2966⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R u44 (R u34 Z2131 34) 44),Z3341⟩,⟨⟨Z681,Z4126,Z681,Z681⟩,(R (R Z1473 u31 31) u61 61),Z2361,Z3651⟩,⟨(R u18 Z972 18),(R u34 (R u1 Z1669 1) 34),(R Z2694 u120 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1202 56),(R u98 Z1943 98),Z3007⟩,⟨⟨(R u79 Z539 79),Z4066,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1392 u95 95) u123 123),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3505⟩,⟨⟨(R u80 (R u79 Z809 79) 80),Z4153,(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,Z1506,(R u48 (R u44 Z2446 44) 48),Z3745⟩,⟨Z1025,Z1746,(R u119 Z2738 119),Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4012,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,(R u56 (R u48 Z2019 48) 56),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z562,Z4084,Z562,Z562⟩,Z1413,(R u44 Z2247 44),Z3574⟩,⟨(R u82 Z902 82),Z1529,(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨Z1069,Z1792,(R Z2802 u120 120),Z3915⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4029,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1286,Z2083,(R Z3229 u128 128)⟩,⟨⟨(R u79 Z647 79),Z4106,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1438,(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z937,Z1551,(R u119 Z2627 119),Z3826⟩,⟨(R u82 Z1108 82),Z1852,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3956,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u56 Z1186 56),Z1903,Z2977⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,Z1344,(R u98 Z2151 98),Z3395⟩,⟨⟨(R u80 Z698 80),Z4131,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1490,Z2365,Z3683⟩,⟨(R u82 Z997 82),(R u98 (R u65 Z1695 65) 98),Z2706,Z3868⟩⟩,⟨⟨⟨Z175,Z3995,Z175,Z175⟩,Z1213,Z1958,Z3017⟩,⟨⟨(R u79 Z544 79),Z4071,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1397,(R u48 (R u44 Z2224 44) 48),Z3521⟩,⟨⟨(R u80 Z817 80),Z4159,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1510,Z2511,Z3760⟩,⟨Z1038,Z1756,(R Z2751 u125 125),Z3900⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4016,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,(R u56 (R u48 Z2028 48) 56),Z3197⟩,⟨⟨(R u44 Z581 44),Z4091,(R u44 Z581 44),(R u44 Z581 44)⟩,Z1423,Z2285,Z3582⟩,⟨(R u82 Z909 82),Z1534,Z2594,Z3799⟩,⟨Z1074,Z1799,(R u127 (R u119 Z2847 119) 127),Z3920⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4034,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1299 18),Z2096,Z3319⟩,⟨⟨Z652,Z4111,Z652,Z652⟩,Z1443,(R u48 Z2330 48),Z3618⟩,⟨Z948,(R (R Z1628 u31 31) u64 64),(R Z2644 u123 123),Z3830⟩,⟨(R u82 Z1115 82),Z1866,Z2932,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u56 Z1191 56),(R u34 Z1911 34),Z2991⟩,⟨⟨(R Z509 u66 66),Z4057,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2170,Z3458⟩,⟨⟨(R u80 Z713 80),Z4143,(R u80 Z713 80),(R u80 Z713 80)⟩,(R (R Z1497 u95 95) u125 125),(R Z2377 u112 112),Z3703⟩,⟨(R u82 Z1007 82),(R u98 Z1731 98),(R (R Z2721 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4002,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1230 u120 120),(R Z1979 u55 55),(R u44 Z3091 44)⟩,⟨⟨Z548,Z4076,Z548,Z548⟩,Z1401,(R u48 (R u44 Z2230 44) 48),Z3539⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4166,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1515,Z2537,Z3764⟩,⟨Z1046,Z1768,(R u56 Z2757 56),Z3904⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4020,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1265,(R (R Z2063 u112 112) u120 120),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z624,Z4097,Z624,Z624⟩,Z1427,(R Z2300 u61 61),Z3591⟩,⟨(R u82 (R Z916 u66 66) 82),Z1540,Z2610,Z3805⟩,⟨(R u18 Z1081 18),(R u34 Z1811 34),(R (R u119 Z2855 119) u120 120),Z3924⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4038,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1311,Z2109,Z3325⟩,⟨⟨(R u79 Z657 79),Z4116,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1447,Z2339,Z3633⟩,⟨Z960,(R u80 Z1644 80),(R u56 Z2654 56),Z3837⟩,⟨Z1129,Z1874,(R (R Z2938 u59 59) u61 61),Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
