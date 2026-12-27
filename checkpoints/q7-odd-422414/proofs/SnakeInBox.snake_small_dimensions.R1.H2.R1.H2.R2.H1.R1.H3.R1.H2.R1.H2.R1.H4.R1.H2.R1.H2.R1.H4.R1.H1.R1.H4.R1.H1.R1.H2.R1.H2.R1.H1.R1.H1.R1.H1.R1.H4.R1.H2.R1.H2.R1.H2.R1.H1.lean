import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2568178 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1966147) (lf 155659) (lf 155659)) (lf 88859811084653856798556166) (lf 1663115) (lf 1933532)) (node (lf 3154255887) (lf 1360113478899417126) (lf 1540279456911474758) (lf 3277113)) (node (lf 47830836371463) (lf 7852171285) (lf 1859683) (lf 3473785)) (node (lf 51131384569877) (lf 102816283967642) (lf 1941677) (lf 126454441230366))) (node (node (node (lf 2617434119) (lf 16108011622) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 5436432455) (lf 3383707)) (node (lf 783705509597364358) (lf 97318524526737) (lf 5973401625) (lf 3260741)) (node (lf 118209782210711) (lf 100617327796375) (lf 131407277777123) (lf 102264245534736)) (node (lf 157232243326990) (lf 12953518240) (lf 1085498367919390896) (lf 1335397))) (node (node (lf 110511187370119) (lf 8560118009301034123400) (lf 1728595) (lf 3408159)) (node (lf 5570207763) (lf 8855301943827497320616) (lf 14967087307) (lf 3490135)) (node (lf 119307280490633) (lf 106115288719541) (lf 132506789404873) (lf 105563317338136)) (node (lf 106113677893785) (lf 5839069255) (lf 2007157) (lf 16107552814))) (node (node (lf 11476787339) (lf 6862972516324592599178) (lf 7852433491) (lf 3440943)) (node (lf 86321931657363) (lf 133602810945683) (lf 6241755165) (lf 3424615)) (node (lf 10537361555) (lf 7084382990303170461848) (lf 15906660523) (lf 117658213859356)) (node (lf 434217) (lf 7047159881) (lf 1693419988130267224) (lf 12483076154)))) (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 6241787981) (lf 1949918)) (node (lf 25840603750407) (lf 97318524510375) (lf 119311441748167) (lf 3277117)) (node (lf 100615582834835) (lf 12416622741) (lf 827491) (lf 3219847)) (node (lf 121506840682651) (lf 35738221977629) (lf 15906480301) (lf 11677319203))) (node (node (node (lf 11208302727) (lf 16644964472) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 183623811121166) (lf 3490065)) (node (lf 10035389090457605750792) (lf 132503030849705) (lf 8120901657) (lf 3342667)) (node (lf 7896026205551489900690) (lf 100617260679318) (lf 131407143526599) (lf 9664503824)) (node (lf 122606352326811) (lf 614467) (lf 7852679219) (lf 1966243))) (node (node (lf 1812045835) (lf 10994466657705893576714) (lf 12470512450370236071954) (lf 3522847)) (node (lf 5570256915) (lf 8855301943827363070096) (lf 14832722075) (lf 3293533)) (node (lf 7969822186296669536392) (lf 106115288719513) (lf 136905372803273) (lf 126454038577176)) (node (lf 864779649745649816) (lf 127008023060679) (lf 136905641320629) (lf 105565330604086))) (node (node (lf 13624500363) (lf 4094042157) (lf 7852433429) (lf 3162419)) (node (lf 954862087519248530) (lf 133603213598867) (lf 14832738461) (lf 3211625)) (node (lf 102815008776339) (lf 4094124083) (lf 16040681643) (lf 133051376877596)) (node (lf 1482915) (lf 15638012103) (lf 136905641238745) (lf 133053390143546)))) (node (node (node (node (lf 89070240874630) (lf 136353804124246) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 14832738507) (lf 3285391)) (node (lf 87420906365067) (lf 1071953480082833550) (lf 999917878962176198) (lf 3440961)) (node (lf 100615582834823) (lf 31339772796951) (lf 1908965) (lf 3383707)) (node (lf 990879889489084564) (lf 35738222010417) (lf 1958119) (lf 12482723875))) (node (node (lf 13355835527) (lf 12416524455) (lf 663625) (lf 3293463)) (node (lf 97317584773257) (lf 106114751766673) (lf 136903762043081) (lf 3490127)) (node (lf 1253401) (lf 35737953558553) (lf 8781695141208057757862) (lf 136349106503696)) (node (lf 999887088878010510) (lf 11953940565911115726914) (lf 134706483716307) (lf 16644333688))) (node (node (lf 2885902347) (lf 11745468587) (lf 16309215443) (lf 3309861)) (node (lf 10403094675) (lf 63225878470707) (lf 14161633435) (lf 3490145)) (node (lf 17044376608787) (lf 136901614297241) (lf 9150666052579048063144) (lf 86871887822876)) (node (lf 319523) (lf 117661167575174) (lf 16712114389) (lf 15369420854))) (node (node (lf 95118293082253) (lf 11879686315) (lf 14832836821) (lf 3359031)) (node (lf 17044108140551) (lf 1482805) (lf 1827031) (lf 3482023)) (node (lf 12550660251) (lf 3959840795) (lf 130857723052202) (lf 95668115193886)) (node (lf 1482925) (lf 14027399305) (lf 136905573990584) (lf 12885729344)))) (node (node (node (node (lf 4764803079) (lf 16241279077) (lf 4764803079) (lf 4764803079)) (lf 8486322024707362447522) (lf 15906513101) (lf 3449251)) (node (lf 96217938927759) (lf 26941189365777) (lf 1777753) (lf 3547567)) (node (lf 118208171532435) (lf 1396146674501730326) (lf 1612345848116297798) (lf 9663963152)) (node (lf 1302559) (lf 175926222979120) (lf 132507057856721) (lf 1335363))) (node (node (lf 7305658333200028598407) (lf 11879653513) (lf 131955422757064) (lf 3244315)) (node (lf 7674638256168252833928) (lf 132504104607913) (lf 136903761928345) (lf 3342675)) (node (lf 119307280507029) (lf 66524816023605) (lf 1908841) (lf 10939990040)) (node (lf 88521357598865) (lf 1745101) (lf 134156727894226) (lf 11677491246))) (node (node (lf 10403029131) (lf 102816082649227) (lf 1089988771796639890) (lf 3309867)) (node (lf 14161207443) (lf 100617462112403) (lf 120960373571738) (lf 3260771)) (node (lf 32437673615371) (lf 106115288604825) (lf 16040960227) (lf 100066027552796)) (node (lf 1368227) (lf 5436416071) (lf 9150688575524852891828) (lf 136351656640566))) (node (node (lf 1171471) (lf 15906218125) (lf 14832803989) (lf 3506487)) (node (lf 30238650327059) (lf 3825639445) (lf 193520221225040) (lf 3252619)) (node (lf 1286173) (lf 12550815914) (lf 1974509) (lf 10603749406)) (node (lf 1368103) (lf 8560262142083443769480) (lf 16443613405) (lf 133053792796736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 5436448843) (lf 16376496348)) (node (lf 25840603750411) (lf 1360113478899417102) (lf 1540279456911474710) (lf 3359035)) (node (lf 47832447049751) (lf 12416622771) (lf 13060808269526108487714) (lf 3506553)) (node (lf 51131384569869) (lf 35738222026805) (lf 16175177933) (lf 16107421726))) (node (node (node (lf 4764917767) (lf 133056342933606) (lf 4764917767) (lf 4764917767)) (lf 2751782921) (lf 5436399631) (lf 3260681)) (node (lf 783713206178758790) (lf 132503030849709) (lf 66526426882073) (lf 3293509)) (node (lf 118209782145159) (lf 101167352135846) (lf 128108608643239) (lf 105562780467216)) (node (lf 1288046537603203086) (lf 12953452704) (lf 1085498367650955440) (lf 15435874339))) (node (node (lf 92919001391241) (lf 1400875) (lf 63227757764691) (lf 3440927)) (node (lf 1812127763) (lf 8855234388183685070992) (lf 14967087259) (lf 3539287)) (node (lf 119309428072601) (lf 101717107974297) (lf 132506789404841) (lf 10201096216)) (node (lf 106113677893777) (lf 6912925767) (lf 66528306159701) (lf 133052584837166))) (node (node (lf 13624270987) (lf 3288703019) (lf 5973385237) (lf 3457327)) (node (lf 99516339658901) (lf 102816619585683) (lf 1567303803253391388) (lf 3457383)) (node (lf 102814874558603) (lf 9150418326558640242840) (lf 15906463915) (lf 10469810204)) (node (lf 10773348927599370633250) (lf 5973286921) (lf 1693419988130267192) (lf 15369453626)))) (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 5436448781) (lf 3162371)) (node (lf 2080497671) (lf 96218744414351) (lf 122610110881943) (lf 3350935)) (node (lf 118207768879251) (lf 16443187381) (lf 860261) (lf 3277179)) (node (lf 121506572230805) (lf 35738221912093) (lf 1974511) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 136355683172466) (lf 13355786375) (lf 13355786375)) (lf 3825541129) (lf 183623408467982) (lf 3522833)) (node (lf 97317584773263) (lf 106114751783057) (lf 103972048106303450790821912) (lf 3359055)) (node (lf 7896026202252887867526) (lf 1515577) (lf 131407143526567) (lf 126453501706256)) (node (lf 122606352326807) (lf 680003) (lf 64329148424243) (lf 16241279011))) (node (node (lf 2885787659) (lf 10994520700901422022666) (lf 14430150867) (lf 3178789)) (node (lf 5570453523) (lf 1466419) (lf 14967005387) (lf 3318163)) (node (lf 7969822190145161576584) (lf 136902151184567) (lf 136905372803241) (lf 16107372568)) (node (lf 864779649745649808) (lf 118210990497927) (lf 16443662549) (lf 12214362166))) (node (node (lf 1155085) (lf 3288702989) (lf 14564368595) (lf 3277107)) (node (lf 1237015) (lf 6863008549520194945170) (lf 1810589) (lf 3309929)) (node (lf 10671579283) (lf 4094124075) (lf 15235375275) (lf 136349911810076)) (node (lf 1417385) (lf 13490512009) (lf 136905641238713) (lf 136351925076026)))) (node (node (node (node (lf 1105927) (lf 15436914790) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 15906480331) (lf 3293443)) (node (lf 96216999387275) (lf 1071952929991475342) (lf 999917878962176150) (lf 3473729)) (node (lf 118207768879239) (lf 31339772698647) (lf 1941733) (lf 83572547584016)) (node (lf 990879889489084556) (lf 1441187618913452080) (lf 1958063) (lf 12483584058))) (node (node (lf 11208417415) (lf 11342766217) (lf 663569) (lf 3424537)) (node (lf 7674566190327676371080) (lf 132504104607917) (lf 119311441666201) (lf 3539279)) (node (lf 10330573028832560988180) (lf 66524816023607) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 999886538786652302) (lf 1679561) (lf 134706483716275) (lf 100067235512366))) (node (node (lf 5033385995) (lf 102815948431499) (lf 14430134419) (lf 3326245)) (node (lf 12013707411) (lf 63225610002451) (lf 122060556353738) (lf 3514795)) (node (lf 17044376608779) (lf 106115288703129) (lf 8855486620552901755048) (lf 10469269532)) (node (lf 352291) (lf 126457260597382) (lf 16712114357) (lf 126456051843126))) (node (node (lf 112710479126669) (lf 15906218155) (lf 16443449557) (lf 3408183)) (node (lf 30238650343447) (lf 3825639475) (lf 1826975) (lf 3277173)) (node (lf 12550627475) (lf 3959775259) (lf 129757540335786) (lf 100066161770526)) (node (lf 1876141) (lf 15638143177) (lf 136904768684216) (lf 15369502784)))) (node (node (node (node (lf 1543626759) (lf 16242221170) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 15906611405) (lf 3482023)) (node (lf 96217938911371) (lf 35737416622121) (lf 5973401685) (lf 3178821)) (node (lf 118209782145171) (lf 1396146124410372118) (lf 1612345848116297766) (lf 10939924496)) (node (lf 17044242358287) (lf 106115288670369) (lf 132507057856689) (lf 14362001443))) (node (node (lf 9740205152083657170950) (lf 15637815465) (lf 114912656949392) (lf 3326235)) (node (lf 1204243) (lf 132503030800529) (lf 977398781112287384) (lf 3359063)) (node (lf 101715631349911) (lf 66524816023593) (lf 13282128667113555558440) (lf 95667712540696)) (node (lf 106113677910169) (lf 1876181) (lf 134156727894194) (lf 117659421818926))) (node (node (lf 11476770955) (lf 12550791339) (lf 1744981) (lf 3375405)) (node (lf 12013756563) (lf 133602945179827) (lf 122059885199514) (lf 3309923)) (node (lf 10404224881745549475850) (lf 136902151184553) (lf 16040960203) (lf 102265050841116)) (node (lf 1400995) (lf 5973286983) (lf 2039929) (lf 105565599039546))) (node (node (lf 25839664226315) (lf 1433647) (lf 1761367) (lf 3522871)) (node (lf 47830836371475) (lf 7852204085) (lf 23623073880) (lf 3375481)) (node (lf 33537051025429) (lf 12550815898) (lf 16175177933) (lf 117658348077086)) (node (lf 30239724216359) (lf 1663051) (lf 16376496348) (lf 136352327729216))))) (node (node (node (node (node (lf 1138823) (lf 16643981379) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 6241755211) (lf 16376496348)) (node (lf 2080497675) (lf 1360113478899384334) (lf 1540279456911376406) (lf 3391803)) (node (lf 84023517438318590189256710) (lf 12148170901) (lf 16309346531) (lf 3539321)) (node (lf 10478164998020038606868) (lf 35738222026781) (lf 16175177901) (lf 133051511095326))) (node (node (node (lf 9597689991) (lf 136354877866086) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 183623811153990) (lf 3293453)) (node (lf 1187857) (lf 106114751783081) (lf 8120901717) (lf 3342661)) (node (lf 6715326495144419672198) (lf 101167352135830) (lf 131407277777095) (lf 9664225296)) (node (lf 88521357615255) (lf 106115221553312) (lf 1990771) (lf 15436374118))) (node (node (lf 110511187435657) (lf 32438747504683) (lf 47834460741651) (lf 3473695)) (node (lf 5570224147) (lf 8855301943827497320592) (lf 14832787659) (lf 3211609)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 136904835915977) (lf 117657945423896)) (node (lf 106113677861009) (lf 5839052807) (lf 13724904574675183108148) (lf 136351119769646))) (node (node (lf 11476885643) (lf 4094009387) (lf 7852499029) (lf 3506479)) (node (lf 954848893111279762) (lf 133603213631667) (lf 1810645) (lf 3506535)) (node (lf 10537361547) (lf 9150449853405299277976) (lf 16040878283) (lf 126454307012636)) (node (lf 1384611) (lf 14027399367) (lf 1693419988130136120) (lf 126456320278586)))) (node (node (node (node (lf 1335435) (lf 16107880534) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 6241755149) (lf 3187075)) (node (lf 3154239495) (lf 1071953480082866342) (lf 119311441649815) (lf 3375425)) (node (lf 87421443301511) (lf 1098979476296319124) (lf 958565) (lf 3342715)) (node (lf 121506840682645) (lf 11658617006051033448476) (lf 16175194343) (lf 12214255651))) (node (node (lf 10134610055) (lf 7046897705) (lf 1712209) (lf 3391763)) (node (lf 114909770817679) (lf 132504104607919) (lf 136903762043093) (lf 3440975)) (node (lf 7896026205551489900678) (lf 35737953558581) (lf 1071984270166999238) (lf 16107307024)) (node (lf 999887088878043286) (lf 811075) (lf 7718330419) (lf 16241680498))) (node (node (lf 1812062219) (lf 102816082665643) (lf 133605092925651) (lf 3195173)) (node (lf 82814444134824463330082835) (lf 32439284441139) (lf 14967005339) (lf 3375457)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 132506789159081) (lf 133051108442136)) (node (lf 864779649611399312) (lf 127007083520135) (lf 16443662517) (lf 117659958689846))) (node (node (lf 9887797121271134789642) (lf 4094009357) (lf 14832804051) (lf 3309875)) (node (lf 17044108140563) (lf 8929043885775664726162) (lf 14832803997) (lf 3342697)) (node (lf 102815008776331) (lf 4094124059) (lf 130857723248842) (lf 10603487262)) (node (lf 1482921) (lf 14564335817) (lf 136905574121688) (lf 12885450816)))) (node (node (node (node (lf 1006706695) (lf 1966181) (lf 1006706695) (lf 1006706695)) (lf 127005875298439) (lf 13758980237) (lf 3326211)) (node (lf 87420906365063) (lf 1450033) (lf 999917878962077846) (lf 3506497)) (node (lf 118209782161559) (lf 1396146674501828646) (lf 2007269) (lf 85771570872336)) (node (lf 990878240020267148) (lf 175926223011896) (lf 16040911023) (lf 12885426211))) (node (node (lf 13355901063) (lf 15637749927) (lf 132505178579089) (lf 3490073)) (node (lf 7674638247921714299016) (lf 132503030833297) (lf 136903762043033) (lf 3162451)) (node (lf 10330573028832560988168) (lf 66524279136297) (lf 1071984270166769830) (lf 86871619387416)) (node (lf 88521357631641) (lf 1745097) (lf 134706483585203) (lf 102266258800686))) (node (node (lf 5033517067) (lf 12550774955) (lf 133605092909203) (lf 3309863)) (node (lf 10403111059) (lf 92487031319405306755432466) (lf 122060556353690) (lf 3539297)) (node (lf 32437673631771) (lf 136902151184565) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 417827) (lf 126458200121478) (lf 136905641074869) (lf 16107618358))) (node (node (lf 918828891648401546) (lf 11879686285) (lf 14564368533) (lf 3424567)) (node (lf 47830836387863) (lf 7852171315) (lf 14967038111) (lf 3309941)) (node (lf 12550627467) (lf 11584825526706189451290) (lf 130857051963562) (lf 102265185058846)) (node (lf 1876149) (lf 14564270217) (lf 942139) (lf 126456722931776)))) (node (node (node (node (lf 2617368583) (lf 16643981413) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 14832738445) (lf 3514795)) (node (lf 96217938911367) (lf 35737416622097) (lf 5973401673) (lf 3195205)) (node (lf 100615985488007) (lf 101717107957927) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 157232243359766) (lf 106115221553312) (lf 1085498367919587536) (lf 14362632278))) (node (node (lf 84122371432583) (lf 15637881001) (lf 131955422757008) (lf 3391773)) (node (lf 1812111379) (lf 132504104607889) (lf 1117012018828214424) (lf 3424599)) (node (lf 119307817394327) (lf 66524816023577) (lf 13282196222757233557544) (lf 100065759117336)) (node (lf 106113677910161) (lf 125358554317000) (lf 134156727763122) (lf 15369355310))) (node (node (lf 13624254603) (lf 11745452171) (lf 5973385299) (lf 3359023)) (node (lf 14161240211) (lf 102816485367955) (lf 1810525) (lf 3342691)) (node (lf 10671595675) (lf 136902151184537) (lf 16040960171) (lf 105563585773596)) (node (lf 1466531) (lf 5973352521) (lf 66528306077753) (lf 12482797626))) (node (node (lf 25840603766799) (lf 26941189316623) (lf 48934106587159) (lf 3178809)) (node (lf 47832446984211) (lf 4094074901) (lf 23623073872) (lf 3424633)) (node (lf 51129237069837) (lf 12550750362) (lf 16175177901) (lf 10604027934)) (node (lf 56628540203047) (lf 1486229663507824650) (lf 1999084) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 5167996941) (lf 1958111)) (node (lf 3154239499) (lf 1360112928808026126) (lf 1540278906820018198) (lf 3522875)) (node (lf 87421443301523) (lf 16443154611) (lf 1089997568963535010) (lf 3187075)) (node (lf 10478164998020038606860) (lf 33539064438813) (lf 132507057627309) (lf 136350046027806))) (node (node (node (lf 10134560903) (lf 16242311282) (lf 10134560903) (lf 10134560903)) (lf 3288670217) (lf 183623811153934) (lf 3457297)) (node (lf 10035389090457605750796) (lf 97318524493969) (lf 8120901705) (lf 3162443)) (node (lf 7895918115861830975622) (lf 101167352037526) (lf 131407277777063) (lf 117657408552976)) (node (lf 88521357615247) (lf 581699) (lf 7852679251) (lf 1966115))) (node (node (lf 1138699) (lf 32438747488267) (lf 12470512451469814947906) (lf 3490079)) (node (lf 3422773267) (lf 8855301943827497287824) (lf 14832787611) (lf 3244381)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 136904835915945) (lf 15369175064)) (node (lf 725166411895472272) (lf 6912794631) (lf 16712114419) (lf 102266795671606))) (node (node (lf 13624369291) (lf 3020251149) (lf 6241820693) (lf 3522863)) (node (lf 954862087250813074) (lf 133602945163411) (lf 1810637) (lf 3539303)) (node (lf 12550643867) (lf 1531963) (lf 16040878251) (lf 16107405340)) (node (lf 1417379) (lf 14564270279) (lf 1693419987324829752) (lf 16107651130)))) (node (node (node (node (lf 1335443) (lf 133055269191766) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 14027432139) (lf 3227907)) (node (lf 3154370575) (lf 1071953480082866318) (lf 122609976533143) (lf 3408193)) (node (lf 118208171548823) (lf 1499191) (lf 1876195) (lf 3416479)) (node (lf 8117288054694580748428) (lf 1581121) (lf 16175194287) (lf 12215148598))) (node (node (lf 11208351879) (lf 11879653543) (lf 663629) (lf 3162391)) (node (lf 97317584773261) (lf 132503030849681) (lf 119311441764505) (lf 3457359)) (node (lf 7896026205551422750854) (lf 66524279136309) (lf 1071984270166999206) (lf 133050571571216)) (node (lf 999887088878043278) (lf 696397) (lf 7718199347) (lf 16643981347))) (node (node (lf 5033287691) (lf 96218878664843) (lf 16309199059) (lf 3260709)) (node (lf 10134659219) (lf 32439284424723) (lf 14966939803) (lf 3440993)) (node (lf 1269787) (lf 136901614297257) (lf 136904835670185) (lf 136349643374616)) (node (lf 1335331) (lf 127008023044231) (lf 134706483601589) (lf 12214640694))) (node (node (lf 112710479093899) (lf 90673421238059478307651596) (lf 16443416787) (lf 3326259)) (node (lf 47830433718291) (lf 8929061900174174208146) (lf 14832738461) (lf 3285391)) (node (lf 10671579275) (lf 3959840811) (lf 130857723248810) (lf 10940039198)) (node (lf 1876137) (lf 15638077641) (lf 136905574121656) (lf 117660629778496)))) (node (node (node (node (lf 2617319431) (lf 1966309) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 14832771277) (lf 3350935)) (node (lf 96216999387271) (lf 35737416622125) (lf 999917328870719638) (lf 3522881)) (node (lf 100615985488019) (lf 1396146674501828630) (lf 1892455) (lf 86871082516496)) (node (lf 990879889489035404) (lf 175926223011888) (lf 132507191877809) (lf 12886237248))) (node (node (lf 13356032135) (lf 12416589993) (lf 132505178546321) (lf 3522841)) (node (lf 7674638256168252850312) (lf 106114751733905) (lf 136903762026649) (lf 3293523)) (node (lf 88520954929301) (lf 66524279136281) (lf 1071983720075411622) (lf 10200834072)) (node (lf 88521357631633) (lf 1876169) (lf 133605898215603) (lf 105564793733166))) (node (node (lf 9597722763) (lf 11611234443) (lf 16309182611) (lf 3162411)) (node (lf 12013723795) (lf 102816619602099) (lf 122060556288154) (lf 3162467)) (node (lf 32437673615379) (lf 136901614280857) (lf 9150666052578913616040) (lf 95667980976156)) (node (lf 811043) (lf 1646665) (lf 16443416757) (lf 133053121708086))) (node (node (lf 918828892453707914) (lf 15906250925) (lf 16443482325) (lf 3473719)) (node (lf 47832447000599) (lf 4094107701) (lf 193520221225040) (lf 3342709)) (node (lf 6862900449933387776138) (lf 102816351084699) (lf 1941613) (lf 105563719991326)) (node (lf 1026919682631073954) (lf 15638012041) (lf 25368084538) (lf 16107700288)))) (node (node (node (node (lf 4764852231) (lf 16644874360) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 15906480269) (lf 3547567)) (node (lf 711647915559436422) (lf 106114751783085) (lf 8120901719) (lf 3227973)) (node (lf 118208171532423) (lf 101717107957911) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 157232243359758) (lf 12953518256) (lf 1085498367919587504) (lf 1876003))) (node (node (lf 110510650499207) (lf 15637749897) (lf 131955422724240) (lf 3359007)) (node (lf 3422724115) (lf 7084346957107568115856) (lf 14967087315) (lf 3473751)) (node (lf 119307817394325) (lf 94300641405253634983526424) (lf 136905372803303) (lf 102264782405656)) (node (lf 88521223381137) (lf 1630279) (lf 133605831098546) (lf 126455514972206))) (node (node (lf 10403045515) (lf 12550758539) (lf 6241820755) (lf 3408175)) (node (lf 14161436819) (lf 133603213615283) (lf 6241820701) (lf 3359079)) (node (lf 102814874558611) (lf 136901614182553) (lf 15906660555) (lf 10469531676)) (node (lf 1859747) (lf 5436416009) (lf 66527500640313) (lf 117660227125306))) (node (node (lf 2080514063) (lf 11142049619144025096206) (lf 48934106488855) (lf 3211577)) (node (lf 30238650327047) (lf 7852236853) (lf 23623041104) (lf 3449251)) (node (lf 51131384569883) (lf 102816283967642) (lf 1941709) (lf 15369224222)) (node (lf 88858040197222780681601030) (lf 1679563) (lf 1999068) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xef2416c4510921 0x1c4436f482f87da 0x20ce388863e9063 0x20de0ce88358d1a) (w 0x1a3241cc6ff0cc1 0x12a43a5483b8e22 0x3541bd483d9052 0x1a5e30f8696907f)) (q (w 0x210637086ff0c85 0x191c1cc861d0d29 0x21160a7837a9087 0x1a44423c6ff0df9) (w 0x212e1cc85e31093 0x1c12426c3ed0979 0x213e32485e50c3e 0xef2428c5050a59))) (q (q (w 0x1c4432e48538966 0x215e37f86ce90ab 0x179427f86fd8dfa 0x216e41986cc90b3) (w 0x1c4437d485d8342 0x218638886cc90bf 0x1942341c7110d05 0x218e0f186a30d96)) (q (w 0x186c37148658762 0xca411883248dc7 0x20ee41d865c90cf 0xc9242fc85f0ce1) (w 0x114426948698656 0x192630f864890d7 0xa4a314c6d30c51 0x7f4140486d84b6)))) (q (q (q (w 0x21c6121837c90df 0x19740cf8283029e 0xc9a310c6210c7e 0xdf231fc111041e) (w 0xb941bc465d829e 0x198c378864490e7 0x21de1c2876690eb 0x4243cc1130929)) (q (w 0x19a243dc1dd05d2 0x4840d946698e0e 0x21fe199831490fb 0x22061f283ed0929) (w 0x220e14780630ae1 0xa1c442c875033d 0x22261b5836d110f 0x186c3228845033d))) (q (q (w 0x3cc0d0488b8cc6 0x223e18182ea911b 0x1672448c2730bf9 0x84429748938af2) (w 0x16f244ac58d0a7e 0x15e42b648978b8e 0xe5c41a81a09133 0x22761a981f69137)) (q (w 0x4244fc5490bd9 0x1b4c36848a18f3a 0x13f4452c6951147 0x1abe37886ae914f) (w 0x1994358c6d30d61 0x186630c86749153 0x1a12455c85b09f9 0x229c1cb46858e1e))))) (q (q (q (q (w 0x1e5e3cb8010915b 0xe8a3c9c7930021 0x2272457c60104ee 0x12bc429489d86b2) (w 0x214e4528396895f 0xa1430dc61b0cc5 0x14542fe46638d26 0x19c2458c5130d27)) (q (w 0x21242f248b38e22 0x22de459868c916b 0xc6445cc61d0cf1 0x14542fd48bb8c8e) (w 0x1bfc35e48bd8a26 0x1214460c643117f 0x1aee38886ba9187 0x186432148c58df6))) (q (q (w 0x191c45c831a918f 0x232e06a812e9193 0x199a3c7c78f0021 0x22fc35646678c3e) (w 0x233e2148485119b 0x2042468c29f0745 0x234e3f787cd0666 0xef246ac2110651)) (q (w 0x127c3ec48d789ce 0x1aec36648d98f9a 0x191e30e864691b7 0x193225ac4b50be1) (w 0x19fe0f1867f0e12 0x187630e86d109f9 0x193c16a86110cd5 0x20243ce81f68c23)))) (q (q (q (w 0x1b4634d83b08cd7 0x1e760ed81dd06f1 0x1e763ce88b11139 0x185e0f186170ca5) (w 0xbe61d882f910c5 0x17c2329c05f0525 0x5d41be48638b8e 0xe7c1388378913b)) (q (w 0xdec032837891bb 0x23860b881b291bf 0x238e0ec81dd0651 0xe7a472c25b0ae1) (w 0x171c2dd48e7855a 0x23ae282856e91d3 0x1aaa476c16b0359 0x1c4636686ab8e22))) (q (q (w 0x171c2f648ef8852 0x23ce357864491e3 0x160c2d048f58852 0x19d641c867491ef) (w 0x68241cc2b30745 0x165429a48f99186 0x84414948fb8422 0x1da41c287e891fb)) (q (w 0x240642181a091ff 0x207433fc67f067d 0x964329837c9207 0x1e2c00846538c0e) (w 0x238e4718010920b 0x34423c818b01d1 0x233e46787ee8317 0x63a483c30501d1)))))) (q (q (q (q (q (w 0x14542dc44e989d2 0x96414749098a1e 0xa1443a81a09217 0x243e0ec821a921b) (w 0x1552488c2350b45 0x244e2d0859f07de 0x1f943c081550ec9 0x144428a85ee922b)) (q (w 0x4241718324922f 0xfb41f985a29233 0x1eec24f87c49237 0x7ac0f88362923b) (w 0x248614e8398923f 0x244a491c167038d 0xb2c1bc4925847a 0xc0c1bd49278486))) (q (q (w 0x19d633a82869253 0x192c495c7070c15 0x178a496c1e30006 0x170c2f2492f8a72) (w 0x24c625485e48b87 0x20ee141883b072d 0x182e306860b0005 0x183618c885f0bcd)) (q (w 0x24ce19883330e9d 0x136a10cc1d90431 0x187c343493580d2 0x1a1e19b85e48c3f) (w 0x147a498c3371261 0x143c283493783fa 0xfbc21d450783be 0x15d249cc59f0b42)))) (q (q (q (w 0xe6249dc06100c6 0x15e42b7493d8666 0x25062e085fa927f 0x17ea4a1c5c10bfd) (w 0xccc3bb49458af2 0x235e27288d6928f 0x114c26d494989a6 0x11cc2ec494b82e6)) (q (w 0xe5445b8316929b 0x253e18385fe916f 0x250a4a8c4c706f9 0x5cc26a495389ba) (w 0x255e117828e92ab 0x234c19b81bb0e89 0x11bc22c4959861e 0x25762a0859c92b7))) (q (q (w 0x18024afc1710701 0x1c1c35a496188ee 0x258e29c85188d6b 0x1fda353c7070d4d) (w 0xa7439649658b46 0x1fea4b4c7c112cf 0x114426d496b866e 0x1b8637f86e092db)) (q (w 0x25be0198037092d 0x15524b8c4710779 0x15562ce85a10476 0x17924b9c1eb06c9) (w 0x7ac16249758946 0xb2c1c042c5858e 0x17c411e8552858f 0x97414949778bda))))) (q (q (q (q (w 0x25ee20084da92f3 0x243a4bec61b0505 0xca44bfc3250462 0x1ce639c80109303) (w 0x1a6a4c1c619062d 0x1a6e1d880031256 0x24b2495c88f0741 0x424c2c2cd059e)) (q (w 0x8dc1b141e583ca 0xca24c3c3a30742 0xb941c0498985ca 0xd0410d83229317) (w 0x11cc2fd421b83da 0x263e1f383d0931b 0x124a429c85309f5 0xffc26b499188a2))) (q (q (w 0x12bc43c499389ce 0x135423b85b890f3 0x128427d4995889e 0x17b411e85f0932f) (w 0x125c1f384929333 0x1ecc03e871e9337 0x16a430881e2933b 0x1144413461185ea)) (q (w 0x1644475499f8bea 0x674460848291d7 0x136c20884d49343 0x269607a819c9347) (w 0xc924d3c2e50b7d 0xf9429a49a985b2 0x14142dc49ab87de 0xc5c46381a0935b)))) (q (q (q (w 0xc1c2da85d8935f 0x22d645a83949363 0x168a4d9c17106f5 0x26de30389b58a7e) (w 0x12144dcc8db09fd 0x26f60e083a09377 0xde24dfc5390b45 0x216c27f49c1860e)) (q (w 0x10cc4e2c19f1387 0x5540ce49c780fe 0x3d425088c29393 0x255c14949cb934a) (w 0x27362bf856c92af 0x10924e7c4010ae9 0x1b024e8c4ff0e22 0xc5a45cc3171172))) (q (q (w 0x215c27d48c7918e 0x270c0ce46bd8d7a 0x274e2bc87c090af 0x40c4eac8c30339) (w 0x276612f898a93af 0x14144edc5cb0b71 0x277e21884fe93bb 0xe824f0c3490741)) (q (w 0xd3419349e38696 0xec24f3c20913cb 0x27a621786a58d4a 0x19c24f5c5010ae9) (w 0x1b4c360467190c2 0x19ee34c867a8d83 0x27b624880350925 0xe7a4f7c5590c11))))))) (q (q (q (q (q (q (w 0x19ec18d49f18572 0x27b41e9849093e7 0x27de42d819e93eb 0x243a4fcc49909f5) (w 0x27ee19183250066 0xc9a4fec1030339 0x8c42f949ff846e 0xec2500c5470a5e)) (q (w 0xdc1e8469f8d3e 0x17b2501c52d0a5e 0x171c2fd4a058a7e 0x28261fd8570940f) (w 0x8d42a94a0b8486 0x283e46b8a06941b 0x13da508c9d30f7a 0xec246dc48511b6))) (q (q (w 0x13744a046a38d46 0x284e37e85e09283 0x182250ac5c70bf9 0x28663e08a178b16) (w 0x286e213871109f9 0x1c7403f88ef09fd 0x10b421a849f0786 0x13cc2aa87bb0ee2)) (q (w 0x28543e28a1909e2 0x1ef41de87c10b16 0x134a38ec7bf13a6 0x5d426d47c588e2) (w 0x287e2728a06943b 0x287a510c103062d 0x155250fc71d13a6 0x13942fd4a238b16)))) (q (q (q (w 0x13fc43086de944b 0x1efc2cf85390a32 0xb6c08187b28dbf 0xaec15a81f71376) (w 0x10ec27987710dbe 0x24743e08555085a 0xee43de878b0786 0x16f43dd86070f7e)) (q (w 0x287c50c85b90a02 0x1c742e589d30e3a 0x167a2aaca1909e2 0x134a36fc2950a72) (w 0x27742aa471d882e 0xef420886008f17 0x14142b687bd0f16 0x15562aa859113a6))) (q (q (w 0x67a3c5c33d1169 0xcc191486180fe 0x23d40cf49dd864a 0x34c48348f580fe) (w 0xbbe0ee82ee920f 0x176210bc1d9042d 0x77417645d98a2a 0x9860ed826085db)) (q (w 0xbaa10ec1d90439 0x14442a842eb83ba 0x154e28885528aa3 0x223a2abc5110aad) (w 0x13c44b6488f83ba 0x253628a894c92db 0x9224d8c5151361 0x142c29d424983a6))))) (q (q (q (q (w 0x171628685c48a77 0x92a1fec3a907f9 0x142c29e424b83a6 0xb560ea82d48a7b) (w 0x11220ffc1d103fd 0xeac22344498756 0x8060e88200888f 0x279a281c1d70a05)) (q (w 0x256440849e78222 0x24ae0ee892a92b3 0x86a481c7af1205 0x143430841e983d2) (w 0x184630980028437 0xa309c6150005 0x18b406640038c1e 0x183e32581e2819b))) (q (q (w 0x78a30ac64d03c5 0x19440f1462d8c9e 0x9be32d826e83c7 0xec2325c69d0761) (w 0x1c2c2fb43b18d42 0x17de38685f68c9b 0x33231ec70f0c79 0x1bfc31940cd8e1e)) (q (w 0x189e37886268c67 0x18aa31ac6d30c69 0x1a6431b462b8d32 0x193e38386d68c6f) (w 0x195a317c7070c5d 0x1c2430a46518e0e 0x192e384864a8c2b 0x1a7a001c6f90005)))) (q (q (q (w 0x1bbc36c46578df2 0x188e37786228cb7 0xec2316c6ef0c59 0x1b2c31243b18dde) (w 0x18c636586308c4b 0x1b2234cc6cb0d6d 0x1b2c308469d8d96 0x1a7e36586a28c23)) (q (w 0x19ba31dc68b0c75 0x1a2c309466f8d16 0x7660ec80108c27 0x420efc1df0021) (w 0x76c00841cf839e 0x7760ee801083b7 0x420f3c1e70021 0x1e84008468b8f32))) (q (q (w 0x1a8e3b780108d43 0x4235bc7a50021 0x1ea400846c98f5a 0x1b4e3aa80108d97) (w 0x4236bc7b10021 0x240fb40118e36 0x3600681f68013 0x140a007c00f03ed)) (q (w 0x26c20fbc509075a 0x75410d450388de 0x3400481dc8437 0x1b661c283948a13) (w 0x1bbe00380d91301 0x120a336c6110cd9 0x179a378c5e5118a 0xc5a37cc643108e)))))) (q (q (q (q (q (w 0x233421546ff8cf6 0x16ec23785be8e0f 0x1c2e479819e8e13 0x1634304470d8856) (w 0x40407d86128e1f 0x184c36e471b8342 0xe6442485e68eab 0x16842ce82950a72)) (q (w 0x3c00489048edf 0x1c2c2134799801a 0x1e8607a89a08e17 0x1bc23d2c6970729) (w 0xbc0ec46f181ee 0x1bc619b86f08f53 0x17923d6c69f0dd5 0x1aec37d87b19286))) (q (q (w 0x1854374853a9093 0x26c604a81b0918b 0x134a50fc5d10bf5 0x167a513c44107f6) (w 0xd1c1614a298afa 0x1bbe06f86ee9457 0x1e62516c031092d 0x8b429d47998f7a)) (q (w 0x13b427783bc945f 0x279610589e49463 0x14b24c6c4711319 0xaf41d14a338a82) (w 0xfa41f2859c946b 0x16841f7859e946f 0x28ee08784949473 0x168a428c59110a1)))) (q (q (q (w 0x14142b64a3d857a 0x1712520c591147f 0x16e217dc5e705f6 0x1782226c5cb089a) (w 0x17342dd42fb85f6 0x1092522c2db1487 0x184a523c409080a 0x10a4212804f0036)) (q (w 0x121406284489493 0x292435c4a4b8902 0x120424280c50892 0x293e2bc8600949b) (w 0x1ef41de844f0aa9 0x294e26e8a4e94a3 0x28be2f08a2f0bc9 0x138a52ac55f09b1))) (q (q (w 0x15b232bc6570d8e 0xff2363c57b07fe 0x13e2148425009e 0x224a52bc4150165) (w 0x293c3e048938b16 0x28fc1ff8a5094b3 0x274e42889d30a82 0xefc22086bd0901)) (q (w 0xe5445284fa94a3 0x1e963d286d494b7 0x25b252ec0470c15 0x5d44bd4a5f82ca) (w 0x29862c8860892f7 0x1e62531c40109ad 0x9542fe837b060e 0x28dc2b88535045e))))) (q (q (q (q (w 0x130426185411472 0x1ef42bc860111ae 0x181c3e185f50f6a 0x100426c4a659432) (w 0x29243544a6782ea 0x29943e04a69809e 0x29ae260860094cb 0x29be2bc8a6d8ada)) (q (w 0x299428386070f82 0x169c2414a659432 0x14dc1f4852e94e3 0x28fc260860894e7) (w 0x14142c885b90bf2 0x29444e987c0947f 0x164452c84dd147e 0x274e532891d0f76))) (q (q (w 0x214a51fc16706f5 0x17342fe4a51870a 0xacc15c879914eb 0x28e414a8a510f6e) (w 0x224a3ccc58b0af2 0x40c242496392c6 0x1b3417286bb0f66 0x1e643da84fb06f6)) (q (w 0x1dc446b84eb0eae 0x1f0450c84f30986 0x24743de8a5909ba 0x274c3df83c314ca) (w 0x14e451e47578f76 0x1ed61e584948f33 0x224a3deca370921 0x285a48ec3ed07e6)))) (q (q (q (w 0x1d5e3ab89d389e2 0x286633d82cb062d 0x1ef23abc7570f81 0x1ef62c58579123a) (w 0x28f62e682df0b75 0x296612f816306f9 0x29de26b80dd08b1 0x120253cc0db0649)) (q (w 0x11042404a7b8786 0x29fe12a837c94fb 0xe92540c2e50645 0x1a9c3684a83857a) (w 0x1f042a48892950b 0xd2c1cf4a87885a 0x14b401b82169513 0xc0c1774a8b8a5e))) (q (q (w 0x854546c329064e 0x97c1be4a8f823a 0x2a4e1ff83bc9523 0xef254ac5490779) (w 0x280a256c4b1095a 0xef254bc52d07ce 0xe9225bc4b9096e 0x105c4174a9986ba)) (q (w 0x29dc269482f88e2 0x2a6e2c0860094ef 0x17ca54ec4f114c1 0xd142f74a9f86ba) (w 0xffc4e64aa18ba6 0x2a8e2e985fe939b 0x1822552c57f0c01 0x36c1764aa789e2)))))))) (q (q (q (q (q (q (q (w 0x2aae1bc8aa986fa 0x141a556c0f51375 0xb8c1944aaf8b22 0x26de21689b69563) (w 0x17ca559c3450be1 0x8dc2f94ab5869e 0x15e42c5854b0b3e 0x2ae629c8892956f)) (q (w 0x263a55dc5890c01 0x12242aa498f806a 0x14142c883e7152e 0x1724559448990a2) (w 0x2ace5008a8a8aab 0x67255ec4570b7d 0x104c2694abf81e6 0x139c5034ac18836))) (q (q (w 0x114427884ad1582 0x2b0e20b83bc9583 0x16f2562c2e506f5 0x2842563c5c905be) (w 0x2b2653287570962 0x293435483af009d 0x3bc35586bb1492 0x13e27b88db0d9a)) (q (w 0x13c077c4dd0bfd 0x1cec24487bf0786 0x284425c83f3150e 0x1e243dc8ac90f76) (w 0x1d5c2e384990b4a 0x5c41be404f94ca 0x1cee27981ae8913 0x28423c4c5850bf9)))) (q (q (q (w 0x13c2e385ed0a92 0x281a027c75714ca 0x113c46b83bd0b06 0x13e02787c08eaf) (w 0x183a3dfc2e513f5 0x28460fb88db8c9e 0x982524c23b0aa5 0x17444bb4a6584e6)) (q (w 0x17441de4977876a 0x2b262c085fc950f 0x2ace2f983511565 0xef2565c5f90bd9) (w 0x1c6a50fc8d7143e 0x68238dc19f02a6 0x1bf427d4acd81d6 0x16ae2d58316959f))) (q (q (w 0x2ae2568c1030341 0x10b44494ad3885a 0x2b5e22885b895ab 0x2762208c41112e1) (w 0x26341de49d982ea 0xe024c6c579123a 0x1a7c37a4ad985d2 0x2b7624f84fe95b7)) (q (w 0x1802509ca1309fd 0xd7c2f94adf8b06 0xbfc2f14ae18a8e 0x28ee2578a3a95c7) (w 0x17c2572c1170359 0x20bc2f64ae78ba6 0x3cc4d74ae98bf6 0x2bb62e685fe95d7))))) (q (q (q (q (w 0x160c2fd85e90b39 0x2bc6280851a95df 0x6ca20ac41500e9 0x9641be4af3823e) (w 0x102c23182f895eb 0x61c0c2822504d6 0x9ae19e87d8830b 0xe0217cc6d509f9)) (q (w 0x14142ba440b84b6 0x2bde155829088c7 0x2be6254833d14b5 0x2bee0ab81590c25) (w 0x2bf614b829b0c1d 0x78a47bc43511ed 0x136a57fc2970536 0x343c74b0182e2))) (q (q (w 0xdf2581c7d1001e 0x245814b0582ce 0x11cc23585b89607 0x2c2604b8290960f) (w 0x2c1a585c25b06f9 0xa8c1474b0d8a0a 0x5ac08381b2961f 0x135c06e84d2820f)) (q (w 0x23e607a88f89623 0x14ba589c2af0521 0xb7c1bc4b15840e 0x2c663888426962f) (w 0x2c0a17dcadb05f5 0xd641d24adb8fa2 0xd4c1d04b03856e 0x2c7615883a29637)))) (q (q (q (w 0xef258fc2e906f5 0x16445868a9707e6 0x81c1464b218a0a 0xdf406d83789647) (w 0x2c9e36684fa964b 0x1bd617a86f50b89 0xa12594c8d709a9 0x2cb63338b2b83f2)) (q (w 0x1832597c30705d9 0x14b429b853903f2 0x2cc623884d48c1b 0x2cce0f582a31225) (w 0x10ea59ac6670505 0x2cc41de4b37881e 0x124c1f38b289663 0x35c0ee4b39892e))) (q (q (w 0x16e418382ea9677 0x4644764b3d8b7e 0x2cfe1f383d291db 0x16fa5a0c4970926) (w 0xc1c2df4b4388a2 0x24b25a2c4510b72 0xbac2df4b4784ca 0x2cc25a2c451168a)) (q (w 0x8441934b319346 0x76c0ec82929693 0x2d360a181cc9697 0x14b429b8235042d) (w 0x15d4532856c969f 0x2d4608c81ac94cb 0x6ba5a9c4eb0ec1 0xbbc1924b5582de)))))) (q (q (q (q (q (w 0x2a3448781ed0462 0xc6c12182c696af 0x2d6648b881e858f 0xe7a5adc2d10629) (w 0xfa424a4b5d8566 0x22cc18a4b5f87e6 0x134424b4b618d1a 0x1f162b287c489a3)) (q (w 0x125c2498031167d 0x2d5c0178a8c967f 0xbc018853696af 0x124c1e48b3096c7) (w 0x45c4504b65892e 0x11b426b4b67823a 0x4aa50eca1d08b2 0x6ca095c0050016))) (q (q (w 0x91c4964b6996ce 0x47459d4b6b848a 0x11625b6c3270646 0x113c594446d88da) (w 0x14fc2974b6f877a 0x26fe21689be96e3 0x17f25b9c5490b39 0x25442ff4b758afe)) (q (w 0x2dde25f85fe92a3 0x17f44a8855d0c12 0xef41f985ef111e 0x16ec2dc80df16ea) (w 0x17f24a8cb070b8e 0x25462e389510a26 0xc0c2888ac90a11 0x25442f889990bda)))) (q (q (q (w 0x171c2dd85b901be 0x15bc209857492a3 0x20404787168827 0x2de61e1842896eb) (w 0x120a58ccb1909fd 0x5543b34b7b8206 0x17ba5bec7e70f06 0x40c4d74b7f846e)) (q (w 0x20841e1842a9703 0x2e1604787769707 0x19624bcc59312f1 0xaac3fc46598c22) (w 0x243644b878e5e 0x14225c4c81b001a 0x1e4a5c5c2a5053e 0x2e363f1800d0012))) (q (q (w 0x4345c7c09d0361 0x76c0ec828c9723 0x1ea25c9c00d0012 0x1ea6147828d00be) (w 0x1ea25c6c00f1719 0x3c5c947a9964a 0x1ea63d4837c9727 0x343514b95849a)) (q (w 0x1dfc007877f0012 0x17f423b85d8972f 0x1e5a5cdc6011733 0x1fcc004800d001e) (w 0x83c0888328973b 0x2e8604e8796973f 0x2e825d1c58f0519 0x10cc27e4ba18136))))) (q (q (q (q (w 0x2b3e56785e4974b 0xf425d3c0df09b5 0x141429b4ba994e6 0x1fd41e187ee9757) (w 0x2ebe282852e975b 0x2ec611b82310519 0x2e662c08b991535 0x14da5d9c1b91361)) (q (w 0x1c4427f4bb5877e 0x25864b085d88e23 0x2cca5dbc0db0651 0x15ba599c5850b1e) (w 0x164c1288bb98b02 0x2ef62c885349777 0x18225dfc30306f1 0x1aac2134bc18b2a))) (q (q (w 0x2f162bc859e9787 0x2d425e3c4551681 0xca25a8c4f502d2 0x10cc27f4bc9841e) (w 0x24404a88e29797 0xc40d94bcd8242 0x2f46176837a979f 0x2f4e59d80a10365)) (q (w 0x2f3e27a811f179d 0x2f425eac25306f9 0x96c5df4bd19252 0x21b62c9886c97af) (w 0x15d25eccbbf0741 0x96c5d84bdb84b6 0x2c7c06e85bc97bb 0x2f5e5eb83a097bf)))) (q (q (q (w 0x49624989ed0249 0x2f865b182130521 0xe4a584c2051611 0x166421c439396c2) (w 0xa422ccc41907de 0x181c5b0c02d0066 0x2f8e19383231676 0x2244561c4771585)) (q (w 0x2c3a5f2c2730c02 0xfcc5064b0f8b26 0x135a5f3c5ef0be2 0x10fa5f4c40102ca) (w 0xdea21ec43d0766 0x10fe18389c100ca 0x10a41f180190075 0xee21980a909fe))) (q (q (w 0x18024aec58d12b9 0x167a561c5fd1586 0x28e25f5c53f0b1a 0x28242134bed8b16) (w 0x2dd427e86cd0d56 0xa8c13885970ee2 0x161430084dd17da 0x5da2cbc437085a)) (q (w 0x165c5614a0980ce 0x17f22cbc5850efe 0x2fc62bc8bef8ba6 0x1dfc55b882f1125) (w 0xd6c1cf4bf38a96 0x2b5656a84fe97eb 0x2fc45cb8bf3149d 0x2fce2fa878497e3))))))) (q (q (q (q (q (q (w 0x17f25fbc8d70bfd 0x10dc1de4bf98af2 0xfcc1f3885097f7 0xef422789da97fb) (w 0x2d962788b6493b7 0x81c5398bff87a2 0x16443bf8b9704c2 0x2ffa600c0690a0a)) (q (w 0x7ac1288a8b07d2 0xb9c06d80d71802 0x1dfc00380df05c2 0x276a5ffc5050b22) (w 0x2ffc35183cd07fe 0x2ffe03485050efe 0x2e5c50185430f05 0x21ec12a83cf079a))) (q (q (w 0x14142c88bff05be 0x115c35143cf80d2 0x16fc3848a93079a 0x14143bf8069079e) (w 0xf3e4548284879b 0x15bc5ffc5790f05 0x14142c883cd1803 0xf345ff8a40879b)) (q (w 0x1bc625186f0879b 0x95c5a78a45172d 0x14dc11a800504ba 0xf3442885050b22) (w 0x1a8c10982609807 0x16e42dd80df05be 0x9cc5cb8c058b9a 0x14142c88537046a)))) (q (q (q (w 0x301e60183cd10a2 0x141429b81f11809 0x300e2c88c03079a 0x1e0c2cbc5970b41) (w 0x301c6018b9704e2 0x14142c88537046a 0x141460083cd10a2 0x17cc3c343cd8b22)) (q (w 0x1812600c499093e 0xd2c19146059462 0x1f64251873c9807 0x301e1a585f2980b) (w 0x302624f84a10e9d 0xe92605c4a90e89 0x2edc5724c0d868e 0x302c4084bb7822e))) (q (q (w 0x165447e4c099812 0x12441f489f491fb 0x303e250874c93eb 0xe7a608c00d03b1) (w 0x1841464c13853e 0xc8c06b82ee982b 0x164c3044c17864e 0x306e24f87fa9833)) (q (w 0xa42441c25d1105 0x107c03a4c15982a 0x65c300805900eb 0x282c21341978322) (w 0x1c5c5ba84330506 0xacc5cb47718ee2 0xf343c24a0b8572 0x8ec11a8290983b))))) (q (q (q (q (w 0x12441f485f2983f 0x308607a81a08923 0xdec1be82591675 0x30960aa87589847) (w 0x5322eac5d50779 0xe144564c2781c6 0x12dc1ab8c26915b 0xecc1dc84ba984f)) (q (w 0x17602e84149853 0x20b220ac5111419 0x162c363482d89e2 0x23962c988e48d8f) (w 0x21f2506c12116cd 0x70458d487d89ea 0x30ae0e28b0296cf 0x2892605c49f1815))) (q (q (w 0x13cc0834a258b96 0x23b627a88ec820f 0x1bd2284c00f0a11 0x165459146f58b52) (w 0x2ece0868bb29647 0x2c3a599c1f31665 0x162c5e24b0f84a2 0x2f260918bc8978b)) (q (w 0x2e625b4c87d16d1 0x164c4414c2d83e2 0x124625884909107 0x2a3a4bbc3bb12ed) (w 0x12845564a8f800e 0x28ee27a8a3a955b 0x18125f3c91717cd 0x7d4613460583e6)))) (q (q (q (w 0x4a4003812c984f 0x4b61748bde8253 0x10a2174c4e71549 0x2f7e1e184330102) (w 0x28b23f1c7e31719 0x1c0bb4a2d805a 0x137426a4b8d800a 0x167c20c843a985f)) (q (w 0x247c1cf44198b46 0x30ce1a0839e9863 0x147261ac4330e29 0x45c4d44c378786) (w 0x30ee27986089873 0x30f628885130b3d 0x163c10882031225 0x31060168326987f))) (q (q (w 0x2f9a621c5c70bdd 0x8445f34c458b8e 0x2e7412781e697cf 0xc9a127c2db05ce) (w 0x29cc2ab4be797ce 0x29e457245578a5e 0x1a41304a79822e 0x311e2b78ae58ada)) (q (w 0x2904034827104c1 0x8bc60b4c4991d6 0x31360078b4a9897 0x24006800f0dad) (w 0x2ea429b4c4f903e 0x165e2c285969753 0x2e8a237c46f0925 0x107c03b4c5184a2)))))) (q (q (q (q (q (w 0x314e2b0859e883f 0x1e2262ac5850c01 0xde262bc58512c2 0x8bc5404c5984e6) (w 0x3c0ef47bf8f7e 0x316e2878009001a 0x76262ec2d70a11 0x18b43444c5f801e)) (q (w 0x1a26152839e8c5b 0x2e9e0b98ba706f5 0x318612d85930f51 0x184a631c45113d9) (w 0x184a0a8c15302a2 0x59c26b40f181e2 0x163c157828e98cb 0x31a604b829298cf))) (q (q (w 0x2abe2b88aaf0ae5 0x31ae15882b718b9 0xc92636c035064d 0x31be1728a810066) (w 0xcc1048c5d0649 0x140c26385fe98e3 0x125c1f3897098e7 0x21cc61649718926)) (q (w 0x11c42f84c7584aa 0xbc6204c778ba2 0xfbc1f685f29883 0x31ee107829298f3) (w 0x30ba63ec2110645 0x82c62e4c2f8882 0x2ea263fc325064e 0x8bc1cf4c818416)))) (q (q (q (w 0x321621684289907 0x2932643c123064d 0x27e42f94a4d8786 0x3226168831693f3) (w 0x322e5df8bb118b5 0x32361a2834f18b5 0x196032806912d9 0x1d1c006800f0e71)) (q (w 0x2f823a3c7470012 0x8ac4324c8f8c0e 0xe6427e840d04da 0x1b3405380a9072e) (w 0x127424d86270d1a 0x21844e386451066 0x2192648c07f0866 0x9b411583e30936))) (q (q (w 0xe6427f84fd081a 0x1b3405380a9072e 0x191441986270d1a 0xd3410183268457) (w 0x3c00481da84db 0x219656185a087c7 0x324e2e883bd0b06 0x17ba64ac2d90645)) (q (w 0x325e1cf85fd0b36 0x3400481db127d 0x14542e98c5b001e 0xe7c15989f1192e) (w 0x17d43f14c978b16 0x14f63d6853c9933 0x24fa3d6c4350779 0x316c0ed8c9b8b16))))) (q (q (q (q (w 0x327664b835506b6 0xd5464e86930011 0x32762bc8c9706b6 0x15e464e86930019) (w 0x327664b835506b6 0x15e464e8693001d 0x1a4e64b835b06aa 0x325c2fe85eb1789)) (q (w 0x1a4e2bc86930566 0x325e08180f30e89 0x1f7a64ec4eb038d 0x327e39f877501ea) (w 0x325c39e80f50f99 0x3c00486b6992f 0x2e2235bc813001a 0x22a42134813801e))) (q (q (w 0x7f441248a98506 0x114459c4ca18fb2 0xfcc4164b3989e2 0xfb441643e987d2) (w 0x213c55f43ed87ca 0x3296047842a9947 0x40c18c4ca78786 0x32ae0aa8abe9953)) (q (w 0x2ee2656c1bd0745 0x9544394bb984aa 0x32c61988394995f 0x30c659c2cf0635) (w 0x10fc41f81d8996b 0xc2c19183250066 0x23c486443f860e 0x32e633d8ca8996f)))) (q (q (q (w 0x32ee14e807d1201 0x17fa337c66f0ded 0x14442f646f789d6 0x259c3fb45118a2a) (w 0xb0611b82c092cf 0x32f61bc831d0519 0x25ca65fc2e50b79 0xaf42d0497383e2)) (q (w 0xa42660c58b0af2 0xcf41ca4205840a 0x331612d8b049987 0xc9a253c4a713bd) (w 0x305a4efc2150222 0x307c2ab4cc78b4a 0xcbc30b4cc98a5e 0x97c44e4ccb866a))) (q (q (w 0x333e12e828e999b 0x27de27e814f13ed 0x2ea2485c0931215 0x5643054cd196c6) (w 0x335629f85ee99a7 0x19aa66bc1550ec1 0x15c266cc2a90546 0xc6a66dc57b07fe)) (q (w 0x163c3044cdd83f2 0x33860e083a299bf 0x2d9c152829f0cd5 0x3fc3054ce199c2) (w 0x339618188e699c7 0x12da673c5431789 0x17c450a85ff0836 0x17044974ce98b8e))))))))) (q (q (q (q (q (q (q (q (w 0x33ae2758a4e925f 0x2032676c4a50d49 0x17345fc4cef99d6 0xa8c1548cf18cd6) (w 0x28e446b4cf3901a 0x20242c78a4f0af2 0x33de2c0866a99eb 0x67a67cc4bf0b79)) (q (w 0x33d44064cfb9066 0x293c4064cf399e6 0x20cc1b8819c99eb 0x190c1b4898299fb) (w 0x33fe1b68983833a 0x203a680ccfd0d19 0x174c3354d038bea 0x341e2bc8bea9a0b))) (q (q (w 0x17ca684cd030fbd 0xd7c2c1854b096e 0x34362c2866a9a17 0x203a687c5c70bfd) (w 0x1f343ef82d119e6 0x3e407f865899e7 0x99c02589c90492 0x1a0c31e8375030e)) (q (w 0x554346868f1066 0x61e27384b68097 0x340c40485c70be2 0x1fbc1ca832b11a6) (w 0x1ff427587610096 0x1dec13d87cd0f36 0xe145a9404b89ba 0x22da025c7ef0096)))) (q (q (q (w 0xcc42758761070a 0x33d40258745192e 0x1fbc3e687df19e6 0x164c61d404b8ef6) (w 0x3840c8404b8096 0x19662e089448493 0x152448d8acb1471 0x17fc2e68d028d07)) (q (w 0x1a3e14f82a50cd6 0x2f12565c30b0bfd 0x19ac4068cf3847a 0x33841cf891f1596) (w 0x2b2c1cf4ce18096 0x34366798d0c9a23 0xd643a28c091945 0x17fc30085c119ee))) (q (q (w 0x55468888110f9a 0xcac3ef8ce10ec2 0x2d4a651c04b073e 0x13ec36a86491956) (w 0x13743e687451812 0x219651c88649957 0x3386404858f0b0a 0x1f7c025868f1945)) (q (w 0x328e279877a8d1f 0x2032347cc190d1e 0x33844064cf7855a 0xe7c1a983590cd6) (w 0x12c3478cf71956 0x1a3e60c8ca30fbe 0x218c62183f311ad 0x32ae349880c9947))))) (q (q (q (q (w 0x2852025c04b0d1e 0x17d4407868f8b02 0x7dc28f4ce18cd6 0x193c31781050046) (w 0x2d6c16682cf15fa 0x193e0fe83150632 0xc52189c3130341 0x146a5adc33503f6)) (q (w 0x1b7430781f70452 0x20c04486130c16 0x33de0fe8281050e 0x338a669c15719a5) (w 0x7dc28d4ce381f2 0xcdc08687449a23 0x3540b783191142 0x13cc0d881af01d6))) (q (q (w 0x6be1aa83a0821b 0x344e14a80790509 0xdbc67b82970501 0x20c443f82cd059e) (w 0x17d434688551166 0x250267bc1fd072a 0x203457c89310af2 0x20c442382810c9e)) (q (w 0x1a3434888551166 0x1e6c3fe8cf703fa 0xdbc43f464f900e 0xe54346864f1166) (w 0x7f43f7881111a6 0x23c443464f8f9a 0x221e02587bb0ef6 0x20343ab85491789)))) (q (q (q (w 0x310a4a0c809052a 0x146c1ca85390656 0x198442a86e10d1a 0xdbc2de89410502) (w 0x171c3e681fd0596 0x17d440789510a02 0x12c3dd87ef0c9e 0x152450749418fbe)) (q (w 0xa544068579178a 0x15fc5074cf79012 0x218c3a284b9096e 0x33dc1c9832b0662) (w 0x193c2fa880f1282 0x1f343ef880903fa 0xe4e3f7804b0f76 0x2bf400d862f0209))) (q (q (w 0xa0414383191262 0x1a4442a88b3108e 0x17040cc83950d1a 0xdc41b785bb110e) (w 0x201c16582cd059e 0x12c3dd87cd0f36 0x17d4407880b0a0a 0x1fbc1c9881111a6)) (q (w 0x22cc3e6887f0fbe 0x234c40883950d1a 0x29cc4ed462f8fde 0x2734317864f83f2) (w 0x17d440785910a0a 0xe4c40587df1012 0x21fe28289508c5f 0x202c31785f5101e)))))) (q (q (q (q (q (w 0x1d821c9c7df0726 0xe4c1c2862f99de 0x6ca1c9c7ef0fbe 0x66c3bd888789e6) (w 0x250603c814f01d6 0x276e2c689ab12b9 0x168451c8a250f59 0x33be2bc858b0f5b)) (q (w 0x202414c880d0e4e 0x6f40864299852a 0x20c03d877b0e4e 0x162c489407b80f2) (w 0x261410f880d0af2 0x6c14a829900f6 0x201c3fe82870502 0x145c408879b1012))) (q (q (w 0xae45e24cf783fa 0x1d5268ac539101a 0x146c28e81f70046 0x3454678880c8eab) (w 0x196c37985c499e3 0x178c2f381f7094a 0xacc5e24d158a36 0x33c629c8cf1101a)) (q (w 0x345e42386e11a29 0x33de0fe8cf70631 0x22cc37186fb1a29 0x345c3308cf70cee) (w 0xb340fe880f1022 0x1dec4ac810c99ef 0x1ec14c89850112 0x1ff4143828100f2)))) (q (q (q (w 0x204419a879b100e 0x1dec4ac83a09a2f 0xf1c308807b0346 0x146c28e81f70db6) (w 0x198433286e10c8e 0x7f43cd87fd1a2e 0xc441958371059e 0x203c678836f19ee)) (q (w 0x12c3dd83930bea 0xb3e3e688110fbe 0xa0428d82991421 0xb3c33b861b0dc6) (w 0xb341b78cf7066a 0x1f340fe879b100e 0x203c678804b0f76 0xe4c40887df0bea))) (q (q (w 0x1dec6568726859f 0x7c14a8afb0102 0x1ff41ba82870502 0xbac2dd401f8f36) (w 0x1e6c3fe87550176 0x7f428d8501101e 0x284602587bb0f9a 0x28441e380cd0c21)) (q (w 0x111c00f824706e6 0xc0436d86dd0d32 0x7dc2e084a505e2 0x14742f185e71a2a) (w 0x1b8c34286fb0a36 0x19dc33988b30c36 0x7f43cd87fd062a 0x33c402587bb0f9a))))) (q (q (q (q (w 0x20443ef85f5101e 0xdd200fc2cf0726 0x19ec30f831b1282 0x1b740fb851b0dce) (w 0xa1c14082991996 0x7f4407879b100e 0x5643188104819b 0x8c0fb87550db6)) (q (w 0xc6c28d851d196a 0x1a1430c86e106ea 0x1ff4066865f0cc2 0x8e19b81fd0f36) (w 0xe92066c2950509 0x1dec4ac810d1a26 0x199c33d831b19c6 0x1b740fb851b0dce))) (q (q (w 0x91c1228ccb0c1e 0xcac19783350046 0x7f467882cf003e 0x1f343cd88070ffa) (w 0x20441c9804b0f76 0x7e3ef85f5101e 0x87c54585411019 0x1ec00d89848047)) (q (w 0x1e6c40387fd0632 0x1bec29d85e2820b 0x185c37681051166 0xa1c14082990046) (w 0x16443dd879b100e 0x1f34166880b0a0a 0x704074402387ae 0xfac1ac814b0292)))) (q (q (q (w 0x1d1407588511516 0x178c49883190a72 0x8c33088470c32 0x2ff41658a430f9a) (w 0x14142c889cd077a 0x1eea011c80b1012 0x21c4c24105811a 0xa1c1408299020a)) (q (w 0x1f7c3cd88070ffa 0x41602587bb0f9a 0x1994323808f0345 0x8c19a8311020a) (w 0x16fc38485c108ae 0xb2c1b8836f0b76 0x141402587bb0f9a 0x202c2c88c3b0ef6))) (q (q (w 0xe4c3ef85f5101e 0x41604787ba8047 0xa1c121893f1019 0x17d440785050b22) (w 0x15dc035826e821b 0x70414c86010326 0x334c3b0860f09d6 0x1ff41ba814f02aa)) (q (w 0x3e45b5879b100e 0xc6c19780ff192e 0x1a1430c8b5b062a 0x43432f866110aa) (w 0x1e6c40387fd0046 0x41440887bb0f9a 0xe4c2c88c3b0ef6 0x17d4407801f1016))))))) (q (q (q (q (q (q (w 0x2734327804b0fbe 0x7c40585910a0a 0x1f7c40485f5101e 0x2240418610803f) (w 0xd541ad8ce08047 0xe4c655801e80d7 0x16946788d10803f 0x43627981b08113)) (q (w 0x3ac07c877b0376 0x9161c3862e81f3 0x1b8c37d8ae31a29 0x91e18a86771166) (w 0x1ec07c801b0c21 0x19ec143831b00f2 0x1b7404486e70cce 0xcd4665874503c6))) (q (q (w 0x9141238337065e 0x201c3fe81fd19e2 0x6e40787cd0f36 0x1dec082864f1111) (w 0x16442828c3b139a 0x1eec404801b1016 0xdac1b483930096 0x1f7c2fa880f003e)) (q (w 0x1ac6518d0e8037 0x17d4407801b1022 0x6e3ef88090726 0x7e2bc858b0b41) (w 0xa0a025cc970ef5 0x14145d4406b90ea 0xd141a7866a80f7 0x3e612885708113)))) (q (q (q (w 0x41632586c50955 0x91613882770ae1 0x16842d185871529 0x9be21a8bfa848f) (w 0x2cac1934281848e 0x226c34680eb10aa 0x2d8459d4299872e 0x8445a48323182a)) (q (w 0x30fc4418be2859b 0xc061548cf2859f 0xa8c1288c3f1745 0xc5618585fc8623) (w 0x20242bc83110cd6 0x33e2180c01b0602 0x340c1c3c2db0b9a 0xc44154866b149e))) (q (q (w 0x202450b8579059e 0x2f8a167c01b0fbe 0xc041674311982a 0x28e456142cf901a) (w 0x228c07784fc8603 0x1d841c283950d2a 0x28e42f5842d0c0a 0x3364686859f0b42)) (q (w 0x1f7c19583450112 0x29443b043938036 0x17c426e8a310932 0x2a842e98a4f0a92) (w 0x1f7c404829519b2 0x20242bc88650036 0x1fbc167880d0726 0xe4e08488a0859f))))) (q (q (q (q (w 0x218c62183f31491 0x343c1f98a30878f 0x1eea1f5c8631886 0x13745d242cf859e) (w 0x19ac15a87270c02 0x17d4451880f14ea 0xa5411b83990d2a 0x2f12223c5790656)) (q (w 0x15e44048447124a 0x129662b866a888f 0x15e418a82371892 0x146e26e89448957) (w 0x15e422384ab10c9 0x203413d87df1012 0x6c16d89fa888f 0x2b9449f44ab83da))) (q (q (w 0x9ec0f884ab0a0e 0xb3c2bc87ef088e 0x13744568b528957 0x8ec449842d0c02) (w 0x15e43f787df0cd6 0x16cc4fd451d852a 0x7ac138893f0f12 0x6c167827b0a3a)) (q (w 0x1fbc223880910ca 0x147625582cf0af2 0x15b40348c5704c1 0x12ac28e8507127e) (w 0x1a62bc82cf04f6 0x2572255c5051489 0x12ac681451d886e 0x21922bbc01b0fbe)))) (q (q (q (w 0x161e2bc88091892 0x161c00d84471895 0x9ec2c384a504f6 0x15e4034857710ca) (w 0x20343f782cf1012 0x150421b85a280d3 0x340c2bc8a14859f 0x1a6034880d0fbe)) (q (w 0xd442a284b90be5 0x1a42c5880c888f 0x12961738abc80d3 0xc9a2a0c203182d) (w 0x15de0d081f901d6 0x161e2e8855b14ed 0x1d622f1c3330729 0x19b416a45eb8666))) (q (q (w 0x187e29c86f88c0b 0x24f203ac0750329 0x21c4141462f853a 0x1a544518bca8c63) (w 0x197e42e84fe8c9f 0xc9c12181f904fd 0x6840a780eb06fa 0x19863338649033e)) (q (w 0xca2336c20f0621 0x3c004800d03b2 0x24c3c7467398ba 0x3ec0a986108cef) (w 0x1b160d0819f0202 0xe001863902b5 0xa1a31cc08f15a1 0x1bb60d086db90ea)))))) (q (q (q (q (q (w 0x7e407586f98486 0x1c2619183250702 0x23ba3aac27306f9 0x1e3e1e084a70862) (w 0x21c656d854b0fa9 0x11240ad863b0d71 0x10cc38f40c98192 0xe9c1d5848682b7)) (q (w 0x9f4148804e8c77 0x9f614a807903f2 0x31e0ea80c70c09 0x18165ba825b009d) (w 0x20cc43ac499164d 0x40c46389fc9107 0xe36316838c9113 0x24da316c07d1135))) (q (q (w 0x9f44f948ef8786 0x126427d88530daa 0x9f616583070be2 0x2496322839112f9) (w 0x254249ec25b18d1 0x13cc3a849418b6e 0x261625b85f092b3 0xef44f9c54f0be5)) (q (w 0x28c60fc886c9423 0x23c4d7892515a1 0xa9c58449258206 0x17c44418ad0948b) (w 0x9f6081830704fa 0xf0424e84311375 0x7e402882868783 0x292642d8ad09107)))) (q (q (q (w 0x18b253bc61919b9 0x29dc321462d853a 0x1dac61a8adc94ef 0x2a56219872c9517) (w 0x197255ec5051769 0x181656889fd0c0a 0x2b8e1cf827106f9 0x27aa572c49f1051)) (q (w 0xa1c28f83fb0486 0x27ae0fe83c3194e 0x22da338c671062d 0x12ea593c33101ee) (w 0x17c42f7847107e6 0x2cae150828e88e3 0x2e025a9c08f0ee5 0x9ac39e4b5b811e))) (q (q (w 0x25ac3a0426b9266 0x3dc39a496b9266 0x6825b5c47b192e 0x2ed607a8ba5811e) (w 0x2f8e15382030521 0x2fee10189ff0521 0x17c21f1c00d07c5 0x1d2625c5d306ae)) (q (w 0xbb4139800b01c2 0x522634cd0f0c02 0x1744176890701ae 0x10c1af899910c6) (w 0x312c2848ca39896 0x153c1de45118a22 0x10c1af81489957 0x332e1328282996b))))) (q (q (q (q (w 0x228c2f2895309f5 0x254e3488695108e 0x1a5c330832b1241 0x15e44144cdd853a) (w 0x33c64f3800899c3 0x33de1a683430ce5 0xc9221fc43f0bf9 0x13745674cf799ee)) (q (w 0x34362fe86010b82 0x59c5518c6906f5 0x31a60e58b0509d6 0xdf2688c8d71a1d) (w 0x2aa2689c5ff0986 0x1442554c1f104e6 0x144c2c0857f096e 0xffc26c4d15837e))) (q (q (w 0x245c25b88d71a2f 0x29fc28884b90286 0x2854176817301be 0x31a40df8d1517de) (w 0x166411d80b48287 0x32d42f988cb005a 0x3a425b835f0086 0x2a8c2ff83e30ba2)) (q (w 0x237c2618173083e 0x144c23d837906f6 0x6fc288c57f18b2 0xdea465c14318d2) (w 0x281a68ac6010986 0x167a503c5c719f2 0x33e6303854b0576 0x15ba409c81b1025)))) (q (q (q (w 0x34663038c5b07c6 0x50e0a188cb1a29 0x3164465cbf10f05 0xa74040883a9a37) (w 0x347e216801e9a3b 0x91a0a1c4f30285 0x1e2413885d10602 0x91e303875506fa)) (q (w 0x3152180cd0b19f1 0x34861238cf98986 0x61e55181871895 0x140c691c56309b1) (w 0x59c2ff837b0c02 0x3496582850389d6 0x349e3ec86390f0d 0x1f544fe8333109d))) (q (q (w 0x130c4a1849f0f06 0x1e0a694c4f3029e 0xb2c3ea833316b6 0x18e43c14b5b86f6) (w 0xccc1ca868d1066 0x20a46948b5a8c73 0x34a62bc8b5b89e6 0x14746504d2b809e)) (q (w 0x180416588d70636 0x18643ec881f1a2a 0x1e1c69381030c86 0x3432693c4f30fb2) (w 0x1782696c49f0666 0x199c42382830dbe 0xdf436a86cf0486 0x137426185c109f6)))))))) (q (q (q (q (q (q (q (w 0x1b7e30386010bfa 0x127c6968773011e 0x13c6958b5b1a4e 0x78429d4d2f89e6) (w 0x28bc2d385c505f6 0xec432586f30dd2 0x13ec22f83c3085e 0x1b345bd848509fe)) (q (w 0x190c4198847117e 0x40c568878f093e 0x1ddc5c287fb0f92 0x13c69787f10fda) (w 0x15e468a41e189e6 0x34940f081ca8763 0x348a0a1c14309e6 0x17fc687860112b6))) (q (q (w 0x78658284eb02ce 0x5d45518cf10d95 0xd4448c89170986 0x1bce12f86ca8c97) (w 0xdec16b850913ce 0x246448b864b06fa 0x1422325c58106a2 0x192a678c2d70602)) (q (w 0x94c59d4d2f8af2 0x153c0a48c5d0222 0x12dc1de85f3008a 0xdf40748351122e) (w 0x345426184e708ee 0x24640f086010bfa 0x34c65f7847b06a2 0x34699c1d90645)))) (q (q (q (w 0x34bc6984d358012 0x34de66687969a5f 0x24640f08d2f0395 0x34be23d814306a2) (w 0x34ba685cd0b0b3d 0x1d545cd4d2f89e6 0x22c41bd850905ca 0xf462080b49a73)) (q (w 0x17641da843903ba 0x9e42c4827710e6 0x7c41398c5518b2 0x34ee30085ff1232) (w 0xb5c2848c7103c9 0x1b2a69ec325064e 0x34ec69e81110af2 0x246426181750c02))) (q (q (w 0x15e43794d3b9162 0x2e6c69c89e70de7 0xdf41bd82e505ae 0x1c2269dc9191a76) (w 0x34ec0e54709811e 0x50c2798d2f1a4a 0x34fe2618a9a9a7b 0x35064588d390ce6)) (q (w 0x34f409d834d0686 0xa1209dc1431a5e 0x199c32489210626 0x4120a1c29d0d2e) (w 0x1a7c57f410587b6 0xf6e2798c688627 0xbe6219814305f1 0xcec19c82650719))))) (q (q (q (q (w 0x199c49083970506 0x34940e542658d2e 0xf6e1ed8c6989e6 0x19aa310c6210d19) (w 0x20240c383011a42 0x34be2788d21901a 0x33b2310c6210731 0x13ec0a88ced885e)) (q (w 0x228c0cf84a709fa 0x34f634686951066 0x15e4432c60710c9 0x203431082951a87) (w 0x3516027808f1012 0x351e27084df0d49 0x33b627e8ced09f5 0x1fbc4698d450ef5))) (q (q (w 0x35261c483949a8b 0x6e469784f11a89 0x13f21edc13b07b6 0x13cc0e54d2f89ba) (w 0xd4448c81e11a97 0x34826a6c3db09e2 0x35362788d4d0276 0x2cb636a8b2d064d)) (q (w 0x33b2634cd4d18d1 0x198430b86d5094e 0xe2c310832b0676 0xa12676c08f0712) (w 0x1a3469e88550042 0x23c67683971136 0xa544048d4299db 0x201c3fe8ced101a)))) (q (q (q (w 0x1dec0df87610f36 0x351a69ec04f0372 0x20cc30b86cd094e 0x5fc310819f0676) (w 0x353e04783890716 0x54c01086131a8d 0x67c14284a70186 0x1a5441988551146)) (q (w 0x353c1cb889b0d1a 0x1b342534d4f811e 0x2bfc0cf869f1066 0x1384047838902fe) (w 0x137467a4d5189be 0x1fbc4088c691a7a 0x4ee6a6813b07b6 0xc9a132c29d04c9))) (q (q (w 0x181c1a682bb1222 0x244662e8cf687b7 0x18b209dc4f10275 0xcb41154c698206) (w 0x34f6122801e8457 0x25f6322836b12f9 0x10cc14e822b1975 0x1f84390810315a2)) (q (w 0x2dd43e387910fba 0xdac141422b8332 0x1caa6a6c29d0c5a 0x353439789eb10fe) (w 0x17d4370861b0d5e 0x40c56886430c8a 0x354e0cc8b750c0e 0x354c2fa8d0f0fad)))))) (q (q (q (q (q (w 0x72c6aac22b09d6 0x1dd26abc0690332 0x343c3c24d5989e6 0x13cc0e584eb0bea) (w 0x13c6ab8d591ab7 0xf3c5bc4d578276 0x14fc4fc43cf83fa 0xcac30b87e51a8e)) (q (w 0x243448081fb03fa 0x27e63f087dd0f22 0x7f427e89b70fc9 0xe4430b8ca91a8e) (w 0x1f9c4fc82950536 0x1f743c883890716 0x186408183c10fc2 0x2b4441986cd0c86))) (q (q (w 0x126c4f449b7811e 0x185c6a384fb09fa 0xe5414b829b065a 0x1a3436689b71136) (w 0x40c56883c11066 0x1f743f0875b011e 0x26de3e387750f22 0xda61b583691249)) (q (w 0x190c370860713d5 0x2b4432286af0c36 0x10d425b49f9811e 0x2084411801f10c6) (w 0x21fc6838826886b 0x245c4fc8435886a 0x226c1ca82950656 0x17d4419868d06d2)))) (q (q (q (w 0x27e6081808f15a2 0xa543c1859717e1 0x14044774d078c0e 0x20c443f89510f02) (w 0xe5c2fa868d0f0a 0x27e43a883851a0e 0x7c2168b7893f3 0x1f543e885f5086a)) (q (w 0x10d61ca82950656 0x20cc357868d072e 0xe140aa819f0c8a 0x27e43b98759011e) (w 0x6e40df804f136e 0x341e09d80691aae 0x353439883690bc5 0x1914419861b0d1a))) (q (q (w 0x6645ba810315a2 0xdcc1b68d1c9a9b 0x353438f88d9138e 0x18ba115c0690456) (w 0x1e1c38b849f0c9e 0x13cc3b9464f89e6 0x13c115864f1a3b 0x8ae683813b00d2)) (q (w 0x193e24f833314b5 0x17945bd80cb0435 0xa5c14d8847117e 0x2b444808b810c86) (w 0x1fac047849f0666 0x1eb441540cb8206 0x2d6410dc82919c2 0xa541ca832b0666))))) (q (q (q (q (w 0xda4419889b0d1a 0x32c0478ad10bea 0x351a52dc1030c0e 0xcec19c82970c2e) (w 0x1b341ca839709f6 0x1e3c0cf88330d1a 0x1d64047838502aa 0x1f2c3e387d911b2)) (q (w 0x1a452d87cf0f1a 0x228c28d84fa94b7 0x22d434a85c10c72 0xe1424f8333072a) (w 0x1d443c387730eea 0x8ac0df81b914b6 0x4ec034804f1a0e 0x21fc4f587f48457))) (q (q (w 0x1b8430d86af0a37 0x17d432186450ff2 0x18e63e4860715a2 0x18e4683c4f30eed) (w 0x2b443bb46398102 0x13fc36a864909e6 0x1fec24f84330102 0x1f6c3e4804f0c72)) (q (w 0x4ec11580690e46 0x17d428d87f88c73 0x190c3708607170a 0x27f432286af0c36) (w 0x146e3bb87c902aa 0xf0c51786590fed 0x137426f869f0dd6 0x215c27d840907b2)))) (q (q (q (w 0x146c3fd849f13ae 0x211c08187ed0fe2 0x27f441986cd0c86 0x1ddc3e4875d02aa) (w 0x1f6c31c81bf0372 0x4ec034804f0456 0x4f459684fe8457 0x2a6c3f143d98932)) (q (w 0x13ac6258c17046a 0xf642f985f10b8e 0xa741a881990396 0x1c8411580810866) (w 0x13cc3ba813b009e 0x1c6c4f443d98276 0x11fc32386b10852 0x23c1428cb70cca))) (q (q (w 0x1f9a28dc49b093a 0x1f8c28d82950502 0x174460b81f9046a 0x17cc2f888631896) (w 0x245c02786070932 0x1f843ee879106a2 0x13ec2188d468a37 0x191c451871b09fe)) (q (w 0xe2c110867e8c73 0xe5c1cc82850712 0x30da33fc6650d2a 0x14fc60b87e503f2) (w 0x17cc4318c4b0a72 0x2bc43f249e986a2 0x1d5c66a85390b72 0x1d5e48b85c71886))))))) (q (q (q (q (q (q (w 0x2f1449f853f0a0d 0x7e414382430eae 0x27a409e84b9064e 0x1b9433f82950fce) (w 0x181c28d86390cca 0xd442ed830f0262 0x1d6c3f087dd0f22 0x6e43ba808f037e)) (q (w 0x4ec03483d9009e 0x152464943d98456 0x245c30385f30be2 0x245c1f5475786a2) (w 0x20641b68c9087d7 0x343c39787ab1006 0x2dd414c85f50706 0x17a42ff43838332))) (q (q (w 0x25a43ab84b90832 0x72c2758383052a 0x13c0cc83510c0e 0x4ec034822b07b2) (w 0x17d467488fe8707 0xd4448b808f0532 0x15e425c8a0e8eaf 0x3bc27d49e990c6)) (q (w 0x171c41984990d9a 0x2df4413819f10c6 0x2bc60cc835101df 0x10b426e8aef1309) (w 0x171c24c84ff09f6 0xd4448b860710c6 0x10b45bc8822930b 0x26142bc801f17d6)))) (q (q (q (w 0x191441986af0d9a 0x5544f48768930b 0x17d45788985033e 0x6fc3ab8295011e) (w 0x4ec034804f0706 0xf641158351122e 0xf661ec8d5b0707 0x1e0c5f882b50b2d)) (q (w 0x181c1c183d90372 0x1a341b98cfa8707 0x1b121ecc3971076 0x99436a45978c92) (w 0x72c219817909fe 0x1f843c881990e42 0x217427d4265811e 0x185c1938d4701d6))) (q (q (w 0xe2c195833b03f2 0xe5c1cc82850712 0xf0c3558c848717 0x14e429d86cd0b46) (w 0x18542f384fb0dd2 0x181c1c483911aa2 0x23c31c87030f1e 0xa6c14b8295093e)) (q (w 0x13ec2cb86d48a77 0xce457f86171a8e 0xa6c3f3853b072a 0x1a54332838b052e) (w 0x9940df875b0c72 0x1f8424f808f0f1e 0x1a43f587910fba 0x25f41b6819e84cb))))) (q (q (q (q (w 0xf640cc8b750b2f 0x284a362c19916ea 0x7c2e08539085a 0x127c2758945178a) (w 0xa5414e89690e62 0x66403481cb0d8a 0x13c115838304ca 0x23c2cb46c58276)) (q (w 0x165c04783d88b2f 0x67c30f8bc487b3 0x1d9c24f808f06da 0xa541c283910ed6) (w 0x187e2bc87ac8b2f 0x15c451c8a251525 0x17d4121882b19c2 0xe5448182f306ea))) (q (q (w 0x190441986850d1a 0x1dac4148155033e 0x1d9a381c607103e 0xe9c52547ad803e) (w 0x2bf457f86b50d3e 0x143428585e08d6b 0x7540aa83749207 0x137c48186b503a6)) (q (w 0x10b4204878f0f5a 0xe5427d84ff0672 0x211c45f868d0d9a 0x190432188330d0a) (w 0x1e921bac49f052a 0x10b457e84ff0672 0x1d8c3a987ad19a6 0x67c08081550ebe)))) (q (q (q (w 0x127c2fa83750342 0xa6c2cb808f0e06 0x6fc1ec8295052e 0x13c09882650d8a) (w 0x8ac187813b00d2 0x15e43b842658706 0x1b343c186670d56 0x127c21984ff0daa)) (q (w 0x181c0da87870e2e 0x1a41c182651a96 0x2b4c17d43758276 0x228c25384ff0f06) (w 0x1a5427084df108e 0xe5c42985f50d22 0x1de43be8385093e 0x6fc0dc87510f0e))) (q (q (w 0xe0c1328d5906ea 0x1c5a1bac13b00d2 0x33bc3c2438389e6 0x6e43bf87830bea) (w 0xdd414a829d0706 0x99409d804f1ab2 0x17d467487f884cb 0x1f6c3f9822b06a2)) (q (w 0x1fd2115c13b04ca 0x2f7c21481f9157a 0x1fe433386ab050e 0xdcc2fa86d50d9a) (w 0x181c21989c709fe 0x2ae43fb4375893e 0x137c21682fb0707 0x1b3427d84ff09c2)))))) (q (q (q (q (q (w 0x17d43218833108e 0x6fc3ae8155033e 0x2e143c783750e46 0x66411587fb093e) (w 0x1fb43f88069009e 0x341c09d82650fb6 0x28e459b413b84ca 0x181c2bc8571003e)) (q (w 0x7e419583268457 0x4ea132c2850732 0x14fc2f9413b89e2 0x1f414e829886eb) (w 0xde462c83e28533 0x1a1455485088d0b 0xd5c62d46b59162 0x7c15a8d188d8b))) (q (q (w 0x95455547038af2 0x1d4e43f86b51a32 0x2a8c3008d0f0d69 0x1d8e665838c8d6b) (w 0x7823b8c7550b41 0x9260b384eb0492 0x343c30082ed0a21 0x1e9662e89fa8a23)) (q (w 0x241a038c0710325 0x1eb60a5814508ea 0x13fa4becc5d06f5 0x1cc2082c429020a) (w 0x20824c2c7d918d2 0x7f412085470a96 0xb1c14349e983f2 0x186c318829513d2)))) (q (q (q (w 0x2b4432186450c32 0x14400142c78206 0x3ec3468833033e 0x20ec44d83970202) (w 0xdec52c887a93d3 0x4ec1248d249497 0x1c6452e80108493 0xec06181010e4a)) (q (w 0x191c311819f0342 0x199433e86810c52 0x1acc36a82f7067e 0x1984310883b0506) (w 0x1ad201dc30f011e 0x60c27e433f8986 0x1d6438f815b014e 0x199449286291146))) (q (q (w 0x60e04782831076 0x9f421d87710a11 0x1ad426e84e70d06 0xa744b4871f124a) (w 0xb2c1218183052a 0x13c303837b06fa 0xa0a311c33f122e 0xde42bc824312ce)) (q (w 0x13c687860105da 0x5cc0cf86450c36 0x13c047814f0986 0xfd420c466183da) (w 0x1c7c2a582c70be6 0x181c14a829d12d2 0xb2c12181828833 0x10640c1c37b06fa))))) (q (q (q (q (w 0x13c04786230cc2 0xa745c0871e8833 0xcfc1bd86210596 0x23c20c832b06be) (w 0x137c0824419809e 0xbe435986d509c2 0x1f343b084330286 0x10643fe88070e4e)) (q (w 0x924027808f0262 0x66428841058bb6 0xcfc0f681730986 0x14220a1c1050492) (w 0x9f41be837b04aa 0x181c49286b509ba 0x90c1bd82cb122e 0x95456d427d86fa))) (q (q (w 0x9f40c382f986fa 0x21c4120427d922e 0x19fc143829503f2 0x328c24c86390cca) (w 0x1f3c3c687cb0eb2 0x7b40f58043058e 0xdec2ed808f0262 0x50c13e837d0486)) (q (w 0x50e0828249009e 0xdec1658b8105f1 0xd5c1af833f011e 0x348402781430656) (w 0xc1c2844105820a 0x13c69486008287 0xb1e2f1898484fb 0x349a13ec4c304f9)))) (q (q (q (w 0x13c6958b5b1a5a 0x9f6082827c85f3 0x1c64394853b0e61 0xb1c545829d12d2) (w 0x1a34366863b0c62 0x191441988bf0c36 0x23c0818ad10c86 0xa740c142c7809e)) (q (w 0x60e02782c70e3e 0x1f6469586df16b5 0x9f40c182f911b2 0x414124804f011e) (w 0x4160cc81051a8a 0x73c350829d0cfd 0x1eb20c1c6d30022 0x4444ee83270052))) (q (q (w 0x67c3238182839f 0x342a0c1c14f02ea 0xec14a89690a96 0x13c0988607043e) (w 0xd4448b89190bb6 0x29fc62e837d0486 0xd4448b804f0e12 0x13c04781310306)) (q (w 0x73c48c85db061e 0x4ec124810506a2 0x77c44c86ca8077 0x24643038175099e) (w 0x192c3aa8cf08307 0xd4438489171a62 0x73c01d8183009e 0x414124813b06a2)))))))))) (q (q (w 0x127c4e380108077 0x53c0e786d71a76 0x1a12008c17302ea 0xd0c3008d41063e) (w 0x130c45e8011069a 0x1bcc5cd40118276 0xb940e7891906fa 0x60e027870905ae)) (q (w 0x34e210fc6390d29 0x440c1834d0686 0x414124813b0076 0x29c0be819e8023) (w 0x1b54314864709fa 0xa742198cdd0cfe 0x1dc30f011e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,4523507237986475854794115261145119),(13,117660227911766),(15,16174940336),(17,122406174417886809864421391),(29,254561618981402310714033123694201008226321),(37,7896026205551489368087),(39,1425454),(46,111611974123661),(50,133605092581515),(52,117660630597718),(53,1292559484488859662),(56,8117346603139205382289),(58,586850075887736166076705276042),(61,8966189603542111928454),(68,9187442420744721891414),(99,282270278373146871828672757766),(100,34457485285851971472023562),(101,614074477746186931297359093791),(102,1360184397399375886),(119,5050914258749962643648709570846734),(120,1012654900665982928595003260938),(124,1071986467243679917),(130,4523507237986475890834461581385759),(131,87421443268750),(134,87971601760398),(146,549710667370013839713662861458),(148,963870386419859607),(149,963870386017198219),(150,134156727574675),(157,1004408281698148505),(161,1103507265045233832),(168,123615100178952994481725446),(173,100065222467638),(194,25942769225122153660684405521167855167062856146970),(195,136904499962009),(197,121508115734677),(203,8117342099539577962640),(215,136902151151776),(231,6789226065828324253831),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,1121513967510069394),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,69520355895311878990446726),(251,23757471843),(255,10846928735012546469894),(256,10847144907794660253702),(258,8781442908838773768327),(267,819750800968704134),(268,1035927981531660455),(269,74962182493203576373837938),(270,1035927981128999046),(271,6510901097379621344388983977910286),(277,1085490117555339408),(290,130855441146029),(291,75264524628597517267083418),(292,67405510514773068648521881),(293,1342104577746755594),(295,4929100957977402469016370397888576),(304,837765199746654346),(306,792372905794208187097280798734),(309,1116992773347090489),(310,824254950418882710),(311,1085492868750647441),(320,616566986126428274668372074641),(332,55617339503370884014661649),(352,8855301948225745174700),(354,1080969475564880016),(358,8781690611767021273263),(359,8892402627246401388689),(362,11289920815357093109778),(372,205),(373,837769598330101906),(374,1089971177462849682),(375,1089973376486105234),(381,62476170255734852596722090179832643650),(384,75264524628597516058960017),(392,71939314343690258917744806),(393,16617053857906804223007045228454862882),(394,15839207605),(436,26296534928099783345561631),(442,1121528813870317752),(449,114362095050816),(451,1094497319830085813),(453,1961820292254782700415791487796616517598993046029992173582),(454,247606446115881701997610811420),(457,64684283546847403920375894),(472,132506117955762),(480,5839069206),(483,9187573055373639614641),(486,133606166216734),(487,31133049948863736691679246),(492,292766414593712159),(493,596754504224666594391851450513),(497,1026919682631098536),(500,133606300901577),(501,136905506619549),(502,133605092892873),(510,181424519471114),(517,102816284008602),(520,1026942225639629000),(521,130857051988138),(522,1080992019110232231),(527,1067447680156934282),(538,30512415137465843810931081310138961125654909034510),(542,16107839632),(543,129754922934453),(547,1121523314298642585),(548,1522279351851835410),(550,133605831139541),(561,1094505566838538410),(566,1089992620221554834),(567,9039904513996642492566),(568,9187577548526832779416),(580,12550750367),(584,9187478466036227449016),(594,133605830877331),(595,23623311433),(597,133606166421685),(598,1121521666105204940),(599,1026940026482163865),(602,1121530462063755417),(603,1121521666105114777),(616,8191322754260644618390),(628,7563885732483294199948),(641,136351992602781),(643,16242229475),(644,1026919683100868776),(653,2776746339996619072036748989664891449324593181),(654,1085497268072161425),(669,22016355110099644074337875040237310157741466312733),(670,297137347420983308888509530152),(672,73146875104243433854066857),(680,1117024664621465768),(681,1080992019110232232),(682,1121529912375042229),(683,74962256325246109491724454),(699,10552366373101231136782),(707,616568195199871395230107009238),(715,5030423845294406231884469788598303),(716,15906709713),(725,93696068076206599713513494),(737,13872496542212319518776),(738,1675403390463148084),(746,9187582055974079889589),(748,1117027414004367540),(753,1441218405574606903),(757,6715317470896962609180),(763,27381350458),(770,86445095896377465164455967),(773,14351864145614343323654),(774,4827785482278861670450123736801302),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,14499591230488700059682),(779,15089887040847405711394),(780,3449143),(781,3481903),(782,28790456400),(783,8966203118190224343185),(786,3318029),(787,3481873),(789,3547409),(790,2398346971400487747601),(791,11806461178466844139537),(793,3449113),(794,3514649),(795,3547417),(796,8701401334574001750175287116800014),(797,188022327369750),(798,3416349),(799,828762948495417479),(803,3514655),(804,3547423),(806,26844479546),(807,4464526444836547952695),(808,3186987),(809,1004405532986228875),(811,30226576963107594317611036),(812,16175038581),(813,3285347),(814,12550750235),(815,396360749754269710),(817,1445681871819423758),(819,3547439),(820,3186995),(821,963869287847886934),(822,71939314343690258917744775),(823,3055923),(824,1589801458478759958),(825,68915671624575129729958038),(826,1400645325454360590),(827,55012581810496695578968118),(829,3547447),(831,582583352616985332079934690775999503859726),(834,8744783614469786189992),(835,13872496542762075086873),(836,106115221545129),(837,80273610948675),(839,16712097965),(841,16712081601),(843,3547457),(844,3318099),(845,2028448957264014187361744988487686),(846,3318109),(847,14942313105852063088706),(849,711649014735487006),(850,15052993570294320398402),(851,3187019),(853,3383631),(855,3481935),(856,3514703),(859,1035926881885814886),(861,3383639),(862,23019094104),(864,3514711),(866,9187500967539139477657),(867,16175087821),(868,1089951383434608754),(869,131951194357894),(872,14315123807345938333762),(875,1116972981198831736),(876,1441187618846343197),(877,1292558934397468686),(880,3449191),(881,3481959),(886,1734183115005848895502),(887,1035943925054292115),(888,4464634531228745654297),(890,222109201236019),(891,1999005),(892,6308998163283954548750),(894,3088737),(895,1950089428668399638),(897,72846193351496097525465233),(899,188571210792974),(900,56524071293059637711331359),(901,360328654200455182),(902,333304857412976654),(903,16175128798),(904,22482190416),(909,1012721393541574235948121825294),(910,999914580024598730),(924,684627416971264024),(925,87971601793166),(931,810742502202212376),(937,616563963442921824879614787752),(939,41375994350124993885240453060574437407),(945,411077715827811577897283577450930519638030),(951,596759038729620380977033912376),(964,16376537261),(965,4464634531777360658457),(967,66526292549646),(969,837749804301860922),(971,864771402066083904),(972,8892402614601480544361),(974,869297544836251801),(976,3247018815222519644185),(978,569521333742904006832356163752),(980,1071959527463968938),(984,1693474414291255352),(986,8191327264457543041159),(990,1085489570417098953),(991,73450729886136926427553966),(994,8818566106408933826770),(1009,837768498281513018),(1033,1089970077414260850),(1046,133605160050886),(1047,125359158403281),(1048,3383655),(1049,3383583),(1050,2629919),(1051,176473696845846),(1052,132504104575136),(1053,2398346971951317467150),(1054,136355549216857),(1055,102816283811987),(1056,2941215),(1057,157784281120816),(1058,12550815771),(1059,3449209),(1060,1544855626588028984),(1061,4464634540573453647920),(1062,1117012018828288152),(1063,1292599621294161976),(1064,133606233923782),(1065,414379548592275504),(1066,3383599),(1067,396360749754302486),(1068,544999332492476472),(1069,2892063),(1070,194065882857486),(1071,3088695),(1072,157232243359761),(1073,136905506881720),(1074,1085497267871015088),(1075,100617260703894),(1076,100617260548153),(1077,1094496770007425226),(1078,102816082608270),(1079,11142297321521979711530),(1081,133603213631658),(1082,27650629724),(1083,1080949676838461499),(1084,68916963040788673358667911),(1085,1094477525801844870),(1086,968374535870169230),(1087,136905507004598),(1088,999917328803635350),(1089,11142585547498675355659),(1090,166578092195854),(1091,87421510402190),(1092,3209985700644520189978),(1093,1364693503376089102),(1094,1288059732078305294),(1095,837771247731761298),(1096,16375980203),(1097,16175136976),(1098,9187564043226314105007),(1099,136905506832562),(1100,132507124908234),(1101,2398346971950243561486),(1102,12550750347),(1103,1121530463808848073),(1104,963850593868234838),(1105,3514721),(1106,2892097),(1107,21542699088),(1108,2951812344557387202574),(1109,19260997712),(1110,3394561233270834855965),(1111,120959232483488),(1112,229),(1113,3383607),(1114,4464634531777360658488),(1115,2398346976349900914710),(1116,1544765462205054998),(1117,1292563883072208918),(1118,1876188),(1119,3449175),(1120,2810143),(1121,1292581477405999126),(1122,259998239548003133278107533346),(1123,1292563883072307222),(1124,1292563332980850710),(1125,136900741677086),(1126,2810191),(1127,529896368500471543287483908110),(1128,106114617548960),(1129,9150548936445525671993),(1130,1040432131183337622),(1131,15302631624),(1132,1117010367546597430),(1133,13097638680886774136866),(1134,869297544769192109),(1135,12550815883),(1136,999901932284985486),(1137,824241204979908742),(1138,129755929600175),(1139,132504104665263),(1140,136905506963634),(1141,133606502359210),(1142,118208238706835),(1143,13208332681419566800943),(1144,136905507012824),(1145,2744607),(1146,360326455177199633),(1147,1085498365838753937),(1148,3247018808625449869326),(1149,1044962120432017583),(1150,1040432130981970062),(1151,8929061886975671803965),(1152,2398328957551734079502),(1153,206716307021912),(1154,783706608773414958),(1155,116560246309013),(1156,16309330130),(1157,8781492448984833335435),(1158,1771099121151404851214),(1159,1035923583082487942),(1160,68915671624570731414888598),(1161,614091106047893552814687125672),(1162,8486340030308973068315),(1163,16711983288),(1164,842274297670213779),(1165,1085498366644265136),(1166,16175014089),(1167,1116994424628682904),(1168,1441187618644942865),(1169,6899807449979200667792),(1171,12549775403),(1172,102816753819802),(1173,7121280982050149761170),(1174,2028404384168011861222355525255174),(1175,1693488165703065656),(1176,1693419988129865753),(1177,1116976274834137143),(1178,999914577474044043),(1179,13208332681418425950255),(1180,8892402629995381784720),(1181,130857051480203),(1182,8781492448434473541767),(1183,132507124908202),(1184,1121529912039489715),(1185,1802357),(1186,16376537308),(1187,7084261359569871495198),(1188,1026942774925672648),(1189,999917328333758611),(1190,1117027414004408500),(1191,14765433011),(1192,136905506963638),(1193,176479737151544),(1194,999920077649698963),(1195,1071952929991499918),(1196,122606015725596),(1197,1103514963975757970),(1198,1085497268072218825),(1199,102816283967647),(1200,1117027414004564148),(1201,13208954238642357551174),(1202,8781695128561392156736),(1203,1080969473349263407),(1204,1080959577744744497),(1205,1116998270905163831),(1206,133605092835482),(1207,999917328870465671),(1208,68916963067816319242567830),(1209,1116998273120706712),(1210,13872496542762007986201),(1211,1121528264047395029),(1212,96218408665227),(1213,122059885076619),(1214,8412557571358731862170),(1215,69519986937908557633470598),(1216,8486326530506415587462),(1217,18438295717155610424459286),(1219,9150454355355659141272),(1220,1094477526070509718),(1221,1094477526070542490),(1222,132506453745868),(1223,119311374540951),(1224,1094496769738989718),(1225,14899847322),(1226,1094498969164882074),(1227,193520221216793),(1228,136905573990569),(1229,999917328870744214),(1230,6715398548333900587023),(1231,131955825467451),(1232,3247018815222519644182),(1233,122059885224090),(1234,1288077324264357913),(1235,1094498968359362743),(1236,828762948898046099),(1237,1071983718934585510),(1238,134156727935186),(1239,2066283061724846407694),(1240,8191075032088662122631),(1241,12550815903),(1242,9187564047074940551344),(1243,41376744806715827435463199545392316463),(1244,23019061328),(1245,396364601333694486),(1246,106115221397657),(1247,1085498363892015185),(1248,134702725243050),(1249,19260964944),(1250,396360749754302478),(1251,48380592209937),(1252,1288061931101593622),(1253,391851652568793113),(1254,15973761229),(1255,130857051701387),(1256,48383880937542),(1257,1974487),(1258,3247018808625449877526),(1259,3247018808627060531226),(1260,133603213631627),(1261,1085497268072161446),(1262,101167352135815),(1263,1040432681274515591),(1264,106115154313369),(1265,136902151168160),(1266,1040432130579177622),(1267,100616656593031),(1268,118429231137957005414474126515137293811726),(1269,59489727883970323585424843395913998350),(1270,999917878962176135),(1271,15906660574),(1272,132504104665257),(1273,1121515067961442473),(1274,8597218688323234226386),(1275,698108525146267662),(1276,2776746339331497969338358347169680047718457391),(1277,8486331036855090659496),(1278,1288077325875011610),(1279,824256049930616982),(1280,9187550532427432263849),(1281,8781695141208057888968),(1282,1121530463808970968),(1283,1121529913717547186),(1284,7490215850328657715346),(1285,8892199937224012447774),(1286,824246153117778006),(1287,1121529913717588168),(1288,75264044959202359117283497),(1289,544999333566283856),(1290,16712098028),(1291,1974494),(1292,1950157048700657686),(1293,50582904193038),(1294,599230082293228958457462407307),(1295,1121526064889823432),(1296,11437373169657520209951),(1297,74962293209726508034818248),(1298,16309387477),(1299,122060555313227),(1300,1085498367650693293),(1301,594269556353898501132059508880),(1302,999917328870269063),(1303,113652309244507546731610184),(1304,102816082411559),(1305,8892402627248079315142),(1306,132504104468625),(1307,1085498367919333575),(1308,1085498367919333552),(1309,8412683683694915084441),(1310,133605830910133),(1311,12550815901),(1312,133606502359242),(1313,133605830860978),(1314,1071952929924194439),(1315,183624683593798),(1316,1589818500908834830),(1317,1094477524325580934),(1318,56831271426894235268499945912483201058),(1319,1974492),(1320,3394597262067853819933),(1321,1974365),(1322,1067477921022230682),(1323,62871706699349633019265160),(1325,337597164556864540663933790508740145176607),(1327,1094492920508293259),(1328,1892574),(1329,122060555894923),(1330,8781668103664690380938),(1331,120960373448843),(1332,826968127563246703680042491922),(1333,15839518923),(1334,130857723248863),(1335,132507124908255),(1336,12618099930801560543254),(1337,1071983720075436198),(1338,16309387445),(1339,1292624905967648790),(1340,8191183131674529751187),(1341,1540287703315832914),(1342,1540347076943732806),(1343,12550774938),(1344,1094477526137757862),(1345,1085473625417711761),(1346,12212194982943049449538),(1347,1121531012692148424),(1348,136902151168176),(1349,12987624806370683576348),(1350,8929061901822569136274),(1351,8929264565456209174663),(1352,12550619275),(1354,16107307089),(1355,8781695141208057913558),(1356,1121502421899804825),(1357,1802413),(1358,1892567),(1359,1121523865061171353),(1360,136904768413877),(1361,16711909557),(1362,1802445),(1363,1949911),(1365,1089973926376145066),(1366,391857152744218649),(1367,133056746307754),(1368,842273746773524627),(1369,616566079210716153310124294297),(1370,1121523865061089449),(1371,136905372663977),(1373,14765629613),(1375,1288059732078313497),(1376,1121529913180627159),(1377,129757674610888),(1378,133603213631642),(1379,1121529911972421813),(1380,1999021),(1381,14765465781),(1382,157240296464398),(1383,544999332760977464),(1384,1288077325875011598),(1385,16174096465),(1386,193530221625432),(1387,134156727894231),(1388,1094477525197996179),(1389,819754099772031030),(1390,193522167373904),(1391,16175038669),(1392,1121523315305160857),(1393,869297544769151130),(1394,136355548700759),(1395,136903694680245),(1396,9187577556774378307793),(1397,2066283061724846432270),(1398,16309256373),(1401,8191322730068435910791),(1402,102816082509963),(1403,8781519470032237764750),(1404,544986136809275417),(1405,123615100291544634567647238),(1407,122105197422654854925770786),(1408,999914579554689183),(1409,869287647553724561),(1410,12550750365),(1411,133605831155925),(1412,8781442908838773792903),(1413,12550791322),(1414,133606166700245),(1415,132502896615566),(1416,122060556288147),(1417,8892402596457726746766),(1418,8781695141208057569449),(1419,133603213615274),(1420,48383880937486),(1421,106115020095641),(1422,106114483224721),(1423,133603213394067),(1424,8966158076695654613196),(1425,1040428282691272873),(1426,12550750355),(1427,3210026235790281293849),(1428,1026942774925656218),(1429,8781438404139701903502),(1431,1103514961828012178),(1432,8412715216039937900698),(1433,1117025214175502509),(1434,1950085030084952078),(1435,114912589840528),(1436,1094500068206264470),(1437,98416425255046),(1438,8966135548799832473746),(1439,8486502191235264069775),(1440,8486502191235264069766),(1441,133605831139506),(1442,8966135551548611543186),(1443,16616688737389691836617105506075492358),(1444,1040432681274695830),(1445,8781438389294415822982),(1446,8006751720834031911056),(1447,71939609680754869359984774),(1448,968376734960574611),(1449,819741997224288271),(1450,999887088877944971),(1451,599232499111764944048062873743),(1452,15369437304),(1454,132504104665261),(1455,1049460773398061206),(1456,1071953480082710663),(1457,1071983720074961031),(1458,8523422700980447428758),(1459,106115020071065),(1460,67102135213099909569921110),(1461,6715326495140123959319),(1462,828762947891486858),(1463,8966144562597365088410),(1464,9187564047074940698790),(1465,9187564047075276095689),(1466,86871082655759),(1467,16376389843),(1468,1504258906229702670),(1469,12617969311018801094687),(1470,1080966175754780699),(1471,1121530463204548777),(1472,3209985700644520189966),(1473,12323506031598225670158),(1474,864777994169081871),(1475,8929021365024385925136),(1476,8929034874177625145458),(1477,68915892971992665942253714),(1478,837756402579759239),(1479,8191142586633432514695),(1480,8191142586633432539271),(1481,71939498793112749145948328),(1482,1071959527463968941),(1483,810742502202261534),(1484,136355683664045),(1485,136355684122804),(1486,864790096045736000),(1487,824256600088977543),(1488,7084337941660231131200),(1489,1085464278964977830),(1490,157233317142550),(1491,122059348205715),(1492,8781690634858845749382),(1493,1094505566838505638),(1494,1035945574924869696),(1495,1094505566905884838),(1496,1071958427885191337),(1497,999886538719502471),(1498,1288077325338140697),(1499,8191178618729053544595),(1500,130857051840685),(1501,15168037037),(1502,127558852591782),(1503,102816753819818),(1504,15503966383),(1505,227054520451086),(1506,16175136944),(1507,73450730043779953600913542),(1508,968374537145409671),(1509,23623041041),(1510,7932924197847889485967),(1511,968383331963191431),(1512,8929066406522781909138),(1513,549699483293319691374515273862),(1514,102815948292235),(1515,869297544567840928),(1516,869297544567799968),(1517,1071980969685639343),(1518,1071959528067948713),(1519,1504258906229432337),(1520,8781690634856295686279),(1521,8781474434036165386382),(1522,1026935627428765867),(1523,75264635363083714307678358),(1524,122060555919499),(1525,1121528814205984944),(1526,132506990485680),(1527,16712040629),(1528,1121528809910419486),(1529,133051510644766),(1530,136902151110825),(1531,16376430792),(1532,1999089),(1533,8781474434036165427342),(1534,133606166700233),(1535,15906095134),(1536,8560117999400060117022),(1537,1121502422369714342),(1538,9150404799260976144438),(1539,1121523865061171383),(1540,136353804386393),(1541,117657945710681),(1542,869295345208991904),(1543,1089954680358510679),(1544,68915413320611904489668742),(1545,106115221545133),(1546,1071953480082833547),(1547,8929061902373466046630),(1548,1818799),(1549,1116998266677551168),(1550,127004197142558),(1551,1071984816164249742),(1552,1288077324264349710),(1553,842269347921715334),(1554,6715317436811363737627),(1555,75263159357832243644145800),(1556,119311374590104),(1557,106114214731921),(1558,16644980909),(1559,122056126210131),(1560,9150454355355390812312),(1561,106115154485424),(1562,85771571306524),(1563,1612345848116207654),(1564,828762948898119827),(1565,1949855),(1566,132507124932784),(1567,614091105974070521880817033383),(1568,101167351849095),(1569,136905507012792),(1570,9187573055373639614631),(1571,8781713152855103619244),(1572,8966180596340978229422),(1573,136903694655641),(1574,4827778040735130712100415426609286),(1575,1116991675178483832),(1576,1085464278965002406),(1577,8892402627797902033067),(1578,16175038637),(1579,1117025764669554861),(1581,124806650757288),(1582,8412557571359201657000),(1583,68915413320611904489603206),(1584,12550799535),(1585,1094496769738989703),(1586,999920077112828061),(1587,1085463728873414798),(1589,68915893003520062491336849),(1590,896317493198766215),(1591,1094477526137757831),(1592,68915671629080378624761991),(1593,136353603281051),(1594,136351992701101),(1595,136904030462136),(1596,136903225057464),(1597,8781474434036232470663),(1598,1040432681274720431),(1599,69823878640316744065187990),(1600,71939609680763665520074886),(1601,106115221495975),(1603,968375087236694151),(1604,11437499272096421175318),(1605,71939461931154746920763562),(1606,1121521114201645228),(1607,8523413698176957669511),(1608,16617114680374698255540980816824975377),(1610,828762948898177171),(1611,963870386016215063),(1612,837768498281513075),(1613,16175087786),(1614,995384038939361424),(1615,7896044219949998620695),(1616,9150620988537844391975),(1618,1504242962169978911),(1619,12322888959833321889823),(1620,11437373169657520111647),(1621,9187528012779088347305),(1622,106114684543121),(1623,133603213631661),(1624,1441187618913443865),(1625,11437247068317056942099),(1626,75263602025642968384438417),(1627,216198623187427350),(1628,15975272211790069809183),(1629,2398328957001978265617),(1630,71937986182620551457398954),(1631,1099011913835569335),(1632,132505111371921),(1633,1441218405574606873),(1634,12550791325),(1635,6863017558368784269427),(1636,614090803816416128956676489358),(1638,1532043),(1639,1071953480082636939),(1640,8781690634858845749391),(1643,7895909072372517560347),(1644,8892294512816187367510),(1645,132507124736170),(1647,16175055023),(1648,16644939896),(1649,117570471175457090184601610),(1650,1085473625216540847),(1651,132506654736553),(1652,1121529913180356761),(1653,1974429),(1654,2085368782861801295696979496244278534990979101),(1657,132503567728809),(1658,14765703254),(1659,68915671624574030218207382),(1660,132506117841051),(1662,1860019085119840278),(1663,2250768520160596975638),(1664,1445687919401754646),(1665,133055268962363),(1666,9187582048275350749270),(1668,133055269781590),(1670,129750492971064),(1671,16712098012),(1672,136905506980040),(1673,134155385397418),(1674,129757338886322),(1675,120960373596314),(1676,8707890146113576337576),(1677,9187546004635327381534),(1678,122607760752670),(1679,16174678097),(1681,1067474072060125338),(1682,16644530333),(1687,23624130640),(1689,6789226075723257692294),(1690,564556275254154755074738684050),(1691,864793942591324224),(1692,9150427334307650797722),(1694,1085498366040293549),(1695,14966694043),(1697,132506453794992),(1699,15052993575241854238749),(1700,1441187618644992029),(1702,614061784025080978240780492831),(1703,254551317058769454685330316136192271441949),(1705,41376744796800819706046316942358601759),(1706,41376744806715827398515668202444677151),(1708,122608029220894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568178,get4 s2568178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec39383011019 0x1c2416b8bd50cd6 0x24640e788a102ea 0x201c09885db06a2) (w 0xee3b0879b1012 0x33b20becc551019 0x235c52741839a9e 0x202413ec01f086e)) (q (w 0xa74393880d052a 0x1d8401d88110306 0x443fe88070f36 0x13c09d8249020a) (w 0x1142ea85f08023 0x17fa01dcc27096e 0xd5c2e9803b09de 0x52c004812e8077))) (q (q (w 0x17441de80450a9e 0x41625b85f30be2 0x15c2097c54b0be5 0x17d45c441838c0e) (w 0x15fc082835f0fc6 0x225c54d82610306 0x58426684cf05d6 0x22f401d819902ca)) (q (w 0x8ec05c418389d6 0x281c2cc814118b6 0x506621886311d2 0x13a40a084591a2d) (w 0xbac08283b900e6 0x13ac03888bd0076 0x12dc0a641058332 0x3c0c7804300e6)))) (q (q (q (w 0x22f401d810501c2 0x1b22039c4eb00e2 0x40c4d788e905a2 0x3c284800d0012) (w 0xd7c3f18adb18b6 0x60c03880730656 0x13ac45e8d550076 0x1a4027813b011e)) (q (w 0x14244fd40718022 0xd4448b84470a9e 0x416071814480e7 0xfdc4fd83210295) (w 0x17c42e883bd088e 0xd4448b84b70be6 0x5362778aba8283 0x5341f58141182d))) (q (q (w 0x5061a881f103d6 0x17cc2f88073150d 0xd4448b84b71896 0x218c11a8c1680e7) (w 0x38c0cb41838be6 0x3400481d8832f 0x245c4318183182e 0x9262848d348307)) (q (w 0xc9c17782351885 0x1bc0c78139064a 0x60c12489e703ca 0x1be2778351122e) (w 0x3c19382330289 0x1be03780e10212 0xc9c00480290209 0x34ca082c11113ce))))) (q (q (q (q (w 0x5940b0813983ba 0xd4448b806e8307 0x1bc01d819680df 0x50403981050306) (w 0x1c42758351122e 0x23d201dc0110276 0x55431689c708fe 0x1d6438f815b070a)) (q (w 0x10d433f406f9aa6 0x20cc32386af0d1a 0xe140aa819f0c8a 0x27e43e7878d0eb2) (w 0x4c404789b700de 0x44034804f0332 0x13f2037c03b0bb6 0xe244518c9102fe))) (q (q (w 0xa7421982990cfe 0x1f743f087210eb6 0x6645ba830f0f22 0x283c4878c1680e3) (w 0x7ac2c28a3917d6 0x41648b860703e2 0x1cc0a0c4e715bd 0x25a4082c351020a)) (q (w 0x4c40388757052a 0x1c61a885db009e 0x19fc14a81050fcd 0x1d6c047851b0c72) (w 0x4c43c887dd0fc2 0x13c038830f0bb6 0x4140cc80ee80e3 0x1d5c14a808f0bea)))) (q (q (q (w 0x1bc1a881cf00e2 0x1a4027813b0076 0x32c3e3403b8022 0x1c668088b680df) (w 0x40c04783691135 0x3be303821a8197 0xccc67f80710729 0x32c14a85f501de)) (q (w 0x1f52038cd4d0206 0x13ac45e8071149e 0x1c6034804f00de 0xf646a6829d0e3d) (w 0x13c0388a5b00de 0x254c1cc406f80d2 0x199c1c5876280e3 0x15e43f340cb8d2e))) (q (q (w 0x13ec26e8601020b 0xce419d80cb0daa 0x1f843ee879100e2 0x87c1cb40cb811e) (w 0x1e3c24f80cb13d2 0x1e443ee87e1011e 0x192456683da8197 0x1614382842d0fc6)) (q (w 0xbfc30085e510b2 0x1d6c1c684eb05e2 0x1f743c8853b0722 0xa5c24f808f0fc2) (w 0xa7439087e70536 0xc9c441861082b7 0x684075810101f6 0x60e3338649033e)))))) (q (q (q (q (q (w 0x1a7c29c84650bc1 0x13fc216842f0b46 0x60c36a870509f6 0x181c195833915fe) (w 0xa54047878f093e 0x179c4df84fe831f 0x1a4434a88471146 0x1f9c0ad818f072a)) (q (w 0x1fac24f80cb052a 0x181c3c887dd0fc2 0x56e1ec804e8197 0xa5440f85f501dd) (w 0x56c027829d0e62 0x195a077c04f0196 0x67a0c7c42f08ca 0x17fc1b685c1109e))) (q (q (w 0x127c2cb839109d6 0xf0c5174197811e 0x138c22f84650902 0x13fc27d842f1a8e) (w 0x1ba436186d50e0a 0x185430b869d0306 0x127c195833915fe 0x23c3c7829b052e)) (q (w 0x13fc0c784fa8307 0x22d434a88a30c72 0x1e3c24f8183072a 0x187c3d54183811e) (w 0x181c3cf87190f4e 0x200468f89d0831f 0x284a10dc3a70752 0x143428588151a3e)))) (q (q (q (w 0x17d40c7821b0306 0x56c14a829d032e 0x1bc06580ef093e 0x13c00880690076) (w 0xee30388f68023 0x27ea008c4f10021 0x1be0f682d70686 0x3202065c6750635)) (q (w 0x14ba077c6070a0a 0x56e303823d0462 0x3342021c0430289 0xbb468d41458c0e) (w 0x130c0b98d0f0c02 0x127c19980708307 0x107405940718f0e 0x60c53f88ca831f))) (q (q (w 0x22c43bd8071030e 0x1c600884f31a3a 0x35620c1cbdf1049 0x1a8a038c01100e2) (w 0x24640f081cf199a 0x424351419786a2 0xb9412f8cf70222 0x2e6a0e7c873195e)) (q (w 0x65c0e78bff087e 0x4ec00884f31162 0x13c400880711ab2 0x4be1af812e80e3) (w 0x65e1ab85c90be1 0x73e35586bb1499 0x1dfc3c1827d0e2d 0x13c038829d052a))))) (q (q (q (q (w 0x7f461b40718022 0xccc24f85e683c3 0x1c627980708437 0x2b0a10fc3c30a3d) (w 0x2f1400f857907de 0xa662f5876a84fb 0x2e405b8057083d 0x13ac30040578b42)) (q (w 0x2400786ca858f 0x2ffc50a42d1801a 0x1d42175c5f50f0a 0x180426e84eb14a2) (w 0xbe624f87830af2 0xbe414a8d430f05 0x443bf82eb0f0e 0x13cc038836700d2))) (q (q (w 0x2ba4449401189e2 0x1fe2038c53f0af2 0x2e144f542eb90fe 0x2ee217cc7770c0e) (w 0x24fc3fb43018c0e 0x25dc508433f8c0e 0x2e74097835f06d3 0x312c2fa87db0602)) (q (w 0x1fcc4a884b70ff2 0x1abc37182f8825f 0xbe636186bf0cce 0x4be30389cd025d) (w 0x218c373832b1971 0x4bc280850711de 0x121424c849f0ff6 0x1fd40fe8bad05f2)))) (q (q (q (w 0x1f243bb810308f6 0xbe627887ee825f 0x443db84f3025e 0x168415a8722825f) (w 0xe26303842d0866 0xa40fc80cd016d 0x181c5a7853716c6 0xefc21684330e46)) (q (w 0xe2e3db842b084e 0xe361bc82cb0635 0xe463038a971565 0x1f6c0c383011739) (w 0xbac1dcc7f30bea 0x4bc27883910a8e 0x110426c42eb8022 0xf6e3f987528723))) (q (q (w 0x12e425b88d71549 0x1f6c0c383db15c2 0xbac28287f90bea 0x61e008812f0fe6) (w 0x1782175c5790fed 0x13fc2d3842d0706 0x211c45f86cd0906 0x127c56886431066)) (q (w 0x1fec27887ef0206 0x15e4624886487b7 0x1fe43f983670fee 0x1ddc3db8b8507b6) (w 0x108427f43eb8f92 0x1b34242838b07df 0x20cc45f861b0d5e 0x1d7438d86430c8a))))))) (q (q (q (q (q (q (w 0xfac3ed85f71a4a 0x13c43f78103093e 0x1e541ed87f90a0a 0x2e143bb87c90fda) (w 0x4ec0c387fb0f6e 0x4be097801109e6 0x15b20c3c4f31709 0xba403942eb85d6)) (q (w 0x4409783b903d6 0xe2e28380110ff2 0x24643cb825f139d 0x30b45ce834d13ce) (w 0x181c2fa87db00de 0x4bc1c585070ff2 0x16cc2f7406f8022 0xd443f98ce88717))) (q (q (w 0xbaa1dcc12f0022 0x44408487970802 0x90c19f42eb8c0e 0x52a19fc61b050e) (w 0x14e448e889307e2 0x172c2f083bd0fee 0x120422085b90b82 0x7e419f87010d7e)) (q (w 0x181c4e682eb064e 0x127c3fa83c30fe6 0x1b8c4b187f685d7 0x121446786bf085a) (w 0xcfe3fa83c308f6 0xa54216801f0fed 0x199c358828516f2 0x7e428f86e70dca)))) (q (q (q (w 0x140419f80eb064e 0x127c3fa83c305d6 0xcfe3038a6c85d7 0x1abc5bc83890fed) (w 0x17ec260857087b7 0x1c042f285c11122 0x1fd4303858107b6 0xd341a18b9d093e)) (q (w 0x1fec09d82eb0656 0x4bc03783b9030e 0x4417c80110f6e 0x2a6c552807280df) (w 0x443f9844711ae 0xe22039c12f00de 0x34da09dc7f70b0a 0x277c2fa87db1232))) (q (q (w 0x443fc806f025e 0xbae2fa87da830f 0xd341a18c2d1739 0x1cc008812f030e) (w 0x2e742c0833e80e7 0x32040c3c5050956 0x4bc008860713be 0xe2603780730a0a)) (q (w 0x4bc1c4834d030d 0xe2603780730022 0xe2408a89e5030d 0x44037812f00e6) (w 0x1be0dd83a08023 0x1e02039c27107c5 0x5540cf412f96f2 0x1f945ef8720830f))))) (q (q (q (q (w 0xd4c41c8c5a8713 0x34521dcc3a106b2 0x1dea1edc8b10d0a 0x1924355819f025e) (w 0x922097c6d50d9a 0xe1c2ff4249801e 0x7c416143878b9a 0x34bc30043eb83da)) (q (w 0xfde0e28a8287e3 0xc9a20cc08f0ee9 0xd24037441d845e 0x15e41dc833e886b) (w 0xf361e68bf28773 0x127c5de8a9f1941 0x10a427f83bf0932 0x186c35786cd050a))) (q (q (w 0x4221bc6451066 0x85c4d544478742 0x141c130895d000a 0x130446b85cd0ae2) (w 0xacc30085fd18b6 0x143c303839f0572 0x85e0088579067e 0x11963ac8a491515)) (q (w 0x10da23fc39f0021 0x18042c082c30476 0xa1427e81f909ba 0x1914419861b0d9a) (w 0x2a5402781bb16ea 0x1f1a21bc295038a 0x10dc568819f184a 0x7145ba81c10f06)))) (q (q (q (w 0x6a271c04f0376 0x11fc00884e309e2 0x2f9210bc447042e 0x316c115801f1472) (w 0xcfc0e2839b0a1e 0xd6430385790772 0xee6008821706a6 0x44223c1c50745)) (q (w 0x311c28982d088ff 0x13a630384e398b6 0x4bc3c1815508c9 0x13f43f384f10036) (w 0x25842828b75152a 0xcfc30085fd09ba 0xe8c0e084e90b02 0xee4027835306b2))) (q (q (w 0x13cc008821706ba 0xac4271446588fe 0x1304457447f8c0e 0xe6c23f82c3048a) (w 0xd641a983b908ca 0x85e0088607042e 0x14242ba84cf06f5 0x20e461e8c5b07c6)) (q (w 0x71415e8b031636 0x95411543b98c0e 0x8ae1dc839f0f3a 0x22c468c83071a29) (w 0xae415985790bfa 0x8ae00882170456 0xb0c53f84cf0489 0x181c1d0839f038a)))))) (q (q (q (q (q (w 0xee611582170022 0x1e74232cd3f14fd 0xee610b80110772 0x441dc835900dd) (w 0x203421b860480df 0x13c41d087830faa 0xd640378c2b073e 0x4410b822b0772)) (q (w 0x277408481d880df 0x199210bc3250646 0x7e413f842d0c3a 0x141c191824312ba) (w 0x235c2e683070ae2 0x143c62d84dd0982 0x15e419f86010bfa 0xacc14a804f0c0e))) (q (q (w 0x335c3ef422b873e 0x7145ba822a84ff 0x1bc27983490742 0x912115c04f0022) (w 0xb0c19fc27714d6 0xe841cf81c50456 0x4403783490c0e 0x241465b86a28457)) (q (w 0x277446f80eb03f2 0x31721dcc3250646 0x10040f244379162 0x20345ef882088ff) (w 0x320c19344e38e5a 0x2032274c349022a 0x1b3427f850d95ca 0x2dd43c181a11066)))) (q (q (q (w 0x4f454f87c1152a 0x8ec117832701d6 0x13a41d0839f0572 0xd241158c2b086a) (w 0xc9a008c01100de 0x11c42ff406f827a 0xe7c15e81c68457 0x22c412444358742)) (q (w 0xb4640b82d089d3 0x313c288c5791a19 0x14ee2fa88268a37 0x20fc1dc45978fce) (w 0xe7c14a8c6b064a 0x13a40fa83870b2e 0xe7c0e382b1056e 0x9ec00884350742))) (q (q (w 0xee61e18820870f 0x26b22ccc08f11f2 0x25d441388210b82 0x211c2fa84410786) (w 0x2df432187a11396 0x1d2c5da88290fce 0x21922eac27b0022 0x146c0f982b30b0a)) (q (w 0x2a6c62e451b8baa 0x22c469c83db0986 0x44604832b0a36 0xd041a5834704f6) (w 0x31d4335451b870e 0x13ec26e817c8bab 0x9fc0cf88330d9a 0x146c335808f0baa))))) (q (q (q (q (w 0xd041a583471812 0x13c413d8011070e 0x13ec37e897482fb 0x18042fe84dd0b82) (w 0x2e5c195877b0b02 0x1e1c25483470682 0x9fe27887350696 0x1e0a1c3cbf30ee9)) (q (w 0x5f413f8011086a 0xb420bec27b0022 0x13ac30085791536 0x146e0e18b1c84ff) (w 0x146c2c282b31271 0x1faa0a6c607029a 0xd1c13f45d58952 0x180213fc17d0682))) (q (q (w 0x15dc14245e18312 0xfc22bbc6670c92 0x5360a68277152a 0x10cc39884a90e25) (w 0x1a4c52984fb09fa 0x53413d80110586 0xe7c1d081c30daa 0x12642f9883c829b)) (q (w 0xae411d8a9509fe 0x2dd42bb86d5029a 0xe841cf81c3052a 0x5f413d801104fe) (w 0xe7c5058782829b 0x1b431281e287e3 0x1541338223080e 0xa0c05480a7084e)))) (q (q (q (w 0x199c31586ab050a 0x12a427f86d50d9a 0xbc41f586930f0e 0x2dd438b843307e2) (w 0xe841cf81c3052a 0x1cd40be817904fe 0x1df43b6827b0022 0x2ed417c4055829a)) (q (w 0x1b54054c64900db 0x13f426e8a9a829b 0x2e7409dc13b029a 0x5f613d80110e82) (w 0x78e303842d12c9 0x12a40f1814d09fd 0xd3c11b823d0ff6 0x53613d80110e82))) (q (q (w 0x5340be830b0ded 0x1d020a6c0550eee 0x1543bb813b8276 0x1fda0bec27b0022) (w 0x13ec111c4dd149e 0x12a457387fa84cf 0x20cc36682670932 0x1543bb874100da)) (q (w 0x5360a6827b0022 0x15341de845b0cad 0x1c8c15d81e30076 0x10bc21984310fee) (w 0x1fb43f984ff09f6 0x128417c427f8fe2 0x2a436a827f05f3 0x5e40be814d173a)))))))) (q (q (q (q (q (q (q (w 0x4402a87770e82 0xbe427f40a984f6 0x9ec008813a829b 0x20cc36682668277) (w 0x9ec008874100da 0x2b9a0bcc0550eee 0x12a43fd817d868a 0x1543a081790932)) (q (w 0x15a0bcc27b0022 0x1c8c15d81e3047e 0x181c21684330fee 0x1b340bc8b9d029a) (w 0x72409d806d1066 0x1543bb87410152 0x32b202ac27b0022 0xf8c1bc40578562))) (q (q (w 0x1072054cc5d00db 0xd1c1d0839f0356 0x15627980548277 0xa1a0a6c5d50e7d) (w 0x20f427d417986e6 0x1cc40c1881083c7 0x8fe158839c8307 0x99e5ba8a950cbd)) (q (w 0x343a13fc50911d1 0x298215dc5c708e2 0x166217cc38f00aa 0x15425082f9142e) (w 0xb1c0e343f1871e 0xe841cf82b104ee 0x10760f88c56880f 0x116e2c58579188d)))) (q (q (q (w 0x15de387841d0a0e 0xf8c0b383410869 0x107462e837906f6 0x27ea21ac8b10d26) (w 0xdc5a0459998d6 0x78a2eac327092e 0x53c26e819d10b6 0x14ac2df45eb89a6)) (q (w 0x14841c546059806 0x301c292882c8717 0xc8424685328a43 0xe2c56b85210bd2) (w 0x136a1c5c4510c0a 0x4bc27e448d8bd6 0x136c269814f09ba 0x20cc43a882c8a43))) (q (q (w 0x1374248819d07a6 0x25b4269848d029e 0x3ac091811b08fe 0xf4e2288a610baa) (w 0x238a248c4330e5d 0xe7a292ca8d042a 0x2374608453398d6 0xe7a299c5330646)) (q (w 0x13fc36a8667019a 0x2f0a066cb75152a 0x15d22f4c6cd0866 0x244c045eb84be) (w 0x11442ea46058a12 0xe3c02a8a168c2b 0x340048c5e8c2f 0x187e4a782ee8c3b))))) (q (q (q (q (w 0x10d621a834713e1 0x149c15d838b064d 0x19c59d438b9886 0x12f2033c48d09aa) (w 0x125c1f38529089a 0x19c4fd444d8926 0x3ac1e98d0f08a2 0x1b3427d84dd0246)) (q (w 0x9ec4068ba51066 0x19e075838f00aa 0x11445a185650919 0xc7c0758131101a) (w 0xfc409880670696 0xe3c02a86090c2e 0x320c335406785f2 0xe3c02a84070c2a))) (q (q (w 0xf4e19282db064e 0xf4a203c99f0fcd 0x19c17c83f10262 0x125c1f384bc87a7) (w 0x235c54d44bd8926 0x125c30283e70a4f 0x15422889090926 0xd04033827b071e)) (q (w 0xbe41e9880d068e 0x20f2033c3f10c2e 0x20f21e9c49910c6 0x4c403383d30696) (w 0x16405a40678c2e 0x76423f84d700be 0xc8c4fd8233045e 0x13fc26e842d0c3e)))) (q (q (q (w 0x2e9441986cd09f6 0x3ac091811b04ce 0x1661c7805504f6 0x15402c84070ba9) (w 0x32644094059871e 0xd2c1a38b990467 0x16668480590682 0x243c4fd800705dd)) (q (w 0x17c42e98c17046a 0x17d441543d3980e 0xf4a294c14d07cf 0x126425485290696) (w 0xfc4098827b00b2 0x16617c80670c2e 0x11be4a6846f0bb1 0xc9c63581f90199))) (q (q (w 0x7a429940cd864a 0x48c08d82b718d6 0x334075880d04ce 0x22c413d834b1512) (w 0x99c15b859883d3 0x9ec1cf80cd01d6 0xd1c05440cd9162 0x22c461680cd0682)) (q (w 0x29fa054c2f903d2 0x31740e38a9b0312 0x301c11d89fb18d6 0x22c41a58a8913c6) (w 0xc9c1178c5c819b 0x7a6458839f064a 0x20f2294c3470c09 0xbe40548499019a)))))) (q (q (q (q (q (w 0x185c1f8813104f6 0xe7a02cc06700b2 0x285c3c140678656 0x164054c38f00aa) (w 0x33613b82c280b3 0x2a6a098c1091351 0x1643a543f189d6 0x1bc54c45338c2e)) (q (w 0xd2443183c7188a 0x166608a861480df 0x310c03785451a21 0x285c414806f8692) (w 0x154299834916b2 0x7141d045d5871e 0x5e2133c2670bb3 0x13fc36a812f0cce))) (q (q (w 0x4bc2ec8a94825f 0x99c075832703f2 0x185c2998349011e 0x127c406412f85f2) (w 0x4be30b85d5025e 0x1f9a0bcc3490b31 0xe3c02a8179025e 0x4be17c86170a66)) (q (w 0x165a0bcc5f50fcd 0x1faa097c12f0c2e 0x4bc054426787ce 0x4be44282828153) (w 0x14ac52188dd07c5 0xb9454088730f7e 0xbe61cf88b10c12 0x9c4300818906f9)))) (q (q (q (w 0xbe421a82c3019a 0xf9e1d081c7073e 0x9ec1f382b90e95 0xe7c02c838f00aa) (w 0x13744fb43e78152 0x2dd4138860106fa 0x1c3c16180cd152a 0xe7c1c7805504f6)) (q (w 0x2d743d244358152 0x1324557452b9162 0x9c4300837d0a67 0x10d429582c3019a) (w 0xe3c02a827b05f2 0x148217cc0a9073e 0xdf454a8b7518e6 0x301c5cd855d0ab6))) (q (q (w 0x7a41918115027a 0x7ac0f683a10c12 0x29841178a810476 0xae41c7805507ce) (w 0xbe6054839f05f2 0x90c0a7808f025d 0xbe4635837906f6 0x2a4458839f052a)) (q (w 0xd1c63a874685f3 0xbe41a083490696 0x14aa17cc0a900b2 0xf9e1cf870f0572) (w 0xe84603813d03d1 0xf9c3c144358692 0x2a417c87350692 0xe3c02a827b00b2))))) (q (q (q (q (w 0x1d2c250880c80b3 0xbe61c487de8153 0x26c21c4c09116a9 0x1f1458343e7823a) (w 0x14862288c63097a 0x2eda295c05f0141 0x6c22ccc007121e 0x1756090859916ae)) (q (w 0x107a2ecc0810e61 0x13c4631427984f2 0x118e2c88462883f 0xb3a302c30f16d5) (w 0x181c5fd42cf8b1a 0x185e303866c8c2b 0x20fa1c4c4f30711 0x164c645461f81ae))) (q (q (w 0xb362ca82cc8c43 0x244a188c6070621 0x7cc1234623987a 0xa060f98280848f) (w 0x1752312c4c906f9 0x240c17d44f589ea 0x17562c9893c85f7 0x109a140c2b50501)) (q (w 0x10cc5bc42b58866 0x47408b81da8c53 0x18b60ee83808c57 0xb5c5cd855d0c11) (w 0xe3c02a837d06f6 0x2db2318c05902e2 0x8ec2f7895b126a 0x2b8c1f182e3045e)))) (q (q (q (w 0xe7c458837d06f6 0x18c434983eb02e2 0xe3c02a827b073e 0xf8a318c059037a) (w 0x2e6c244863984e6 0x18c41a383410696 0x1b2318c8b100b2 0xd0463a806d8a12)) (q (w 0x18c41d089e3068e 0x15dc2cb46319162 0x15de1c7805504f6 0xfac619464b8c62) (w 0x1cbc5ef88228cbf 0x1aac17c8d090bea 0x2a5424c84ff0d9a 0x9ec0de8a6107a6))) (q (q (w 0x18c402c838f00aa 0x278c32586930696 0x1aac27142f98c96 0x285c54a84ff0d9a) (w 0x6ec0de8c0914c2 0xf4e02c838f00aa 0x6ec1e9834b0575 0x302215dc2f900b2)) (q (w 0xadc60643d393c2 0x18c61a083a089c7 0x1aac42385e50305 0x170427b86cd0d9e) (w 0xb0c54d8ac909ba 0xe8419583470746 0x285c1e98a61152a 0x9ec1c780550576))))))) (q (q (q (q (q (q (w 0x15c27182d08307 0x15402c8a170306 0x60e15d8631071e 0xe94037838b078d) (w 0x60c1a58693122e 0x15417c86090576 0x14a40f4406f871e 0x197c2bb88b118ea)) (q (w 0x9ec02c8121037a 0x1bc1c7805514c2 0x11442908b408307 0x15453086090306) (w 0x6ec0378121071e 0xe3c02a8a1700b2 0x7a40b88ae28307 0x36c5e942bb8242))) (q (q (w 0xaec17780070016 0x197c090834b064a 0x311215dc1bd0d26 0xc9c15d86090716) (w 0x6ec0c1834b0d26 0x4841c7805504f6 0x28aa0c1c05900de 0xe841d18277179a)) (q (w 0xaee3188b9b16a2 0x13d45ab834714f1 0x3a177c1210362 0x138c1a484bd0776) (w 0x14ac53c80dd00ae 0xaec1778a8f0a4a 0x6b40d8805f0c62 0x3104471400f8242)))) (q (q (q (w 0x6b40d8805f14f2 0x114451640578242 0x6c402f88e30577 0x16620d8c121035a) (w 0x18240d88455089a 0xd241a38121001e 0x15c1a58a1700ae 0x15402c806f0306)) (q (w 0x1e02007c38f04f6 0x23c47c40578786 0x1be2fa872080b3 0x1d340c1c5f50e7d) (w 0xbbe07a89c88363 0xde217cc6af16f1 0x18ec3fe438b98ba 0xf4e17181dc871f))) (q (q (w 0x15ba226c49f0fbd 0xbbc3c044558b26 0x202c3f287490eca 0x13d60f6854089c7) (w 0x3c02744f7868e 0xe7a292cc190a43 0x17d43f245298556 0x15062fa87ea8a57)) (q (w 0x99c24f8d030899 0x16661a38b928aef 0xe92325c44d0fd5 0xa241bc43a5854a) (w 0x9341f1465f8646 0x197e62e865e8cc3 0x123622884010919 0x1ce2332c093199d))))) (q (q (q (q (w 0x2622336c797067a 0x2ac233ac2e512fe 0xe0233ec2e312fe 0x287233fc25902ea) (w 0x94c4be46818802 0x2c340425386fa 0xdec17181da8d03 0x1a16548868386fa)) (q (w 0x1b2a1c9c1150725 0x1a860ba869d82e6 0x17d43fc46858d0a 0x127c24980688d63) (w 0x23c0cf46b58932 0x1b4e1cb868d1066 0x45439a848d0361 0x1aec53d41b181d6))) (q (q (w 0x110426e84fb0d9a 0x136c26b80690a1a 0x17d4413840112da 0x208434287e70a4a) (w 0x10bc26f8312891b 0x1e9c36984ff09f6 0x1b341c288151002 0xc4e047819f1066)) (q (w 0x14340d884071681 0x330c25383390626 0x20cc34686cd072a 0x1d9c1c2808f033e) (w 0x53c0b781650f06 0x14943fb804f091a 0x18220b2c6850fce 0x115c2df84db0aca)))) (q (q (q (w 0x1f9c2fa882705ce 0x157c30041b18d96 0xe1443488b48627 0x5842de87670b82) (w 0x37435a85f5104e 0x1b2c0d880db01aa 0x1f9c29287f702ca 0x9744e741658d0a)) (q (w 0x592246c5930363 0xb8c1c041659832 0x13ac26a468584b6 0x1b4e275876a8d6b) (w 0x20a236fc5930cc9 0x96c316416582ca 0x285c0b2462d8d0a 0x107620e845a8d0b))) (q (q (w 0x163c15482030519 0x1bce57a86828dd3 0x1bde22084dd09a5 0x1bf606d80dd0b7d) (w 0x2ce2358c6b10fb5 0x8dc33047018236 0x652330c2910526 0x114c4aa470982ce)) (q (w 0x12e302804a8ea7 0x1b62302c2b307c5 0xdec20e47558d2e 0x1d8e0b78a628eaf) (w 0x2dc13ac27500ed 0x5b436540b78166 0x25ac3e4416982d2 0xc401684948ecb)))))) (q (q (q (q (q (w 0x1df608f8b3a8ee3 0x20da3bfc3370c19 0x13f23c7ccb101e6 0x10cc04085e98bd2) (w 0xe961ac83a48f3f 0x7045b388d118b6 0x1e961e588788f43 0xb3a3d6c8bb0339)) (q (w 0x15e45f642cf855e 0x1f0660c804e8f7f 0xe23dac1230f69 0x33f437f47c583f2) (w 0x1f7e43b87f68dff 0x1422403c26b0731 0xdf41bd82df049a 0x20fe479888c9073))) (q (q (w 0x21ec0af81db06f1 0x3cc5d2415f82c6 0x219614a87a8909f 0x21a641081fd0fa9) (w 0xe62438c8bb1749 0xae4302486590ca 0x21d621c80b48c0b 0x1ea416f82a50a11)) (q (w 0x21de458825b06f2 0x9fa1e3c237078d 0x152c2ce427f98b6 0x46c0ed48838b16) (w 0xc92442c3291792 0x226e3398c5d177e 0x226c1018bb1064d 0xb4149489b8c0e)))) (q (q (q (w 0x22d6171832103ba 0x13a45dc02d18f5 0xa5465b48bd851e 0x325c025877291eb) (w 0x23de01b8c6c8097 0x121a484c1fd0195 0xf0c24349139182 0x1e045c087d2924b)) (q (w 0xbc10e480b9016 0x24f603f81a0926b 0x24fe1ca8835033d 0x94a4a6c08f0851) (w 0x8dc27a495382ea 0x1ae03581a092ab 0x2c093495d80fa 0x2f434d4961800a))) (q (q (w 0x8845a3446788ce 0xa0c06180510042 0x199c0d0819f050a 0x26d2010c2f70c92) (w 0x1bbc5a040518b1a 0x15f45f540c3800e 0xe64010839685ef 0x2f40ce40218d2e)) (q (w 0x99205ec0ed0266 0x204a132c6970cce 0xe741a9c35906a6 0x10e021881286b3) (w 0x25d21cec3431025 0xcf432188471286 0x190c42387b08d37 0x250e4a188588f63))))) (q (q (q (q (w 0x11d4182813f01cd 0xdec02d81950326 0x16e0b1800b06fa 0xb5209fc5d70bf5) (w 0x13ea0b1c5c50cde 0x186465441938952 0x4430444758c86 0x175e12d87e88b8b)) (q (w 0x303c24f8c4b1055 0x13c4407466f8932 0xc8c45a832692c7 0x25962c9825b0406) (w 0x25921c5c81b0715 0xe2c1018bb10ca6 0xe2e232825b0c0e 0x13de27b8c331025))) (q (q (w 0x13ac329ca4f104d 0xcac03c893e92cb 0x181c10184f50522 0x17fc26e8af889eb) (w 0xd14185874d1056 0x272c3a6493f8686 0x1b2441181310786 0x199449f8617059a)) (q (w 0x204c33789c70e5e 0x13dc3fc88ff09ea 0x554278880f0c0e 0x1e143f489650ed2) (w 0x141a27ac38b09e6 0x160414684550422 0x13d630384f504a2 0x2e1a19fc607067d)))) (q (q (q (w 0x1da40aa8a51138e 0x194c14a84dd09d6 0x255419f88130cde 0x13cc407878509ea) (w 0xe2e1c587e909e2 0xe0227ac4f30d01 0xb8c19282e301aa 0x185e02f825289ef)) (q (w 0x17a2329c34f0649 0xd0c19245e98866 0x57e0af8a4a8ccb 0x12ea337c9130345) (w 0x8dc00885f318f2 0x181c2a5859f0552 0x152c5bf85a28b3f 0x2fc43c3454b8c0e))) (q (q (w 0x340048c4c8d03 0xf8a47fcb0f001b 0x2aaa49fc35f06ae 0xa4c0274955977e) (w 0x17be1f985ee92cb 0x233a3b2c26b0ec9 0x27d42f648cf975a 0xfec0a7870a92d7)) (q (w 0x10aa4bec4d31652 0x22fc3578487144e 0x2b4408186430c8a 0xfec0a7870c92ff) (w 0x26a62698b29130b 0x2e524d5c4c30c11 0x17c24d8c58f0546 0x80c18849b5977e))))))))) (q (q (q (q (q (q (q (q (w 0x14b24dfc34f136f 0x120a296ca0307ca 0x14ba4e7c4a301ea 0x181c2ab8145183e) (w 0x27861288b2a828b 0x211632488451349 0xe7a344c3470d11 0x7d460986890cbe)) (q (w 0x1ccc07a893c8cbf 0xc9c4c785f293cb 0x148c514866a931f 0x96c66c828d1646) (w 0x210e421819e8a47 0x27a62a1858d0b45 0x3a2010c08f0041 0xa7c3d440e988f2))) (q (q (w 0xc41e849eb849a 0x218c25b847087a3 0xdec26685be93e3 0x24d414649f585be) (w 0x13cc5304935851e 0x90c047806a93ef 0xbb24fdc37d13f3 0x28544aa4a0381be)) (q (w 0x2192503c27104ee 0x2392432c25b0b26 0x2aaa472c57f07fe 0x284612d8a0b83e2) (w 0x21de2c989eb10ed 0x17f2509c09d0ef5 0x96c64d4a1d9382 0x28a618a8b9a944f)))) (q (q (q (w 0xf42114c2291189 0x27a4148853107ca 0xf462c78543040e 0xf964068a270035) (w 0x231612d85791439 0x163c1f285070a46 0x2aaa1f2c80d0036 0x20342bc801b143a)) (q (w 0x9bc15f87be8a47 0x14e442542bf9586 0x16762d0859d052a 0x174c40888d3057e) (w 0x17043f788090cd6 0x15e42fe860108ee 0x20bc55b42bf901a 0x7b42bc86011736))) (q (q (w 0x202428385431126 0x20342c583e5057e 0x11de00d852304aa 0x298400881a9038d) (w 0xc1c15e837b0312 0x28a41d08b9b073e 0x11dc34986010bfa 0x20341f2801b0af2)) (q (w 0x1e7c39344778a0e 0x33d426e84e504de 0x20242bc856d07f6 0x11dc1f287bb101a) (w 0x132418387568a47 0x19ac3008bef0bfa 0x224c12a856d0476 0x203464d8579003e))))) (q (q (q (q (w 0x148c00d847707ca 0xc521f2c80d0b16 0x33cc1cf44778af2 0x284a291c80d0572) (w 0x4b432488a1111a 0x216427f85c10daa 0x1e43a288111812 0x148e291866a8eaf)) (q (w 0x44387858b0c45 0x26c41598b5d123e 0x1a4c00d81eb0b0a 0x131c2de479f901a) (w 0x247e1bd85ff1097 0x148c509c2df0b9a 0x148e00d83e50f3e 0x7b416f884b1071))) (q (q (w 0x10cc0a387568f3f 0x235c07481cb1236 0x9404e872709d6 0x22845b08205012e) (w 0x19ac66c87a904b2 0x20242ff812d0f3e 0x96c3d440e98b1e 0x3a42c785cd19b2)) (q (w 0x6c1f287cd11a6 0x152a074c80d0a46 0x20e2096c999105e 0x343c66f812d0986) (w 0x203440480e90b8e 0x18ba074c01b07ca 0x10b41378727114e 0x2024300859d09ba)))) (q (q (q (w 0x18240088c088397 0x1a4442385e5040b 0x152e2e388110b82 0x1c9c14a826f0b45) (w 0x152c2cec62f0732 0x72c2c183bd0a9a 0x171c2e5881111a6 0x203440487cd0b82)) (q (w 0x1eec29187ef07ca 0x20242ce454b81d2 0x228c10284fa8b07 0xef42a685830d2a) (w 0x17fc20d84dd1012 0x13942ed87bb0bfa 0x4b430442058bfe 0x812096c8091022))) (q (q (w 0x1fbc2ff812d0666 0x152c3e6880d0a46 0xafa096c0e90cd6 0x3a4291812d03da) (w 0x16fa074c80d0b16 0x72a096c37b098e 0x1eec40888d30b16 0x26c450a85c10b96)) (q (w 0x1f3407485850f12 0x1fbc00d83e5101a 0x1274352401b8a46 0x8dc03940e98936) (w 0x13fa0e5c3a30742 0x255c10e42058942 0x17d43e342bf8526 0x106e157801e87cb)))))) (q (q (q (q (q (w 0x12041d7844514d1 0x1b3435586bb039e 0x24b20e7c3c309fe 0x89c00a826905fa) (w 0x4d41cc80bd0266 0x282426a42278342 0x5d4365426989a6 0xbf610786f3164a)) (q (w 0x1bcc17e82590d39 0xebe19382fd841e 0x164c1498bb10c2d 0xbf412c83af102e) (w 0xc444f5859884b3 0xb8c5c585250c0e 0x111640b82fd05ae 0x1a34419865d10c1))) (q (q (w 0xcac14682950732 0x25c396809d0f06 0xebc16b82fd0cc2 0x96417186cb102e) (w 0x164c12d84450fee 0xe5212cc2fd0652 0x24c1644227844e 0xe5217ecc150526)) (q (w 0x17c45a43af906e 0x164c222c3210526 0x96c12c837906fa 0x46c09186ca84b3) (w 0x1c4c19b8730893b 0x152e1548b228a47 0x32f22a6c3410cbd 0x181c609829f049a)))) (q (q (q (w 0x121c22e8448849b 0xdac437445d890a 0x121e34b8667072e 0x160e097836d1075) (w 0x1616353804707f9 0x204a2ccc40f14ad 0x204a2cec2b30572 0xe8c1d082370616)) (q (w 0x18be12d8c668c2f 0x2fa232fc4eb18c9 0x15e4413466189d6 0x3064130469d955e) (w 0x986275869d1536 0x1802020c0410291 0x13ac34ec6090ab6 0x8ec449426184c2))) (q (q (w 0x23c3e046a5803e 0x17d408282c68d4f 0xecc3d2410584c2 0x17f40078b2e84c3) (w 0xa3c117886c858f 0x2aaa379c25b0b26 0xe4a393c5ff1382 0xfac17643938222)) (q (w 0xb1e163800f0af2 0x1d5e1d083030395 0x4ba3cfc33115d5 0x170456747a58486) (w 0x16a42d786f08f53 0x1f433189208de3 0x244c5684663853a 0xa8c28447bb8206))))) (q (q (q (q (w 0xb5c3748ba30f83 0x20262c98bda8f9b 0xf4c620832110d9 0x59c0c84817863e) (w 0x2ce059827509d6 0x72405784eb0e11 0xb12057c2b70166 0x2bc0278893001e)) (q (w 0x31e41d98c410482 0x17840e340af87e6 0x2b8c1cf83a1019a 0x2ee400440b38d26) (w 0xfcc5de8507015e 0x9c08e832105ca 0x205c48b8607006a 0x4441da80e7063e))) (q (q (w 0x9e16b82e307a6 0x151400485071771 0xb9401385f30a9e 0xf4c18f89170c0e) (w 0xf0c02c402785ae 0xef42e88bf680b3 0x245c0138607139a 0x2be1728507063e)) (q (w 0x2ef42a3852718b5 0x245c01380af0a6e 0xc8418f82d70c0e 0x1c4a013c3d3006a) (w 0x156c2fd40af8942 0x39e26a84d712b6 0x11641be856909b5 0x14ca073c0e718ee)))) (q (q (q (w 0x17fa120c4710bf2 0xddc12086010b0e 0xb8c172860901ce 0x9c0918111063e) (w 0x16345b8402787a6 0x12b425b812681cf 0x4840b684f48483 0x16a0b6c02705ca)) (q (w 0xba4120405b89de 0x32ac2844275800a 0x17cc3008a9b0afe 0xb5c13a85f10ba2) (w 0xb8c013816d122e 0x227401342c5863e 0x94c2a788d68643 0x17cc162832106ee))) (q (q (w 0x245c01382e304ea 0x329213ac16d063e 0x254a162cba511e6 0x16c0e34321922e) (w 0x8ec60384350482 0x245c002832103d6 0xe7c63583a1073e 0x245c0b6802705c6)) (q (w 0x6a45714027863e 0xb941a58c2c80b7 0x31ac0598b9a82db 0xb940b6839f04ee) (w 0x440f981eb05ae 0x16c4f140b3849a 0xb940598c2d0696 0x9c69281c680b7))))))) (q (q (q (q (q (q (w 0xe841cf81e918d6 0x1a2409d83470022 0x16c16b88b10a12 0x16e12d8454804f) (w 0x2ce2a682030491 0x237c30f800f1209 0x2cc01389dd064a 0x22c4013832311ba)) (q (w 0xd1c1a083da801f 0x15ba007c00f004e 0xc8c63e82890a0e 0x173418a8c33060e) (w 0x922013c5fd0c0e 0x181c55340b39826 0x2cc19587a88277 0x2cc1a4813b1812))) (q (q (w 0x17f430084dd004e 0x16e2013c8b10d12 0xd1c18840b3897e 0xb420b6c2a50406) (w 0x6a63038b93055a 0x682088c1111939 0x25e403c8a951156 0x7a4088813883d3)) (q (w 0x325461982ab0f06 0x18c419381ab01d6 0xc8c4a784dd11ce 0x17e403a41118682) (w 0x71c06a80cf061a 0xb6461c8131064a 0x141c0d840758272 0x33e30385ff0b9a)))) (q (q (q (w 0xc340c68137038d 0xc940d580cf0bf2 0x33c16d853a819f 0x83c10880750fce) (w 0x30cc47382ab0222 0x144c0d486310682 0x160400780270d12 0xbbc3694027804e)) (q (w 0x192461d88110f0e 0x1fac30384fb0daa 0x9c26e874f001e 0x1604300813b1812) (w 0x20a2007cc130692 0x1a24627834111ce 0x1992007c027001e 0xd2c609402785b6))) (q (q (w 0x2f9c0074075801e 0xd041928ce5060e 0x122c09e822a819f 0xd04007817d0ba6) (w 0x922067c631019e 0x176c1a58b5902da 0x14840678075001e 0x1d607b8484801f)) (q (w 0x18944a740cf8942 0x1f4610411186f2 0x1d4438a87330ec2 0x4de0d08c9f030e) (w 0x180209dc275064d 0x187c0ed412d825a 0x1574096413d90e6 0x182443982e50ace))))) (q (q (q (q (w 0x5b60ba86c8825b 0x5b20c6c1c90171 0x127c27d416d82e6 0x4ee09d83228353) (w 0x2ca20d5c6bb14e1 0x25fa0d8c3b50896 0x12b43da41e98786 0xd3c09d4241877a)) (q (w 0x276409e42498412 0x9362898638827b 0x5ec3c887dd0005 0x4cc1b6804d002a) (w 0xe540d080bd026a 0x1b0c34b86490c6e 0x5607a89a10906 0x21aa007c00f0a49))) (q (q (w 0x171c2dc417b89e2 0xa262c88bae84eb 0x4c216cc4f10ea5 0x162c66d41318686) (w 0xc862798b00863f 0x19f21a0c5951629 0x162c69e4347800e 0x6c61dd81b08693)) (q (w 0x1c0a1a5c8b11585 0x142c11443b58d4a 0xeee1bb84448453 0xf4221ac58b11fd) (w 0x235c4be43d18552 0x96c2c9828e888b 0x11662ed868488ab 0x6c2130c3b704c1)))) (q (q (q (w 0x46c06141b189e2 0xc0268ad08187 0x122e047804e8007 0xbd423480bf02c5) (w 0xcdc3438133062e 0x19ec31b84a301ee 0x2fe35d86fb0d86 0x2b3a0b1c8490905)) (q (w 0x128c00a42f5893e 0x11a64a38772802b 0x1b2277c1031249 0x204396406d9162) (w 0x48c08d81e689eb 0x64e0c9878683cf 0x1faa289c94f0a11 0x2342290c73f067a))) (q (q (w 0x8ec59145258382 0x94449a43418682 0x8be11789fe8a4f 0x1e1a063c2f3018d) (w 0xccc41442f388d2 0x2baa234c7d50fee 0x1ddc3e48741170a 0xa9c3038b088a67)) (q (w 0x14ee04787828a6f 0x22da2a6c2a90f81 0x6dc1f3456f8666 0x135c23684da87cf) (w 0x15b4126857488db 0x4c431f81388adb 0x40c3c041318686 0x7cc11941398fa6)))))) (q (q (q (q (q (w 0x26320f7c1f503de 0x7ce41381ef0282 0x7bc174898d0fcd 0x4120f9c1f30bea) (w 0x802082c4eb17d2 0x288418d86550442 0xf0c1e2867b0c22 0x1b540ac837102ae)) (q (w 0x40c27f88571376 0x8062fa87ab1006 0x17ca110c5af0905 0x1b5434b83990656) (w 0xa5430084dd09fa 0x15245b98a39085a 0x162c2bc86b1143e 0x7cc17485970d26))) (q (q (w 0x263447841ef83de 0x15241db83b303de 0x1a4007801a83e7 0x8ce45888d680d3) (w 0x12ac43f43c583e6 0x165e2c9804e8b0f 0x9d444b830318b5 0x1b0405484808b5f)) (q (w 0x20841e185190dca 0xd141ab89510a02 0x16bc034844104fe 0x266429c83e90a8a) (w 0x7bc2e388f110c6 0x3dc3a443e9876e 0x151653d84830fa6 0x2a842d784410d7a)))) (q (q (q (w 0x176e26e81ef03da 0x9fc1a789ef12a1 0xfcc03484710bb6 0x12645fe84b90962) (w 0x171c1e2858107d2 0x285411983b703de 0x100452f43b783de 0x8cc0f987e6878b)) (q (w 0x218c4cc85ae87d3 0x29443b343f38b8e 0x2ec4027853312ce 0x285413c85610172) (w 0x223c1e381c90016 0xcac2d7835b191a 0x20bc25b83f508e2 0x141434783f30932))) (q (q (w 0xfa4278860709ba 0x13ac2e380b30a1e 0x8cc0f984f309ce 0xedc25f88970596) (w 0x28042b640b983de 0x77c2df41f38a0a 0x124c26a8b3b01aa 0x5ec22889ed0802)) (q (w 0x2e4687427989e2 0xf3c41040b983de 0x12041e1813883df 0x97417e41398906) (w 0x6161ee818485fb 0x1a21adc2a9136d 0xede24c849f083e 0x51e0a58309028d))))) (q (q (q (q (w 0x22f20a5c5c71331 0xc263038079011e 0x27a21e7c2070289 0x2f8c02743dd8572) (w 0x1e43e48b850e46 0xfce007898687d3 0x339a13fc14b04fd 0x61427d45338552)) (q (w 0x1b341cb839509fa 0x1904419863d0d1a 0x9c6274185870a 0x1d3c398826713c2) (w 0x13c440882ef10c2 0x5540ce80eb0c2a 0x1dac3f5818700f2 0x13c403442678c0e))) (q (q (w 0x55413387d913fa 0x61c245876b0fd6 0x2f1a133c76b0fd6 0x24421c2c00709e2) (w 0xb7c0e5448b84da 0x32ca2d7c37b06fa 0x141437e40fd81fa 0x1fc17c86448bb7)) (q (w 0x1f6a17cc93d0866 0x2b522f0c0791462 0x32242f0461f8952 0x192433d888d0632) (w 0x187c3fb45e181e6 0x1b5438285e70a72 0x1f243fd84a90bc2 0x1fda2f0c7410eca)))) (q (q (q (w 0xe0c2f3461f9126 0xe0e21684a90e0a 0x20c1efc3df08cd 0x4d40998319003a) (w 0x18dc33d888d033a 0x13ec20483830c92 0x1e543f687f109fe 0x1bd200ec0f30952)) (q (w 0xc5c49885c30046 0x19ec423888d017a 0x1b5436786490c6e 0x3cc2f0804f003a) (w 0x1d0425487950fda 0x763b287c90ff6 0x8e08581130f2d 0x1fdc5d685790a39))) (q (q (w 0xa0413f40838856 0x1fec2c580b9158e 0x13ec0d484990fee 0x1c8c04186ab0d9a) (w 0x20e23d87f30bd2 0xa062798a170fed 0x1fba1c1c5911755 0x27145bc8499105a)) (q (w 0x119e0cf86450d5e 0x2215dc4f10575 0x2b1c1a4818b196a 0x13ec3fd84990172) (w 0x136c26984dd0352 0x262405c418b8fe6 0x1eec24f87c90ff6 0x440c5844114f6)))))))) (q (q (q (q (q (q (w 0x329c4e583fb0e82 0x10cc3918097009e 0x1b34233842d0fee 0x191441988bf0d5e) (w 0xb403c819f0c86 0x1fd43f782810eee 0xc41c182bb175a 0x1c1c53d418b805e)) (q (w 0x3a635480e907fa 0x22fc53d80b91835 0x3a42178b790d5a 0x26243ed8afb02b2) (w 0x1fb43f887bb0f92 0x11f427d40e98f2a 0x1aac32486cd0342 0xfec26e842b0d66))) (q (q (w 0xd2622084db09aa 0x2e400885d50e45 0x11f43fd874105f2 0x2de223ec49f0942) (w 0x25c39184330e22 0x11f447c87410022 0x62c0a780e90692 0x1ddc016801300f2)) (q (w 0x2eb43fa87ef0502 0xbc01883830576 0x17c0b087968063 0x62e43d840a81d3) (w 0x3a601880e90d69 0x3a422b86610f2d 0x100c5bc40e98062 0x1c3432283fd0d5e)))) (q (q (q (w 0x184c3548155030e 0x55433780fb0202 0x1d743bb87950fda 0x262c3dd87c88203) (w 0x11045d681010fb6 0x11c030806309b6 0x11ec140877700f2 0x235a030c0e90a2e)) (q (w 0x13741fd84e50106 0x1e5c22b84d509b6 0xc43f9807900c2 0x13740d487fa80c3) (w 0xfec3668b110172 0x1f6c0c3870d1066 0x11ec3bb8079175a 0x5cc3cb875d0a2e))) (q (q (w 0x1840a7805f0f2e 0x186140803101d2 0x1fdc008841b0e45 0x119c3a0842d0866) (w 0x145c5d681551396 0x10b430f408388f6 0x1abc28c8b790a72 0x190c32281f70dc2)) (q (w 0x17dc326871b0cb6 0x145c5d687950fda 0x1e43ae808308f6 0xf5414087770b4a) (w 0x11ec28b803100c2 0xc40af87da80c3 0x10b40e788ce8107 0x2bb45ce87f70d4a))))) (q (q (q (q (w 0x1fec2758a9b093e 0x1e404183670172 0x145c3ca87ed0b4a 0x2e72030c06108f6) (w 0xa2c10388eb0b02 0x16fc5d480a3060e 0x24ec3cb8457135a 0x1843fa85910a0a)) (q (w 0x186140803108f6 0x1e5c06b85db1671 0x1644282893b1686 0x1843f780310fe6) (w 0x1e5c06a8b3e8107 0x1144278803100be 0x17e04180610fde 0x1fec3b284a9159d))) (q (q (w 0x1d042de80b90b82 0x8c59d818b0e02 0x18c26e80a30f2e 0x17c59c896d09aa) (w 0x1843f784f108a2 0x8e01887f30502 0x2c5c28483c717e9 0x27c2018c5c7123e)) (q (w 0x2ff41de405f8b8e 0x2cdc38e4061961a 0x20e1f684510876 0x1202051c1c9016d) (w 0x1f43c140e9893e 0x302c3c541018e5a 0x62e1df80ce82bf 0xa065b182131991)))) (q (q (q (w 0xd26297823d0aad 0x39e30e8c5b01cd 0xf1e37a86990891 0x2c06b80a1110d) (w 0x3c5e883d5800e 0x12243ab81bd06ee 0xb7416344039036 0x6f4201839f0b3a)) (q (w 0x1f0c40d84890eae 0x19c4d74403904e 0x1cbc03e800f0fae 0x274c40740678b3a) (w 0x1f5c03381030837 0xb741658785001e 0x19e3e18403104e 0x10ee0e28b1d06a5))) (q (q (w 0x71421d823f0085 0x204c15b839e8087 0x19e4323884e847f 0x8fa21dc0f3062e) (w 0x1d3421d832b14fe 0xb7406980670086 0x1f5c3e180db01ae 0x100c3c282cb001e)) (q (w 0xa5408189fa8087 0x209c4e9839f101e 0x1f0c3c2800f0fae 0x10c17683030806) (w 0xefc3e24067801e 0x272c65b80ab0162 0x4a40e382950e9a 0xe7c008880f192e)))))) (q (q (q (q (q (w 0x1e143e18bd909e2 0x10c17683030806 0x59c1bb814f001e 0x208a058c06702da) (w 0x186418d81fd14c2 0x1f5c0798abf0c86 0x71416340d3801e 0x1f0c1d080d30e9a)) (q (w 0xc0c20187850596 0x53c007804305da 0x231a033c0b100ce 0x2c60798abf066e) (w 0xbb41818067073d 0x1712021c00f0086 0x203a033c8270b16 0x6bc0e540d38206))) (q (q (w 0x5b6607841a8253 0x19245da89b30f09 0x13ec4e986d5101e 0x209c3a6816d14a6) (w 0x10e3e1804300ce 0x209a033c6170bfd 0x8fe279816d942e 0x209c2168cc10921)) (q (w 0x1b3441584a909fe 0x1f5c44688330172 0x13fa163c08f001e 0x274c1fb85770922) (w 0x209c05c8c2d06a6 0x1da40c388330d9a 0x1d3400887e9020a 0x8fc3c2808f058e)))) (q (q (q (w 0x19a021c7c30086 0x19e27581c30a36 0xcf42548511104d 0x10e02187f90e9a) (w 0x10b40fc88f500a1 0xefc29f84ff177a 0x20cc47c88230d9a 0x3d45da808f00b2)) (q (w 0x13cc40787850942 0x209c50b858b154e 0x10c415874d0f86 0x70e2798a168087) (w 0x326c14a824300d5 0x127c242423f803e 0x171402142c78786 0x286a021c8270b16))) (q (q (w 0x136c26a83fb09ba 0x1b3469784d286a7 0x67c385883307f6 0x14f21a9c353029e) (w 0x8b611683e10bbe 0x2aaa1f0cb0b0fd1 0x3c12d88090222 0xfde2b186008223)) (q (w 0x100e019802d10d9 0x1d220dc3370631 0x96c4e040758946 0x28e41a585a08877) (w 0x112640d827c8697 0x13ac3b484911159 0xabc3fc8a4f09ba 0x10c2248295055a))))) (q (q (q (q (w 0x119e1a883248893 0xe2c27880d30fad 0x112441340d38086 0x10c12d84498fd2) (w 0xde4261851288fb 0x206c413854b06fa 0x2ec440944a38086 0x13963038043177e)) (q (w 0x17cc184859b104d 0x275c1fd84990e1a 0xf0c2ba805b1056 0x128c4118507058e) (w 0x190c45f8a0b09ca 0xe2c06987d7033a 0x258c23e86070086 0x102c3f4405b8892))) (q (q (w 0x186418d82cb06e2 0x6841c586430fae 0xa3403c81f901a6 0x53c3038043051e) (w 0x178c415428f80b6 0x1a343f480b906da 0xc4441987d704b6 0x10c03c828b0342)) (q (w 0x15bc415428b80b6 0x1fa405c836d06e2 0x10c1c584550fae 0xd643fc828f0516) (w 0xa2e069805b037e 0x642147c34d0739 0x38e0a780e309d6 0x1e44d783710bad)))) (q (q (q (w 0x204c1188bb10522 0x34c14787d701c6 0x10c0df828b0656 0x38e397805b0c0e) (w 0x1fa4021825b09c9 0x6820c8c05b02aa 0x1e414682cb14ee 0x40c22a825b0816)) (q (w 0x1b2448c81bf8fae 0x10c485814f0a6e 0x1fa4278880f0c0e 0x6fa145c05b02aa) (w 0x64414588130262 0x1fa4278890b101e 0x1cbc071876902aa 0x16c0a786070086))) (q (q (w 0xff424d8a8481c7 0x13fc02984050323 0x1abc366842709fa 0x1fc49e86451066) (w 0x34c40784910782 0x200c07180a509e2 0x642029c05b1032 0x13f427f8049081a)) (w 0x1abc36680a7084e 0x24f432288330c4e 0x24c43300fe 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,389297484450790414671770269821277091020806),(4,1026919682631073927),(6,71939498793112199188775054),(7,1581239),(8,14966702233),(10,460550267830307604527801688089),(13,14362787926),(14,74960485185570016082788383),(15,16174940336),(16,1072086299601892661888882589727),(17,133603548848192),(19,1094475326912929942),(24,5050921702712394336454953884025002),(29,1085490119501545617),(32,65289410679054060817121415),(33,16241770610),(36,2028456383695102638033438737874961),(37,963870386419859479),(39,1425454),(40,1121528813870252208),(41,73148240127270042215530527),(42,122607827943471),(43,1035914781552861214),(44,3800425643783286415385),(45,1089993713020821530),(46,111611974123661),(47,75264598415572714405855416),(48,1094501718346637516),(50,133605092581515),(51,1089977223233020018),(52,14362820694),(53,1771099123350428106766),(54,102816418201768),(55,102264246001680),(56,1121530463808970980),(57,1026919682966642856),(58,12618117929805699014681),(61,8966189603542111928454),(65,1094496769671831696),(68,9187442420744721891414),(81,34564065977383691047795050085079924872),(84,131955757875289),(87,684626314170916880),(88,4464359791307088150553),(89,1099011914909606109),(91,515044717463179285298995609736),(92,2039994),(94,86448526675474818955157523),(95,103669853657478479611355161),(97,8486502191233452327059),(99,282270278373169389826809610246),(100,34457485285851971472023562),(101,16624574905800796888285198),(102,8855504605810728960144),(103,1540278906014588953),(105,1089993713020821527),(115,75264524642111064458494120),(116,1540297598853333062),(119,73450766941771153106346118),(120,1012654900665982928595003260938),(124,1071986467243679917),(126,11437373171306787553299),(128,1080950781651574799),(130,133055806652573),(131,87421443268750),(134,87971601760398),(136,1089995367591141551),(146,549710667370013839713662861458),(148,1121521664494231712),(149,963870386017198219),(150,133605562474679),(151,1771099123350428139534),(152,824258249356419210),(155,47524241745527376853886844540404621326),(156,103371643899066700337438802),(157,1121499123901980838),(158,1094477526070386822),(159,129757137772725),(160,1974477),(161,1103507265045233832),(162,614090803558139192279955792038),(163,7969808679346279465096),(165,136905506881705),(166,1116994972370542650),(168,123615100178952994481725446),(173,1040455773703315625),(175,64683139704580399499280409),(177,66495384587235043788128278),(178,9150666050929243381894),(180,1080966725577695366),(182,16242163826),(188,16107651187),(189,133605428486346),(190,136903694672053),(193,102264782872600),(194,5821299172063615601848455277027354),(195,1288061931101593614),(197,1540340479806595097),(198,4219216619733198971022679922016392),(199,66800826302568819349110920),(201,12987624807466705076249),(203,1121529912375025817),(212,193522167414871),(213,15237537589268316872726),(215,136902151151776),(216,14430150810),(225,1974431),(229,1026926829993549984),(231,282281462043940593503605899287),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,13208337187767973240879),(241,1585403424383631452),(242,92918531571846),(243,968374536809668746),(244,67103500019922945465114638),(247,594280735301704160164568227854),(249,75264598460614208371900596),(251,23757471843),(255,10846928735012546469894),(256,599189578592249364127955664927),(258,193519885615129),(267,828762948696744074),(268,1035927981531660455),(269,13872496536164938293303),(270,1035927981128999046),(271,1612345298024849446),(272,12618090908758831423510),(273,12885663808),(275,29233222134314316329596799643072931737703702249482),(276,31738066224962816346259490),(277,1121530461996646552),(278,31737992514565309171515449),(279,100617193595030),(281,1810632),(287,72846119496877287590248462),(288,616563056527160169971571941511),(290,130855441146029),(291,9187564038825650266266),(292,1121499123834757255),(293,1342104577746755594),(294,130304208887976),(295,4929100957977402469016370397888576),(297,8412557571358463312011),(300,131953946189999),(304,999917328266371207),(306,130872972157190267312922638),(307,86447346691911527884062751),(308,67103500501862538332569746),(309,1116992773347090489),(310,824254950418882710),(311,1085492868750647441),(314,136905506963666),(316,133605428494551),(318,16175104176),(319,9187573048775630291116),(320,74962256325246109491781767),(324,133606233923750),(332,9150404801458388541468),(346,183623408033806),(349,133605092352135),(351,71939572589095693147291782),(352,8855301948225745174700),(354,333304858486759446),(355,1540297599927115798),(358,1040432681274704047),(359,1085494517279613073),(360,131953476337832),(362,11289920815357093109778),(364,120960708993171),(372,205),(373,105565599457344),(374,1089971177462849682),(375,10551929455767118389273),(377,9150449851754554531870),(378,544999332760969272),(379,1121528813869990061),(380,463918592455524369),(381,7626485626920758319577906935300162),(382,594283157027587551196007940235),(384,124259780747437),(393,15235514571),(394,15839207605),(399,16174915754),(400,115462278439071),(415,14966726829),(416,1040455770481967273),(419,8486344547653704138899),(420,74962256325246109491863718),(421,132507124990128),(425,999914571366129678),(429,8892335047412259610793),(436,616566683599825468032627966121),(442,1121528813870317752),(449,133606166544550),(450,1094501167717859475),(451,133053390503966),(452,87971601719435),(453,1089993717652512882),(454,11437823592292419944470),(455,188030850195478),(456,120959836307539),(457,824242854582894678),(466,869290946692645017),(471,2398346976348290105366),(472,132506117955762),(474,8892357586852550967441),(475,1094476973093101657),(476,131956831084615),(477,71937986173611153112129687),(480,5839069206),(482,133605092466827),(483,4317051569790614134802),(486,127004196691998),(487,614090803558139192279955792041),(488,8892371099301103132841),(489,842273747645841542),(490,6604718092144692322448),(492,292766414593712159),(493,1004405533321871528),(494,1085494517749522601),(495,136128400686889749762659555718424179056646),(496,1089967327426789434),(497,1026919682631098536),(498,102266796138550),(499,8191178614880561406087),(500,589317493374893613895318110223),(501,1080963428250927248),(502,133605092892873),(503,193519952683079),(504,1417373),(505,1116998822540869784),(507,14765613227),(513,102816082485383),(515,131955825467578),(517,102816284008602),(520,1026942225639629000),(521,130857051988138),(522,1080992019110232231),(524,837756396002205711),(525,11437526291493953937430),(526,9150675064176080535726),(527,133605160050823),(538,8892357563210836279438),(539,842273747646120104),(541,134702725243055),(542,16107839632),(543,129754922934453),(546,68916963018268468278714382),(547,106114684493969),(550,963872582959571002),(554,102816149790862),(556,1035949972367917177),(557,1085491767493902508),(558,103375628089502813068115986),(561,133606166577322),(562,14966808749),(563,1121496924475826326),(564,1117024661869609017),(566,8929224048454000656530),(567,74962440810696296556298390),(568,9187577548526832779416),(570,10588822942266880737311),(571,16174751925),(575,111611772813446),(579,130870020295329207393058863),(580,12550750367),(581,68915671624572380950765718),(582,15168037003),(584,133050571571281),(590,1080982120351064202),(594,133605830877331),(595,23623311433),(597,133606166421685),(598,1121521666105204940),(599,1026940026482163865),(602,1121530462063755417),(603,1121521666105114777),(606,74961592138866218084008086),(616,8191322754260644618390),(625,708171223601909578370112487526),(628,828762948831117480),(631,12618036865013211652127),(634,131951059394575),(635,842274297670353043),(641,136351992602781),(643,16242229475),(644,1026919683100868776),(646,136355549724761),(648,132499272040504),(654,1085497268072161425),(656,9150422813657874776121),(657,9150269686871960772624),(658,869290946961055897),(659,71939572589096243238903976),(660,106115221545105),(661,126456320385126),(662,8781695141208057888977),(665,132506654728361),(667,1004398935513636999),(669,131951998918671),(672,136351925076083),(674,103371643899063401802555474),(677,1085494515534741673),(678,8892357563211104788655),(680,1117024664621465768),(681,1080992019110232232),(682,1121529912375042229),(683,74962256325246109491724454),(694,1071980969685581992),(699,1117025762857664601),(705,19647221500737045271928846),(706,213864340357195),(707,136905507004597),(715,1957934),(716,7564079388915934544008),(719,616566986052618781477324857513),(725,93696068076206599713513494),(727,8966144546653305307290),(738,15973335193),(748,1116971880478531599),(749,133606166192275),(753,1441218405574606903),(757,1071980969685639307),(759,1121530462198112440),(763,27381350458),(770,8892357570357997478059),(773,14351864145614343323654),(774,4827785482278861670450123736801302),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,8228072111824878878862),(780,3449143),(781,3481903),(782,1026919682631073959),(784,8375664084311025746090),(785,74962293218737005958398120),(786,121509659500714),(788,1504258906229186574),(789,824252750724522122),(790,6899906538516784431238),(791,1085470326278725774),(793,3449113),(794,3514649),(795,3547417),(797,188022327369750),(799,828762948495417479),(803,3514655),(804,3547423),(805,1117010367815032890),(807,4464526444836547952695),(808,3186987),(809,1121496924475957398),(811,30226576963107594317611036),(812,16175038581),(814,12550750235),(815,122059348205725),(817,2398328957002448101393),(819,3547439),(820,3186995),(821,963869287847886934),(822,58034047809302028981575737),(824,1589801458478759958),(825,68915671624575129729958038),(826,73450729886136376067539078),(827,55012581810496695578968118),(829,3547447),(831,102816284008587),(832,1085462078800461854),(833,842273745968119942),(835,13872496542762075086873),(837,80273610948675),(839,16712097965),(841,16712081601),(843,3547457),(845,10589421956753596620825),(846,14899970251),(847,14942313105852063088706),(848,131953945960582),(849,711649014735487006),(850,16174940329),(851,14898421775),(853,3383631),(855,3481935),(856,133053793386560),(858,122059884830874),(859,1035926881885814886),(861,3383639),(864,3514711),(866,9187500967539139477657),(867,16175087821),(869,131951194357894),(872,14315123807345938333762),(875,1116972981198831736),(876,1441187618846343197),(877,1292558934397468686),(879,96768768483467),(880,3449191),(881,3481959),(884,1085468127255675049),(886,1734183115005848895502),(887,1035943925054292115),(888,4464630027627306311705),(889,102816082632846),(891,122059347435603),(892,6308998163283954548750),(894,133605830647955),(895,130881457249631660283256854),(901,360328654200455182),(902,333304857412976654),(903,16175128798),(915,1089992068653564074),(924,684627416971264024),(925,87971601793166),(931,810742502202212376),(938,1950094376739209245),(939,1026926829926441120),(945,122060555935883),(946,1116998272919207993),(951,596759038729620380977033912376),(952,999917878961627271),(958,968372336846889098),(959,4827785482278861670450123669446678),(964,16376537261),(967,2398346975798534291481),(969,837749804301860922),(971,864771402066083904),(972,8892402614601480544361),(974,869297544836251801),(975,2398324455051618361358),(976,1022423230030520473),(978,6309002671831384277006),(982,2066283055127776673814),(984,1292654047455281208),(986,8191327264457543311495),(989,3210102802481504575502),(990,1085489570417098953),(991,16174882992),(998,596756014607177867081553363110),(1007,1080969474154668091),(1009,837768498281513018),(1027,11807033199947460124720),(1028,124258371461295),(1029,569517102317950776764696772622),(1048,3383655),(1049,3383583),(1050,2629919),(1053,2398346971951317467150),(1054,136355549216857),(1055,1508736113819459598),(1056,2941215),(1057,2398328957551734112270),(1058,15975722638825163579417),(1059,3449209),(1060,1544855626588028984),(1062,1117012018828288152),(1063,1288059733152096281),(1064,133606233923782),(1065,414379548592275504),(1066,3383599),(1067,396360749754302486),(1068,544999332492476472),(1069,2892063),(1070,194065882857486),(1071,3088695),(1072,157232243359761),(1073,136905506881720),(1074,1441254696840339512),(1075,100617260703894),(1076,1080990366620311591),(1078,102816082608270),(1080,2066283060076048801814),(1081,133603213631658),(1082,594272881453273220781851115656),(1083,133603616317615),(1084,68916963040788673358667911),(1085,1094477525801844870),(1086,968374535870169230),(1087,136905507004598),(1088,999917328803635350),(1089,1121528814205796521),(1090,64986515114354248252702858),(1091,87421510402190),(1092,3209985700644520189978),(1093,1364693503376089102),(1094,1288059732078305294),(1096,16375980203),(1097,16175136976),(1098,9187564043226314105007),(1099,136905506832562),(1100,132507124908234),(1101,564568062428483459448483168406),(1103,1121530463808848073),(1104,963850593868234838),(1105,3514721),(1106,2892097),(1108,2951812344557387202574),(1111,120959232483488),(1112,229),(1113,3383607),(1115,2398346976349900914710),(1116,1544765462205054998),(1117,8781474434036232544391),(1119,3449175),(1120,2810143),(1121,1292581477405999126),(1122,132503701987503),(1124,1292563332980850710),(1125,136900741677086),(1126,2810191),(1130,1040432131183337622),(1131,15302631624),(1132,1117010367546597430),(1133,13097638680886774136866),(1134,869297544769192109),(1136,999901932284985486),(1137,824241204979908742),(1138,13758849199),(1140,136905506963634),(1141,133606502359210),(1142,118208238706835),(1143,13208332681419566800943),(1147,109413756493959),(1148,3247018808625449869326),(1149,1044962120432017583),(1150,1040432130981970062),(1152,2398328957551734079502),(1153,206716307021912),(1155,116560246309013),(1156,31131869222130632009891854),(1158,1771099121151404851214),(1159,1035923583082487942),(1162,8486340030308973068315),(1163,16711983288),(1166,16175014089),(1167,134156727574706),(1169,6899807449979200667792),(1171,12549775403),(1172,102816753819802),(1173,7121280982050149761170),(1175,1693488165703065656),(1176,1693419988129865753),(1177,1116976274834137143),(1178,71939572589096243238879400),(1179,13208332681418425950255),(1180,8892402629995381784720),(1182,157232243326993),(1183,9187505471138766872729),(1184,1121529912039489715),(1185,990858444381225016),(1186,16376537308),(1188,1026942774925672648),(1189,999917328333758611),(1190,1504246260704862239),(1192,136905506963638),(1194,1089973926577488042),(1196,122606015725596),(1198,1771099123350428106769),(1199,102816283967647),(1200,963857191877664907),(1202,1071950180943773742),(1203,1080969473349263407),(1204,1080959577744744497),(1205,75264635318068610969821394),(1206,133605092835482),(1207,999917328870465671),(1208,68916963067816319242567830),(1209,1116998273120706712),(1210,13872496542762007986201),(1211,1121528264047395029),(1213,122059885076619),(1216,8486326530506415587462),(1217,18438295717155610424459286),(1218,914315941205237774),(1219,9150454355355659141272),(1220,1094477526070509718),(1221,1094477526070542490),(1222,132506453745868),(1223,75264192524140601371189414),(1224,1094496769738989718),(1225,14899847322),(1226,1094498969164882074),(1227,193520221216793),(1229,999917328870744214),(1230,6715398548333900587023),(1231,131955825467451),(1232,3247018815222519644182),(1233,122059885224090),(1234,1288077324264357913),(1235,1094498968359362743),(1236,564567761414635275583008006158),(1237,15973720219),(1238,134156727935186),(1239,2066283061724846407694),(1241,12550815903),(1242,9187577545776241746090),(1244,23019061328),(1245,396364601333694486),(1246,106115221397657),(1247,9187482952041386860713),(1249,19260964944),(1250,396360749754302478),(1251,48380592209937),(1252,1288061931101593622),(1253,391851652568793113),(1254,15973761229),(1255,12618117929806504124441),(1256,48383880937542),(1257,1974487),(1258,3247018808625449877526),(1259,3247018808627060531226),(1260,133603213631627),(1261,1085497268072161446),(1263,1040432681274515591),(1264,1071952930192629902),(1266,86443952171191957568323601),(1267,100616656593031),(1273,1121515067961442473),(1274,1094498969231777973),(1275,1892511),(1276,770141927713792022),(1278,1288077325875011610),(1281,1089987120515678387),(1282,1121530463808970968),(1283,9187320823554715820205),(1285,1089973926376087722),(1286,824246153117778006),(1287,1121529913717588168),(1288,1089973926376104109),(1289,16308986037),(1290,16712098028),(1291,1974494),(1292,1950157048700657686),(1294,129754922918058),(1295,1121526064889823432),(1296,11437373169657520209951),(1297,74962293209726508034818248),(1298,16309387477),(1299,132506319282351),(1300,136355684122809),(1303,113652309244507546731610184),(1305,8892402627248079315142),(1306,132504104468625),(1307,1085498367919333575),(1309,8412683683694915084441),(1310,133605830910133),(1311,12550815901),(1312,133606502359242),(1314,1071952929924194439),(1315,183624683593798),(1319,1974492),(1321,1974365),(1322,1067477921022230682),(1328,1892574),(1330,8781668103664690380938),(1331,120960373448843),(1333,15839518923),(1335,132507124908255),(1337,1071983720075436198),(1338,16309387445),(1341,1540287703315832914),(1342,1540347076943732806),(1343,12550774938),(1344,1094477526137757862),(1352,12550619275),(1354,16107307089),(1356,1121502421899804825),(1357,1802413),(1358,1892567),(1361,16711909557),(1363,1949911),(1365,1089973926376145066),(1366,391857152744218649),(1367,133056746307754),(1370,1121523865061089449),(1371,136905372663977),(1375,1288059732078313497),(1376,1121529913180627159),(1378,133603213631642),(1379,1121529911972421813),(1381,14765465781),(1383,544999332760977464),(1384,1288077325875011598),(1385,16174096465),(1388,1094477525197996179),(1389,819754099772031030),(1390,193522167373904),(1392,1121523315305160857),(1395,136903694680245),(1398,16309256373),(1401,8191322730068435910791),(1403,8781519470032237764750),(1405,123615100291544634567647238),(1407,122105197422654854925770786),(1410,12550750365),(1411,133605831155925),(1413,12550791322),(1416,122060556288147),(1417,8892402596457726746766),(1420,48383880937486),(1423,133603213394067),(1424,8966158076695654613196),(1426,12550750355),(1427,3210026235790281293849),(1428,1026942774925656218),(1431,1103514961828012178),(1432,8412715216039937900698),(1433,1117025214175502509),(1434,1950085030084952078),(1436,1094500068206264470),(1437,98416425255046),(1438,8966135548799832473746),(1439,8486502191235264069775),(1440,8486502191235264069766),(1441,133605831139506),(1442,8966135551548611543186),(1444,1040432681274695830),(1445,8781438389294415822982),(1446,8006751720834031911056),(1447,71939609680754869359984774),(1449,819741997224288271),(1454,132504104665261),(1455,1049460773398061206),(1456,1071953480082710663),(1458,8523422700980447428758),(1459,106115020071065),(1460,67102135213099909569921110),(1463,8966144562597365088410),(1466,86871082655759),(1467,16376389843),(1468,1504258906229702670),(1469,12617969311018801094687),(1470,1080966175754780699),(1472,3209985700644520189966),(1473,12323506031598225670158),(1474,864777994169081871),(1478,837756402579759239),(1479,8191142586633432514695),(1480,8191142586633432539271),(1482,1071959527463968941),(1485,136355684122804),(1486,864790096045736000),(1487,824256600088977543),(1488,7084337941660231131200),(1490,157233317142550),(1491,122059348205715),(1492,8781690634858845749382),(1494,1035945574924869696),(1496,1071958427885191337),(1497,999886538719502471),(1498,1288077325338140697),(1500,130857051840685),(1501,15168037037),(1503,102816753819818),(1504,15503966383),(1509,23623041041),(1511,968383331963191431),(1512,8929066406522781909138),(1515,869297544567840928),(1518,1071959528067948713),(1519,1504258906229432337),(1520,8781690634856295686279),(1521,8781474434036165386382),(1527,16712040629),(1530,136902151110825),(1532,1999089),(1536,8560117999400060117022),(1538,9150404799260976144438),(1540,136353804386393),(1543,1089954680358510679),(1548,1818799),(1550,127004197142558),(1551,1071984816164249742),(1553,842269347921715334),(1556,119311374590104),(1557,106114214731921),(1558,16644980909),(1559,122056126210131),(1560,9150454355355390812312),(1562,85771571306524),(1567,614091105974070521880817033383),(1568,101167351849095),(1569,136905507012792),(1571,8781713152855103619244),(1576,1085464278965002406),(1577,8892402627797902033067),(1578,16175038637),(1581,124806650757288),(1584,12550799535),(1591,1094477526137757831),(1592,68915671629080378624761991),(1593,136353603281051),(1598,1040432681274720431),(1599,69823878640316744065187990),(1603,968375087236694151),(1606,1121521114201645228),(1607,8523413698176957669511),(1612,837768498281513075),(1613,16175087786),(1614,995384038939361424),(1615,7896044219949998620695),(1616,9150620988537844391975),(1618,1504242962169978911),(1619,12322888959833321889823),(1620,11437373169657520111647),(1623,133603213631661),(1627,216198623187427350),(1629,2398328957001978265617),(1631,1099011913835569335),(1632,132505111371921),(1633,1441218405574606873),(1634,12550791325),(1635,6863017558368784269427),(1638,1532043),(1640,8781690634858845749391),(1647,16175055023),(1648,16644939896),(1649,117570471175457090184601610),(1651,132506654736553),(1653,1974429),(1660,132506117841051),(1666,9187582048275350749270),(1671,16712098012),(1673,134155385397418),(1676,8707890146113576337576),(1678,122607760752670),(1681,1067474072060125338),(1682,16644530333),(1692,9150427334307650797722),(1699,15052993575241854238749),(1700,1441187618644992029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12439782af104d 0x13c4069880f0782 0x16c02188191006 0xf82024c053052a) (w 0x14e0a7804306da 0x1fe2052c04d0191 0x1da4593849100ce 0x1fa40aa83710402)) (q (w 0x1f5c4078c0f1616 0x10c13d838b09e2 0x1243a6805b029e 0x1da2024c05b00a6) (w 0x2e543f4815507e2 0x12402d86070086 0x314a021c049067e 0x181c1e8854b0a86))) (q (q (w 0x13cc3c240498552 0x1172021c16d0086 0x2efc5ce40538d72 0x1f342a582a318fa) (w 0x844146800f0fe6 0x3c12d87f70b2a 0x337c247896080b7 0x2e742cd834311f6)) (q (w 0x3c2b882450592 0x2ec4108828d11aa 0x18c049859518fa 0x23f45d0879711fa) (w 0xa8404f4063801e 0x16f435840678016 0x3640338b9d0616 0xa345d88063022e)))) (q (q (q (w 0x16c2ca821111fa 0x18e46a8c7d001e 0x136426e885d0351 0x2ea4646856b0ff6) (w 0x9440758c7d0b2a 0x36410888850fde 0x18ac3bb879701aa 0x3c46a806304ba)) (q (w 0x26b4358406780f2 0xa4411b83e30616 0x9743cb80d900ce 0x8443f9806304a2) (w 0x2354007805b0b2a 0xe0c358406398fa 0x3c46a8063006a 0x93a01ac05b0422))) (q (q (w 0xb341468be1047a 0x18e2ca8211001e 0x1cc5ce827711d5 0x141416d80630476) (w 0x84400787f30512 0x1edc02d86b1006a 0xb6c2a64035801e 0x1ea02dcc7d059a)) (q (w 0xc0ce40638b22 0x14143638b208007 0x1ce1c1804280cf 0x10a03dc9510085) (w 0x5c40e340a79686 0x2c2c21d85ff0312 0xa940368bd70556 0x1c7a064cc61053e))))) (q (q (q (q (w 0x1fc39840d380fe 0x131c2da85fe81b3 0x45e0ba8b0a81c7 0x5b63c184991389) (w 0x940e38a950292 0x84c4368079034e 0x141c08b81dd0806 0xde459283050222)) (q (w 0x2c2c12d814f0312 0xe6c15588770bfe 0xab4152806d17ae 0x446152806d0876) (w 0x4441cf879d0191 0x32600788771422 0x44600782551415 0x224413885c71861))) (q (q (w 0x281c4c34117801e 0x7c400783a10746 0x343c0668c308323 0x69e0f5800f0c02) (w 0x22c40dd81710b5d 0x22243c341bf8222 0x28820eec2f50fb2 0x772100c5e510be)) (q (w 0xde42fe82cb0b82 0xd7413b814f09ba 0x16bc45781cb0656 0x22c400d83a10746) (w 0x6fc007811103e2 0x9164ce819e846f 0x1e0c38288890c92 0x127c26e85e518aa)))) (q (q (q (w 0x9541bc41dd83ba 0x32400d81dd0596 0xcac11b81c5037e 0xbd20eec00f06ba) (w 0xdf4139860109ba 0xcac00d81dd029e 0x222412241dd801e 0x6a436a86490f06)) (q (w 0x1374165837d029e 0x17fc3c4891f1122 0x44400d81dd0b82 0x7140df80c9001e) (w 0x20a20eec32b046e 0x18646548ca10e1e 0x40c03e81a10c86 0x7743ec87870e62))) (q (q (w 0x4400d832b06ba 0x6fc064800f009e 0x15ca03ec237038a 0x18042fe86250b66) (w 0xe7c1388277037f 0x1f6088807d11ba 0x69c0c48489038d 0x3241cf8b5d0562)) (q (w 0x1f408b837d0322 0x1a3c1b141178222 0x1f408b81eb03e2 0xc203ec00f0222) (w 0x285443f89510ac2 0x1a4c03e88b1001e 0x2fd415b8c9c8063 0x2aac0e5807d00da)))))) (q (q (q (q (q (w 0x4464588031001e 0xc0c23841178ba6 0x392088c1170222 0xc32068c47901a2) (w 0xadc0e340e586aa 0x344072806d17ea 0xdec1bc81290312 0x1f445881170222)) (q (w 0x280c2b1832081a3 0x3962fe800f1556 0xe7c1d081bd0199 0x26cc07281ed0606) (w 0xf52066c6930bfa 0x6f44d98b2f06ee 0x3342e98aab0396 0x324458800f01a2))) (q (q (w 0x26cc49140cd8062 0x2aac45881cb06f6 0x2fd415b8031001e 0x1f40668aa300da) (w 0x280c1bb8d2281a3 0x18045518aab01a2 0x3360078031019a 0x3460358927135d)) (q (w 0x32840fe83370e91 0x346080890d01a2 0x7f430c832b1951 0xa544108643073e) (w 0x1e0c08080d10342 0x18641c640d1801e 0x68437686430486 0x15744d540e583fa)))) (q (q (q (w 0xc545df89290bfe 0xe844c381018616 0x32da088c0cd001e 0x12c027878310d2) (w 0xe7c14a83eb037a 0x324088800f0202 0xcac04789ae8203 0x1e0c06882b7073e)) (q (w 0x40403682cb0faa 0x324027804b00fa 0x346007801b019a 0xdec0a783b913a9) (w 0x3024025878301a2 0x346007801b019a 0x4063a580f70fa9 0x2a5408083b91375))) (q (q (w 0x3c00d80d1037a 0x34606681111812 0x13fc36686ab17bd 0x12c0de8713022f) (w 0x3024088804f0e92 0x324007801b019a 0x12c0de87130866 0x45a094c111001e)) (q (w 0x3dc3e9871f0866 0x334604804f0252 0x12c0de80c90036 0x144208bc111001e) (w 0x1a02094c825066e 0x19ec4278319066e 0xf0c24286c30c92 0x13c03e812903fa))))) (q (q (q (q (w 0x6c0668c0901a2 0x62608b80c9001e 0x1abc18c8bdf0a45 0x121436186bf0cf6) (w 0x13c0c8c1fd0786 0x3c00d80cd1812 0x6240de81170192 0x302406881290222)) (q (w 0x6f40c840d1819a 0x13c0688749022e 0x6c0668c090222 0x392094c0c9001e) (w 0x1d240948735011e 0x45c064804f01a2 0x13c02c877281a3 0x334064801b1812))) (q (q (w 0x3c06887d30e7a 0xf0c21989ba8253 0x4a40de871f0313 0x44408b80d10fa6) (w 0x3c066801b1812 0x66468e8a6081a3 0xad208bc00f01a2 0x20cc35786cd07de)) (q (w 0x1dcc49e88f90c8a 0x6c60281170096 0x1ecc040873d019a 0x3c38f80c9001e) (w 0x3c51a87d4822f 0xf740364129822e 0x13fc1cf842d08ee 0x20cc3ea86cd057a)))) (q (q (q (w 0x6f40258773174a 0x30143d981170252 0x1f4064800f0036 0x1e1a08bc0d1019a) (w 0x53c4fe87350de2 0x19ec18b82cb06f6 0xefc24286c30c92 0x255451485610a62)) (q (w 0x8f42c882890086 0xadc1cf832b0462 0x228c0c94129801e 0xc643d686790e6a) (w 0x6440fc83488323 0x53c2ff856109ba 0x24a41858bbf062a 0x164403681bd0656))) (q (q (w 0xdf426187268323 0xe7c14a8a6113f2 0x13c0368a130322 0x6f4604804b0252) (w 0x1f406680d1022e 0x1e0c007801b0192 0x11dc1cf4191837a 0x4a40368191057a)) (q (w 0x6c0de8c090096 0x34400780cd00fa 0x27dc0e34117822e 0x45c06880cd1a4a) (w 0x3242e240cd8222 0x5b41fc40d1819a 0x2dd42dc85cb077a 0x15642bf8a95087a))))))) (q (q (q (q (q (q (w 0x6fc0a788b1009e 0x8e411d80d10376 0x2aac1bc80e30586 0xe7c06483eb001e) (w 0x1f43ce83a1038a 0x1abc4a640e3819a 0x1e0c54a819f0c8a 0x13c07183bf16ea)) (q (w 0xe840e2814f0376 0x1f4066879d0192 0x1b5460084f881c7 0x2dd459a84dd025e) (w 0x90c2ae8601152a 0x6c161823b01c6 0xa54064800f009e 0xe840dd81c5073e))) (q (q (w 0x53c066807d0f3a 0x346068858b01a2 0x1c7c0818b7500d5 0x257408187d481c7) (w 0x13c3c1800f01c6 0x38e1be8243052a 0x1814088c30717f1 0x3441be837b01c6)) (q (w 0xe7c1d081c50376 0x32403e80cd0f3a 0x1f6007801b1162 0x7ec65482250509) (w 0x191430d86430c32 0x1cb404081ee8193 0x14540a140cd8faa 0x38e2df804281a3)))) (q (q (q (w 0x10a08bc20d03c9 0x16945cd41298b9a 0x50e44b8042825f 0x5b648b84ad06d1) (w 0x15320c8c4ad15cd 0x20a4630881f118a 0x1f20c9c25b06f2 0x2b6402141a789e2)) (q (w 0x71e1c28042837f 0x66c0a883c11a8d 0x10d43fb41cb8116 0x18543a0802703bb) (w 0x1fbc3f980eb01ea 0x18bc3ed41e589e2 0xbe40aa87230fee 0x2eb401181e513aa))) (q (q (w 0x1ddc27887ef0eba 0x15401a87f5009e 0x1d041a8886283cb 0x126424f84a10ff6) (w 0x79627887ef03ca 0x40c17c887f0fe9 0x7be27887ef0f92 0x2e741af8c1f0be5)) (q (w 0x8c0f7872313c2 0x440f7c1970c0e 0x127c25087fb0e82 0x13c43f781e50932) (w 0x21445d641fb8eee 0x1f6c0aa89d5077e 0x1fbc3038c1f0de6 0x1fcc0ee422589e2))))) (q (q (q (q (w 0x55458587da83bb 0x173c1de4237829e 0x1fdc22082cf135a 0x27544d08723175a) (w 0x8940ee8237138e 0x13c43f780230fe6 0x1414216823e83bb 0x16436687f509fe)) (q (w 0x2e943a088330fee 0x7740278011170a 0x7943e4810303f6 0x13c43f7875d0eee) (w 0x15ec52087f483bb 0x443a087f700b2 0x13c43f78777009e 0x1fdc157803a83cb))) (q (q (w 0x79411b89c70e46 0x1ddc0ee875d07fe 0x307c21a85528077 0x7bc0f983510be6) (w 0x1fcc303802307fe 0x1d0400881970766 0x126424f84a10ff6 0x13c43f787770076)) (q (w 0x441b0403b83ba 0x9dc2c48b9500be 0x181c62d85ff0bfa 0xc627880310a1e) (w 0x3202fc2ab1531 0x77630382a70542 0x74c0ea81d10195 0x74e1518c508197)))) (q (q (q (w 0x1c820eac34d06b5 0x79620c8081037a 0x6420f7c8eb0085 0x7d45f7807d0afe) (w 0x6bc2fa81e506aa 0x11dc1d041af8086 0x1c4c254851083cb 0x3c040871f0a46)) (q (w 0xfac2ec81e50376 0x2060d7827b16ea 0x20415e81bd0a75 0x6be22880428103) (w 0x10a0f2c2db0085 0xb8402141f385be 0x7ee2e4804283eb 0x10a112c5bb0085))) (q (q (w 0x16f402142378b72 0x8ee28280428473 0x10a11ec87b0085 0x16dc021423f8b66) (w 0x93e2d88042848b 0x10a139c5a505d9 0x172c02142778b8e 0xa3e22780428517)) (q (w 0x10a14fc4570085 0xb9c02142a185ca 0xac64b68042854b 0x10a15ac5a50a0d) (w 0x265402142c3934e 0xb364c480428593 0x10a167ca250085 0x2b0402142db9482)))))) (q (q (q (q (q (w 0xb862aa804285bf 0x10a172cb070085 0x2dbc02142e7968a 0xc1e58f804285db) (w 0x30b2184c5a517a1 0x23a4021430d8b4a 0xd2620f80428623 0x10a1aacc6f0085)) (q (w 0x2a04021435990e6 0xd7650a804286b7 0x10a1b1ccbf0085 0x2b1c02143699886) (w 0xe0e59e804286ef 0x10a032c0650085 0x32bc0214385941e 0xe361f680428717))) (q (q (w 0x10a1cdcb390085 0x1694557439d947a 0xece68780428743 0x10a1e8c8630085) (w 0x21fc02143d58956 0xf86231804287bb 0x10a1f6c5a51555 0x169423740ef81de)) (q (w 0xfc64d6804287df 0x10a1fec6750085 0x169420e4405894a 0xe1e2d28386881b) (w 0x10a20ec5a50aed 0x5ec021441f8dfa 0x10d64ec804282f7 0x10a21ec68f0085)))) (q (q (q (w 0x262c02144499282 0x9d613a8042889f 0x10a228c5a5165d 0xa24021445793ea) (w 0x4b609680428513 0x10a059c0b30085 0x4f4021445d958a 0x118e2d28a0a827b)) (q (w 0x10a236c5a508d9 0x9e4021427f84fe 0x11be576804284f3 0x4120a5c14b0085) (w 0xedc02141058b4a 0xf161e28042876f 0x10a23cc5db0085 0x8c021406180c2))) (q (q (w 0x11f64c880428047 0x280a041c0830085 0xaec021448f8b4a 0x16e02d80428577) (w 0x10a031c0630085 0x29d4021406780ce 0x65e0cb80428923 0x10a013c0270085)) (q (w 0xc4021403b8076 0x10e2c380428063 0x1f9a040c5a50101 0x76c1be44a38fbe) (w 0x26c12e82be894b 0x68a04dc593000a 0x53c585425d9192 0x12ae03e87c8857f))))) (q (q (q (q (w 0x103c13c898d0871 0xe4213cc17b071a 0x28dc519438d829e 0x103e156827c8723) (w 0x235c0d787bd0fa9 0x35c1cd44398fa2 0x29e17380a7083e 0xb9e278869d02f5)) (q (w 0xb9e17384f10871 0xef220fc58b0fa9 0x1b1c2bc82cf0722 0x10e63e883918476) (w 0xe1413b891d113d 0xf643d944d98af2 0xa5415e82af0f92 0x10b4219801f0e3e))) (q (q (w 0x1f4c26c88d9039e 0x1f2c3c687d50872 0x6c20f87c70fa2 0xe443e942bd85ce) (w 0x107c00d87d10786 0x15401a43d985ce 0x281418580e6883f 0xa8e15482a306ea)) (q (w 0xd9221cc4f311c1 0x26e42414315862a 0x7600e877689cb 0x49645884ad0249) (w 0x12ba1dec8b10779 0x22c443c44af9162 0x26458800889f3 0x12b2282c8b1143d)))) (q (q (q (w 0x22c44c644ad9162 0xb7e45882de8a0f 0x28ea25bc8b1096d 0x22c4284450f9162) (w 0xbb645882ec8a13 0x2522288c8b11661 0x22c459445139162 0x145e4588b648a2b)) (q (w 0x30fa208c8b10821 0x22c4638451b9162 0x14be45889708a47 0xe12298c8b118fd) (w 0x22c41cd43859162 0x14f645886728737 0xed22a1c8b11a31 0x22c41f143b59162))) (q (q (w 0x1c6458807087c7 0x288a129c8b104a5 0x22c449f454b9162 0x9be458826e8a9b) (w 0x26a22a9c8b11135 0x22c400645559162 0x11164588444801b 0x9022aec8b10c39)) (q (w 0x22c424542419162 0x9fe458827e8917 0x39a030c8b100c1 0x22c43ab40e79162) (w 0x77645881dc8adf 0x16a13ec8b104f9 0x22c4033405b9162 0x646458819080cf)))))))) (q (q (q (q (q (q (q (w 0x103a13cc8b104f1 0x22c4053440f9162 0xe464588390814f 0xa8a26cc8b109b1) (w 0x3dc20d42a39162 0x1b6441a89c88837 0xf7c09a45738206 0x24c21efc4090266)) (q (w 0x294c3c145778b82 0x161e24f84fb0af7 0x7c41a285230275 0x56e2b0815a8b13) (w 0xabc4e484550fb9 0x1fc36187250c92 0x40c3dd863b00f2 0x1ff22cdc3ab074e))) (q (q (w 0x33ac3af859b09e2 0x329441f87428b37 0x166c3dc8011011e 0x9f22cdc3a9074e) (w 0xccc1cc859d852a 0x166e2cd8a168b4b 0x166e2cd81c30ef1 0xa5415683990fd9)) (q (w 0x179c21685390b46 0x1a5c36686fb09fe 0x127c24086c30d76 0x14622d1c3ab074e) (w 0x1abc371842515a6 0xe9c1c784258d7e 0x10922d7c3ad0752 0xeb61d683a9074e)))) (q (q (q (w 0x2002212c2b5144d 0xe9c074459b8b36 0x164c55340e98756 0xd042ae85568b63) (w 0x96c1ee839d1772 0x29921a0c23b0b2a 0x274c40045b387fe 0x16de27987628b6b)) (q (w 0x20020e1c1c31001 0x15f407c45b9942e 0x15d43748c5a81f3 0xaa44df457581f2) (w 0x1f2c07c857507c6 0xb1207cc6070b36 0x1ee4008874301ea 0x29ea162c3a9074e))) (q (q (w 0x10c24c87ff075a 0x166c3e583ab05c2 0x10e40085b50ffa 0x1a2a170c23b1129) (w 0xd44233863f054a 0xe3c25080eb0e86 0x1ffc20083ad0902 0xe9c02182e101f2)) (q (w 0x1f2c2dc82c50756 0x70c3bc88010b36 0x168a021c5b50ffa 0xeb43ff40f98b1e) (w 0x200407c832b00b6 0x1f2c2da87fd01d2 0x32943dc405b8b36 0x3a435f86af00b6))))) (q (q (q (q (w 0x16d43fe83a9074e 0x201202dc1c30ef2 0x16ba021c05b0086 0x16e40087ff09e2) (w 0x1f7412d83010aa5 0x10c2cd87cb0bea 0x10c15a805b01d6 0x13c416287fc80b7)) (q (w 0x16c074c1c30ef2 0x1974386405b8b72 0x84412d886d00f2 0x70c3bc83a9074e) (w 0x10c2fa87dd00b6 0x2002021c59b0f96 0x16c02180e90e1e 0x18b40b981d88087))) (q (q (w 0x14a02dc20f091a 0x2c4c3fb40538c26 0x3a63fa81890e46 0x3b602180ed01e1) (w 0x180a078c26f0b41 0x2207cc47309da 0x9643f341c38492 0xc9c1dd837c841f)) (q (w 0xa54421832b0646 0x96c436828d00f2 0x164c108827b006a 0xb162fa820e806b) (w 0x10b438542e1944e 0x146c14885a100f2 0x1bc03f870c8523 0xa4403482af0786)))) (q (q (q (w 0x22642bc83fb0b62 0xb8405c852b058a 0x150a148c593056a 0x1241de8233027e) (w 0x50438789db0b62 0x4fe10881d30af2 0x18020a0c291058a 0xa140fc89db0466)) (q (w 0x74c14a834a83a7 0x191430d87e70af2 0x17d40cc8419033e 0x5062c88141009e) (w 0x76a148c33110e1 0xb1612f82550a46 0x30c229811b0a2d 0x13ec2d486708187))) (q (q (w 0xcdc07982e1959e 0xd2e0b88af28647 0x47c04ac0950365 0x285c3f341b382e2) (w 0x1e427885f511c2 0x135c5888176871f 0xe9e262852e82ef 0x16c42fa8419009d)) (q (w 0x1a8a1d5c38f0753 0x12541e583ad811e 0x17ec1f784ad0a0a 0x15a42ad82d9143a) (w 0x306430483a7009e 0xffc1d5838f09e2 0xadc040806c85b3 0x2dd405b80b50392)))))) (q (q (q (q (q (w 0xad2036c07700f2 0x21b45a588090426 0x213405140818b26 0x112c28940a389f2) (w 0xc3403640b5877a 0xf2c01f83f9095a 0x2dd44408b5f04c2 0x13c1c782e9016a)) (q (w 0x197c03c894b0102 0xeb427883ab05b2 0xb644a58081009e 0x1e4278838f0756) (w 0x2060b884a480db 0x137405ac4a90645 0x13541f287750306 0x35408d81190216))) (q (q (w 0x2e42a0879308a6 0xe0205bc4f10bea 0x5cc4a580d70ad2 0x46c04086a28237) (w 0x2a9c2c9804f011e 0x20603684f1016e 0x100c027858b0a75 0x2de0368081023e)) (q (w 0x46e2bf83ff0741 0x2c205bc0b7154d 0x10c0a8861305a6 0x10c6a380b48393) (w 0x2141de83d70392 0x60c3ad81b11326 0x4145c683e50eea 0x2e42a087910fc2)))) (q (q (q (w 0x48c08f8113016e 0x17d403680810026 0x534170406d89e2 0x60c26e83e5066e) (w 0x43c2db887d01d6 0x15041d4816f071e 0x1b403c85f50172 0xe82036c06d199a)) (q (w 0x16040f388f709a2 0x9540ba84f108c6 0x2de0f585268103 0xc6c654804d018d) (w 0x192433d89fd15a2 0x181c5ee40c78086 0x3ac193804a829b 0x82c4c785348393))) (q (q (w 0x79e2a38607069e 0x8ec144892f0449 0xc5c18c82cb03f2 0x182105c619108e) (w 0x8ec278847d139a 0x21c30540618b22 0x70a043c043011a 0x4a41f8408d8b12)) (q (w 0x181c19f80b68387 0x75c10f87a2816f 0x2f7c38b41d183a2 0x445ba84e3026e) (w 0x13c403484f3009e 0x15e41c88622826f 0x2eec06841d78c0e 0x76414f823701c6))))) (q (q (q (q (w 0x8ec140848d0aae 0x127c4e240d18c0e 0x99a109c825122a 0x1aac32486cd15ba) (w 0x2de4109421f8d66 0x5540e789d48427 0x1c6438a849f0786 0x1fc06c872b0e42)) (q (w 0x87c112c0430426 0x2a5427984f100d2 0xa260e7818884cf 0x1e1c3b68717093e) (w 0x13c403482670f02 0x99e0218a9509e6 0x99c11d83cf01a1 0x1cb2068c01109e2))) (q (q (w 0xe1c20e8b7d138e 0x34606884f309e2 0xfec2a0857905b5 0x10cc10f82130e16) (w 0x1dac39880d902aa 0x13c403487eb0f0e 0x1ca10fc0d109e6 0xade1df83d90422)) (q (w 0x10a415b813f07c9 0x1b543248ad10426 0x127c27f86cd0d56 0x1bc1c882248427) (w 0x1b34355821300fe 0x1e02109c49f09fe 0x1db438b8c1d0512 0x10c24f8213070e)))) (q (q (q (w 0x4427986070427 0x13c4034821f01a2 0x181c0378390844b 0x15e459985428513) (w 0x3ac136806f004e 0xf0c4eb89d50e3e 0x1c5c0aa82890e56 0x89461a84330e42)) (q (w 0x13c4034821f093e 0x9e068801109e6 0x9a068ca530351 0x27944ac40278172) (w 0x24f40c38c9e843f 0x84c09b407f80fe 0x10cc2fa83cd04ce 0x87c03f87750f0e))) (q (q (w 0x1b5436686490d56 0x2e427980690c0e 0x30245e584f1004e 0x1fe01384f10172) (w 0x1cc41638659145d 0x2e442b843100d2 0x137426f869f0dd6 0x211c45f86cd09f6)) (q (w 0x20cc54a8431085e 0x3d417788570c86 0x1c5c394871502aa 0x1fc05787130e42) (w 0x13c403484f3004e 0x71402f407f8086 0x2ad411a813a80bf 0xafc4fe40af869e))))))) (q (q (q (q (q (q (w 0x160426483a0826f 0x16240048a9b04aa 0x13740d442138492 0x8962b18602843f) (w 0xcf42518b7d075d 0x1e0c05c8829078a 0x127407584350fee 0x4543a5800f0242)) (q (w 0x4866668178822b 0x25ba08ac49d022a 0x9641668981035e 0x45454e84f10542) (w 0x11cc2af8602846b 0x144c1ff83bd05ca 0x101c23e899b0466 0x8d608a84f1046a))) (q (q (w 0x144c1df89850f05 0x266c24b84390a2a 0x6cc0c64249967e 0x2c1454a8077031b) (w 0xfd411282c11632 0x9841f789730932 0xef412088810f6a 0x45400783fb07fe)) (q (w 0x4841e9825900da 0x8d40bc82d709e2 0x135c1098c72844b 0x112c09083d3044a) (w 0x4540bc806d0492 0x25a2112c23509e2 0xb0403b8265031a 0x78c1fa89730daa)))) (q (q (q (w 0x22043da82610962 0x1374275823309ce 0x964027800f0fee 0x63454e8224831b) (w 0xf4c0368115064e 0x8d40bc84f10242 0xb14040837c831b 0x634104831d0a12)) (q (w 0x48417183d305ae 0x28a040c23502f2 0x1cb4121811b0482 0x1e0c4458663050e) (w 0xbc22584950872 0x1fdc014896f006e 0x13c4090806d001e 0x7e451f8259009e))) (q (q (w 0x204192832b0652 0xa608a823502f2 0xa40ec81730185 0x48412c80810652) (w 0x13c408a823502f2 0xde07982908053 0x20614b82ff0451 0x144a051c3b91395)) (q (w 0x5cc0bc40c387fe 0x1c13d8980822b 0x1cb208dc0db01aa 0x61c03c89e110c2) (w 0x157436c868d1066 0xca4195830b0462 0x3c3fb8593064a 0x48408d804e8243))))) (q (q (q (q (w 0x36c06a814f0472 0x5cc3f3878301ba 0x5e40b0816b0ece 0x3540e340db82e6) (w 0x214045805281bb 0x27f432188bf0772 0x2ec06e880d0206 0x5ac3c1814f0f4e)) (q (w 0x10c08a80db0faa 0x2ee08182c680a7 0x20a405d81c71019 0x67c32188bf0172) (w 0x5cc06a814f00a6 0x1f54410816b0f06 0x5e423c811501b6 0xcdc567405382e6))) (q (q (w 0x137424c84b11052 0x20a441e8ace8177 0x1d2c414833709ba 0x35c11c85c10286) (w 0x14c26a839b0216 0x14c35a40d5853e 0x216c0d440db853e 0x137406d87671392)) (q (w 0x1f9c14f805309aa 0x20343c181031052 0x41c3a540db81aa 0xee45c180cf00f2) (w 0xa7c26d83fb14c2 0x1aac06a880d00a6 0x13740d486cd0d76 0x203414f805309aa)))) (q (q (q (w 0x1f5406a80db1052 0x8ec0b240d58172 0xa9420280070286 0xdea06ac29f01aa) (w 0x2c00380d5047a 0x14c18340d580a6 0x1fc61582d081b7 0x1d2c00889bd1776)) (q (w 0x20a41958469066e 0x8fc3ea82010faa 0x1e0c40682cb054a 0x2e4286882909e6) (w 0x4a42e080d509e2 0x1e84234410781b6 0x17943b3804f0e96 0x1bec4e488ef0d0e))) (q (q (w 0x1afc35d86490dc6 0xc3c08182c70d86 0x1d2a085c5011052 0x2c195833d042e) (w 0x180208ac00f0fee 0x45417a84dd14aa 0x8ec410810b0faa 0x14c2e0810701c6)) (q (w 0x13cc3c1880d053e 0x2e428688290fce 0x41e06a84f101b6 0x1b8c51085dd0a31) (w 0xb1c36186bf0cf6 0xee43ea81030216 0xb2c15285011042 0x41c11c823707e2)))))) (q (q (q (q (q (w 0x1f9c05c88290a1a 0x13cc406878301b6 0x35614f80d509e2 0x69c4de852900fd) (w 0x11a419b874b0022 0x36e414830f0656 0x1bec5bd85a70bc9 0x288433c88b30d82)) (q (w 0x354414850d01b6 0x203427987830596 0x108c10240db89e2 0x1e0c3a5888d019e) (w 0x41e45186c10c8e 0x1e4027845502f1 0xe645c08ba5052a 0x19e4323810301aa))) (q (q (w 0x1e0c51088b30d1a 0x42e278880d09e6 0x4402f893d0e59 0x191c08587f7020e) (w 0x1e0c0818a210cf2 0x17e278880d09e6 0x14c26d85690c11 0xe7c3fb410781be)) (q (w 0x1ac195879f052a 0x14ec025805f0e96 0x13cc06d80110f06 0x1c00586830faa) (w 0x13c1be82430596 0x14c1be810700a6 0x13c428b8b4080bf 0x37c003800b1676)))) (q (q (q (w 0x2c585805e8017 0x5e4029837b00a6 0x7f420d400b81aa 0x178c41a8ad080a7) (w 0x356021861080bf 0x1a7a06dc0430cad 0x10c36841078086 0x4560218afa8217)) (q (w 0x54208dc04305f5 0x10c67141218086 0x586021822682a3 0x820b5c043039d) (w 0x10c0c240218086 0x61e021822c830b 0x72a001c0430005 0x10c1ef418d8086))) (q (q (w 0x69e00586ca8087 0x1a84032c06506f9 0x105c0c741c7834e 0x1cb40e2859902f6) (w 0x126415d84af138e 0x6bc24b802b0692 0xa2c25e402b89e2 0x13ec26e82df0bfe)) (q (w 0xd2424c81af09e2 0x2afc41986cd038e 0x3c3ea802b0e96 0x15dc414402b838e) (w 0x13ec26e82df0bfe 0x190c41988470d9a 0x3ac089819d0e96 0x1f541a484990056))))) (q (q (q (q (w 0xae0a781c7001e 0xae01581710f05 0x170436a8a190471 0x20a419b80bb09f6) (w 0x137420881250e96 0x12640758113023e 0x136c1cd84d51346 0x1c01581af0692)) (q (w 0x13c400787d5038e 0x2234026819c8057 0x1a5c324863702c2 0x1d2c27d89330daa) (w 0x44c26e81250faa 0x13544d180eb0246 0x13c43d388150736 0xd2424c800b035e))) (q (q (w 0x60427d404d8332 0x20cc31986cd0266 0x3cc3c78abf0c86 0x48c19440bb8662) (w 0x30c25741138542 0x1d9c05d874b04c2 0x1fdc026814f02ce 0x1f541a484990056)) (q (w 0x13c40d7896f0226 0xac1a587828057 0x1b2a015c4f10576 0x2c01586a100ca) (w 0x1361b380688057 0x24aa032c4f108f9 0x142c0c340bb801e 0x3be27880ee8187)))) (q (q (q (w 0xa0202cc4a100b1 0x13c404141138b2a 0x4962c982fc8107 0x13520c0c4d903ad) (w 0xcdc0214187835e 0x63e21689d08087 0xa841aa813d0649 0x71608182f8827b)) (q (w 0x71e19985ab0bc9 0x13ea0e5c4031691 0x1aec4518483185e 0xa0e7c68d0d2a) (w 0x4d405e84850032 0x19e431a86470d82 0xe0a001c0f31442 0x316c2b640198476))) (q (q (w 0xf0c25088f8817b 0x76624f89c283af 0x78e3a583b900e9 0x8e2100c42d1389) (w 0xef2104c30b0606 0x12bc03242178792 0x89e1d28c98844b 0x8a6278899b0779)) (q (w 0x257a116c2af009d 0x46424942318efa 0x228c102423588a6 0x9541d04237885a) (w 0x9dc2fc84c10172 0x8fe54d84f11812 0x23940a689f30779 0x1d1c55b80a8829b))))))))) (q (q (q (q (q (q (q (q (w 0x302424c85d3047e 0x1524054423f89e2 0x8fc2ff85ed0466 0x2a624c84f11812) (w 0x8fe1a2824d06b1 0xc449484c706ed 0xc605985fd047e 0x7ec26689290be1)) (q (w 0x5f400d423f86ee 0x33e4123417d89e2 0x91e0ba82528483 0x91c450821314fd) (w 0x5f433583db05c6 0x128400d8069015e 0x12642788c090152 0xf4413b803082fb))) (q (q (w 0x6c03480af0766 0x302405484a109e2 0x2a60be84f10932 0x5f612d843b1369) (w 0x1924109cba5009d 0x130c27d86d51616 0xafc027424789ba 0x1ec45d2819d0493)) (q (w 0x13c43bd8069048e 0xdf2126c33d09e6 0x170469c85fd02b6 0x13742618acf1252) (w 0x339c406415b867a 0x56c565853d045e 0x93407580690a62 0x13c4408800f0fde)))) (q (q (q (w 0xad4537880c82b7 0x13c4303830d02b6 0x13c3248bb482b7 0x130c4cb8b0b0daa) (w 0x94e279878709ba 0x269212ccce10c01 0x962124cbb50492 0x94e2fa87eb04a6)) (q (w 0x2164204817f01b5 0x110c2d3815f159e 0x1f841e08141002a 0x36e19e85f5070e) (w 0x12142d3842310b1 0x1a6c42481630342 0x1b320a0c33d048e 0x58e4cb82f50356))) (q (q (w 0x13cc05481410af6 0x94c06d8141867a 0x13cc27880a9083e 0x9241e188c281b7) (w 0x6ae3c387eb104a 0xb1c0b184dd1091 0x2a4175852b0a42 0x5040d542538bea)) (q (w 0x96605484f30bea 0x1540278a270fed 0xad40d5825304b2 0x3c27980a901b6) (w 0x9f43c140db8bea 0x15e421f812e84a7 0x36c07a8c9f0f06 0x2a4278815b0bea))))) (q (q (q (q (w 0x88418b40db89e6 0x190c3b28619117e 0x1fac3ec824900fa 0x17d4025801b0f0e) (w 0x2c40c689ae82b7 0x1bc405a83370006 0xf941c387910fc2 0x50400e40038bea)) (q (w 0x12c0ad800300fa 0x13c405480db0036 0x18dc0b0400389e6 0x1b540ac86970c92) (w 0x1dba00ec20510ae 0x8dc34a40b1885a 0x181c2bc85a50ede 0x36e27884aa816b))) (q (q (w 0x15742c0825703dd 0x13c41ea806301de 0x5ac4dd40ef800a 0x170422083628283) (w 0x1b0c38289cf12ea 0x56e19e82a1108a 0x181c0b0c3911051 0x20a41578180831b)) (q (w 0x1e406c804f17c6 0x63441281d700b2 0x204427987870c0e 0x8020c0c00309e2) (w 0x3b43b7808502a6 0x1d842fb824d0af2 0x1340348607147e 0x13cc278877b0f36)))) (q (q (q (w 0xa84054880d067a 0x3c3f7800300d2 0x292026c18109e2 0x26940d0836d02fe) (w 0x2b3c382845f0c92 0xfc42e085e502be 0x3d419e80150882 0x13c420f8c1d002b)) (q (w 0x13ac4a240858152 0x9bc42c807f0b82 0x15e4167876f085a 0x13ac42440a58c0e) (w 0xee40518b7d090a 0x28e07a833d09e6 0xcf405284f3010a 0x2a40018181009a))) (q (q (w 0x2a419e80a50f06 0x3b600184f30302 0xbe423783e90ab9 0x2a6c07a88f901d2) (w 0x8c3fa804f09d6 0x15401d8777175a 0x2a4278860701da 0x134042800f061e)) (q (w 0x8e00184f30302 0x13cc0ad83b10f05 0x331402740858542 0x8c04280550076) (w 0x604279800f0006 0xdc445c4023809a 0x190c1df89fd019e 0x181c11d820b0efe)))))) (q (q (q (q (q (w 0x1bea026c33701ee 0x183202ac7050dfe 0x5c02140858476 0x1b3409a831909f6) (w 0x1aec0ac86370cf6 0x33c4eb8aad0d86 0x10e3038084802f 0x9ac00a80a50145)) (q (w 0x13c400d80030152 0x2160118d1d0fb2 0x3a630383910fa9 0x1c7c2168cc10fa9) (w 0x3b61e18189155a 0x1f2407680e90fa5 0x12c68e8003010a 0x8c278801b09e6))) (q (q (w 0xed441440858152 0x10cc275846f0e62 0x15cc00e876b085a 0x20743d787eb0f0e) (w 0x54051401d89e6 0x1e0c05480b509e2 0x2a4135801d016a 0x13cc025801b0006)) (q (w 0x56042802309e2 0x1cc42168cc11051 0x20941e18189155a 0x13cc3fd8787031a) (w 0x10c05f818a803b 0x1f92021c337009a 0x5a026c0bf058e 0x2fe419b83b90f4e)))) (q (q (q (w 0x15434389030b82 0x5e19b8043009a 0x10b43c18cc10e2d 0x1ddc3c089bb0312) (w 0x13cc00b8c1d00ae 0x6c0548015003a 0xc27884f30096 0x92200ac0850046)) (q (w 0x6c05482470d36 0x1f6427884f30096 0x8c00a80db1a3a 0x760ee8454802f) (w 0x10e303804302c1 0x6ac05f80b503c5 0xc054826b0086 0x13c4279804b0036))) (q (q (w 0x5c00a83670046 0xc0548042809b 0x13c4279804b0036 0x33a021c0170046) (w 0xd9c03e80bf175a 0x2a402680430356 0x13cc025801b0006 0x541b3802309e2)) (q (w 0x2fc0674043802e 0x10c3c38c1d00ae 0x13c4279801b0006 0x5c00a83670046) (w 0x5609b82128007 0x5e63e81cb1675 0x9f42bc829503a5 0x23c322874b0c36))))) (q (q (q (q (w 0x258400b804f174a 0x60c39a84f10a62 0x10b421f83b4802f 0x1d2c4dd87130af2) (w 0x2a43a483c30312 0xc0c184f10e8a 0x96c31081448047 0xc34278813f0422)) (q (w 0x15e428e82328087 0x32ec3a587b10e26 0xcac021804f174a 0x60c1868023002e) (w 0xc39a874f0152 0x22fc0e38482802f 0x190c011c8470c32 0x1cf2026c183002a))) (q (q (w 0x1d14054804d002e 0xc39a874f09e2 0x2e94116801e802f 0x1c4c21686490e96) (w 0xb1c0c489bb0d86 0xe443a5404d8786 0x5c026874900ab 0x1d143a780a90c0e)) (q (w 0xc3a0873509e2 0xf4c23f85ea802f 0x148c21b82e3056a 0x181c0e483250a62) (w 0x216278804b01d6 0x9f423b822f06c9 0x13c402580eb0e96 0x5c0c1830d010a)))) (q (q (q (w 0x85433640858006 0xed43a540a381de 0x5ac21684330e26 0x79415280a30e92) (w 0x2a419581c9064a 0xc3a787450e6e 0x13c400b804b01d6 0x219c18a40a3810a)) (q (w 0x15e405282a1027a 0xc3a0874f0152 0x13c400b804b01d6 0xc3a580a3010a) (w 0x60c02a401789e6 0x1cd4025804d0e92 0x1d3c054860709e6 0x5c03e800f0e8a))) (q (q (w 0x1c2001c00309e2 0x79c03482411a0a 0xc40684f10036 0x2bc487401789e2) (w 0x4ec1748a270a0e 0xc1208089011a 0xad427880690036 0x5e2788017101a)) (q (w 0x150a026c0b90005 0x2a8c168405597de 0x2a8c073899709ba 0x45a042c99709ba) (w 0x151c35285350016 0x10b42328607010a 0x92441986cd040a 0x15e444140858006))))))) (q (q (q (q (q (q (w 0x2141e18b830d6e 0x108c2108aa314ce 0x11041df84dd085a 0x120c2428997040a) (w 0x20cc45f86af0d9a 0x2a412486430c8a 0x216001846501ea 0x174c261892908e1)) (q (w 0x22600184f11546 0x5e00b80850099 0xc0a184cd08b9 0x13c400d80690542) (w 0x24a42f74017802e 0xddc23584cd0976 0xc27881fb047e 0x5c04280b88147))) (q (q (w 0x80c27440178006 0x22402640858276 0x13423288ca8113 0x5e00b84f30006) (w 0xecc23880310171 0x7ac00184f104ee 0x1d1c2e8859e8063 0x119403888930af2)) (q (w 0x14fc00b84f10172 0x5c044874b0006 0x141c55b8054809b 0x1d2c00186c70af2) (w 0x13415a80b908ca 0x2e202ac0170006 0x1be2038c0030146 0x7e427b80eb011e)))) (q (q (q (w 0xd6c39c8653009e 0x10d41508085011a 0xc3a3834f0172 0x5c03884f30e6a) (w 0x52018c0550062 0x121405c86c30c92 0xf0c018873d0096 0x13cc39a804d0e92)) (q (w 0x13c43a280030152 0x277c6114003802e 0xd40218553029e 0x13cc00d877b002b) (w 0x13c420e830d04b6 0x5200bc0030022 0xc34001801104b6 0x5c24f8192802b))) (q (q (w 0xc00884f1083a 0x1a400a877a802f 0x5627984f10036 0xc008813f041d) (w 0x16943f340318bea 0x150417580230d22 0x11a2011c5f507ca 0x1b3443281a914a6)) (q (w 0x19740ce40358d1a 0x88c0d4404384b6 0x10c41986cd006a 0x2b6a011c0230326) (w 0x13c40248579143a 0x344a01ac3e504b6 0xd43ea40498876 0xc40118103061a))))) (q (q (q (q (w 0x5400b80030022 0x13cc09f8782802f 0x1a5445185868047 0xe1c01182f310ca) (w 0x5400b87870eee 0x5627980030022 0x14fc151852d00a1 0x1b1200bc4f10c0e)) (q (w 0xa8c1ba801705ee 0x334200bc00315c2 0x5f40068c5b0aba 0x119447284b715c2) (w 0x13c430380150172 0x1392006c0030022 0x122a00ac857071a 0xc27880690726))) (q (q (w 0x331c1a687e28047 0x8c00d40318006 0x80c018402389e2 0x27c43640318fc6) (w 0x96c02d848b1176 0xc30381310062 0x7143904031891a 0x2c2a01ac7e50f8e)) (q (w 0xd4026c809099e 0x8c0cc8031056a 0x445dd82b5091a 0x342fa82b50006) (w 0x7c1fd818e8063 0x1fac22683c31132 0x2ccc01186070fca 0x4415a84f1091a)))) (q (q (q (w 0xabc51385f50006 0xc008800d056a 0x1343f340238062 0x8c15a80030022) (w 0x18a2011c5f5001a 0x2e2018c71f01a6 0xc0088023084a 0x29143654035801a)) (q (w 0x136303800b05a2 0x1422028c0b90045 0x12dc2058977029a 0x104c26784c11546) (w 0x14412d83011012 0x443038023006a 0x8e00682b50006 0x289c01184f3070d))) (q (q (w 0x3415a80030022 0x342798782801b 0xaac223400d8046 0x340018023804e) (w 0x242ae8ba8806b 0x89a028c4f10c0e 0xd45b385250382 0x1f40018011001a)) (q (w 0xa006c4f1001a 0x2cc2ff403583aa 0x3c202ac00d0252 0x1c6303805b855e) (w 0x76c08982af191d 0x1234265829f07c2 0x44006823b0386 0x2e400180270006)))))) (q (q (q (q (q (w 0x8ec5dd8050810b 0x2260018011001a 0x18a038c2cf00e1 0x3427882070a6e) (w 0x9c04480030022 0x11ba013c0850006 0x9c006808589d6 0x14cc0a240278112)) (q (w 0x81c00684f10476 0x9c044c0030022 0xd7c2a38368813f 0xc0068027013e) (w 0x4a45bb8238804f 0x38a04fc00d03ca 0x316c28480bd0996 0x15c2051c00d0c0e))) (q (q (w 0x28c128858114d6 0xc0088607013e 0x1b7c0ed828c813f 0xc0088607054e) (w 0x209417c8730814b 0x1e0c00a849f0153 0x1fc2758015952a 0x3ac084847f014a)) (q (w 0x9b44f380350406 0x13cc0018011013e 0xd601384f100d2 0xc00882a904f9) (w 0x13ac2378a9b0146 0xaf204fc00d00fe 0x3840ca40a58206 0x54267847f00ba)))) (q (q (q (w 0x1a40068003014a 0x13cc01a802709e2 0x127c4a1405d80fe 0xe0a057c78705e6) (w 0x5400384cb0626 0x1a405780a500ba 0x13cc01a802709e2 0x13ac2378a9b0146)) (q (w 0x27c54a800d00fe 0x342bc8070802b 0x8e202ec0030022 0x4940ef829f03ea) (w 0x340f8812900aa 0x42038c0030022 0x1c203fc003016e 0x1c603f80a3043a))) (q (q (w 0x10424c84a310a5 0x24d414982950066 0x8e424883050ac2 0x137425f82330412) (w 0x28c02a81290c0e 0x44038809700fe 0x174279803b0006 0x9c0068035002a)) (q (w 0x28c006846e8077 0x9c01a803b00fe 0x1fc00680a3010a 0x13201dc027006a) (w 0x5415386df00ba 0xec0f680030022 0x56013803500fe 0x12e425b857f0709))))) (q (q (q (q (w 0x3400183d1006b 0x5400183510077 0xd7c1ab80a28083 0xee001807f0076) (w 0x5601380150082 0x76c16184cd089d 0x1172013c00d03be 0x2e7c013804182e6)) (q (w 0x4400682a10cfe 0x115c02840278006 0x3411d80890602 0x10cc0ec893c809b) (w 0x7404b867680a3 0x25c049823c80ab 0x5200ec00d003a 0x19c00b404d809a))) (q (q (w 0x4400684f10682 0x5402680270006 0xb1c4608042802f 0x9c00d80030022) (w 0x1b3456e404389e2 0xc438f86ab0866 0x4412d80488063 0x5cc0df40498006)) (q (w 0x3412d804900aa 0x1f4c01880030022 0x9c278801b0fb2 0x1caa006c017002a) (w 0x6c05480510086 0xde2018c4f1004e 0x96c0248031003a 0x40c00b80030022)))) (q (q (q (w 0x54013801b001a 0x224c3c1400d89e2 0x179c56e8539085a 0x1a4434a88471146) (w 0x13cc001801110ca 0x13c4013801b093e 0x343bb878705e6 0x3600a802709e6)) (q (w 0x5400b80270075 0x11d4568400d801a 0xc0118010802b 0xe940514017801a) (w 0x445b385250382 0x1f400b800d0006 0x1c3c001c4f1001a 0x460018a16801b))) (q (q (w 0x293a00bc00314c1 0x762bc851d0466 0x1822011c5910721 0x11e400c40278006) (w 0xc11d82c9051e 0xc60d487ea8033 0x2f0201dc1a91051 0x3fc0d040438006)) (q (w 0x1361cd80688093 0x103402ac0031831 0x1f9c00b805d856a 0x1c62868a7c80cf) (w 0x337a033c5f500cd 0x1694173407f8006 0xc0918458810b 0x14543de87e68113)))))))) (q (q (q (q (q (q (w 0x24e001814f035e 0x1e443ad81210bed 0x25e00184590026 0xfec53d88cd1949) (w 0x13ac35a84d70882 0xf0c0a7849f012e 0x13c3f2809300d2 0x19c3f5800300fe)) (q (w 0x169204bc7e7002e 0xc081849f039e 0x1f9c3e380690fd6 0x53c0338093012e) (w 0x17ec1278c468127 0x162c27586b518aa 0x25e001876b19c2 0x73a04fc0890735))) (q (q (w 0x53c1cb883b0336 0x1efc17640a38006 0x28c14a80031326 0x11641db809f00d2) (w 0x13c1b9836d029e 0x1fc04b800300fe 0x7fa04bc155029e 0xe54653851f0676)) (q (w 0x7dc34b86af0dc6 0x1b7432a86c30d7e 0xee408a80d514f6 0x55c0ac87a71042) (w 0x1ad426b844107f6 0x4c034876709d6 0x53c22c809f076e 0x20a4001830f02aa)))) (q (q (q (w 0x19c00b809706da 0x40c02640978126 0x1d6445b804d81d6 0x178c3ea409f8532) (w 0x127c09c86c30d2e 0x61c22080691052 0x27c27586b519d6 0x5541b8836d012e)) (q (w 0x5c0cc814f0126 0x13a049c00300ce 0xabc13e409780aa 0x28e4c183ae813f) (w 0xc2bc87bd0a95 0x2a421684448153 0x8a2057c0030f7a 0x9a41ff855f01f2))) (q (q (w 0x266c06e82330a26 0x29c1cd806580ca 0x1552059c003035e 0x266c24b8233077e) (w 0x1fc027808f0112 0x1f9c00181af0fd6 0x15c414a87a48113 0x10b42bc858b003e)) (q (w 0x19141fd86af129a 0x13c047819f0e1a 0x22403483c300fe 0xe5a00fc7e70fca) (w 0x1a342ce858306d6 0x1fc027819f1066 0x7c03f804f011e 0x7e00b80670126))))) (q (q (q (q (w 0x2e0c1fd807109a5 0x1a4414821f0772 0x1abc32188bf0052 0x67c41986cd0c8a) (w 0xc35340718006 0x24c00b801f00e2 0x6a437b8a7a803f 0x1c60018459076e)) (q (w 0x1daa044c1af015d 0x7a426e84eb030a 0x24c0cf808900d2 0x20943d7881d00ce) (w 0x7c3ec87eb002e 0x16c02740af8006 0xb3c057808f01b2 0x16e03385790b16))) (q (q (w 0x169405282c70fa5 0x2140348643117e 0x5c03388330d1a 0x6bc04180a8810b) (w 0x294034809f0107 0x23c0278067002e 0x16c042819d033e 0x9e202dc01f0126)) (q (w 0x6bc4cd80a90466 0x29403440858006 0x1f9a042c0eb010a 0xccc05980eb0146) (w 0x28e17381991052 0x2082057c05b1051 0x190c45f80af058e 0x28c03480a5033a)))) (q (q (q (w 0x19c00f8093002e 0xfec038401f80b6 0x22fc35786cd0856 0x16e32186451066) (w 0x1f6c0aa8ceb0eb9 0x1a45d6805a8127 0x13c0478089033e 0x5c3fa87fb00fe)) (q (w 0x16e033801f0126 0x22fc1638aa700d1 0x16c042819d0c86 0x1fd43fd858b0126) (w 0x1fdc00f8067002e 0x22c024401f803e 0x16e03f804e8093 0x9f2033c0b9003d))) (q (q (w 0x1fe64d845b04e2 0x6bc13b82df12d5 0x273449c40858006 0x112c10b40898af2) (w 0xba42578493092a 0x3cc03485f50e7e 0x22e00180eb0206 0x1f9c219801d00dd)) (q (w 0x42c2c28176803b 0x137427084df07f6 0x129c00e84fd084e 0x191441986af0d9a) (w 0x10c0278ba50832 0x1f843f581050eb6 0xc0cc808b0bea 0x40c0308068803b)))))) (q (q (q (q (w 0xc6a030c01d01d6 0x16ca037c28706de 0x29cc5d483bd000a 0x64053806f03f2) (w 0x13c00785910476 0x3c11d80a6800b 0x16343cc811a8033 0x1c8421687e708be)) (q (w 0x14456e84830812 0x64034864b0062 0x1b3400287eb094e 0x211c30c88bf0c36) (w 0x23c32186451066 0x74021804f174a 0xf94002c0b900c2 0x8c3ea4019801e))) (q (q (w 0x1600780050032 0x9740d1836f0db5 0x53c0264019811e 0x23c4848820803b) (w 0x17d41b9801d06e2 0x29c0d78064803b 0x140cc800f009a 0xc081806901d6)) (q (w 0x21a400c40238bea 0x3c00e8023009e 0x1f540028055009e 0x762078019801e) (w 0x316a011c14f0735 0x9f415c82b30922 0x742fa857900fe 0x763f380198032)))) (q (q (w 0xab40448c2b0c45 0x2e415a8579081a 0xc7c11240318b16 0x191430d82870486) (w 0x13c0fe8419033e 0x1cfc018802319be 0x3ac08180f300d2 0x1f1c00287e50332)) (w 0xc00c801d001e 0x47 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,223),(2,127006546542623),(4,98967590600839),(5,1966227),(6,1974503),(7,1581239),(8,241),(10,3209985700643714883598),(11,231),(12,106115354812447),(13,14362787926),(14,131954348867615),(15,136352328269855),(16,130869909614858717284810783),(17,106115354583063),(19,238),(20,16107888823),(21,131955825270898),(26,136903761535090),(27,2398324453402820730905),(29,1585403424383139927),(32,102816619323506),(36,157233854013447),(37,963870386419859479),(39,1425454),(41,93696215596118192817561625),(43,1035914781552861214),(44,463918593529339929),(45,1974318),(46,1117025214175592563),(47,36573216069578322816000014),(49,1040449172807925874),(51,12886425631),(52,14362820694),(53,1771099123350428106766),(54,14429347855),(56,58492968968134222967230986519061520471),(57,127006881923186),(58,12618117929805699014681),(61,136904365752434),(62,14362878139),(63,132506319274158),(64,2373301921865760393546729519439906),(65,9150670554528400670834),(66,136904634458226),(67,1751926095852224527),(70,1121499123834781831),(74,8191070525740255682695),(75,46),(77,1035927981598695563),(79,16174669969),(83,1017931725769457778),(84,9150670554528401211600),(88,596759038729228549667041058872),(92,2039994),(93,869296994677686418),(95,103669853657478479611355161),(97,472926894779105337),(99,8782565635006407006921443971874822),(100,86743637538542289527496718),(101,247723820377620494),(102,594280738806873782139868282927),(104,193530220716119),(106,1823976541990764550),(114,56521082343986918194331662),(120,8892402629995918655633),(126,11437373171306787553299),(128,1080963976328306711),(131,1824012830304206920),(133,1747451636638908488),(134,87971601760398),(136,16174719155),(148,16443154546),(149,963870386017198219),(150,122058341539954),(151,136355281010803),(156,103371643899066700337438802),(157,1121499123901980838),(160,34458186284660716980453410),(161,136903291977842),(163,7969808679346279465096),(165,136903694557298),(168,14351814606019314769930),(177,299616249518973221276641075222),(178,9150666050929243381894),(180,1080966725577695366),(182,75264487744112172197150889),(188,16107651187),(189,120960709116018),(196,463919145969434641),(200,1121514518406955189),(203,1121515066619011186),(211,16107257990),(212,193522167414871),(215,14430134386),(216,14430150810),(217,8191322745461934268551),(231,11843809579107110019094),(232,196828017123363),(237,94018043199622),(240,13208337187767973240879),(241,103372013050117660321964087),(249,102816485367922),(251,23757471843),(268,1035927981531660455),(269,13872496536164938293303),(271,193528878538839),(277,1121530461996646552),(280,7932942218294585385098),(282,999917878961758355),(284,134154512908402),(285,15504007282),(290,124808731189362),(293,1342104577746755594),(297,11812454430),(302,16624574865262352122691598),(304,999917328266371207),(306,130872972157190267312922638),(311,132505379938449),(313,819754100241612915),(314,136904365981810),(315,16712114290),(318,1974448),(319,1121515066552057970),(344,118211057238130),(346,15436898419),(355,1540297599927115798),(359,15839436914),(360,131953476337832),(362,11289920815357093109778),(372,205),(377,9150449851754554531870),(387,102814673166450),(388,6899915549564329934963),(392,136904365719666),(400,115462278439071),(419,8486344547653704138899),(420,118761685311602),(425,999914571366129678),(426,842274297670066290),(430,16712040562),(443,1121511768487010418),(451,102265185525790),(452,87971601719435),(453,102816619536498),(461,118207835979890),(462,124257364779122),(464,129755929460851),(473,16711909490),(475,837743755846893657),(476,131956831084615),(478,14228750536),(480,5839069206),(483,4317051569790614134802),(488,136903694680178),(489,842273747645841542),(494,136904701296754),(499,8191178614880561406087),(501,1080963428250927248),(502,842273197957398643),(505,1116998822540869784),(507,14765613227),(510,69520134534379144305754226),(518,9150670552327431503987),(519,16174817455),(522,1080992019110232231),(524,837756396002205711),(538,102816619257970),(542,16711524466),(548,1121512317907263602),(552,1103481976277581939),(556,1035949972367917177),(558,102816619380850),(561,842273197487636595),(564,1117024661869609017),(566,8191318250108308570227),(579,130870020295329207393058863),(580,12550750367),(583,950359589014364275),(595,23623311433),(598,136903762043084),(599,119311441690777),(602,1121530462063755417),(603,136903761952921),(631,12618036865013211652127),(634,131951059394575),(641,136351992602781),(643,16175014092),(646,136355549724761),(647,968386083359547545),(648,999918428382363802),(649,122059885199560),(663,8191349782456284315798),(669,131951998918671),(674,103371643899063401802555474),(678,1121498023584948377),(680,1117024664621465768),(695,106114885968032),(707,1585353938373894174),(715,1957934),(718,1974321),(722,1441284380030410807),(731,14765252747),(775,14315123789751604543522),(780,3449143),(781,3481903),(786,121509659500714),(795,3547417),(804,3547423),(807,4464526444836547952695),(808,3186987),(815,122059348205725),(819,3547439),(820,3186995),(829,3547447),(833,842273745968119942),(835,13872496542762075086873),(841,16712081601),(843,3547457),(861,3383639),(864,3514711),(869,131951194357894),(875,1116972981198831736),(876,1441187618846343197),(880,3449191),(886,1734183115005848895502),(887,1035943925054292115),(925,87971601793166),(938,1950094376739209245),(946,1116998272919207993),(952,999917878961627271),(1007,1080969474154668091),(1027,11807033199947460124720),(1029,569517102317950776764696772622),(1048,3383655),(1054,136355549216857),(1056,2941215),(1059,3449209),(1066,3383599),(1076,1080990366620311591),(1080,2066283060076048801814),(1082,594272881453273220781851115656),(1091,87421510402190),(1100,132507124908234),(1105,3514721),(1106,2892097),(1108,2951812344557387202574),(1119,3449175),(1120,2810143),(1132,1117010367546597430),(1133,13097638680886774136866),(1137,824241204979908742),(1142,118208238706835),(1143,13208332681419566800943),(1152,2398328957551734079502),(1155,116560246309013),(1158,1771099121151404851214),(1159,1035923583082487942),(1172,102816753819802),(1179,13208332681418425950255),(1199,102816283967647),(1202,1071950180943773742),(1203,1080969473349263407),(1207,999917328870465671),(1213,122059885076619),(1225,14899847322),(1229,999917328870744214),(1231,131955825467451),(1239,2066283061724846407694),(1257,1974487),(1267,100616656593031),(1278,1288077325875011610),(1286,824246153117778006),(1291,1974494),(1315,183624683593798),(1319,1974492),(1328,1892574),(1341,1540287703315832914),(1352,12550619275),(1354,16107307089),(1357,1802413),(1363,1949911),(1370,1121523865061089449),(1384,1288077325875011598),(1390,193522167373904),(1403,8781519470032237764750),(1407,122105197422654854925770786),(1410,12550750365),(1440,8486502191235264069766),(1446,8006751720834031911056),(1447,71939609680754869359984774),(1449,819741997224288271),(1456,1071953480082710663),(1460,67102135213099909569921110),(1479,8191142586633432514695),(1480,8191142586633432539271),(1490,157233317142550),(1491,122059348205715),(1497,999886538719502471),(1500,130857051840685),(1511,968383331963191431),(1527,16712040629),(1540,136353804386393),(1550,127004197142558),(1556,119311374590104),(1568,101167351849095),(1603,968375087236694151),(1619,12322888959833321889823),(1627,216198623187427350),(1633,1441218405574606873),(1700,1441187618644992029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x72018c0b900b9 0x416a4043881e 0x1944334831b0496 0xcd4321860f0c32) (w 0x2e943768263065e 0x7f420c8cb710e2 0x8c0188043009e 0x1f943c887e10332)) (q (w 0x1fac00787c7000a 0x600e80190172 0xc4413a80df0175 0x103415683a2800b) (w 0x2e443a540198d26 0x76001800b0d96 0x6615a801902f1 0x62011c09915ed))) (q (q (w 0x43c14019802e 0xc60018a170003 0x14bc094810f07e5 0x2ec0bd823909ce) (w 0x6bc4768aa70aca 0x10e001800f014e 0x4cc18b80c1078d 0x3dc343833708c2)) (q (w 0x624011872c809b 0x1b2c07b8b8f0066 0x164c0058821003a 0xc24f800f0136) (w 0x1b0c33d8052803b 0x2ecc011c1e30e96 0x50454a83890d96 0x2c3d388210772)))) (q (q (q (w 0x1a424f801d009e 0xc00c80310086 0x15641ae401d9052 0x6400e8609000a) (w 0x440018a610006 0x16008800f0faa 0x136c28981a51335 0x29c0d78aa70aca)) (q (w 0xf0c0a040198006 0x1d240268824803b 0x211c0e8801d0a8a 0x18dc33d86bb1062) (w 0x13fc36a86cd0d9e 0x3c00c80691812 0x40de8a950376 0x5c05c8179000a))) (q (q (w 0x125a000c003142e 0xc26d40058006 0xc600184d28033 0x25ba019c0030359) (w 0xc4c940438006 0x1460018b68809b 0x144a029c0030a21 0xc5a040558006)) (q (w 0x1960018bb280c3 0x2e9a037c00312f5 0xc22c40898006 0x24e00181648117) (w 0x98204cc0030ee1 0xc09640a38006 0x2be001846c814b 0xd4a059c00307cd))))) (q (q (q (q (w 0xc0d940b58006 0x2ee001865e816f 0x25205ec0031335 0xc0e740958006) (w 0xe00182348183 0x13a067c27b0431 0x9ec050409d813a 0x34e13d890e8143)) (q (w 0x2d3a06cc27b0ddd 0x2d8402740db84f6 0x37e13d83ea81bb 0xd1a070c27b07f9) (w 0x9ec03f40e384f6 0x26e04d804e80ff 0x1f52027c09f009d 0x600780010022))) (q (q (w 0x27e000801f0f05 0x39e000801f070d 0x13c04185870035 0x39c2d286951146) (w 0x1e1c3bb830f013e 0x6a027c001003e 0x1fc553850111de 0x16943468831009e)) (q (w 0x27c2c58777061e 0x400f87870f02 0x2a5441e84fe803f 0x37408681b5036e) (w 0x1a343668399052a 0x17602e8178809f 0x15204fc0010fed 0x10c05e89650ad6)))) (q (q (q (w 0x165c4cf80a7023e 0x1d9a021c09d0fce 0x1aec34b804f0db2 0x2a5403281e30d86) (w 0xedc021801b003a 0x2c41086cb013a 0x27c19987e70f4e 0x7c187809b00ba)) (q (w 0x1b9a021c8290b2e 0x57449b87670eaa 0x2f42808053077e 0x29c1a4811f000a) (w 0x1b2c3f3830f133e 0x8c41040058016 0x6c00e8a9500ca 0xccc36583b7000a))) (q (q (w 0xc3c410800b0f4e 0x1f7c327801a800b 0x100426e84eb0562 0x1f9c002816f0b6e) (w 0x17404f801f0002 0x16414830f0086 0x7e24f80b115b9 0x2a2011c05b0009)) (q (w 0xb3c04181af04de 0x117c08540438af2 0x3f453d81a9010e 0x228c2178431050a) (w 0x74333867b0d82 0x23bc24f86e70dca 0x9f414a80430036 0x1fc43fa87fb03fa)))))) (q (q (q (q (q (w 0xc3c00087db0f2a 0x8c03f850100ba 0x174021401d800a 0x7c00d404f800a) (w 0xccc34a88a3009e 0x15e42c5830f0b4a 0x23ba027c01d000a 0xa5400d84870dce)) (q (w 0x1fac412827d0086 0x174187801d009e 0x14011807f0a02 0x10f40cb827e800b) (w 0x1605c8004803b 0x30a011c4410061 0x5c00240318936 0x1694452801e800b))) (q (q (w 0x10e0dc812a803f 0x13e00080670f05 0x1943ef8cc30e95 0x992029c7f70166) (w 0x1a5c029896709ea 0x4743f380010fee 0x42a000c0050faa 0x31422f842b010e)) (q (w 0xec24083fb148e 0x14341dc8071058e 0x1b54253802900d2 0x24c00086b30d86) (w 0x20543d3804f1042 0x25c0bc80050faa 0x605c80171052 0x2ba002c10715fd)))) (q (q (q (w 0x201dc01901b2 0x13e1b380018022 0x2029c5030001 0x7cc000405585ba) (w 0x17612a800080b7 0x2033c25f0001 0x5cc000406982ea 0x1fe0b3800080e3)) (q (w 0x2041c1710001 0xdfc000408786fa 0x26e1bd80008127 0x204ec4890001) (w 0x2c14000409f8612 0x2a64948000814f 0x2037c06f0001 0xddc00040898112))) (q (q (w 0x2ce1ce80008163 0x205cc3790001 0x38400040bd8c4a 0x31607180008187) (w 0x206cc6830001 0xfb400040dd82d2 0x38e548800081c3 0x2073c3210001)) (q (w 0x2ee400040a5814a 0x3b609d800081d3 0x2fa077c45d0001 0x118c00040bf809e) (w 0x3d621a800081e7 0x203ec07d0001 0x257c00040f78716 0x3f61aa800081f3))))) (q (q (q (q (w 0x2072c0e50001 0xf4c00040ff860e 0x2360468000820b 0x205bc0b70001) (w 0x13c06340bb8176 0x1060208000809f 0x2015c02b0001 0x13ac1fb40018462)) (q (w 0xfec01140bb8176 0x1e1c27788248047 0x6c09c88d9093e 0x22e04586d6818f) (w 0x29a03ac0bf00e9 0xc0c1cf40bb8176 0x12402740bf84e6 0xccc00a40498206))) (q (q (w 0x35c0038060809f 0x26c03e8273091e 0x2242b1812e80c3 0x226043809b04e6) (w 0x40c00d854d02d9 0x14ec01b86ed0e96 0x224121805d05a2 0x1fdc43487d50f06)) (q (w 0x21c04b804d00c2 0x44404d40618022 0x35e054839e8113 0xfc07580ab0071) (w 0x76c03580df0796 0x90c033839f077a 0x2a40d880550ade 0x25c03e809b010e)))) (q (q (q (w 0x224410403f809a 0xccc0c8882880d7 0x6c3fb83990656 0xfc42a81030d1a) (w 0x7f40268285121a 0x7b4067808f012e 0x1ac0448783012e 0x35c3fb403f80c2)) (q (w 0x40c07240a9852a 0x1d2c1ab84b50036 0x25c0fe85d3006e 0xe405683f88157) (w 0x51c02386cb0796 0x3ac0a884b3008a 0xef401b88710e96 0x11a4027801b0362))) (q (q (w 0x183c05585511052 0xa5c3d388150016 0x33c17880a90536 0x13403581fd03da) (w 0x25c14a80d712ce 0x25c030827d011e 0xa54129803f052a 0x2243ea4039807e)) (q (w 0x293a01cc0610072 0xfe2c588990992 0xa5412180bf0171 0xfc4348285050e) (w 0x1b40cf86450c36 0x53c15a809700fa 0xfc410404580e2 0x23ba023c2b50072))))))) (q (q (q (q (q (q (w 0x11c0fe825d0b5a 0x190c3708103012e 0x23c01c814f13fa 0x26443a404f812e) (w 0x1d2c257803d0146 0xa543fb86cb006e 0x3cc03b809712ce 0x7f414282870486)) (q (w 0x67c322861b008e 0xba4027801b00da 0x1c40348045007e 0x53c15a809700fe) (w 0xfc3c140378072 0xde01b8039056a 0xdc3ea82b5007d 0x240201bc0170072))) (q (q (w 0x14c05340398b3a 0x19c0348086807b 0x11602e8086807f 0x1052014c029006d) (w 0xd3c55a80ed0a9e 0x2a6c05e83a0808f 0x69a027c05d0b02 0xdc01f804f011a)) (q (w 0x29ec10f8022809f 0x1acc36186d5194e 0x14e19c8d488047 0x3540298aff0041) (w 0x2e940cf80fb02a6 0x4c01186970c92 0x14344108767034e 0x1e9c29d8829101a)))) (q (q (q (w 0xf401f87f7102a 0x5c01b800f012e 0x443c1804f0052 0x2e9446082c68027) (w 0xa61a880ec8047 0xc01bc1db010d 0x20c00d80b7095a 0x31447140038026)) (q (w 0x25c0018a0d012a 0x282001c0130106 0xb639d8033005a 0x143c4438bcf0141) (w 0x34a027c097021e 0xa402880471882 0x12dc027801b06a2 0x5c001802d039a))) (q (q (w 0x20c05d804d007e 0x252001c013012e 0x15a40134029823e 0x26c24780e701c2) (w 0x38c01b809b00aa 0x9cc04d402d8026 0x21c057856317de 0xc23d802d000e)) (q (w 0x24a016c0130106 0xfc01d81050ad2 0x114046403b812e 0xb401380830076) (w 0x4c001847b002e 0x221c021873a8007 0x464443402d8122 0x38c04b80a1006e))))) (q (q (q (q (w 0x38c01b403b8026 0x522021c00b006f 0x7342578907013e 0x1340d8809b004a) (w 0xa44438033007a 0x10c0038013023e 0x14c00240258006 0x30427084df100e)) (q (w 0x4043a583c102c6 0x1641487a7102a 0x259c54a84f51151 0xf43b3800500ca) (w 0x6c057850d07f6 0x21c1218469004a 0x10c3fb8007012e 0x4c04180130006))) (q (q (w 0x1401f80d8800b 0x321c01e8b4c804b 0x109a017c02f0132 0x90c04e403d8d66) (w 0xfec01e86670506 0xcc003802f015e 0x4744438079012a 0x47404a8a9512ce)) (q (w 0xc0098097004a 0x440098083000a 0xec0de88ec8007 0xc03e80370026) (w 0xe7c06f8272800b 0xa4007809b013e 0x4c0028097000e 0x11442fe40258006)))) (q (q (q (w 0x9400785790136 0x1f400280070006 0xe00980830006 0x158400c82450125) (w 0xc13b85fd0abe 0x202c02c873c800b 0x8ac195808f135e 0x12c04b878304ee)) (q (w 0xc0a182cb0036 0x1e00183dd010a 0x1c00284c70765 0x30a002c00300f6) (w 0x104042808d024e 0xc04b801701ee 0x15842638092800f 0xd842fe805b0162))) (q (q (w 0x9dc1e8814b0766 0x30a4283400f80f6 0xf74042800f000a 0xaa002c003000e) (w 0x2d4c0d040078006 0x121436186490092 0x18c06d81f9077e 0x25c2c8823b183a)) (q (w 0x52007c01b0006 0x1e0c29d87d510d2 0x19245d240138eca 0x1cc1df84850d86) (w 0x2cc0748009041a 0x164411d8c1d001e 0x6c0258c090026 0x140018097000e)))))) (q (q (q (q (q (w 0x1d0402c87f4801f 0x23c01c40138eee 0x15c03a8786802b 0x4c00a87350ee6) (w 0x274c00d804b001a 0x1d940018097001e 0xc0524005800a 0x20c0774005800a)) (q (w 0x3e0028003001b 0x1bc08f81db0001 0x20c0d780ff0736 0x6422480f88003) (w 0x1ec2b285670106 0x160028003004e 0x1d2c1dc80751051 0x1400b80030faa))) (q (q (w 0x3c00880070036 0x1dcc00f8786800b 0x44015400f8af2 0x14009c00300fa) (w 0x60018000800b 0xd400280030039 0x240200ac0050006 0x210449b4019811e)) (q (w 0x14ec1dc882115a2 0xcb446d401d8f06 0x32dc43881f704c6 0x40c56880c90dda) (w 0x1e9c4348815003a 0xc3c187f70a76 0x5c003801b012e 0x8c3fa40078faa)))) (q (q (q (w 0x2042f2401d8ff6 0x127c02f821b0032 0x32c1e088250666 0x2e943218847011e) (w 0xc424240198206 0x7f41e181e110e2 0x110405a842f0032 0x190c45f86e1018e)) (q (w 0x40c04b808f174a 0x40c04b801d0036 0x5400389d30036 0xbcc0074019802e) (w 0x6c2c580190eee 0x3e00a800713a6 0xa5414e80f10e3d 0x1b540684019812e))) (q (q (w 0x15e416780190042 0x1e342c58003012e 0x1dcc3e487d90f9e 0x544e9801b001e) (w 0x3dc0044007800e 0x22c07e89e70686 0x5400380f50082 0x1e0028003002e)) (q (w 0x19406e802d0d95 0x400340098016 0x1c00280090003 0x4066801a800b) (w 0x25c0028967152a 0x1c0068011002e 0x130006 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h39 h48 h55 h56 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568178 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4095 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,Z940,(R u117 (R u109 Z1898 109) 117),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨(R u39 Z310 39),(R (R Z1151 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3585⟩,⟨Z530,(R u18 Z1308 18),Z2488,Z3862⟩,⟨Z690,(R (R Z1499 u95 95) u125 125),(R u126 (R u117 Z2788 117) 126),Z3975⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4154 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),(R u39 Z1959 39),Z3341⟩,⟨(R Z349 u103 103),Z1211,(R u48 Z2230 48),Z3637⟩,⟨Z557,Z1381,Z2621,Z3902⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2909 u128 128),Z4003⟩⟩,⟨⟨Z176,Z1021,Z2064,Z3462⟩,⟨(R u1 Z415 1),Z1230,(R u109 Z2304 109),Z3722⟩,⟨Z606,Z1421,Z2679,Z3925⟩,⟨Z815,(R u39 Z1751 39),Z2965,(R Z4030 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z1070,(R u34 Z2125 34),Z3539⟩,⟨Z486,Z1271,(R u48 Z2344 48),Z3787⟩,⟨(R u109 Z651 109),Z1441,(R u117 Z2733 117),Z3950⟩,⟨(R u18 Z891 18),(R u34 Z1813 34),(R (R Z3092 u59 59) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,(R u34 Z1916 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z317,Z1156,Z2198,Z3602⟩,⟨Z541,(R u82 Z1328 82),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨Z701,Z1512,(R u126 Z2799 126),Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4163 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3397⟩,⟨(R Z378 u16 16),Z1215,(R u48 Z2242 48),Z3670⟩,⟨Z561,(R (R Z1393 u95 95) u123 123),Z2632,Z3910⟩,⟨Z754,(R u34 (R u1 Z1666 1) 34),(R u61 Z2919 61),(R Z4010 u56 56)⟩⟩,⟨⟨(R u1 Z199 1),(R Z1046 u53 53),(R Z2089 u45 45),Z3467⟩,⟨(R u1 Z424 1),Z1234,(R u109 Z2311 109),Z3747⟩,⟨Z615,Z1426,Z2690,Z3934⟩,⟨(R Z826 u112 112),Z1780,Z2995,Z4035⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1087 18),(R u34 Z2137 34),Z3553⟩,⟨(R Z510 u66 66),Z1280,(R u109 Z2364 109),Z3794⟩,⟨Z656,(R u61 Z1454 61),(R u117 Z2742 117),Z3958⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z3111,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4122,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,(R u98 Z1936 98),Z3324⟩,⟨Z328,(R Z1180 u95 95),(R Z2217 u123 123),Z3616⟩,⟨Z546,Z1344,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨(R Z720 u94 94),Z1617,(R u127 (R u117 Z2843 117) 127),Z3985⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z998 82),(R u48 (R u39 Z2016 39) 48),Z3428⟩,⟨Z396,Z1222,Z2257,Z3686⟩,⟨Z565,Z1400,Z2643,Z3916⟩,⟨(R Z775 u95 95),(R u34 (R Z1729 u2 2) 34),Z2946,Z4014⟩⟩,⟨⟨(R u1 Z211 1),(R u117 Z1053 117),(R u109 Z2102 109),Z3495⟩,⟨(R u65 Z437 65),Z1248,(R u109 Z2320 109),Z3762⟩,⟨Z619,Z1430,Z2695,Z3940⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1794 u97 97) u103 103),(R u126 Z3003 126),Z4043⟩⟩,⟨⟨Z287,(R u82 Z1103 82),(R u98 Z2154 98),Z3572⟩,⟨Z517,Z1288,(R u127 (R u109 Z2420 109) 127),Z3830⟩,⟨(R u109 Z660 109),(R u61 Z1466 61),(R (R u117 Z2750 117) u125 125),Z3963⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R (R Z3120 u123 123) u128 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,Z965,(R u98 Z1943 98),Z3333⟩,⟨Z334,Z1185,Z2223,Z3620⟩,⟨Z551,(R (R Z1366 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3898⟩,⟨Z724,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2897,Z3991⟩⟩,⟨⟨Z139,(R u82 Z1008 82),(R (R Z2058 u103 103) u112 112),Z3445⟩,⟨Z405,Z1226,Z2269,Z3706⟩,⟨Z595,Z1407,Z2647,Z3921⟩,⟨Z808,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z4020⟩⟩,⟨⟨(R u65 Z225 65),Z1063,(R Z2114 u97 97),Z3524⟩,⟨(R u65 Z447 65),Z1264,(R (R u109 Z2327 109) u125 125),Z3771⟩,⟨Z632,Z1437,(R u117 Z2727 117),Z3944⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z3015,Z4048⟩⟩,⟨⟨Z300,(R u82 Z1121 82),(R u98 Z2161 98),Z3578⟩,⟨Z524,(R u18 Z1302 18),(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3854⟩,⟨Z671,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u126 (R u117 Z2781 117) 126),Z3967⟩,⟨Z917,Z1850,(R u126 Z3220 126),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,(R u34 Z1906 34),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z314,(R (R Z1153 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3589⟩,⟨Z531,(R u82 Z1316 82),(R Z2513 u53 53),Z3863⟩,⟨Z691,Z1501,(R u126 Z2793 126),(R Z3977 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4155,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z973 18),(R u39 Z1965 39),Z3355⟩,⟨(R Z352 u103 103),Z1212,Z2233,Z3639⟩,⟨Z558,(R (R Z1389 u95 95) u123 123),Z2624,Z3903⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2910 u128 128),Z4005⟩⟩,⟨⟨Z184,Z1023,Z2067,Z3463⟩,⟨(R u1 Z417 1),Z1231,(R u109 Z2306 109),Z3724⟩,⟨Z610,Z1423,Z2680,Z3926⟩,⟨Z817,(R u39 Z1763 39),Z2968,Z4031⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1077 18),(R u34 Z2132 34),Z3540⟩,⟨Z497,Z1273,(R (R Z2354 u45 45) u62 62),Z3789⟩,⟨Z652,Z1444,(R u117 Z2736 117),Z3953⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1814 34),(R (R Z3093 u59 59) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R u34 Z1918 34),Z3317⟩,⟨(R u39 Z318 39),Z1167,Z2203,Z3613⟩,⟨Z542,(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3870⟩,⟨Z704,Z1514,(R u127 (R u117 Z2834 117) 127),Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z984 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3399⟩,⟨Z387,Z1216,Z2247,Z3680⟩,⟨Z562,Z1394,Z2633,Z3912⟩,⟨Z757,(R u34 (R u1 Z1668 1) 34),Z2922,Z4011⟩⟩,⟨⟨(R u1 Z200 1),(R Z1048 u53 53),(R u109 Z2091 109),Z3488⟩,⟨(R u1 Z426 1),Z1235,(R u109 Z2313 109),Z3756⟩,⟨Z616,Z1427,Z2691,(R Z3936 u56 56)⟩,⟨(R Z827 u112 112),Z1781,(R u126 Z2997 126),Z4036⟩⟩,⟨⟨Z247,(R u18 Z1088 18),(R u98 Z2145 98),Z3559⟩,⟨Z512,Z1282,(R u126 (R u109 Z2365 109) 126),Z3799⟩,⟨(R u109 Z657 109),(R u61 Z1456 61),(R u117 Z2745 117),Z3959⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z3112,Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,Z4142,Z88,Z88⟩,Z962,(R u98 Z1937 98),Z3325⟩,⟨Z329,(R Z1181 u95 95),(R Z2219 u123 123),Z3617⟩,⟨Z547,Z1349,(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R Z721 u94 94),(R (R Z1628 u31 31) u64 64),(R u127 (R u117 Z2847 117) 127),Z3986⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z999 82),(R u48 (R u39 Z2020 39) 48),Z3434⟩,⟨Z401,Z1223,Z2258,Z3688⟩,⟨(R Z588 u16 16),Z1401,(R Z2644 u123 123),Z3918⟩,⟨(R Z776 u95 95),(R u98 Z1735 98),Z2947,Z4017⟩⟩,⟨⟨(R u1 Z212 1),Z1057,(R u109 Z2103 109),Z3496⟩,⟨(R u65 Z440 65),Z1251,(R (R u109 Z2323 109) u125 125),Z3763⟩,⟨Z620,Z1432,Z2696,Z3941⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1795 u97 97) u103 103),(R u126 Z3004 126),Z4044⟩⟩,⟨⟨Z288,(R u82 Z1109 82),(R u98 Z2157 98),Z3574⟩,⟨Z518,(R u18 Z1290 18),(R u127 (R u109 Z2424 109) 127),Z3847⟩,⟨(R u109 Z663 109),(R u61 Z1467 61),(R (R u117 Z2751 117) u125 125),Z3964⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,(R u98 Z1948 98),Z3335⟩,⟨Z340,Z1187,(R u48 Z2224 48),Z3632⟩,⟨Z554,(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨Z735,Z1649,Z2898,Z3995⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1009 82),(R (R Z2059 u103 103) u112 112),Z3449⟩,⟨Z406,Z1227,(R Z2271 u112 112),Z3716⟩,⟨Z597,Z1412,(R Z2670 u56 56),Z3922⟩,⟨Z809,(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),Z4023⟩⟩,⟨⟨(R u65 Z226 65),(R u117 Z1064 117),Z2117,Z3527⟩,⟨(R u65 Z449 65),Z1265,(R (R u109 Z2328 109) u125 125),Z3773⟩,⟨(R Z643 u45 45),Z1438,(R u117 Z2729 117),Z3945⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z3071,Z4050⟩⟩,⟨⟨Z303,Z1129,Z2170,Z3579⟩,⟨Z525,(R u18 Z1303 18),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3858⟩,⟨Z677,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u117 Z2782 117),Z3970⟩,⟨Z922,Z1852,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,(R u34 Z1910 34),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨(R u39 Z315 39),(R (R Z1154 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3591⟩,⟨Z534,(R u82 Z1322 82),(R u117 Z2525 117),Z3864⟩,⟨(R Z694 u16 16),Z1503,(R u126 Z2794 126),Z3978⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3378⟩,⟨Z353,Z1213,(R u48 Z2235 48),Z3641⟩,⟨Z559,(R (R Z1390 u95 95) u123 123),Z2626,Z3904⟩,⟨Z751,(R (R Z1657 u95 95) u128 128),Z2912,Z4006⟩⟩,⟨⟨Z185,Z1025,Z2068,Z3464⟩,⟨(R u1 Z421 1),Z1232,(R u109 Z2307 109),Z3726⟩,⟨Z612,Z1424,Z2681,Z3929⟩,⟨Z820,(R u39 Z1764 39),(R Z2990 u62 62),Z4032⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1081 18),(R u34 Z2134 34),Z3542⟩,⟨(R Z507 u66 66),Z1274,(R u126 (R u109 Z2361 109) 126),Z3791⟩,⟨(R u109 Z653 109),Z1446,(R u117 Z2738 117),Z3955⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R (R Z3094 u59 59) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4120 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,(R u34 Z1923 34),Z3318⟩,⟨(R u39 Z319 39),(R Z1177 u95 95),Z2205,Z3614⟩,⟨Z543,(R Z1337 u94 94),(R u34 (R u18 Z2561 18) 34),Z3872⟩,⟨Z710,(R Z1525 u62 62),(R u127 Z2837 127),Z3983⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z985 18),Z2011,Z3403⟩,⟨Z388,Z1217,Z2252,Z3683⟩,⟨Z563,Z1395,(R Z2641 u123 123),(R Z3914 u56 56)⟩,⟨(R Z773 u95 95),(R u34 (R u1 Z1669 1) 34),(R u61 Z2930 61),Z4012⟩⟩,⟨⟨(R u1 Z205 1),Z1051,Z2093,Z3489⟩,⟨Z429,Z1236,(R u109 Z2315 109),Z3758⟩,⟨Z617,Z1428,Z2692,Z3937⟩,⟨(R Z829 u112 112),Z1782,(R u126 Z2998 126),Z4039⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1093 18),(R u98 Z2148 98),Z3560⟩,⟨Z513,Z1285,(R u126 Z2374 126),Z3800⟩,⟨Z658,(R u61 Z1457 61),(R (R u117 Z2747 117) u125 125),Z3961⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4145 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,Z963,(R u98 Z1938 98),Z3327⟩,⟨Z331,Z1182,(R Z2221 u123 123),Z3618⟩,⟨Z548,(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨(R Z722 u94 94),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u127 Z2850 127),Z3987⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1000 82),Z2053,Z3437⟩,⟨Z402,Z1224,Z2259,Z3697⟩,⟨(R Z590 u16 16),Z1403,(R Z2645 u123 123),Z3919⟩,⟨Z804,(R u98 Z1736 98),Z2948,Z4018⟩⟩,⟨⟨(R u1 Z213 1),(R u117 Z1058 117),Z2106,Z3505⟩,⟨(R u65 Z443 65),Z1260,(R (R u109 Z2325 109) u125 125),Z3764⟩,⟨Z621,Z1433,Z2697,Z3942⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1798 u97 97) u103 103),Z3007,(R Z4046 u56 56)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1114 82),(R u98 Z2158 98),Z3575⟩,⟨Z519,(R u18 Z1297 18),(R u127 Z2427 127),Z3848⟩,⟨(R u109 Z664 109),(R Z1468 u31 31),(R (R u117 Z2752 117) u125 125),Z3965⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R u63 (R u61 Z3137 61) 63),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4149,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R u98 Z1949 98),Z3337⟩,⟨Z343,Z1190,(R u48 Z2228 48),Z3633⟩,⟨Z555,Z1369,(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1653 u94 94) u95 95),(R Z2906 u128 128),Z3996⟩⟩,⟨⟨Z172,(R u82 Z1011 82),(R (R Z2061 u103 103) u112 112),Z3452⟩,⟨(R u1 Z411 1),Z1228,(R Z2275 u112 112),Z3719⟩,⟨Z598,Z1413,(R Z2673 u56 56),Z3923⟩,⟨Z811,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2961 u123 123) u125 125),Z4027⟩⟩,⟨⟨(R u65 Z227 65),(R u117 Z1065 117),(R u34 Z2119 34),Z3536⟩,⟨(R u65 Z450 65),Z1267,Z2329,Z3774⟩,⟨(R u109 Z648 109),Z1439,(R u117 Z2730 117),Z3946⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z3086,Z4051⟩⟩,⟨⟨Z308,Z1135,Z2174,Z3581⟩,⟨Z528,(R u18 Z1305 18),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3860⟩,⟨Z680,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u117 Z2783 117),Z3973⟩,⟨Z935,(R (R Z1877 u45 45) u53 53),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R u34 Z1912 34),(R u127 Z3260 127)⟩,⟨(R u39 Z316 39),(R (R Z1155 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3596⟩,⟨Z539,(R u82 Z1323 82),(R Z2538 u97 97),Z3866⟩,⟨(R Z695 u16 16),Z1508,Z2795,Z3979⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4162 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z982 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3395⟩,⟨(R Z377 u16 16),Z1214,(R u48 Z2240 48),Z3661⟩,⟨Z560,(R (R Z1392 u95 95) u123 123),Z2627,Z3907⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),(R u61 Z2918 61),(R Z4009 u56 56)⟩⟩,⟨⟨Z194,Z1037,(R Z2085 u45 45),Z3465⟩,⟨(R u1 Z423 1),Z1233,(R u109 Z2309 109),Z3745⟩,⟨Z613,Z1425,Z2682,Z3933⟩,⟨(R Z825 u112 112),(R u39 Z1765 39),(R u126 Z2992 126),Z4034⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1082 18),(R u34 Z2135 34),Z3543⟩,⟨(R Z509 u66 66),Z1277,(R u126 (R u109 Z2363 109) 126),Z3792⟩,⟨(R u109 Z654 109),Z1447,(R u117 Z2739 117),(R Z3957 u56 56)⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64),(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,(R u98 Z1932 98),Z3321⟩,⟨(R u39 Z320 39),(R Z1179 u95 95),Z2214,Z3615⟩,⟨Z545,Z1341,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z719,Z1606,(R u127 Z2841 127),Z3984⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z997 82),(R u48 (R u39 Z2013 39) 48),Z3422⟩,⟨Z393,Z1218,Z2253,Z3684⟩,⟨Z564,Z1398,(R Z2642 u123 123),Z3915⟩,⟨(R Z774 u95 95),(R u34 Z1723 34),(R u61 Z2931 61),Z4013⟩⟩,⟨⟨(R u1 Z207 1),Z1052,(R u109 Z2096 109),Z3493⟩,⟨(R u65 Z434 65),Z1247,(R u109 Z2317 109),Z3760⟩,⟨Z618,Z1429,Z2693,Z3938⟩,⟨Z830,Z1792,Z3001,Z4042⟩⟩,⟨⟨Z282,Z1100,(R u98 Z2151 98),Z3561⟩,⟨Z516,Z1286,(R u126 Z2375 126),Z3823⟩,⟨(R u109 Z659 109),(R u61 Z1465 61),(R (R u117 Z2748 117) u125 125),Z3962⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4146 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,Z964,(R u98 Z1942 98),Z3328⟩,⟨Z332,Z1184,(R Z2222 u123 123),Z3619⟩,⟨Z550,(R (R Z1364 u31 31) u59 59),Z2594,Z3897⟩,⟨(R Z723 u94 94),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2895,Z3988⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1007 82),Z2056,Z3439⟩,⟨Z404,Z1225,Z2265,Z3704⟩,⟨Z592,Z1404,(R Z2646 u123 123),Z3920⟩,⟨Z805,(R u98 Z1737 98),Z2958,Z4019⟩⟩,⟨⟨(R u65 Z221 65),(R u117 Z1059 117),(R u109 Z2109 109),Z3517⟩,⟨(R u65 Z446 65),Z1262,(R (R u109 Z2326 109) u125 125),Z3765⟩,⟨Z630,Z1436,Z2699,Z3943⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R u126 Z3010 126),Z4047⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1115 82),(R u98 Z2160 98),Z3577⟩,⟨Z522,(R u18 Z1299 18),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3849⟩,⟨Z665,Z1490,Z2753,Z3966⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),(R Z4075 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4150,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u98 Z1950 98),Z3339⟩,⟨(R Z348 u103 103),Z1210,(R u48 Z2229 48),Z3635⟩,⟨Z556,Z1370,(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2907 u128 128),Z4002⟩⟩,⟨⟨Z174,(R u82 Z1012 82),(R (R Z2062 u103 103) u112 112),Z3460⟩,⟨(R u1 Z414 1),Z1229,(R u109 Z2303 109),Z3721⟩,⟨Z604,Z1418,Z2678,Z3924⟩,⟨Z814,Z1746,(R (R Z2964 u123 123) u125 125),Z4028⟩⟩,⟨⟨(R u65 Z231 65),(R u117 Z1069 117),(R u34 Z2122 34),Z3538⟩,⟨(R u65 Z452 65),Z1268,(R u48 Z2342 48),Z3784⟩,⟨Z650,Z1440,(R u117 Z2732 117),Z3947⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),Z3091,Z4054⟩⟩,⟨⟨(R u39 Z309 39),(R Z1150 u31 31),Z2179,Z3582⟩,⟨Z529,(R u18 Z1306 18),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3861⟩,⟨Z681,(R (R Z1498 u94 94) u125 125),(R u126 (R u117 Z2787 117) 126),Z3974⟩,⟨Z938,(R u117 (R u109 Z1886 109) 117),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
