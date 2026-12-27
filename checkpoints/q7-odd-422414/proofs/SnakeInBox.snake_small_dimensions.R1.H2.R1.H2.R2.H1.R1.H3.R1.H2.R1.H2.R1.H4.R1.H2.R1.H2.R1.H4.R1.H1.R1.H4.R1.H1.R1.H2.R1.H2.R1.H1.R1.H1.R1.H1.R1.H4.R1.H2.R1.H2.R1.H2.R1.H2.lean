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
private def s2568235 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11678277678) (lf 90119) (lf 90119)) (lf 106113677893785) (lf 12953518256) (lf 134706483716275)) (node (node (lf 42333143965709) (lf 15436914790) (lf 42333143965709) (lf 42333143965709)) (lf 11342766217) (lf 14832738445) (lf 3326229)) (node (lf 14161436819) (lf 4362477585) (lf 5973401625) (lf 3227973)) (node (lf 7969822190145161560200) (lf 1515577) (lf 1612345848116297798) (lf 3539321))) (node (node (node (lf 2617368583) (lf 16241680498) (lf 2617368583) (lf 2617368583)) (lf 1859747) (lf 1630279) (lf 16712114389)) (node (lf 25840603750407) (lf 102815948431499) (lf 14430150867) (lf 3522847)) (node (lf 47832447000599) (lf 32439284424723) (lf 977398781112287384) (lf 3359063)) (node (lf 12550643867) (lf 94300641405253634983526424) (lf 8121032807) (lf 102264245534736))) (node (node (node (lf 9740205152083657170950) (lf 117659958689846) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540203047) (lf 4899528713) (lf 136904768684216)) (node (lf 1225005488064806924) (lf 90673421238059478307651596) (lf 14564368595) (lf 3408175)) (node (lf 100615985488019) (lf 8929043885775664726162) (lf 1810525) (lf 3228003)) (node (lf 10478164998020038606868) (lf 136901614182553) (lf 15906463915) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 12885729344) (lf 5033517067) (lf 5033517067)) (lf 6715398561535624495238) (lf 1486229663507824650) (lf 3285391)) (node (lf 5570207763) (lf 96218744414351) (lf 1540278906820018198) (lf 3211577)) (node (lf 10330573028832560988180) (lf 16443154581) (lf 2883676) (lf 3441009)) (node (lf 88521357615255) (lf 102816283967642) (lf 1958119) (lf 133051376877596)))) (node (node (node (node (lf 1204359) (lf 12483584058) (lf 1204359) (lf 1204359)) (lf 864779649745649816) (lf 581699) (lf 134156727894194)) (node (node (lf 95118293082253) (lf 16644874360) (lf 95118293082253) (lf 95118293082253)) (lf 15637815465) (lf 22414966798) (lf 3522841)) (node (lf 10182981059645284720658) (lf 97318524493969) (lf 66526426865689) (lf 3162443)) (node (lf 32437673631771) (lf 35737953558553) (lf 131407277777123) (lf 3244411))) (node (node (node (lf 4765048839) (lf 102266258800686) (lf 4765048839) (lf 4765048839)) (lf 1482915) (lf 5839052807) (lf 9150688575524852891828)) (node (lf 87420906365067) (lf 12550791339) (lf 14430134419) (lf 3260709)) (node (lf 47830836371463) (lf 92487031319405306755432466) (lf 14967087259) (lf 3539287)) (node (lf 10671579275) (lf 106115288719529) (lf 8121032745) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 133053121708086) (lf 110511187370119) (lf 110511187370119)) (lf 88859811084653856798556166) (lf 14027399367) (lf 16443613405)) (node (lf 97317584773263) (lf 11879686285) (lf 14832836821) (lf 3522863)) (node (lf 118208171532423) (lf 4094074931) (lf 1810645) (lf 3359079)) (node (lf 720662262378037388) (lf 1531963) (lf 15235375275) (lf 136349643374616))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 1384489) (lf 6241755211) (lf 3449251)) (node (lf 5570256915) (lf 1071953480082833550) (lf 119311441649815) (lf 3522875)) (node (lf 119307280507029) (lf 31339772698647) (lf 13060808269526108487714) (lf 3539313)) (node (lf 720663361889681550) (lf 35738222026781) (lf 202317388120112) (lf 95668115193886)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 696397) (lf 66528306159701)) (node (lf 1171471) (lf 1400875) (lf 14027423888) (lf 3391773)) (node (lf 954848893111279762) (lf 864788446912544936) (lf 103972048106303450790821912) (lf 3391821)) (node (lf 87421711769747) (lf 66524279136281) (lf 131407143526567) (lf 3383707))) (node (node (node (lf 13355786375) (lf 11677769774) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 118210990497927) (lf 1693419988130267192)) (node (lf 96217938927759) (lf 4094009387) (lf 1744981) (lf 3211559)) (node (lf 100615582834835) (lf 102816485367955) (lf 14967005387) (lf 3375457)) (node (lf 6862900449933387776138) (lf 136901614297257) (lf 136904835670185) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 117660227125306) (lf 1138699) (lf 1138699)) (lf 127005338443943) (lf 14564335817) (lf 1933532)) (node (lf 7674566190327676371080) (lf 26941189316623) (lf 14832803989) (lf 3326259)) (node (lf 7895918115861830975622) (lf 4094074901) (lf 14832803997) (lf 3539303)) (node (lf 990878240020267148) (lf 3959840811) (lf 129757540335786) (lf 95667980976156))) (node (node (node (lf 13624270987) (lf 16241279043) (lf 13624270987) (lf 13624270987)) (lf 3825606697) (lf 7315496973) (lf 3383707)) (node (lf 10403094675) (lf 3288719405) (lf 999917878962176150) (lf 3408193)) (node (lf 119307817394325) (lf 1396146124410372118) (lf 860261) (lf 3309941)) (node (lf 999886538786652302) (lf 1581121) (lf 7852679267) (lf 10603749406)))) (node (node (node (node (lf 1543577607) (lf 1876131) (lf 1543577607) (lf 1543577607)) (lf 811043) (lf 1876169) (lf 136905641320629)) (node (lf 3154255887) (lf 10994520700901422022666) (lf 47834460741651) (lf 3408159)) (node (lf 17044108140563) (lf 864788446778294416) (lf 119311441666201) (lf 3490127)) (node (lf 102814874558611) (lf 35737953443865) (lf 1044962122311188646) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 136351119769646) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 126457260597382) (lf 136905641238713)) (node (lf 783705509597364358) (lf 7315267629) (lf 6241853525) (lf 3244331)) (node (lf 118208171548823) (lf 133603213631667) (lf 122060556353690) (lf 3490145)) (node (lf 51129237069837) (lf 136901614280857) (lf 16040960203) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 133053390143546) (lf 2885804043) (lf 2885804043)) (lf 100617059360903) (lf 15638012041) (lf 3162371)) (node (lf 7674638256168252833928) (lf 1360113478899384334) (lf 48934106488855) (lf 3473719)) (node (lf 7896026205551422750854) (lf 12148170901) (lf 14967038111) (lf 3342701)) (node (lf 157232243359766) (lf 102816351084699) (lf 1639370194458083372) (lf 10469531676))) (node (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (lf 7046897705) (lf 13758980237) (lf 3457297)) (node (lf 12013723795) (lf 4362477615) (lf 1777753) (lf 3522881)) (node (lf 7969714099905612644488) (lf 101167352135846) (lf 1908965) (lf 3424633)) (node (lf 88521357598865) (lf 175926223011888) (lf 7718330451) (lf 126454441230366))))) (node (node (node (node (node (lf 155659) (lf 12214255651) (lf 155659) (lf 155659)) (lf 106113677893777) (lf 12953518240) (lf 134706483585203)) (node (node (lf 42334217805837) (lf 16241279077) (lf 42334217805837) (lf 42334217805837)) (lf 15637749927) (lf 15906480269) (lf 3162391)) (node (lf 7748434236364146507923) (lf 106114751783085) (lf 66526426882073) (lf 3293509)) (node (lf 1269787) (lf 35737953558581) (lf 1612345848116297766) (lf 3162491))) (node (node (node (lf 4764852231) (lf 16643981347) (lf 4764852231) (lf 4764852231)) (lf 10773348927599370633250) (lf 5839069255) (lf 16712114357)) (node (lf 2080497671) (lf 12550774955) (lf 133605092925651) (lf 3178789)) (node (lf 30238650327059) (lf 63225878470707) (lf 1117012018828214424) (lf 3424599)) (node (lf 102815008776339) (lf 106115288719541) (lf 7047274569) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 12214640694) (lf 84122371432583) (lf 84122371432583)) (lf 56628003266567) (lf 7047159881) (lf 1121530463204868280)) (node (lf 1225005488064806920) (lf 11879686315) (lf 14832804051) (lf 3440943)) (node (lf 118208171532435) (lf 8929061900174174208146) (lf 6241820701) (lf 3260771)) (node (lf 10478164998020038606860) (lf 7084382990303170461848) (lf 16040878283) (lf 15369175064))) (node (node (node (lf 80396297311661228071944203) (lf 15369502784) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8486322024707362447522) (lf 1679563) (lf 3293443)) (node (lf 1812127763) (lf 1071953480082866342) (lf 119311441748167) (lf 3277113)) (node (lf 10330573028832560988168) (lf 1098979476296319124) (lf 2883672) (lf 3457393)) (node (lf 88521357615247) (lf 102816283967642) (lf 1958063) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (lf 864779649745649808) (lf 614467) (lf 134156727763122)) (node (node (lf 112710479126669) (lf 133056342933606) (lf 112710479126669) (lf 112710479126669)) (lf 12416524425) (lf 22414934030) (lf 3244315)) (node (lf 86321931657363) (lf 106114751783057) (lf 8120901705) (lf 3244363)) (node (lf 32437673615379) (lf 66524816023607) (lf 131407277777095) (lf 3277179))) (node (node (node (lf 9597689991) (lf 105564793733166) (lf 9597689991) (lf 9597689991)) (lf 1417385) (lf 6912794631) (lf 2039929)) (node (lf 96216999387275) (lf 11745452171) (lf 133605092909203) (lf 3309861)) (node (lf 47832447049751) (lf 102816619602099) (lf 14832787659) (lf 3211609)) (node (lf 12550660251) (lf 106115288719513) (lf 108807751456828358694338600) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 88859811120682653817520134) (lf 14564270279) (lf 16376496348)) (node (lf 97317584773261) (lf 15906250925) (lf 16443449557) (lf 3162419)) (node (lf 118209782210711) (lf 7852171315) (lf 1810637) (lf 3424615)) (node (lf 8117288054694580748428) (lf 4094124083) (lf 130857723248842) (lf 86871887822876))) (node (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (lf 3825541159) (lf 7315497035) (lf 3482023)) (node (lf 5570453523) (lf 1071952929991475342) (lf 122609976533143) (lf 3277117)) (node (lf 101715631349911) (lf 1396146674501828646) (lf 16309346531) (lf 3359091)) (node (lf 999887088878043286) (lf 35738221977629) (lf 24696946736) (lf 100066161770526)))) (node (node (node (node (lf 89070240874630) (lf 14362001443) (lf 89070240874630) (lf 89070240874630)) (lf 319523) (lf 11953940565911115726914) (lf 13724904574675183108148)) (node (lf 25839664226315) (lf 32438747504683) (lf 14027391120) (lf 3440925)) (node (lf 954862087250813074) (lf 797232803100295312) (lf 136903762043093) (lf 3359055)) (node (lf 87421711769739) (lf 35737953542169) (lf 1071984270166999238) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 15369355310) (lf 10134610055) (lf 10134610055)) (lf 1876141) (lf 127007083520135) (lf 1693419988130136120)) (node (lf 96217938911371) (lf 3020251149) (lf 5973385299) (lf 3309863)) (node (lf 118207768879251) (lf 133603213615283) (lf 14967005339) (lf 3408225)) (node (lf 1286173) (lf 136901614297241) (lf 1049465172316979368) (lf 10200834072))) (node (node (node (lf 1812045835) (lf 12483076154) (lf 1812045835) (lf 1812045835)) (lf 100616656707719) (lf 15638077641) (lf 16376496348)) (node (lf 7674638247921714299016) (lf 11142049619144025096206) (lf 16443416725) (lf 3359031)) (node (lf 7896026205551489900690) (lf 7852236853) (lf 14832738461) (lf 3342697)) (node (lf 990879889489035404) (lf 3959840795) (lf 130857051963562) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 16643981379) (lf 11476885643) (lf 11476885643)) (lf 3288670217) (lf 12249124504285601153036) (lf 3260681)) (node (lf 12013707411) (lf 35737416622121) (lf 972895731106496662) (lf 3440961)) (node (lf 119307280490633) (lf 101717107957927) (lf 893029) (lf 3342709)) (node (lf 88521357631641) (lf 35738222010417) (lf 7852679251) (lf 117658348077086)))) (node (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 1368227) (lf 1745101) (lf 16443662549)) (node (lf 25840603750411) (lf 102816082665643) (lf 63227757748243) (lf 3440927)) (node (lf 47830433718291) (lf 1466419) (lf 136903762043033) (lf 3539279)) (node (lf 10537361555) (lf 66524816023593) (lf 1071984270166769830) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 102266795671606) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 126458200121478) (lf 136905574121688)) (node (lf 783713206245908618) (lf 4094009357) (lf 7852466261) (lf 3309867)) (node (lf 100615582834823) (lf 133602945163411) (lf 122060556288154) (lf 3514795)) (node (lf 51131384569883) (lf 106115288604825) (lf 16040960171) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 136351925076026) (lf 5033287691) (lf 5033287691)) (lf 127005875364007) (lf 8560262142083443769480) (lf 3187075)) (node (lf 1204243) (lf 1360112928808026126) (lf 1540279456911474758) (lf 3506487)) (node (lf 1253401) (lf 16443154611) (lf 23623073880) (lf 3285391)) (node (lf 157232243359758) (lf 12550815914) (lf 1941709) (lf 117658213859356))) (node (node (node (lf 15944059559947) (lf 133055269191766) (lf 15944059559947) (lf 15944059559947)) (lf 7046766601) (lf 14832771277) (lf 3490065)) (node (lf 14161207443) (lf 3288719377) (lf 5973401685) (lf 3547567)) (node (lf 7969822190145161576596) (lf 101167352135830) (lf 1941733) (lf 3449251)) (node (lf 106113677910169) (lf 175926222979120) (lf 7718330419) (lf 133051511095326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12215148598) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677861009) (lf 12953452704) (lf 133605898215603)) (node (node (lf 86321394720907) (lf 16242221170) (lf 86321394720907) (lf 86321394720907)) (lf 12416589993) (lf 5033746447) (lf 3293463)) (node (lf 15944596496403) (lf 97318524526737) (lf 8120901717) (lf 3342661)) (node (lf 17044376608787) (lf 66524279136309) (lf 1612345848116068390) (lf 3187075))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (lf 1384611) (lf 6912811079) (lf 136905641074869)) (node (lf 3154239495) (lf 11611234443) (lf 16309199059) (lf 3195173)) (node (lf 47830836371475) (lf 63225610002451) (lf 14967087315) (lf 3473751)) (node (lf 10671579283) (lf 101717107974297) (lf 66527500754985) (lf 9664225296))) (node (node (node (lf 110510650499207) (lf 15369420854) (lf 110510650499207) (lf 110510650499207)) (lf 56628540137479) (lf 5973286921) (lf 942139)) (node (lf 79724190736521) (lf 11611234445) (lf 16443416787) (lf 3457327)) (node (lf 118209782145171) (lf 1482805) (lf 6241755165) (lf 3309923)) (node (lf 121506840682651) (lf 9150418326558640242840) (lf 16040878251) (lf 126454038577176))) (node (node (node (lf 9597722763) (lf 126456722931776) (lf 9597722763) (lf 9597722763)) (lf 8486285992611741450374) (lf 1663115) (lf 3326211)) (node (lf 5570224147) (lf 8781442908838841073806) (lf 119311441748119) (lf 3359035)) (node (lf 88520954929301) (lf 1499191) (lf 23623073880) (lf 3482023)) (node (lf 122606352326811) (lf 35738222026805) (lf 16040911023) (lf 10603487262)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (lf 864779649745617040) (lf 680003) (lf 133605831098546)) (node (node (lf 918828891648401546) (lf 136354877866086) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637881001) (lf 183623408467982) (lf 3277083)) (node (lf 99516339658901) (lf 106114751766673) (lf 5973286937) (lf 3293515)) (node (lf 32437673615371) (lf 31339772715033) (lf 131407277777063) (lf 3342715))) (node (node (node (lf 10134560903) (lf 11677491246) (lf 10134560903) (lf 10134560903)) (lf 1482921) (lf 98531217821732469624815622) (lf 66527500640313)) (node (lf 87420906365063) (lf 12550758539) (lf 16309182611) (lf 3326245)) (node (lf 84023517438318590189256710) (lf 100617462112403) (lf 14832787611) (lf 3244381)) (node (lf 12550627475) (lf 136902151184567) (lf 136904835915977) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 105565599039546) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 15638012103) (lf 1999084)) (node (lf 97317584773257) (lf 15906218125) (lf 14564368533) (lf 3277107)) (node (lf 118209782145159) (lf 4094107701) (lf 14832738461) (lf 3457383)) (node (lf 990879889489084564) (lf 4094124075) (lf 130857723248810) (lf 10469269532))) (node (node (node (lf 10403045515) (lf 827459) (lf 10403045515) (lf 10403045515)) (lf 2751782921) (lf 7315628109) (lf 3514795)) (node (lf 82814444134824463330082835) (lf 1450033) (lf 999917878962176198) (lf 3350935)) (node (lf 119307817394327) (lf 1396146674501828630) (lf 1089997568963535010) (lf 3178869)) (node (lf 999887088878043278) (lf 35738221912093) (lf 24696913968) (lf 102265185058846)))) (node (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 352291) (lf 1679561) (lf 16712114419)) (node (lf 25840603766799) (lf 32438747488267) (lf 1728595) (lf 3522845)) (node (lf 954862087519248530) (lf 864788446912544912) (lf 119311441764505) (lf 3440975)) (node (lf 102815008792731) (lf 66524816023605) (lf 1071984270166999206) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 1876149) (lf 127008023044231) (lf 1693419987324829752)) (node (lf 96217938911367) (lf 7315234859) (lf 6241820755) (lf 3326247)) (node (lf 87421443301511) (lf 133602810945683) (lf 14966939803) (lf 3440993)) (node (lf 33537051025429) (lf 106115288703129) (lf 1117020815994978472) (lf 10939990040))) (node (node (node (lf 2885787659) (lf 15369453626) (lf 2885787659) (lf 2885787659)) (lf 127005875314855) (lf 15638143177) (lf 1958111)) (node (lf 7674638256168252850316) (lf 1360113478899417126) (lf 1761367) (lf 3408183)) (node (lf 7896026202252887867526) (lf 7852171285) (lf 1827031) (lf 3244397)) (node (lf 1302559) (lf 3959775259) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 14362124374) (lf 13624369291) (lf 13624369291)) (lf 7046832169) (lf 14832738507) (lf 3326217)) (node (lf 14161191059) (lf 3288719401) (lf 999917878962077846) (lf 3473729)) (node (lf 119309428072601) (lf 101717107957911) (lf 958565) (lf 3252619)) (node (lf 88521357631633) (lf 1441187618913452080) (lf 7852679219) (lf 10604027934)))) (node (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 1400995) (lf 1876181) (lf 16443662517)) (node (lf 2080497675) (lf 96218878664843) (lf 12470512451469814947906) (lf 3473695)) (node (lf 30238650343447) (lf 32439284441139) (lf 136903762026649) (lf 3293523)) (node (lf 102814874558603) (lf 66524816023577) (lf 1071983720075411622) (lf 95667175669776))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (lf 56628540153895) (lf 1646665) (lf 136905574121656)) (node (lf 783713206245908614) (lf 7315365933) (lf 5973385237) (lf 3375405)) (node (lf 118207768879239) (lf 133603213598867) (lf 120960373571738) (lf 3539297)) (node (lf 51131384569869) (lf 136902151184553) (lf 15906660555) (lf 105563317338136))) (node (node (node (lf 2885902347) (lf 12885450816) (lf 2885902347) (lf 2885902347)) (lf 127005338427527) (lf 1663051) (lf 3227907)) (node (lf 1812111379) (lf 97318524510375) (lf 1540279456911474710) (lf 3522871)) (node (lf 48929945346057) (lf 12416622741) (lf 23623073880) (lf 3375473)) (node (lf 157232243326990) (lf 12550815898) (lf 1941677) (lf 10469810204))) (node (node (node (lf 42334217674763) (lf 136353804124246) (lf 42334217674763) (lf 42334217674763)) (lf 11879653543) (lf 15906513101) (lf 3522833)) (node (lf 12013756563) (lf 4362477613) (lf 5973401673) (lf 3178821)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 2007269) (lf 3473785)) (node (lf 106113677910161) (lf 106115288670369) (lf 7718199347) (lf 136350046027806))))) (node (node (node (node (node (lf 1138823) (lf 12482723875) (lf 1138823) (lf 1138823)) (lf 725166411895472272) (lf 106115221553312) (lf 134156727894226)) (node (node (lf 112710479093899) (lf 16643981413) (lf 112710479093899) (lf 112710479093899)) (lf 11879653513) (lf 22414966854) (lf 3490073)) (node (lf 29139004497941) (lf 106114751783081) (lf 5973385241) (lf 3162439)) (node (lf 17044376608779) (lf 35737953558569) (lf 1612345298024710182) (lf 3219847))) (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 6912925767) (lf 16443416757)) (node (lf 3154370575) (lf 102816082649227) (lf 16309215443) (lf 3227941)) (node (lf 30238650327047) (lf 92487031301390908245950482) (lf 14967087307) (lf 3490135)) (node (lf 102815008776331) (lf 136901614297269) (lf 8121032777) (lf 117657408552976))) (node (node (node (lf 92919001325703) (lf 126456051843126) (lf 92919001325703) (lf 92919001325703)) (lf 88858040197222780681601030) (lf 7047028745) (lf 25368084538)) (node (lf 88520417992841) (lf 15906218155) (lf 14295916693) (lf 3506479)) (node (lf 100615985488007) (lf 3825639475) (lf 1567303803253391388) (lf 3342691)) (node (lf 121506840682645) (lf 9150449853405299277976) (lf 16040681643) (lf 133051108442136))) (node (node (node (lf 10403029131) (lf 133053792796736) (lf 10403029131) (lf 10403029131)) (lf 8486322021408760414342) (lf 1679437) (lf 3350935)) (node (lf 3422773267) (lf 1071953480082866318) (lf 122610110881943) (lf 3391803)) (node (lf 101715094462613) (lf 31339772796951) (lf 1859683) (lf 3506545)) (node (lf 122606352326807) (lf 35738222026797) (lf 24696946792) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 548899) (lf 1335435) (lf 1335435)) (lf 864779649611399312) (lf 811075) (lf 2007157)) (node (node (lf 918828892453707914) (lf 136355683172466) (lf 918828892453707914) (lf 918828892453707914)) (lf 8560118009301034123400) (lf 14027423944) (lf 3326235)) (node (lf 117108525703317) (lf 106114751733905) (lf 8120901657) (lf 3342667)) (node (lf 10404224881745549475850) (lf 66524279136297) (lf 131407143526599) (lf 3416479))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (lf 1876137) (lf 127008023060679) (lf 1693419988130267224)) (node (lf 96216999387271) (lf 6862972516324592599178) (lf 1089988771796639890) (lf 3162407)) (node (lf 87421443301523) (lf 133602945179827) (lf 14832722075) (lf 3318163)) (node (lf 12550627467) (lf 101717107875993) (lf 136904835915945) (lf 85772107743256))) (node (node (node (lf 110512261243017) (lf 12482797626) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196615) (lf 13490512009) (lf 1999068)) (node (lf 6493974569610265067656) (lf 1433647) (lf 16443482325) (lf 3309875)) (node (lf 6715326495144419672198) (lf 7852204085) (lf 1810589) (lf 3506535)) (node (lf 990879889489084556) (lf 4094124059) (lf 130857723052202) (lf 10940022812))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 7046766631) (lf 6241755149) (lf 3547567)) (node (lf 10134659219) (lf 35737416622125) (lf 8191327264458147414166) (lf 3375425)) (node (lf 101715631349909) (lf 1396146674501730326) (lf 827491) (lf 3277173)) (node (lf 999887088878010510) (lf 11658617006051033448476) (lf 1990771) (lf 105563719991326)))) (node (node (node (node (lf 1006706695) (lf 1335397) (lf 1006706695) (lf 1006706695)) (lf 417827) (lf 1745097) (lf 136905641320661)) (node (lf 2080514063) (lf 10994466657705893576714) (lf 63227757764691) (lf 3359007)) (node (lf 1237015) (lf 864788446912512144) (lf 136903762043081) (lf 3457359)) (node (lf 10671595675) (lf 66524279119897) (lf 8781695141208057757862) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 133052584837166) (lf 13355835527) (lf 13355835527)) (lf 1026919682631073954) (lf 117661167575174) (lf 136905641238745)) (node (lf 711647915559436422) (lf 4094042157) (lf 7852433491) (lf 3162411)) (node (lf 100615985504407) (lf 102816619585683) (lf 122060556353738) (lf 3473761)) (node (lf 33537051025421) (lf 136902151184565) (lf 16040960227) (lf 95667712540696))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 127004935774343) (lf 14564270217) (lf 1949918)) (node (lf 7674638256168252850312) (lf 1360113478899417102) (lf 48934106587159) (lf 3424567)) (node (lf 7896026205551489900678) (lf 12416622771) (lf 1826975) (lf 3309933)) (node (lf 17044242358287) (lf 11584825526706189451290) (lf 7315497005) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 15369683030) (lf 13624500363) (lf 13624500363)) (lf 3825541129) (lf 15906480331) (lf 3391755)) (node (lf 10403111059) (lf 35737416622097) (lf 999917328870719638) (lf 3506497)) (node (lf 6789122479188201341064) (lf 100617327796375) (lf 1876195) (lf 3375481)) (node (lf 106113677910173) (lf 175926223011896) (lf 64329148424243) (lf 15369224222)))) (node (node (node (node (lf 1543626759) (lf 16241279011) (lf 1543626759) (lf 1543626759)) (lf 1466531) (lf 125358554317000) (lf 134706483601589)) (node (lf 3154239499) (lf 11745468587) (lf 12470512450370236071954) (lf 3490079)) (node (lf 47830836387863) (lf 63225610018867) (lf 136903761928345) (lf 3342675)) (node (lf 10537361547) (lf 94298575369917379513745432) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 12214362166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239724199943) (lf 5973286983) (lf 136905573990584)) (node (lf 783713206178758790) (lf 7315234829) (lf 7852433429) (lf 3359023)) (node (lf 118209782161559) (lf 6863008549520194945170) (lf 122059885199514) (lf 3162467)) (node (lf 10478020865789331144716) (lf 136902151184537) (lf 15906660523) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 117660629778496) (lf 5033385995) (lf 5033385995)) (lf 127005875298439) (lf 5167996939) (lf 3260675)) (node (lf 3422724115) (lf 97318524477583) (lf 1540279456911376406) (lf 3178809)) (node (lf 48932092846089) (lf 16443187381) (lf 23623073880) (lf 3408241)) (node (lf 1288046537603203086) (lf 12550750362) (lf 15906480301) (lf 126454307012636))) (node (node (node (lf 24740957921293) (lf 15435874405) (lf 24740957921293) (lf 24740957921293)) (lf 12416524455) (lf 15906611405) (lf 3391763)) (node (lf 14161240211) (lf 4362477609) (lf 8120901719) (lf 3195205)) (node (lf 7969822190145161576584) (lf 100617260679318) (lf 1892455) (lf 3506553)) (node (lf 88521223381137) (lf 106115221553312) (lf 13651113095330339110962) (lf 11677319203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1762448c4a709d9 0xc0441548938ae6 0xbe43d1489585f6 0x107a44ac8950f3a) (w 0x22542f6489788a2 0x226e04a82d69133 0x1bbc44ec7910e91 0x22863c88696913f)) (q (w 0x22960ec88a38dde 0x1f12453c77b0d85 0x22ae2d088a98a1e 0xf72456c7910ddd) (w 0x19bc37c48af81ee 0x2232458c3fb0df3 0x19b437b48a99152 0xf72459c69f07f6))) (q (q (w 0x1dec3bc48b58306 0x1d8245cc6f3116f 0x148a45dc7790ef6 0x19bc3c048bd88a2) (w 0x164a45fc6a10c66 0x146420f48c18ad6 0x23163c886be9187 0x1de4463c77b0e69)) (q (w 0x18cc464c5630ef3 0x23362d0862e9197 0x774467c8a10e61 0x234e3c8877691a3) (w 0x1dda46ac7910e61 0x16844668581113a 0x1b963c886e491af 0x88c381872f0d55)))) (q (q (q (w 0x19ac3a648d98826 0x22b645686be91b7 0x16d246ec8d30da5 0x129c29b48df8506) (w 0x238e3c8875c91c3 0x1a82472c7790c65 0x1dd43aa46a18cde 0x88c2ec86a70eab)) (q (w 0x17643aa870091cf 0x1cec33d45d98826 0x1d5615482ea8cf7 0xf7a474c24105a9) (w 0xb5c0c188eb8522 0x19c434b86bf03b6 0x4ec12c837c8ce3 0x23b60c183de8d7f))) (q (q (w 0xfea477c33907b5 0x1d9434e48f185f2 0xaa43f648f38d8a 0x4f427a48f58fd2) (w 0x22662d0889891ef 0x23e62b1862d0bd9 0x1bbc398875d07f6 0x87c19e801291f7)) (q (w 0x1a8c3c286ca91fb 0x7c2193c223064e 0xe2c1b546cb8296 0xbd42d485e891ff) (w 0x112422884f49203 0x18d445d85e89207 0x241e47981da920b 0xf341e7890985b6))))) (q (q (q (q (w 0x243608e81dc9217 0x1932487c357067d 0x96c2ca4911858e 0x146e28d86409227) (w 0x77248ac6150c15 0x8da48bc3f91146 0x4e40f74919876a 0x247640a80129237)) (q (w 0x1bdc48fc73b0e71 0x1c5a491c5611243 0x1cec38c47178eca 0x1b5a492c6c70e33) (w 0x233c2b049278cd2 0x66c0cf80129253 0x1b9e3c786e69257 0x24ae0d088091255))) (q (q (w 0x4a496c92307f1 0x2024009480d901a 0x194416584049013 0x24661dd8918925f) (w 0xb8a461c5151185 0x24841fc493184b6 0x1b1633586c49267 0x193249ac6f505b2)) (q (w 0x4a49bc57b0afa 0x24e620f88199032 0x24ee0d281a90025 0x18ca49ec7910da5) (w 0x24f4377493f9172 0x1b6a4a1c36f1283 0x1a7c1b789458cda 0x15ec2be864a928f)))) (q (q (q (w 0x252e3bd87229293 0x253e26f894d8d36 0x1ddc4a8c7910e41 0x2556493869a92a7) (w 0x255e2f6866f0ed1 0x256634f894506e1 0x4a4adc0f702b1 0x19bc364495d900a)) (q (w 0x25864a5871492bf 0x10124b1c48b09be 0xe2c43e49658606 0xdfa4b3c85f1082) (w 0x152c20f496984b6 0x210427f884a92d7 0x25be4a8873092db 0x1a92336c66d0d3d))) (q (q (w 0x1a7e11186e10f0e 0x1b324b8c1a70025 0x198635483290cc2 0x1b3643b8815046d) (w 0xf6a4b9c6fd0825 0x24624bac21d043e 0x1ab248cc975126e 0xbaa333c2230cce)) (q (w 0xdcc00986ad80da 0xa6c1ef83db01fa 0x25de09781ea92eb 0x185431f49798346) (w 0x205640a897092f7 0xf6a4b8c1af07bd 0xf6a4bec4010586 0x1cc24bfc3dd00e6)))))) (q (q (q (q (q (w 0x25e40094981918a 0x7c2402c83b100a 0x12a427849838356 0x86c10f837e930b) (w 0x262615485ce930f 0x17324c5c6150c11 0x24d41fc498d8ad6 0x26460d281ea931f)) (q (w 0x1c4a4c9c1a50025 0x265e39889958f22 0x1d2c2c249998916 0x267630a863a9337) (w 0x266a4cfc7170d39 0x229c36b46698cd2 0x229e4a781dc8daf 0x166a4cdc77b0e29))) (q (q (w 0xbaa4d0c25b0bca 0xfa43ef49a384b6 0xfa442c49a590ae 0x16842c249a78fc2) (w 0x26ae45981dc9353 0xf7a34fc69f0741 0x1ab632a82a70d5a 0x4a4d6c8010025)) (q (w 0x258c42f4987930e 0x26be1ac811492c7 0x181a2a6c54d0395 0xb9a4d8c5770afa) (w 0x23cc0ee49b3854e 0x86c13249b585b2 0x1fe40c487de84cb 0x15f431e49b790ae)))) (q (q (q (w 0xcdc1bd49b98af2 0x19ac3b149bb8262 0x20bc27f8838937b 0x8ac11883c4937f) (w 0x270e17b83fa9383 0x1daa4e2c1a1040d 0x7cc0f5476b8f22 0xf6a4e4c139138f)) (q (w 0x1de42b249cb8636 0x27361ab83dc8acb 0x19624e7c6d705b5 0x1435189d18f0a) (w 0x167c31849d38446 0x1846308863293ab 0x4524ebc50f0c65 0x22b41fc49d9899a))) (q (q (w 0x196400249db85ae 0x237431a46598cb6 0xe2c3e4465b86de 0x86c13148dd8712) (w 0x277603b853e84c7 0x18ca337c66f0dd1 0xe444eb46e98722 0x1596287856513af)) (q (w 0x161a4efc11703e1 0x15dc2b649e18482 0x19ac36c456d8442 0x1bc03885d293c7) (w 0x279e1c583fa93cb 0x18d24f4c2fb0bd9 0x238c38949eb8b42 0x1bd24f6c5ed11c7))))) (q (q (q (q (w 0x183c325466b8cd6 0x19ae335876293df 0x183c327476387f6 0x27ce1c587ee93e3) (w 0x14dc4b5c54912d5 0x6b4254853e93eb 0x27e6265862893ef 0x25061fb894106d9)) (q (w 0x27ee461813309dd 0xf7a4fec35b0c9d 0x15044f849ff8a5a 0x280e0d685389403) (w 0x1d32502c27d05cd 0x7ec3e0474d93c6 0x278e1b289670722 0x1942503c4c5095d))) (q (q (w 0x6ac1f14a098baa 0x283626786509417 0x1c22507c60f0c65 0xe4443447098f0a) (w 0x284e253853e9423 0x107a50ac77b0e95 0x234c3894a178992 0xe441be883c8e27)) (q (w 0x1b5c16a48d38702 0x286628186328daf 0xc5618b822b0629 0x1d7218bc31b07c5) (w 0x1d341b74a1b927a 0x167c320474d8b0a 0x18fc14685b2943b 0x119429f4a1f8c76)))) (q (q (q (w 0x288e36282d69443 0x992364c9570d91 0xdfc4abc37b04fe 0x1ed63da8012944b) (w 0x104c00289d10df9 0x274648784028dfb 0x289e18e832113a5 0xf12112c2250025)) (q (w 0x28a62028403050a 0x7b2515c453083d 0x159c3044a2d8152 0x28c619c837e945f) (w 0x10da519c33907c5 0x24cc2af4a358896 0x28de39d87669267 0x14ea51cc4a709e1))) (q (q (w 0x23da51dc54b08c6 0x133c30348f79186 0x157a51ec4a50a72 0xa3431f4a3f8a02) (w 0x112c2784a418c76 0x2543cf4a4389ee 0x19841114a45904e 0x291e1a585f50cc3)) (q (w 0x13724c6c5e11319 0x2362524c1d9129a 0x16f43034a4b857e 0x11d429c4a4d8c96) (w 0x47c0ec4a4f8a7e 0x294e19c860c94a3 0x181a52ac32d06f5 0x25540ee4a578ad6))))))) (q (q (q (q (q (q (w 0x180c3144a5986da 0x24fc1fb4a5b86b6 0x29760d583dc927f 0x181c2cf860f0c5d) (w 0x17241f14a5f8b26 0x156a530c1ab0a7e 0x29962448a63932e 0x137c4b7c96f0ac5)) (q (w 0x29a6100840294cf 0x158a535c35b07b5 0x29be0ed8a6d919e 0x6240ec4a71812e) (w 0x2326464863494e7 0x253a53ac5a10a1e 0x29de528811f0a02 0x172a502ca0505d5))) (q (q (w 0x7e40f74a798bb6 0x1ce651b873894f7 0x174a51bc19703d9 0x15ac32a8a7d88ca) (w 0xab430f833e94ff 0x15ac53f86070c1a 0x1eda30fc00d1002 0x45c08e84f30a2a)) (q (w 0x158c4cb848689e7 0xdb44a287268a2b 0x2a0618d8a58928b 0xdb2541c99f03b9) (w 0xe041b6495592aa 0x1d3c2c0859f0c7a 0x137c393873b0db6 0x2a1e18d8827150b)))) (q (q (q (w 0x2a1c28e81210f6d 0x13e4289882f084e 0x181c3058567143e 0x20d441388330c2e) (w 0x1c8c463855e950f 0x4ac544c4df118f 0x1fa42a08427137e 0x15542ab853d105e)) (q (w 0x209c30f8835150e 0x2a2e53681d8950f 0x2a3630b8513143d 0x1e443ae85a10bcd) (w 0x20e40ec85d50d2e 0x15643f484f3151a 0x2a12279c8351066 0x13e428e87b70242))) (q (q (w 0x185c305831b143e 0x1a5e41388351066 0x4ac542c94f03b1 0x60c0d487e9151f) (w 0x109c34b882f137e 0x60c41384f3105e 0x2a1c03985d30ace 0x187c41a84390caa)) (q (w 0x185c52b8a8c89e7 0x1a5e1568a328c3f 0x15ac543c61b0c0d 0x2a4630d860a951b) (w 0x152429e4a938672 0x2a5e08f8a8a952b 0x1fa254cc3ab0805 0x14743db893b14ee))))) (q (q (q (q (w 0x20cc4008617143e 0x2a3441a84270306 0x160413782469277 0x1c9c39d874f0b0e) (w 0x1acc38f849f09b6 0x198c332872f0dda 0x20b40948125000a 0x1443f48a850ffe)) (q (w 0x6a441784270306 0xd9425885ef137e 0x195403985d30ace 0x2a5449d8a8d106a) (w 0x9be2798555105e 0x9bc258c5bd150d 0x2a5407e8a9084df 0x12c4400826f0026))) (q (q (w 0x13ce1d6840284df 0x14f43f4818314ed 0x1edc41784270aae 0x187c50f851d0992) (w 0x185e41a88330c2e 0x94c30fc3af06f9 0x2a46069879c9277 0x74a382c7050825)) (q (w 0x43c0ff8237059a 0x1edc3ce813b1276 0x6c42948a7714e2 0x20cc4008a950306) (w 0x155c3f48009000e 0x2a4c30d860b065e 0x20064178427104e 0x157a549c18303b1)))) (q (q (q (w 0x2a4c29e4a958a82 0x1dec398869b152a 0x137c39087230f22 0x20042ab87e90256) (w 0x15544178427137e 0x12c441a826f0c2e 0x159c2e9426f951a 0x185e46a86d28963)) (q (w 0x1b4e08e836d0abe 0x1c9a390c12114cd 0x22ec2f347238e76 0x20d42d088cd0e4f) (w 0x1b7637d86dc8ef7 0x2006276803b09e1 0x181c46ac5b70cad 0x156a137c26f0c36))) (q (q (w 0x179a54dc5e70e72 0xdc254ec48711c6 0x10e42764a9f8dba 0xe41324aa19002) (w 0x107a551c37906f6 0x20cc1378aa58bb6 0x2a9e09581d884df 0x20cc2ed84a5083d)) (q (w 0x16842c0426f84de 0x2aae142837c9553 0x2ab639a894b09b9 0xdfa557c3a906f1) (w 0x1902558c59d0076 0x2ace2d7859504fe 0x16bc55ac2550b29 0x1c063808412956f)))))) (q (q (q (q (q (w 0x164c2ca803d086d 0x164c46f859c9573 0x2aee30a864a91bf 0x2af6148845d0b9d) (w 0x20cc20f846313e9 0x2b0614185b2957f 0x2b0e30c832f0c15 0x20cc562c96b1575)) (q (w 0x1c0c2094ac784de 0x156c2a0864a8e07 0x1d2430787910e62 0x20d42d0858111ae) (w 0x23342a089ee91af 0x27be39887770ab6 0x1414564c2b90bb1 0x27bc2f385ed0a16))) (q (q (w 0x1684418882d0eba 0x2b2e3bc862e93df 0x19342a0860f0ab6 0x1e444f74acd8ca2) (w 0x159c21385810e92 0x155441784630b96 0x20e42d08abf0caa 0x119c41a826f158e)) (q (w 0x1eda233c833083e 0x13e428784f10266 0x1e4630a864c8e93 0x12244f7c9970ac1) (w 0x158a567c097157f 0x132429b4ad19332 0x2b560d7853e95a7 0x121a56bc5491575)))) (q (q (q (w 0x4ac1b64a6394c6 0x119c1378ad695b3 0x121c38988cc95af 0x2b6e30d84668e27) (w 0x119c13784c90c95 0x26fc46b4add95b6 0x109c30385671072 0x2a8446bc835105e)) (q (w 0x2b7456d8ad704de 0x2b76554883495b7 0x2b7e31a88b907ed 0x235a3a5c99b0e95) (w 0x119c30d826f15ae 0xf72233cadb0aaa 0x109c53148d7832a 0x14fc29c845d0a82))) (q (q (w 0x298e21384869337 0x1942546ca8d08cd 0x20cc546841f08ea 0x1784137856b0b96) (w 0x1b40f7426f88ce 0x254c26d446783d6 0x2a361ce893e88eb 0x122a56bc09703b5)) (q (w 0xe241fd4adb8842 0xdec01c837895c3 0x2b961d6863e95c7 0xd0a4d7c0f3135d) (w 0x86c1304343843e 0x18a62be862884c3 0xaba1a0c21f0681 0x86c13342af843a))))) (q (q (q (q (w 0xcfe10f833e84cf 0x16d22d9c5790b65 0x87c48745b58af2 0x284e2aa8a12921f) (w 0x27e2573c3f11129 0x15f452d49f98afa 0xa5e10a829694b7 0x10b2309c5750c25)) (q (w 0x102c230442d8812 0xa6610a829888c3 0xca22d5c5710b55 0x84c1234329842e) (w 0x127e206849e848f 0x92a24ec40d0939 0x84c124424b8426 0x15a610c85688493))) (q (q (w 0x21f249dc13b1275 0x20944c949e393c6 0x274610f89d09327 0x234a193c217064d) (w 0x15d452348d3873a 0x25d61138974948f 0x12574c5010e41 0x199400246638cc6)) (q (w 0x197632e80048ccb 0x18a002c65f0009 0x19fc07640638cee 0x197e351822281db) (w 0x88a33bc6a50445 0x1aa4111467f8d4e 0x88e35582228d47 0x104a160c6bd0581)))) (q (q (q (w 0x1c4423944138dfe 0x1a963c4864688e7 0x191a353c78b0c8d 0x1e0c32346a98f1a) (w 0x1a463c786908c8f 0x3b2031c78f00c5 0x1e3c23940ed8f1e 0x19e63b2867888e7)) (q (w 0x19f2343c73b0d0d 0x1bec344467d8df6 0x1a5637d86948d13 0x1c1a355c7850e7d) (w 0x1e1434146bd8f0a 0x1abe3c286ae8d07 0x191a35bc7850d6d 0x1e1c33b46478f0a))) (q (q (w 0x104e3c384128cef 0x197237dc7750e81 0x1dd433f465d8eea 0x1bfe3ba87008cff) (w 0x19ca380c75b0e85 0x1d6c00246738eb6 0x1a8e3ad86a2800b 0x1c32342c72f0d09)) (q (w 0x1cbc38e47078e5e 0x198e39786628e1b 0x19d2381c72f0e05 0x1bb434046758dda) (w 0x1a3e376868e8d03 0x1b4235ac6ed0d69 0x1bb433246d18dda 0x86e10d80128ccb)))))))) (q (q (q (q (q (q (q (w 0x4a114c2290025 0x84400942218442 0x87610e80128423 0x4a10fc21f0025) (w 0x20440094227844e 0x1c4640b80128ddb 0x4a38ec7e70025 0x2084009472f903a)) (q (w 0x1cfe3e780128e77 0x4a3a0c8250025 0x2c11b40138f36 0x3e00782368017) (w 0x15a2008c011046d 0x296a11bc56f081e 0x85c5234569898a 0x11d623a88cc8adf))) (q (q (w 0x87a3a1c25f067d 0xfda3adc00f0016 0x3ec512476587d2 0x19ac2f547758012) (w 0x1b3a3c2c3f90f07 0x254c26e46cf8cc6 0x1b741b647878c66 0x1824262860c8f13)) (q (w 0x1e364cf81da8f17 0x494332478f891a 0x17aa3cdc1dd0252 0x19943a347cf937a) (w 0xfec45c86348fcf 0x4400589ac9023 0x1e342444817801e 0x28ba40ec0970f1b)))) (q (q (q (w 0x5041bd48218636 0x97c4d648258676 0x254e21a84f69173 0x1e1a517c421090d) (w 0xef440b47878242 0x172a523c833076e 0x13143274a5b8baa 0x28be51784ec95d7)) (q (w 0x1372576c11709e9 0x17542f34aef8242 0x2bce01a821a95e3 0x18ca3c3c3910f0d) (w 0x25443bb8af593e2 0x2be605681ee95ef 0x26b257dc1ab0a75 0x2bf6278880101ee))) (q (q (w 0x14e407b80751359 0x2bfe27888010a6e 0x4f44d64b018942 0x188432749fb93f6) (w 0x2c160c185389607 0x192a583c1830a75 0x19ac2f64b098c42 0xea4189466b87f6)) (q (w 0x1dd608087749617 0x13da586c3ab14d1 0x20cc40b4b0f806e 0x2c46011842c902f) (w 0x2c4e2a88553083d 0x18c230fc2550c3d 0x2c562d485ed04e2 0x2c5e314835b07b9))))) (q (q (q (q (w 0x121a58cc13909e9 0x2302588c4891622 0x15ac2e548c18bc2 0x184a58ec5e11637) (w 0x181a58fc635069e 0x18ba251c61b0946 0x18743044b1f963e 0x121a591c32f1643)) (q (w 0x7c3324b2588d2 0x2c9e245848700b6 0x137c072849f0e3e 0x1cb42a340e589b6) (w 0x230c57e45478dfe 0x14dc29c846508c6 0x1182396c5551066 0x2bf6245848700b6))) (q (q (w 0x2b224a9c14d12a5 0x2b262f385ed08da 0x20b44188b298b42 0x129c57f4b2b9072) (w 0x199c3a94aff8aaa 0x125446384da8ea7 0x24842af4b2d8842 0x13ba598c3f7165f)) (q (w 0x14432c49fb93f6 0x1cb4217896a9667 0x1cb62aa883309da 0x28e259ac19f1425) (w 0x2743324b37827e 0x108c350870503b6 0x2a2c28a873d024a 0x150c2a280150ac6)))) (q (q (q (w 0x6b43e887e9135a 0x11940c181a10356 0x150429b853908ba 0x2ce63ff882d1062) (w 0x288245cc9bb1171 0x19144148a21835e 0x167c45c859a9677 0x2cf6319862f0702)) (q (w 0x14ea59fc5e10cad 0x2d0e0d78b4188ca 0x22dc26d85f31199 0x2d16398873512a2) (w 0x1c942f888db15b9 0x2ce424a84db08ea 0x20d42138b450ab6 0x26fc4178839167e))) (q (q (w 0x11d641b86451052 0x2ce60d784650a79 0x191441489f11679 0x14f42e083de968f) (w 0x209c0958a930ca2 0x19144148b39168e 0x2bf4593870e968f 0x137c592849b1693)) (q (w 0x22dc5a3842109b6 0x1cd4350899512a2 0x15042b1873d0e62 0xdf25a5c7ff105a) (w 0x209c31983811172 0x136c08b812b0be6 0x2ce45a384211512 0x1cf435086451052)))))) (q (q (q (q (q (w 0x1cd445b873112a2 0x16fc2c948b98ab6 0x17542f383df0b3e 0x2d36307864c968f) (w 0x20a45a38b170c99 0x5f258bc8370c8a 0x18cc1c0837b135e 0x45c09585f3104e)) (q (w 0x112c2278a8909b6 0x153c2948b170842 0x22dc45c854912d6 0x1cdc39a8951137a) (w 0x20cc5a5855b0e62 0x20dc4df882f1072 0x11d42ab87e90caa 0x20c2eb84729173))) (q (q (w 0xe5c0c7865f0a8a 0x2c5431989730d1a 0x126c24b8659000a 0x137424280570be6) (w 0x25444de88b703ba 0x1cdc39987350d42 0x108c214873d0e62 0x47c5338a8b0ac6)) (q (w 0xc6c2ff40058c8a 0xab42e983e30ace 0x108441389f1167a 0x22dc26e84db0256) (w 0x1cc439a89510ed6 0x149429885330ac6 0x143db88b9092a 0x20e43ff882d1062)))) (q (q (q (w 0x191441489bf105e 0x155c3f48655106e 0x149c328400588ea 0x158a1cbc5cb0107) (w 0x20d4239c427168a 0x26fc4178839000a 0x1acc1244005906e 0x12162f984dc88eb)) (q (w 0x23022ffc4330b39 0x97c2ff468d8b3e 0x17842b5833b135a 0x121c2108a5e8bff) (w 0x1cc439a8995116e 0x3f429e845d0ac6 0x1cce2b5860d0bc2 0x29fc23280730a79))) (q (q (w 0xd6c399833f0bfe 0x15ac137860d0c0e 0x179c210868c8bff 0x1cdc4a889bd09b6) (w 0x2c6c2ea85630e62 0x17fc346c4950a62 0x2a7a2ffc5e1167e 0x297c2ce87810472)) (q (w 0x23f441384330256 0x18345298b390636 0x1a342f0856b04de 0x17fc59f85570fd2) (w 0x26fc41788390bc2 0x11342ca45ff800a 0x149c32b468d8b3a 0x178430386491636))))) (q (q (q (q (w 0x167c54d47338ad6 0x2cb458d88c10baa 0x17fc2a087330a56 0x144df882f0bc2) (w 0x45c35081d88bff 0x22e6472855a8ed7 0x164430783790702 0x195c19c8a530c16)) (q (w 0x297e556855e91cb 0x1174526860f0e25 0x1182389c8350a6e 0x394387809d0822) (w 0x2544593818303b6 0x49429e86a1132a 0x299c22e873d0e62 0x155c3f485150ac6))) (q (q (w 0x17bc3ff882d0e26 0x142ff8835084e 0x1c4e41c882f137e 0x39426d84b71199) (w 0x1cd44ca8951116e 0x2936213855b0e62 0x24ca53fc1a107b9 0x18743264aad87d2)) (q (w 0x1c4c2a08a4c962b 0x26fc41c87ff105a 0x17fc41a80050bde 0x1c1c57e4713905e) (w 0x293411b8b250e8a 0x17bc3ff882d15ba 0x136c39288db0e2e 0x20e441a8427092a)))) (q (q (q (w 0x17fc4df8713000a 0x27c43bd4005905e 0x2cfc41c86510baa 0x15822ffc0050aaa) (w 0x265439b875d1656 0x13bc21084870e2e 0x117441a89ad027a 0x14e429b872d035a)) (q (w 0x13d2277c5551686 0x10c427a4713886a 0x20cc2ed841f0e5b 0x20a45a189ad09f2) (w 0x194441b85550c8a 0x12a425089ad027a 0x141428787b709de 0x2d0c2ff84f90a16))) (q (q (w 0x20e441b86451052 0x1fa2277c0050aaa 0x3dc4d681491516 0x9bc22584f7022e) (w 0x14dc03a818309f2 0x13bc2538aff0a72 0x2c7a277c0050aaa 0x1d643b988930822)) (q (w 0xae4138834f0cce 0x22dc2f688cd0c6a 0x2a6c39b8735137a 0x76215cc5a10ab6) (w 0x1d660c485ff9252 0x1edc08b81390fd2 0xae427c850f09e2 0x1ccc2a788350fa2))))))) (q (q (q (q (q (q (w 0x20c43228837094e 0x1cce2a085550ffe 0x179c3bdc5d51599 0x26f459f88350b42) (w 0x27ea3e8c55b0e6e 0x27bc24349fb9066 0x6b429f845d149b 0x27ec2108431135a)) (q (w 0x1f4427c850f0f6e 0x1f424fdc5551676 0x23dc4d647d18a82 0x179c2ea85d1055a) (w 0x2cfc41a856d0b42 0x158439b89bd1066 0x2bc42e84a9b8a82 0x20d42b682ad0b42))) (q (q (w 0x2a6c218842f135a 0x1edc2b08737137a 0x12a429587d10a1e 0x20dc4b5854b13f6) (w 0x20a42a085551066 0x20e400284ef0e66 0x209c1c8836c8fa3 0x209a4fdc31b0672)) (q (w 0x23342b2883511ca 0x22dc4fd860b0c1e 0x1edc39e87350dba 0x13e428c81170ab6) (w 0x15962a084ed09ee 0x20d43ff88310571 0x23962328a128573 0xae43a489ad035e)))) (q (q (q (w 0x25ac2b28431085e 0x20a43e885ef094e 0x155427785410e66 0x1600288391066) (w 0xae630e83330c11 0x13be156819d07bd 0x159629d80ff095d 0x136a399c0fd06f5)) (q (w 0x125426d4749884e 0x27ee15183de8fa3 0xfda54dc33906f1 0x1c244b94acd8702) (w 0x17aa578cafd15bb 0xeb42004aff91c6 0x164c01e8260962f 0xd5c1a14b1b8b2a))) (q (q (w 0x97c58fc37f06fa 0x171c1ef4b25828e 0x155c0d5853b0cae 0x109c3e8899a9657) (w 0x13c40a189ac8fa3 0x266e2ab8b3b1002 0x7c427a809115b5 0x2ce615683de965b)) (q (w 0x12a45968149135a 0x20a40d585571336 0x4bc257499b8c8a 0x24429f87b703e2) (w 0x1f44245845d0a02 0x155c417842714c6 0x266a3e8c951132a 0x20d40d587d10a2e))))) (q (q (q (q (w 0x155c3228829167e 0x20dc419896b0a92 0x1cc42b047d1932a 0x20a459585410fa2) (w 0x20dc00287e90c8a 0x266e231841e8fa3 0x2cae24d812509c1 0x144e28b8513083d)) (q (w 0x26b421784a909d9 0x20cc2318465083e 0x164c2258ab8965b 0x2cf628e841e9677) (w 0x60c54b4b458a3e 0x130428e853d0f6e 0x2c14553451d89f2 0xefc2034b05892a))) (q (q (w 0x132423d88969697 0x11742958a2e88f7 0x15962b28536912f 0x10d42d680390b35) (w 0x118c596841f0e26 0x1942389c5e11066 0xf0440b4a2f8bba 0x167c31d86410c46)) (q (w 0x140427e87b71592 0x20c42b085630972 0x155459f4831905a 0x1942596c82f1593) (w 0xefc3204b4f954a 0x2d4e0cd853896a3 0x109c5aac719090d 0x188c1d3863c96af)))) (q (q (q (w 0x29e62318a7896b3 0x26b25adc6230c9d 0x10d45a1853b035a 0x2ba441785550e26) (w 0x1edc413859b0842 0x19041e083b104fe 0x28bc5ad88170b5e 0x1b4a389c5e11606)) (q (w 0xec43db88270a02 0xa8c18d88170782 0x149c29485cf07ba 0x17842a08381167e) (w 0xd7c3248b2d000a 0x25ac2d686410c76 0x1b4e00288330e26 0x1c5c3b387371061))) (q (q (w 0x209a389ca6316ae 0xf041d887b715d2 0x107c32a8a789063 0x190422e85b10aca) (w 0x20c44198b030e26 0x20d42b6882f084e 0x28bc5ad88170da6 0x1942389c829000a)) (q (w 0x155432b4b038bb6 0xf7c07e8340965b 0x16ec5aec3db16af 0x25c067879c96bf) (w 0x2d7c328479d8122 0x16c432083b1165a 0x15545808b03083e 0x28bc5ad88170e26)))))) (q (q (q (q (q (w 0x191441480051066 0x167c2f34713906e 0xa8c41888169603 0x190431186490ba2) (w 0x2bf42358b010c76 0x27405186650e1e 0x121c2458b2b08ba 0x20d43ff882d084e)) (q (w 0x1cc44a889950da6 0x142b08737137a 0x23c54848318a82 0xa8c1568091012e) (w 0x45c2e882ed03ba 0x2c0427a85d50bda 0x167c226845908a6 0x209c3ce890c9523))) (q (q (w 0xa1414587b70412 0x291c04783c10762 0x174415182ad102e 0x18ec32086230c92) (w 0x20bc2aa88971522 0x1a844ca89bd1062 0x158439e87310e6e 0x15044b5854b0a9e)) (q (w 0x20cc369856d0e26 0x191441487d103aa 0x2a2a369c005106e 0x147c3db811f11da) (w 0x16f42df851d083e 0x194427c88330bb6 0x205c2f085af1676 0x20bc0028b5b145e)))) (q (q (q (w 0x1c4e08f8a668a3b 0x1edc28f8b031679 0x147441a84270e26 0x13e40028833105e) (w 0x1e762f0856c8a3b 0x20cc28e8b030a25 0xa8c2e7451d800a 0x2cfc5a388170a4e)) (q (w 0xdc44138b5904aa 0x20d42f0859b0472 0x13742138a930bfa 0x1a8436e8951137a) (w 0x1cc439b811f0e26 0x156c3db882f0e7a 0x112c28f84550a2e 0x13e428e854112d6))) (q (q (w 0x1f4432288290da6 0x147641b80051066 0xdfa369c6650e1d 0xe9c31f47d1866e) (w 0x20a61d88640902f 0x28d2418c5df0ca1 0x138c13748338076 0x15ac2f0844b1676)) (q (w 0x186440b426f9182 0x225e5598b1a902f 0x158251ac4ad0c19 0x17543264a478e72) (w 0x2a4e08e81d89523 0x2c0623f84770a6d 0x144c580854b1575 0x18fa580c4a70aaa))))) (q (q (q (q (w 0xce41ee4b2b8766 0x1864199860a967b 0x1428b8ac6968f 0x104457e4b618a3a) (w 0x254459380e50e1e 0x2a24398811b132a 0x1504327411b8ab6 0x20d4213811b16c7)) (q (w 0x147c22a87b704de 0x20b45b0882f158e 0x185427c85ef0ffe 0xf7a08dc51d000a) (w 0x1b4c230426f8356 0x16c00f84110932 0x121c24580e509b6 0x2a24398899512a2))) (q (q (w 0x155c0f646d38ab6 0x1ffe52385e68f6f 0x18ec2cf864d0baa 0x1428e811b0c2a) (w 0x1428e861516c6 0x46e19c8aa2800b 0x147611b86ab0cbd 0xaba41ac2890b65)) (q (w 0x188450f4ac7858e 0x188420f4a1f882e 0x2d962ee864c96c3 0x225a577c50115dd) (w 0x107a44bc6410766 0xf72584c96b1612 0x61c3cd4b6781f2 0x1ce42f5479b83b6)))) (q (q (q (w 0x199a5b5c56116d3 0x160a5b6c2fd05fe 0xdb211ec5a5047a 0x4ac0ee45a58bee) (w 0x2dbe10184028bef 0x166a5b8c4a70c0d 0xc3448c4b738b3e 0x1a5a5bac403080a)) (q (w 0x5142784b77835e 0x39c32c4b798956 0x22c439e4b7b8cbe 0x2dfe19e83e296fb) (w 0x179c5c0c7390ac5 0x2e1627f85629707 0x237a5a9c4ad16a5 0x158a5c3c59308aa))) (q (q (w 0xf043204acb9596 0xd4c3184b898b5e 0x1ce639c85ec9717 0x230c58c4b8d8ac6) (w 0x2e3e0a081ea9633 0x29625c8c6230c7d 0x18743274b93823a 0x2e5e08084ae972b)) (q (w 0x10025ccc2cb0c99 0x2da42b14b9b85da 0x2e7e22e8a62973b 0x237a23cc4790119) (w 0x3ec10d48df8ad6 0xe744254ba18072 0x2e9639e85609747 0x8725d3c2a907c5))))))))) (q (q (q (q (q (q (q (q (w 0x15ac2e94ba980e6 0x143c1ce8b309757 0x22b645682d69663 0x2eb60c5818d0cc9) (w 0x2ebe17782f30cbd 0xfda5d8c5c905d5 0x14fa5d9c3e50726 0x3c4ae4bb58356)) (q (w 0xf7a5dbc8450022 0x2c5db4bb98342 0x132c2608606976f 0x2ef605782e89777) (w 0x2eea5dfc2a907bd 0x4bc0f84bc18ad6 0x3fc29b4bc3834a 0x47c4534bc58a76))) (q (q (w 0x2f1e1288594914f 0x12225e4c33307b5 0x21145db4bcb932e 0xc3c1dd8406976f) (w 0x2f3e1da8402979b 0xf725e8c30d0809 0x6640e64bd3867a 0xbe42d0881097ab)) (q (w 0x2cec22a841e9023 0x2f5e2b585e11782 0x2f664ae88fd1469 0xf6a5edc25105c5) (w 0x157a5eec3df01fa 0x1dc43094bdf8e62 0x11ac2f347718696 0x1d743a78719090e)))) (q (q (q (w 0x25ac29c4be1913a 0x2f9611c82d897c7 0xd6c1a04be792be 0x2fae2ea85ea97d3) (w 0x2e862768ba109e9 0x16742cf82390cb5 0xcc10f4bed8b26 0x132429c4bef81f2)) (q (w 0x2fce4af82d697e3 0x1b2416c4bf58522 0x2fc65f8841e97ef 0x13dc278844b17c5) (w 0x250e4a183fa97f3 0xcfa5fdc0f9043d 0x2ff6306860706b6 0x10e24c8c1431321))) (q (q (w 0x13dc2788bff8896 0x1832601c4a91803 0xd6c3064c05894e 0x274a603c4a70c0e) (w 0xcfc3064c098562 0x2fc2603c4a7180e 0x96c1be4bf1949e 0x87410d82ea9817)) (q (w 0x303e0ba820e981b 0x9824a1c3891285 0x30462c9859d0506 0x172a609c3e907f1) (w 0x7aa563c5d3158e 0x153c3ed4c158286 0x30660d481ec982f 0xdea60dc42f083d))))) (q (q (q (q (w 0x994116827f0686 0xbec3d04c1d963e 0xdc41488316983f 0x26e4444431785aa) (w 0x308e35b865e9843 0x2b82612c35b0c99 0x113427a4ae185f2 0x24f41b54c2788aa)) (q (w 0x170c5694c298dde 0x13c401b8bfe95a7 0xd458f4bff89ee 0xdc2ce4c2b983a) (w 0x10bc5f84c2d806a 0x1cf25f8c4f709e2 0x153c29d4bf597ea 0x50448e4c2f832e))) (q (q (w 0x130c29d4c31828e 0x55256acad5095e 0x7c20aac007001a 0xa544e94c339862) (w 0x51c5fd4c358526 0x12ba61bc37d06f2 0x2bac5f144c38986 0x7c261cc4170a92)) (q (w 0x1fc4e94c3b8122 0x176c326407b80f6 0x27fe4ff864e80ff 0x195c61ec5250c9d) (w 0x243c32689ff0b76 0x1fc20f84550c7a 0x185430486070202 0x15ec326407f9776)))) (q (q (q (w 0x1d6a03fc61500fe 0x18ec1ab857916ca 0x40403f863f1482 0x1fe30a86090c0e) (w 0x27fe2e684770ba5 0x30fe04c80a70f2d 0x158a620c4270915 0x4ac26e4bcb9796)) (q (w 0x311608e89aa9887 0x1fcc3fc84271539 0x311e0958a58953b 0x109c53186690e29) (w 0x312605387ee8cd3 0x11742ea8aff090d 0x160257fc5d30b9a 0x254444e84db0bf2))) (q (q (w 0x198c35d4581884e 0x1eac18588668bf3 0x3c005873a8d77 0x15043284c4b910a) (w 0x1d6a627c5d5189b 0x2022628c3070606 0x314e42a800f0016 0x315609a80b503dd)) (q (w 0xb8a4bbc1a512ed 0x3c005821d0436 0xb8c0368af298af 0x446294af385ce) (w 0x31660d383de98a7 0x315a579cbdd15e5 0x2bcc1ef4c578022 0x1c7262dc29b15e7)))))) (q (q (q (q (q (w 0x443fb800b001e 0x133c3144c5d8fee 0x31863288c5f8c9a 0x2c00780111019) (w 0x4ec1bf4c6390c6 0x2d44064c6584b2 0x4bc0d181f098cf 0x2cc05a822898d3)) (q (w 0x319e0598c6698d7 0x31b60d181a71019 0x10da637c1010a7d 0x15ac2ce4c718d1a) (w 0x2194213885e98e7 0x31de2b5859498eb 0x31e6142827f05c5 0x317e2ee8c5f145d))) (q (q (w 0x167263dc1f915f1 0x22742c14c7d8842 0x32064cb856298ff 0xb1c506ca0d0c51) (w 0x3f41bf4c839222 0x321e14f82ea990b 0xa7c644c5dd0b99 0x17842cd4c8b8bc6)) (q (w 0x323e1ab83da991b 0x3002648c5e50cad 0x68c60a4c938956 0x2cc0094c158ab2) (w 0xdfa64ac0b50162 0xef40054c9784b2 0x2b44c34c99876e 0x7c264dc14b0152)))) (q (q (q (w 0xd041ee4c9d806e 0x2fec05c81f0993f 0x15640a48c9c9943 0x328e15083de993b) (w 0xf7a64fc9cd193d 0x69c0f68ca580de 0x7b45f783dc994f 0x2e6630a8b9897df)) (q (w 0x2fba654c427108d 0x1c45094bef994e 0x5fc4ec81769957 0x323a023c135008e) (w 0x178c3aa49d98552 0x32b664784028eab 0x2ae2657c2a90ba5 0x2a22658c4190af2))) (q (q (w 0xaa463c4a898a02 0x27664ec84029967 0x53a65ac50f1739 0xba265bc4f11002) (w 0x2ef265ccc2d04ba 0x30a41fa4bbd849e 0x11f4229848e87eb 0xcc01c82e89977)) (q (w 0xde45fd8655197b 0x11545604cbf86fa 0x14ea660c63d0c7e 0x102661c465033e) (w 0x124a00dc4450036 0xf72248c491082a 0x124e1ad8a6b00e6 0xbe4662c5a10bd1))))) (q (q (q (q (w 0x3326300856c998f 0x136c4b0c961090d 0x333650485ea9997 0x333e2b18737137a) (w 0x122c222801d0081 0x6c2668c0c30ac6 0x188c3264cd380ea 0x335e1de840099ab)) (q (w 0x1fea66ccae90f61 0x25ac3274cdb8c8a 0x22c617688b099bb 0x16d266fc1a10a71) (w 0x112c4604ce188aa 0x16bc2ca4ce388aa 0x107c2528a8699cb 0x2fc62aa8bf0950f))) (q (q (w 0x9443468ce7886e 0x17843fb8c5d055e 0x339a674c0770ad6 0x8ac14f8b1b089a) (w 0xcec07e80f919d2 0x1fdc0048101066a 0x2a1a673c56b0bc2 0x339c38e843308c6)) (q (w 0x339e03b856b0fee 0x181c269817d19b1 0x118c20f8bd7094a 0x1fcc210856b0fee) (w 0xec62e8ab9051a 0x1fac21a84330062 0xccc19c88fd0546 0x1dc2b585e119ce)))) (q (q (q (w 0x10cc256871c89a7 0x134c306878b1336 0x134e2b587f700ee 0x2f5e25684650e39) (w 0x2bfa66cc92505b1 0x1fa420087ef05f2 0x317413f827d04a2 0x181c306835b0bba)) (q (w 0x1084219868d17ae 0x15ac2f084d30b9a 0x178426989ff150e 0x128a269c56b0fee) (w 0x2c743fb8aa50ad6 0x26f42f34aff89a6 0x1ec428184db0e4a 0xa3424a84c702fa))) (q (q (w 0x2f0430d85b50c0e 0x167c018803b154a 0x2bfc3f98ab9086e 0x10842b585e10fee) (w 0x134c58e85d50ffa 0x30fc17680d28063 0x122a21bc2db05aa 0x2c6a552c0d3187e)) (q (w 0x2a9413e8c5d1646 0x1fa421b86c70e32 0x10844f282ab00d2 0x174c1488b1d058e) (w 0x113c226844909a6 0x1784018868d0472 0x192429e44378ad6 0x12b4303860d01fa))))))) (q (q (q (q (q (q (w 0x1e1e2818786954b 0x10cc21b8aa50e39 0x15ac2698b1d0062 0x1774488898c8063) (w 0x18241978ab718ba 0x15ac2f0861500fe 0x3172018c0310867 0xaac1528c111646)) (q (w 0x17842ce8283000e 0x10de01888c10ad6 0xccc38e825d055d 0x187430386090202) (w 0xc42b5859d0462 0x1c72269c5e1086e 0xcec60847438e86 0x1d0e2ce87430012))) (q (q (w 0xa8c21b829f146a 0x167414184d318ba 0xc4460856b0bc2 0xbec36482d4954b) (w 0x1c7461680d30f2e 0x16d4552845308b2 0x1fa43a186090c2a 0xb0c162829f0546)) (q (w 0xa4421b84d318ba 0x167414182390b3e 0xc4460856b0bc2 0x14243b98612886f) (w 0x18d431882f10cce 0x26f43bb85e91202 0xe441b586d9127a 0x304401c817d0f62)))) (q (q (q (w 0x8e43fa87e5059e 0x2f5a269c7eb0b3a 0xd6426987e904ba 0x182418d832f06ae) (w 0x11641a2861d0c0e 0x1ff42da8b8718ba 0x17bc3fb84330bba 0x23042ce82830b3e)) (q (w 0x17342ea85d30062 0xc62f0856b086e 0x13e427f86410ff9 0x10de1d683788867) (w 0x134e42585030f71 0x1f22284c3ad0c81 0x1f02364c4ff0a02 0x143c3d847438a1e))) (q (q (w 0x2a961d484069203 0x2ade0a08c85171d 0xd6c30181010685 0x1b243a1887c9573) (w 0x268e2f289a295ff 0x2a86276844d1541 0x10025c3c5010f8d 0x1bc1714bd78606)) (q (w 0xde407c8342990b 0x178c32b4ce786fa 0x33ae27f886899d3 0x232642cc8505d1) (w 0x19440338ced8906 0x1222033c1cd03a6 0x1fa461f82d7157a 0x1fa601887fa83a7))))) (q (q (q (q (w 0x2af6144828305d1 0x33be276844d0c81 0x2bfa678c33107b9 0x2aea679c4f90c82) (w 0x148431d4cf58a82 0x10642be841d0af2 0xf7c1538bfa99ef 0xa442e74cf987ba)) (q (w 0x33f60c487d299f7 0x2eda312c625083d 0x60267fc30d061e 0x153c3e94d01821a) (w 0x24b61f4892c9a07 0x34165a283b91a01 0x341e097813512b9 0x342620a841b0a41))) (q (q (w 0x2b02035c06b08f1 0x155444844798af2 0x26262f189889123 0x1b2a560c14b1861) (w 0x155c61746cb8ab2 0x30c61008bce985f 0x1d0a5e6c2051799 0x9b400d474389fe)) (q (w 0x9b609b8d068037 0x28da5e1c5571785 0x15644c84a378aae 0x1d6e008875a9323) (w 0x2f6a3b8c5f50ee1 0x4d463d4bdb8bca 0x25de2ab897698f7 0x298264bc14d192d)))) (q (q (q (w 0x1b2c6194a618aae 0x341e1188c5e9867 0x287a677c51719dd 0x245924a1f883a) (w 0x1c4e2808712964b 0x30e258cc5591631 0x26e46604c39883a 0x11e11680469983)) (q (w 0x2f2682c2351a09 0x55a05dc0bb000e 0x2c0a05ec1530012 0x2402341538a96) (w 0x55e2f088de808f 0x237e21380990915 0x2c3a629c85518a5 0x240d84b0f8066))) (q (q (w 0x2444ef4d0b800e 0x34362ac8c9093bf 0x91a687c9c10801 0xe8c20040298052) (w 0x34460a08a54848f 0x992689c5570cad 0xdf268ac3430012 0x185431e4d178066)) (q (w 0x346e30a8cc09a33 0x89a68ec25b1981 0xcbc19d8c63053a 0x347e68e837c853b) (w 0x16d62ca868d0b69 0x1cce0a08733171d 0xaba690c13703d5 0x348e2e685cb00ee)))))) (q (q (q (q (q (w 0x16aa692c1f70805 0x18f43fe45ab8ea6 0xde23a9c59f0b42 0x347619786191a3a) (w 0x349e44585a1111d 0x1d02694c0111819 0x2224005800f0022 0x31c6638859c9a57)) (q (w 0x53a696c4c509e1 0x120c0474d2f81ee 0x34ce09f837a9a63 0x2a6a69ac2c707b5) (w 0x88208dc11b04fa 0x15dc005800f0022 0x34e6195875a9a6f 0x1baa69dc0110435))) (q (q (w 0xc1c20046eb8d46 0x34fe2d086309a7b 0x31be0d68c6f07b9 0x350615485e315e5) (w 0x704082810700f5 0x129c400407b8386 0x61c0c28664820b 0x350e0d0853a820f)) (q (w 0x17426a2c0af05d5 0x34e23cec5cf0f3a 0xdea6a3c30d061e 0x352619c8a9b0072) (w 0xe41298d3906f5 0x15a4296864e9a97 0x13dc2258a169a9b 0x23bc6834a1789e2)))) (q (q (q (w 0x132431f4d4f8546 0xd468b4d518c42 0x114c22886409a2f 0x355612c82ea9aa7) (w 0x1e5a6abc5e30ba5 0xa242da4d5985f6 0x357612d83789ab7 0xdec1be82551a71)) (q (w 0x358612a8c709abf 0xdf26b1c27d0801 0x109c0724d65829a 0x140c090865a81cb) (w 0xc8c1b6465b8722 0x323c63c8d369acf 0xe9c1d88d369ad3 0x1cc03b8a129ad7))) (q (q (w 0x3c00887b49adb 0x1f0e3e1800b0f86 0x11bc15d827711b1 0x30c1fc83fb0ac2) (w 0x19e437787310182 0x1a7445084fd09f6 0x35be04b8ad714e2 0x9dc22284fb11b1)) (q (w 0x158c2b0846f0576 0x30406183f907f6 0x228433c86ef0e62 0x9341be42778d3a) (w 0x2c10e42bb875e 0x354420f44458022 0x35ce3228c529ae3 0x222a321cb450c85))))) (q (q (q (q (w 0x35de42b8d758c8a 0x35e641d86451091 0x35ee095811d0f81 0x1d326bec54f040d) (w 0x47c428474d8482 0x21026bfc7bb0fda 0x35ee6bd87b9023e 0x1cba4c0c98105ad)) (q (w 0x220400780110016 0x36060088c4a9103 0x12226c1c2411369 0x2232492c2d7124a) (w 0x2fe26c2c84b0482 0x23425fcc555094e 0x2a4a6c3c561014e 0x29c24648bf917e))) (q (q (w 0xdba6c5c4271b13 0x1646044d8d8256 0x2a4a6c7c2d905aa 0x7f42024d918312) (w 0xbe43b18cc69b27 0x18c42f885828ec7 0x160c30788208be3 0x249c50a863111fe)) (q (w 0xa8c6444821916e 0x365615188ee9913 0xfe26cbc29105a9 0xe241fb4d9985f2) (w 0x36766a5837c9b37 0x367e071832106e1 0x3686099813d0439 0xe424988af0435)))) (q (q (q (w 0xd6c1af837906f6 0x368e05389b48927 0x26aa6d2c6dd1b19 0x1dca6d3c2f7012a) (w 0x153c32746d18da2 0x18ea6d5c7db1b53 0xc422bcc57d0af2 0xa1c1884dad850a)) (q (w 0xb8a06ac0d501a2 0x182a1b9c3db06e6 0x2543f94daf8672 0x36ce1548bb89b63) (w 0x36d632283e70a39 0x15825f7cbef03d5 0x14142858db79652 0x247c6ddc6351b73))) (q (q (w 0x1bd437b88b7137a 0x16841fb8dbd8de6 0x1dca6dfc39507ca 0xd4c3098dc196da) (w 0xfdc31a86310a0a 0x16602c82989b87 0x371618283090d99 0x16616a805905b1)) (q (w 0xdf26e3c50b0ac5 0x339a6e4c25f0276 0x96c6ad4dcb8bde 0x841254d5b9226) (w 0x224a125c2d505ae 0x2af42da4893856a 0xe143334dcd8b2a 0x29c3f94dcf871e)))))))) (q (q (q (q (q (q (q (w 0x374e0cc891c9ba3 0x92a6eac68d083d 0x1c0c35a87571126 0x169c282846d0e0a) (w 0x17ac2b185610b52 0x1bdc4de891f0bda 0xab44b8424b8dea 0x1d5e09b8dd08d6b)) (q (w 0x160a449c0b103d9 0xa62d08aa90052 0xb9a2ecc46d0bb1 0x16846de4dd78556) (w 0x227435780289b7b 0x370c1f287770cbe 0xbe417e8dbd07ee 0x158a6dec5a105fe))) (q (q (w 0x227448f875d1b72 0x197c35780290e9e 0xbe417e8dbd072a 0x2ac4d946af85fe) (w 0x36e612e891c9367 0x28b26decc2d18e1 0x7fc06b4a2d8326 0x37660c686589b87)) (q (w 0x178c2b5825119c9 0x6243ed4ce58d9a 0x377618085ec9bb7 0xba26efc23906e1) (w 0x8042024de18122 0x379611c82e29bc7 0x30c418383030d99 0x2bfc4654de39bc6)))) (q (q (q (w 0x37a609386589bcf 0xc1c18183570d99 0x15826f5c4050806 0x247c627c5eb189e) (w 0x37b637a86f7137a 0x1e44327847f1689 0x275223fc6150c7e 0x15ac34649d58c1e)) (q (w 0x18c26f7c87904a2 0x107c6f785a10e4e 0x186c2ea88770bb6 0x185443e85dd0d9a) (w 0x193c30e86510c1e 0x193c30a89670bc6 0x1b326f7c54f0e4f 0x14943054df18bba))) (q (q (w 0x37d639386571be7 0x18544b3892307ed 0xfa439385411bea 0x76a6fac85f0fb6) (w 0x178c6fa4df79142 0x7626f7c8511bde 0x21ea6fac8a107a6 0x188c3664df98c8a)) (q (w 0x37f66fc88509bf7 0x193a393c7271bf1 0x1c9c4284dff8c2a 0xc8c6f7887a8e4f) (w 0x37be42088510636 0xa5c09181270bf1 0x70c159805514e6 0x2284372869107ae))))) (q (q (q (q (w 0x1560c486ef0de2 0x18fc14bc54b1689 0x37e443b86150567 0x217c1fb838112ce) (w 0x21ac2a787db00aa 0x1fcc16788411026 0xfa460b40558a82 0x250202ac85f00aa)) (q (w 0xe242a787db07d2 0x1c9c02a87c11af6 0x217c42088511bde 0x178c68940558fe6) (w 0x73202ac0550bf3 0x18746fc47278216 0xc0c18386cd0c9e 0x38061af864e9bdf))) (q (q (w 0x10041c089f11bcd 0x379e02a887d1bc6 0x22fa701ce010801 0x37c41dd87c115fe) (w 0x210432786510c1e 0x1f6c0c48e0310fa 0x10041c088511bce 0x364460b48bf80aa)) (q (w 0x2bfc2af873d0d42 0x305e2a088410f82 0x214402a8def117d 0x36462ab87f2917f) (w 0x2b5a45fcce9117e 0x1cf43ed86a10312 0x150460b85611bc6 0x379e6c8830b0f4e)))) (q (q (q (w 0x158439e86a115ad 0x101410287a71bdf 0x305c6f187db0312 0x33a445f8de70a82) (w 0x33a46c8885100aa 0x21446ff8df8917f 0xacc1034c17917e 0x188c1db84030a9e)) (q (w 0xc1c18583030d9a 0x11544b542b390ee 0x1f6a6c8c97b1a32 0xefc6bd854f0eb2) (w 0x22fc42882b30802 0x305c3f9854100aa 0xace2ee879080ab 0x1b3445fc64510f6))) (q (q (w 0x1562fc8054982f 0x7726f1c5ad0c81 0x8ec1b54de786d2 0x62c6ec4e03871e) (w 0x37a60918de89bb3 0x1f02702c2370b05 0xdbc48e8391026a 0x7b408b80f70352)) (q (w 0x100a703c55703de 0x24416c4e09876e 0xbe416a4e0b85da 0x90437788c51c1b) (w 0x24f41e888fe9c1f 0x259c1fb86ef1c1e 0x2104120885f10fa 0x1fcc05389089c1f)))))) (q (q (q (q (q (w 0x3462484c055105e 0x160c1fb859f0702 0x1b0c4628a150dde 0x9041e882f905aa) (w 0x21ec03f85671082 0x20bc42f8e0f0c8a 0x2b12708c85100aa 0x1f0428f8b450bb6)) (q (w 0xfd41c0838912f6 0x191443d8e1105f2 0x214443b82411c1e 0x217c02a882f1082) (w 0x7c341812c87eb 0xb6c1b789d7175e 0x231449e88b705aa 0x7541fb86ef0de6))) (q (q (w 0xf4430489090c1e 0xc6c18e832107a6 0x20bc420881310ea 0x21ec43c856b00aa) (w 0xfd443e89670c8a 0x210447f885110be 0x21f41fb86ef127a 0x2a1a341c85f12ce)) (q (w 0x1a0c484c2390d1a 0x21ec2f0856b14f2 0x21e442888770c8a 0x15ac03f468387ea) (w 0x1a0c322887b150f 0xfd642883f510f2 0x9046638a1b11fd 0x8e436b88fe8d07)))) (q (q (q (w 0x21e42f0856b0d1a 0x176c20f82f90d06 0x193c328861b0baa 0xf2c1e6887b0a9e) (w 0x210443b887d0c8a 0xfa43ed8055105e 0x1a0e42f885107ea 0x19146d5861510f5)) (q (w 0x217c1fa83e90d06 0x155c0f843f590a2 0x45c0eb87f30d07 0x381a36bc0910306) (w 0x24c3f987a703fa 0x289a049c0910136 0x7c178809305ea 0x21d443582db05aa))) (q (q (w 0x286e120887d1026 0x161411b80270fcd 0x1dbc30947e78b06 0x18d411b85050e02) (w 0x28545d7c5830c62 0x286c1b74dab916e 0x1ddc5d74a1b8482 0x286c36c893d11b6)) (q (w 0x90443e8dab0d86 0x278c7034a1b863a 0xbc451380a10fe6 0xb6c16a80910126) (w 0xe3c409887510d6 0x278c2014dab90fa 0x198c04981df0fe6 0x161411b87450856))))) (q (q (q (q (w 0x1b1c50a866d0b06 0x204c4358dab0d86 0xe041e983210482 0x16841e88a1b06ce) (w 0x15441783f50c8a 0x36ae420887d10a2 0xb542c182f10a39 0x36ac36c86c511b6)) (q (w 0xc741e88a1b071e 0x2104120881310ea 0x19142d08055105e 0x14761fa887d10a2) (w 0x1fcc50dcd930f4d 0x8c1768bad0132 0x21ac1eb82db05aa 0xcfc30440239026))) (q (q (w 0x204c43587e701b6 0x9042c1856710f6 0x2eb602a882f1082 0x2eb421580ed0cc5) (w 0x1274011829507aa 0xd543a287470e1a 0x8dc3078505068a 0x16143188635175e)) (q (w 0x236c37387770b06 0x1b6436a893d0d8a 0x904409886b06d6 0x168402a882f1082) (w 0xfd443e88510c8a 0x1b5c1eb40238a3a 0x1d4436e866f06e2 0x373c3a382370b06)))) (q (q (q (w 0x21d416d82d505e2 0x4b2076c2411026 0x1f9c3a2818d0d0a 0x16146cf8027046e) (w 0x28541eb83710b06 0x1b0436186e7124e 0x904409886b01da 0xbb416c40278722)) (q (w 0x381c705840681db 0xdc46f487f313c6 0x160c3a8895f0dba 0x373c32f8747046e) (w 0xe3c01382950526 0x14740118381070a 0x21d443582410b42 0x15441788411026))) (q (q (w 0x2144322887d07ea 0x9e17a882e8047 0xdbc049801f144d 0x4b6409887510d6) (w 0x11243d3820501ad 0x1f0446082fb089e 0x1ddc31889d70b3e 0xbc4013812d127a)) (q (w 0xb6c16a809105da 0x9e4208879105e 0x5fc0be82010229 0x230458d844f0776) (w 0xdbc2cf87c1022e 0x22dc493863113ae 0x2c8442080270d86 0x29e420f8ce30636))))))) (q (q (q (q (q (q (w 0x21e443b856b0bc2 0x4b6052882e804f 0xbc4096809f144d 0x21d443582db05aa) (w 0x20bc42088511026 0x29c0ef412d80aa 0xd9c09686c70cda 0x183c2568027071e)) (q (w 0xf44304860d0f16 0x20bc420831b07a6 0x344c3f9856b00aa 0x191443d88790bc2) (w 0x20ba013c3f510a2 0xe1432f412d814e 0x1b740ef836b1bd2 0xbd4244871b0d42))) (q (q (w 0xa541ea8bab08ba 0xb6416d82f10522 0x1784409887510d6 0xb0214ac64510f6) (w 0x19440e785d500f2 0x197c2a7820105e2 0x60c0c48dd90fb6 0x204c43a886b07ae)) (q (w 0x49c6bd8123186a 0x380c1b58371070a 0x1b0c46286e7124e 0x21ac01382950d82) (w 0x20bc420881310ea 0x344c3f9812d10fa 0x8c43c83f50bc2 0x29e4484805510a2)))) (q (q (q (w 0x8c43c85e10ad6 0x214443b864510f6 0x9e22e84888047 0x1e6050809b0cc5) (w 0x26e1db83bd182d 0x22742ea875d0bcd 0x167c22a8583158a 0x90404d897b1a32)) (q (w 0x1fc543856710f2 0x21dc011864510f6 0x154417884110a2 0xa4c16a402387ea) (w 0x168470240a1856e 0x155c0f742938bde 0x45c09187f303f6 0x23143ae85e8852b))) (q (q (w 0x28615b82bd0142 0x236c3bb8b8b175d 0xb061b586d9127a 0x24c14a801f0cc5) (w 0x1b7416d83710122 0x1d1c149875112be 0xe3c6e787c10446 0x2841608391070a)) (q (w 0x21d443582410b42 0x7e43d88411026 0x1fcc09689091215 0x17842b58d1314f2) (w 0x20bc43b801f10f2 0xf341e583f500aa 0x2144322887b0046 0x26c6c88dfe803f))))) (q (q (q (q (w 0x191443d801f10fa 0x7e428887707ea 0x17842b5861b1ba9 0x1566bd87f28047) (w 0x31c2049c8f305ad 0xec4366409b8ad6 0x24401340a1874e 0x1442149c2e70b9e)) (q (w 0x173a14ac4130e56 0xdf2160c2c30596 0x1bbc08b88c517ca 0x2fea1aac3f9122e) (w 0x302c1bc8c85197a 0xd7c326438584b6 0xd5c61e860a871f 0x18746f943f586be))) (q (q (w 0x321465f4413865e 0x247c5b185608857 0x12766f683fa889f 0x14761c0851185da) (w 0xfd642883f51bf1 0x1b342ee829f0525 0x265453a87c1075e 0x36ea149c381003e)) (q (w 0xa4c398875d0eee 0x21ac43c85a107ea 0x147432b838110ea 0x15ac6fc429390fa) (w 0x1b3414689130d0b 0x96c171829f07ea 0x195c28e88510526 0x4c448e4293803e)))) (q (q (q (w 0x20bc149885e87eb 0x36d435880288527 0xe6c1ca83e70cee 0x1da437c83fb07f2) (w 0x21d447d85ed113a 0x7c1b288511026 0x36fc5b640298b42 0x191435782370e8e)) (q (w 0x21d443588790052 0x7c1b288511026 0x1a146ad402990fa 0x20bc4288029070a) (w 0xa642f8293003e 0xa7c2e785271575 0x144417142938bba 0x1734149856d04b6))) (q (q (w 0xe0405085dd053e 0x20d2288c01f0cae 0x14764bd8d1908aa 0x2c4a342c8511bf2) (w 0x25ec68c8dff08aa 0x330414f8dfa8d5f 0x1ac617482e7049a 0xb843118df10b99)) (q (w 0x279465f824d1982 0x10aa358c6b10cae 0x1ac42b686151982 0x144400f86570d0a) (w 0x34741498ce48d0b 0x176c6b842938cae 0x188c2d6864d0c9e 0x96c1498ce716b2)))))) (q (q (q (q (q (w 0x7c43b85110d0a 0x144627c8a1c8527 0x217c41782930051 0xa4e2ea8b4c8053) (w 0x21e42d087630c62 0x23c437988b710fa 0x2bfc54a46858702 0x1ac61af83a50c9e)) (q (w 0x2632360c28d1569 0x16d42ee82391b2e 0x7c2b586c10d9a 0x247c34286b11bf2) (w 0x23c437786f7118a 0x7c428838105f2 0x1ac62b58b228d0b 0x18742f6844f0ecd))) (q (q (w 0x24b43ed444f85f2 0x194436ac5410a9e 0x13e43ab817e8daf 0xb5c2a781ff199e) (w 0xfe41f483cd0fb6 0xe7437c895f0f82 0x175466387630ed2 0x1a1418882870dae)) (q (w 0x21e442882f9003e 0xb3c18a885f10fa 0x177436b43118052 0x214417c83110daf) (w 0x1e9a188c85f0052 0xa3c04c84531b86 0xb5416b82390122 0x13c1f483cd0fb6)))) (q (q (q (w 0x1be44af87c107f2 0x1d8c20f8769073a 0x17542ed861b198e 0x1b3436a86510c9e) (w 0x191443d844f10ee 0xa42d0885105f2 0x21e418886d710be 0xbe4342887d10a2)) (q (w 0x92a188c02910be 0x21d443586ef118a 0x92e2bf801f06ca 0x194432785db0045) (w 0xfe41f487db1626 0x1b3412a868d0496 0x15ac17c885110ee 0x23ea011c01f0d62))) (q (q (w 0x8e414882d5118a 0x8ac2ee85b5131a 0xbe443e856b0046 0x217c42883111bf2) (w 0x12ec30940238052 0x2aea125c6310c6a 0x24cc2f485410baa 0x25ec68c84f90b3e)) (q (w 0x1bd432289bd10f6 0x1abc6fc431187f2 0xc441f487db089f 0x7c42888770142) (w 0x8c17c8851117e 0x1902011c02910be 0xa61d985ad0a3e 0x29c2dc8c2f0fe5))))) (q (q (q (q (w 0x15043ed82d70ca2 0xfe42b083e9079a 0x1da43b386f9123e 0x168447d85ed118a) (w 0xbe42f0887910fa 0x1582342c5e3105e 0x247c2ee887b19ea 0xc4437b80a10c8a)) (q (w 0xc4600f885107f2 0x1f6c1fd8381089d 0x1a1418883e91bda 0x21dc2f1882f05f2) (w 0x8e011885f10a2 0x339a188c33b1469 0x45c1be444f849a 0x1592342c1dd0472))) (q (q (w 0x1b3236ac6210b72 0x8c1d183a917a2 0x1b5e0118403003e 0x1f4a395c38b07ed) (w 0x1b3c19447458716 0x1d5e67681d08d9f 0xb5a3b1c2f713cd 0x247c2b147e791d6)) (q (w 0x158a45fc6f7106b 0x8e4169490991a2 0x45c1ef837d0522 0x1a840ed81dd0306) (w 0x96421542d392be 0x3c10d837e9217 0x244e69c80110016 0x63a4f1c0ab12b9)))) (q (q (q (w 0x17da345c65d0d16 0x23cc16d49e7814e 0xa4450ec1dd11e7 0xf8c11c8117144f) (w 0xf7a51ac37906f6 0x26646e34ab5858e 0x1a3c38f49998846 0x3a6074849f031e)) (q (w 0x63e204840d09c1 0xb44347c2e90009 0x2c4e17680910472 0x85e10b80e70d9d) (w 0x1b3e45084f917bd 0x2d360958955154d 0xd241f7c6eb07dd 0x2e2e04a89168dd7))) (q (q (w 0x27825d6c4f902f9 0x12c0be4baf884e 0x1cf45898a9e97bf 0x18fc27c855f1266) (w 0x288a54fc31b06b6 0x3512589c69d07e6 0x181403f4be58552 0x30d62ab87ca982f)) (q (w 0x107c65ec5b10c81 0x330611c8754997f 0x29c52c8b130bed 0x1b3c2fb4b138256) (w 0x4ac1ad8a9f0c7e 0x108c27e8a668d9f 0x233e46785f6953f 0x2e2a663c9271bbd)))))))))) (q (w 0x331c34d4b8b85ee 0x339604885f6998f 0x31f2676cb850fc5 0xb0c1ef4c7d8ad6) (w 0xa442584cf58802 0x362c16d858708ba 0x166a258c241084e 0xd1d8b5e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,1188999232510689289),(15,117660227911766),(17,117660630597718),(19,22416023566),(20,1121523314298642585),(24,133606166216734),(35,55616823422433217888854151),(42,7896026205551489368087),(44,91284893901607603404111910),(49,126033247002113479417102347),(51,8117342099539577962640),(53,111611974123661),(60,122406174417886809864421391),(61,3166841946425577600608726120151796729356886022),(63,136905506963638),(65,15839518923),(73,1292559484488859662),(77,8966189603542111928454),(80,9187442420744721891414),(93,95668115996815),(94,963870386419859607),(106,515041091202301341315915432076),(114,6937411062853300203674309803655202),(116,34457485285851971472023562),(118,1360184397399375886),(130,1094496769738989703),(131,123615100178952994481725446),(141,73450729886136926427553966),(150,963865983540518927),(169,205),(170,963870386017198219),(171,9150679562278284099782),(199,188022327369750),(233,6775072595343180205270854049071134),(264,80273610948643),(267,282270278373146871828672757766),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,23757471843),(286,13208413748962376736809),(291,106115154485424),(292,10847144907794660253702),(293,113652751966364216383176756),(304,819750800968704134),(305,1035927981531660455),(306,1035923583082487942),(307,1035927981128999046),(310,716156463526002742),(311,12550750367),(315,47688082805165738617457225379942113294),(329,958573),(330,2434136767347830231678982132613144),(331,1121521666373656729),(332,1342104577746755594),(334,4929100957977402469016370397888576),(343,837765199746654346),(345,16712097965),(348,133605830910133),(349,824254950418882710),(352,130855441146029),(361,1072112598092432306224916324366),(392,133605830877331),(394,105564995960976),(395,6288294749438710112992674367979542),(403,282280554095039643588122443794),(404,11289920815357093109778),(415,837769598330101906),(416,1089971177462849682),(417,1089973376486105234),(426,455617245211614282398937899022),(441,71937986182620551457398954),(450,8781690611767021273263),(455,15839207605),(459,130857723248863),(503,247606446115881701997610811420),(506,64684283546847403920375894),(521,1094497319830085813),(533,71939314343690258917744806),(534,12027736550504451858438),(537,8560117999400060117022),(539,1121502422369714342),(546,8412526040113959207050),(551,73146875104243433854066857),(560,181424519471114),(563,999887088878010507),(569,544998783743361111),(570,14905428604010761609222),(572,128108541313191),(573,125359158403281),(575,1121529913180356761),(578,12618099930801560543254),(584,1712272),(585,134702725259445),(590,4362534960),(591,1522279351851835410),(593,133605831139541),(600,59489727883970323585424843395913998350),(609,1089992620221554834),(617,9150404799260976144438),(631,12550643851),(633,136902151168160),(644,1121523865061171383),(648,136901546549337),(649,1121521666105204940),(650,5906186310),(653,1121523864993988761),(654,1121529913314574513),(675,30226576963107594317611036),(678,7563885732483294199948),(690,8929224051753341321418),(692,136355885244595),(694,16242229475),(695,4316799350066922192914),(700,16711983320),(704,15237528576022754820183),(722,93696068076206599713513494),(725,2434149150677748454006948261855266),(729,128108541313192),(730,9150657044280012767398),(748,32946918352194336587268140),(760,931039112868091513011654033446),(763,1288077325875011598),(764,1433759),(767,50579615465494),(776,13872496542212319518776),(777,1675403390463148084),(779,2892087),(783,1040432130579177622),(786,9187582055974079889589),(788,1117027414004367540),(801,75264635327079107953885337),(803,26106282042),(812,14351864145614343323654),(813,4464580488031405129753),(814,14647012050793696149510),(815,14315123789751604543522),(816,2312442300355490579888528234397714),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,468430991934439462),(821,57178967179312),(822,3514655),(823,3547451),(824,15237852804405841354766),(825,3285257),(826,3350793),(827,14499591230488700059682),(828,3481873),(829,3514641),(830,3547409),(831,14647165183078376472610),(832,3350805),(833,87421510402190),(834,10552366373101231136782),(835,3514649),(836,3547417),(837,163425615864559321056148537350),(838,1071983720075436198),(839,1071953479478657070),(840,3416349),(842,3547421),(843,1094477526070411403),(847,2434136757675242939008448914014232),(848,3547423),(849,14794739135668052885538),(850,26576044090),(851,26844479546),(852,27381350458),(853,3187043),(854,1004405532986228875),(855,1121529913180356765),(856,133606166421685),(858,1532043),(859,3186987),(861,8929021365024385925136),(862,3187015),(863,828762948495417479),(864,8781690634856899731625),(866,3481903),(868,136349643120727),(869,968374535870169230),(870,963869287847886934),(871,338960785718540866325693683441016060174367),(872,3055923),(873,34457780456291094699196450),(874,616568195199871395230107009238),(875,963872585577275478),(878,3547447),(882,3383611),(883,3416379),(884,13872496542762075086873),(885,247606446115877198397983440924),(886,80273610948675),(892,3547457),(893,3252579),(894,2028448957264014187361744988487686),(895,14647165200672710262850),(896,3285347),(897,14942313105852063088706),(898,15052993570294320398402),(899,3318091),(900,3187019),(902,3318099),(904,80273610948709),(905,47833453682713),(907,3481935),(908,3514703),(910,711649014735487006),(912,396364600662482969),(913,3514711),(915,8117288054694580789395),(917,1441218405574606903),(918,8191327264457543041159),(919,1035908187906162790),(921,8191183131674529751187),(924,23690281008),(925,1089951383434608754),(927,702641815480746012),(928,1116972981198831736),(929,117657945710681),(930,6715317470896962609180),(932,1540287703315832914),(933,2941263),(934,31435871654542306642878486),(937,9002839857170163228702),(938,102816082608270),(939,586850075887736166076705276042),(940,414363603391717398),(941,1026919683100868776),(945,11806461178466844139537),(946,1441187618846343197),(949,238054401105946),(952,222109201236019),(954,1035943925054292115),(956,3088737),(957,66527769198680),(961,21542830128),(962,59377990467632),(963,4464634531228745654297),(964,1950089428668399638),(965,133605831123122),(966,40684010815502),(967,333304857412976654),(968,16712098028),(973,1012721393541574235948121825294),(974,133056746307754),(986,684627416971264024),(987,87971601793166),(993,810742502202212376),(999,28522151984),(1000,842273746773524627),(1011,11142675678316504408078),(1012,127004197142558),(1023,7248609372),(1024,999917878962176135),(1026,4503145590547870250863577975439414),(1028,837749804301860922),(1030,864771402066083904),(1032,4464575984982204809263),(1034,64684431147823790921138262),(1035,1121529912375042229),(1036,125903880405126),(1038,40684010815505),(1040,8539496118570289373311757392994342),(1042,1094475876803010707),(1044,1121523865061089449),(1048,14765629613),(1049,119311374540951),(1050,3514456),(1088,1035926881885814886),(1096,133605160050886),(1097,8191142586633432547473),(1098,105564794388529),(1099,616566079210716153310124294297),(1100,13577668425045861408871),(1101,11142049619144025038865),(1102,3383655),(1103,2941249),(1104,3383583),(1105,2629919),(1106,176473696845846),(1107,3247018808625449869326),(1108,1117019161626460249),(1109,1035911485299957849),(1110,1445681871819456526),(1111,102816283811987),(1112,238056146214968),(1113,157784281120816),(1114,12550815771),(1115,3449209),(1116,544999332760977464),(1117,3088753),(1118,1117012018828288152),(1119,2629720),(1120,133606233923782),(1121,1026940026482163865),(1122,3383599),(1123,23019094104),(1124,66527433523256),(1125,66528238829624),(1126,1693419988130259032),(1127,1589818500908834830),(1128,194065882857486),(1129,7084297404314104045593),(1130,15906660574),(1131,102816283877533),(1132,2028448957264014187371642338213922),(1133,3481959),(1134,1116976274834137143),(1135,1504258906229432337),(1136,1094496770007425226),(1137,3023183),(1138,133605092442251),(1139,32946918275615548856664098),(1140,11142297321521979711530),(1141,12550619179),(1142,12550750235),(1143,133603213631658),(1144,175926222979119),(1145,1292558934397468686),(1146,770202401591640094),(1147,68916963040788673358667911),(1148,1657518185039470640),(1149,226507516026928),(1150,1094477525801844870),(1151,11437526296992653131814),(1152,711652312129151006),(1153,999917328803635350),(1154,4464598511777978187824),(1155,166578092195854),(1156,48380592177166),(1157,71939314343690258917744775),(1158,1288059732078305294),(1159,837771247731761298),(1160,16375980203),(1161,68915671624575129729958038),(1162,136905506832562),(1163,2398346971950243561486),(1164,869297544836251801),(1165,8191322730618527359118),(1166,963850593868234838),(1167,3514721),(1168,2892097),(1169,2629724),(1170,333292763858944014),(1171,3449143),(1172,2351196),(1173,86322065752122),(1174,414366903805804573),(1175,120959232483488),(1176,8781690611216795689130),(1177,414379548592275504),(1178,1445681871819423758),(1179,229),(1180,7822338331537795268742),(1181,100616656593031),(1182,3383607),(1183,4464634531777360658488),(1184,2398346976349900914710),(1185,2398324453952576495638),(1186,1544765462205054998),(1187,1292563883072208918),(1188,1876188),(1189,3449175),(1190,2810143),(1191,1292581477405999126),(1192,3383639),(1193,8523395679382683443335),(1194,1292563883072307222),(1195,69519986937908557633470598),(1196,1292563332980850710),(1197,7896026205551691227270),(1198,819735405792378934),(1199,3547439),(1200,23018946630),(1201,64684615295462219725324302),(1202,106114617548960),(1203,9150548936445525671993),(1204,1040432131183337622),(1205,15302631624),(1206,1117010367546597430),(1207,2809944),(1208,12550750347),(1209,14315123807345938333762),(1210,71937986182620551390273670),(1211,87971601784979),(1212,8191196629828960985235),(1213,136905506881720),(1214,869297544769192109),(1215,12550815883),(1216,1589797059895312398),(1217,999901932284985486),(1218,999917878961684627),(1219,824241204979908742),(1220,129755929600175),(1221,136905506963634),(1222,133606502359210),(1223,2398346971951317434382),(1224,118208238706835),(1225,9150301218122102784120),(1226,3383631),(1227,2892111),(1228,66526292549646),(1229,125358554308808),(1230,136905507012824),(1231,2744607),(1232,1044962120432017583),(1233,1040432130981970062),(1234,8486340029205837258813),(1235,8929061886975671803965),(1236,1612355193964904486),(1237,2398328957551734079502),(1238,783706608773414958),(1239,116560246309013),(1240,16309330130),(1241,8781492448984833335435),(1242,1771099121151404851214),(1243,8486340030308973068315),(1244,16711983288),(1245,842274297670213779),(1246,3481969),(1247,1117010367009726510),(1248,1116994424628682904),(1249,1441187618644942865),(1250,6899807449979200667792),(1251,8191070527389791625366),(1252,8191322730068637335705),(1253,12550750259),(1254,102816753819802),(1255,1400645325454360590),(1256,7121280982050149761170),(1257,2028404384168011861222355525255174),(1258,1693488165703065656),(1259,1693419988129865753),(1260,869297544567840928),(1261,2398346971951317467150),(1262,999914577474044043),(1263,999886538785611791),(1264,13208332681418425950255),(1265,55012581810496695578968118),(1266,130857051480203),(1267,1288077325875142687),(1268,202317119217681),(1269,1693419987257720888),(1270,22482321456),(1271,2744412),(1272,1802357),(1273,7084261359569871495198),(1274,1026942774925672648),(1275,999917328333758611),(1276,1117027414004408500),(1277,12550774938),(1278,14765433011),(1279,130857051988138),(1280,958557),(1281,999920077649698963),(1282,1071952929991499918),(1283,1103514963975757970),(1284,1802349),(1285,102816283967647),(1286,1117027414004564148),(1287,1693488158186602552),(1288,9150449786876590481433),(1289,133605092835482),(1290,3449191),(1291,68916963067816319242567830),(1292,13872496542762007986201),(1293,7896075755043464855568),(1294,1734183115005848895502),(1295,136904634466517),(1296,122059885076619),(1297,1914056233065988110),(1298,8486326530506415587462),(1299,6308998163283954548750),(1300,9150454355355659141272),(1301,1049464071731683532),(1302,8191075032089131884683),(1303,1802413),(1304,1094477526070509718),(1305,1094477526070542490),(1306,463045192032744552131226492942),(1307,87971601817742),(1308,1094496769738989718),(1309,14899847322),(1310,1094498969164882074),(1311,193520221216793),(1312,136905573990569),(1313,999917328870744214),(1314,6715398548333900587023),(1315,3022940),(1316,3247018815222519644182),(1317,18112759891526742782501742838389424141),(1318,6174621766),(1319,122059885224090),(1320,1288077324264357913),(1321,1094498968359362743),(1322,828762948898046099),(1323,134156727935186),(1324,2066283061724846407694),(1325,130857051963501),(1326,12550815903),(1327,414379550068850710),(1328,1022432576684834975),(1329,183625354764362),(1330,50583441063950),(1331,48384350666774),(1332,106115221397657),(1333,134702725243050),(1334,2351192),(1335,48380592209934),(1336,48380592209937),(1337,1288061931101593622),(1338,66527366152217),(1339,391851652568793113),(1340,15973761229),(1341,8191070525190499868814),(1342,130857051701387),(1343,12550815901),(1344,6604186610205802545166),(1345,184170278207502),(1346,3247018808625449877526),(1347,136905507004598),(1348,414378999171719190),(1349,48380592209942),(1350,4464634531777360658457),(1351,3247018808627060531226),(1352,1998957),(1353,1288059732078313497),(1354,23624130648),(1355,396364598044999705),(1356,106115154313369),(1357,1094477526137757862),(1358,69521130545932846966063134),(1359,5839069206),(1360,8597218688323234226386),(1361,8486331036855090659496),(1362,869295345208991904),(1363,1288077325875011610),(1364,1612355193965133894),(1365,824256049930616982),(1366,3394597262067853819933),(1367,869295345343209638),(1368,71939609680746622754275463),(1369,9187550532427432263849),(1370,130304678666394),(1371,8191178618729053544595),(1372,134704335896755),(1373,136905507045596),(1374,1071984816164249742),(1375,6174621710),(1376,824246153117778006),(1377,1121529911972389045),(1378,1121529913717588168),(1379,8781668103664690380938),(1380,1892567),(1381,66528238960728),(1382,175934276116540),(1383,50582501187601),(1384,5906153486),(1385,8818566106408933826770),(1386,599230082293228958457462407307),(1387,157232243359761),(1388,11437373169657520209951),(1389,22415990798),(1390,12212194982943049449538),(1391,4464580488581832212536),(1392,1441187618577834009),(1393,101167352135815),(1394,1121530462130938039),(1395,95667175825457),(1396,47833453879321),(1397,14765695187),(1398,999917878962077719),(1399,1540278906819895321),(1400,100948995664980432971677762),(1401,1071959527463968938),(1402,1693474414291255352),(1403,1544855626588028984),(1404,8191075032088662122631),(1405,999920077112828063),(1406,183640588386374),(1407,136353804386393),(1408,1121529913180627159),(1409,1802445),(1410,86446387447654465380212767),(1411,122060556288027),(1412,1121526064889823432),(1413,58337496915969180479881360),(1414,106115154288793),(1415,999917328870269063),(1416,12323893270797368246344),(1417,215421214130975408019552419871),(1418,16309387445),(1419,136902151168176),(1420,8412683683694915084441),(1421,71939646596776408078729384),(1422,133606502359242),(1423,8929061901822569136274),(1424,133605830860978),(1425,133605830877365),(1426,8929264565456209174663),(1427,123624987795925331175727122),(1428,911160442720562915138123399234),(1429,1121530462130856089),(1430,1949911),(1431,21542699096),(1432,544986136809275417),(1433,14352192925980401221638),(1434,1094492920508293259),(1435,8966117537701804040345),(1436,12550619275),(1437,8781695141208057913558),(1438,133603213631642),(1439,1892574),(1440,122060555894923),(1441,122060556165259),(1442,1121521666105114777),(1443,1121529911972421813),(1444,100948110158209000021352466),(1445,1121502421899804825),(1446,3209985700644520189978),(1447,125359091253448),(1448,1121523865061171353),(1449,1094496770006950035),(1450,28790308934),(1451,8929066404873380454570),(1452,136904768413877),(1453,16711909557),(1454,1089973926376145066),(1455,8929300622291043270836),(1456,1121531012692148424),(1457,1998941),(1458,1999021),(1459,102814673199251),(1460,23690313776),(1461,7248511024),(1462,15089887047994768236578),(1463,106115221397649),(1464,134156727894231),(1465,1071983718196101225),(1466,869297543158374545),(1467,133603213631627),(1468,8966117537701804040339),(1469,16616688715106468934918845048620662790),(1470,194068164837424),(1471,1094477525197996179),(1472,3022936),(1473,7248609368),(1474,23623311447),(1475,1089954680358510679),(1476,1121523315305160857),(1477,2398346971400487747601),(1478,6980042800),(1479,8191178615430451511443),(1480,136903694680245),(1481,2066283061724846432270),(1482,16309256373),(1483,1089988771796639923),(1484,136905506562221),(1485,12953518129),(1486,7248478256),(1487,183632065781847),(1488,8191327264457341853834),(1489,9150404751430072582169),(1490,3539036),(1491,102816284008602),(1492,94018647244934),(1493,1094505566838538410),(1494,6789090952341407989849),(1495,13208332681419566800943),(1496,8781672607813335302286),(1497,1441187618846318617),(1498,999914579554689183),(1499,819754099772031030),(1500,12550750365),(1501,133605831155925),(1502,8781442908838773792903),(1503,12550791322),(1504,133606166700245),(1505,87421443268750),(1506,122060556288147),(1507,8781695141208057569449),(1508,133603213615274),(1509,5906186254),(1510,106114214731921),(1511,106115020095641),(1512,106114483224721),(1513,133603213394067),(1514,8117409653533988520083),(1515,106115221545133),(1516,73450582312183234219262006),(1517,1040428282691272873),(1518,12550750355),(1519,65288783422201560281809041),(1520,197369317138502),(1521,1026942774925656218),(1522,8781492448434473541767),(1523,1950150451093954574),(1524,1103514961828012178),(1525,24698003504),(1526,4827785482278861670450123736801302),(1527,999901932352168090),(1528,8523422700980447428758),(1529,1950085030084952078),(1530,1589864679927570446),(1531,468400752680026126),(1532,1094500068206264470),(1533,98416425255046),(1534,8966135548799832473746),(1535,8486502191235264069775),(1536,8486502191235264069766),(1537,8486502191231237513350),(1538,133605831139506),(1539,8966135551548611543186),(1540,16616688737389691836617105506075492358),(1541,1040432681274695830),(1542,8781438389294415822982),(1543,8006751720834031911056),(1544,71939609680754869359984774),(1545,1441187618846277661),(1546,968376734960574611),(1547,1121529912039489715),(1548,999887088877944971),(1549,8523422700980582056135),(1550,599232499111764944048062873734),(1551,837748699420827695),(1552,15369437304),(1553,11031603344631304355874),(1554,15839174835),(1555,1049460773398061206),(1556,1445686270402904102),(1557,599232499111764944048062873743),(1558,1071983720074961031),(1559,13557293213),(1560,106115020071065),(1561,67102135213099909569921110),(1562,122606015725596),(1563,828762947891486858),(1564,14899912858),(1565,999886538786652175),(1566,16376389843),(1567,86871082655759),(1568,183625354764302),(1569,12617969311018801094687),(1570,19647110851798349423779854),(1571,3209985700644520189966),(1572,864777994169081871),(1573,8929034874177625145458),(1574,1933405),(1575,24698945584),(1576,68915892971992665942253714),(1577,837768498281513018),(1578,8191142586633432539271),(1579,71939498793112749145948328),(1580,102815747006603),(1581,1071959527463968941),(1582,810742502202261534),(1583,136355683664045),(1584,136355684122804),(1585,864790096045736000),(1586,824256600088977543),(1587,7084337941660231131200),(1588,8191196629278802469006),(1589,815247750492995727),(1590,7084391984856363483200),(1591,122059348205715),(1592,8781690634858845749382),(1593,1094505566838505638),(1594,1035945574924869696),(1595,1094505566905884838),(1596,1071958427885191337),(1597,999886538719502471),(1598,1094505566838243399),(1599,1860043827621675046),(1600,2744408),(1601,1117025760575856811),(1602,1071953480082833547),(1603,1071952930192801934),(1604,130857051840685),(1605,15168037037),(1606,127558852591782),(1607,102816753819818),(1608,15503966383),(1609,73450730043779953600913542),(1610,788217355763310608),(1611,968374537145409671),(1612,9187505475537685807239),(1613,7932924197847889485967),(1614,968383331963191431),(1615,8929066406522781909138),(1616,549699483293319691374515273862),(1617,102815948292235),(1618,102814673133707),(1619,999901932352168075),(1620,1035927975692394550),(1621,1094492917286953099),(1622,869297544567799968),(1623,1071980969685639343),(1624,1071983720276967638),(1625,1071959528067948713),(1626,66527701631001),(1627,549710667370013839713662861458),(1628,8781690634856295686279),(1629,15906709713),(1630,1121515067961442473),(1631,75264044959202359117283497),(1632,102816082411559),(1633,122060555919499),(1634,1657391190574424112),(1635,1292624905967648790),(1636,134705611301043),(1637,396364601467945030),(1638,24697864240),(1639,14764671024),(1640,7140235206648326454113541548023822),(1641,7490215850328657715346),(1642,16712040629),(1643,136902151110825),(1644,1508732266602610702),(1645,133051510644766),(1646,16376430792),(1647,999920077649698973),(1648,136355079987368),(1649,133606166700233),(1650,1288108114348269599),(1651,8929061902373466046630),(1652,1818799),(1653,1116998266677551168),(1654,1585403418745954332),(1655,9187478466036227449016),(1656,102816485163155),(1657,1044952773643403353),(1658,869297544769151130),(1659,136904567341208),(1660,842269347921715334),(1661,130857723052075),(1662,6715317436811363737627),(1663,7121262966551994310710),(1664,65288783476248604570755208),(1665,121508249124892),(1666,75263159357832243644145800),(1667,16644980909),(1668,119311374590104),(1669,837756402579759239),(1670,127008022847647),(1671,9150454355355390812312),(1672,828762948898119827),(1673,1949855),(1674,599232499111751435999570624679),(1675,101167351849095),(1676,136905507012792),(1677,1121529913314574503),(1678,9187550532425552830630),(1679,9187577528183787217046),(1680,8191178615430451511449),(1681,8781713152855103619244),(1682,106115221414045),(1683,1117025763930816617),(1684,4827778040735130712100415426609286),(1685,1116991675178483832),(1686,9039904513996642492566),(1687,6715326496793754263686),(1688,1067447680156934282),(1689,968375087236792473),(1690,130304678707373),(1691,124806650757288),(1692,8412557571359201657000),(1693,68915413320611904489603206),(1694,106115221545129),(1695,1693419988130259000),(1696,12550799535),(1697,999920077112828061),(1699,68915893003520062491336849),(1700,1094477526137757831),(1701,68915671629080378624761991),(1702,136353603281051),(1703,136351992701101),(1704,136904030462136),(1705,136903225057464),(1706,8781474434036232470663),(1707,124258371362986),(1708,711647909250457630),(1710,1040432681274720431),(1711,69823878640316744065187990),(1712,71939609680763665520074886),(1713,106115221495975),(1714,968375087236694151),(1715,11437499272096421175318),(1716,71939461931154746920763562),(1717,1121521114201645228),(1718,133605092581515),(1719,16617114680374698255540980816824975377),(1721,837768498281513075),(1722,133056342835259),(1723,133056343523430),(1724,133053390700598),(1725,963870386016215063),(1726,995384038939361424),(1727,7896044219949998620695),(1728,8929251051358054056050),(1729,31131869213123432016953358),(1730,9150620988537844391975),(1731,50580689248278),(1732,1504242962169978911),(1734,11437373169657520111647),(1735,3367548648892260790728930442054176270729756678),(1737,106114684543121),(1738,133603213631661),(1740,175926223011887),(1741,1441187618913443865),(1742,68915671629080378624622727),(1744,968367938397724810),(1745,216198623187427350),(1746,15975272211790069809183),(1747,2398328957001978265617),(1748,1999005),(1750,864792845160399020),(1751,1099011913835569335),(1752,7895918079570966880271),(1753,12550791325),(1755,911230258850741961273679347778),(1756,69823362077430136337154134),(1758,8781690634858845749391),(1760,13761721474687680520226),(1762,7896017208799139078230),(1763,23623311433),(1764,1040432681274515591),(1765,6863017558368784269427),(1766,74962182506741865060286606),(1768,963857187447627791),(1769,64684431138816591129526358),(1771,1071953480082636939),(1773,7895909072372517560347),(1774,202317119365137),(1775,1396207697397170198),(1776,1071953480082833423),(1777,1121523315305423032),(1778,1071953480082866215),(1779,10551794345579810906126),(1780,117570471175457090184601610),(1781,7896075756693806645334),(1782,2629680),(1783,50579615465489),(1785,1099011914708263090),(1786,1860019085119840278),(1787,227051231723534),(1788,133055268962363),(1790,133055269781590),(1791,16712098012),(1792,14765465781),(1796,136902151151776),(1798,1360122824748253222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568235,get4 s2568235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148230bc61706d9 0x18fc31e84c908aa 0x351618282e68993 0x1ee26adc0a70fd5) (w 0x1ef25d1c8dd1746 0x1ec2508c8dd1422 0x35c626a8d7b0242 0x7726c5c3990445)) (q (w 0x365e08f8d91814e 0x367e1268aab05d1 0x18fa222c00f0889 0x1d5a6d5c6230772) (w 0xd04163800d0216 0x5f26dacdff0ca2 0x18841a089af01f2 0x12c1e08a4112f6))) (q (q (w 0x36ac3ad8dbb9b56 0x16c420f45798af2 0x12c1e0817c9b7f 0x373e5208d369b87) (w 0xb5a63fcc7f0e61 0x28042af4dd58562 0x1bdc45b891f0c66 0xe944894a018de6)) (q (w 0x124c3264dd9875e 0x37666ec837a8927 0x6845ad8db507b9 0x36d61058bb90a9e) (w 0xf7a6f8c96b1bfd 0x2d5a6fdc64f0a52 0x15e25abc231058e 0x15ec2ee85db168a)))) (q (q (q (w 0x118c29e4e0383fe 0x26e45a2896b1c0b 0x27ec2bc851f02ea 0x1e441a081ad0202) (w 0x36d40ff8e0319aa 0x32ec14480d282eb 0x370c320895b0066 0x4545a283c10096)) (q (w 0x2d6c32784450c42 0x25fc29481ad1a62 0x15ec26a83db07ba 0x7fc2bcc5db1a6a) (w 0xf724adc1751b6a 0x2aea698c6510a52 0x360255dc6151be6 0x11142e64d81910a))) (q (q (w 0x34c26e1c6551a6e 0x333a0bac17512b6 0x151446c495b85f2 0xe1c1f684fd09f6) (w 0xfe42b185610706 0x1d9c37c891f11e2 0x175417c85eb0ed2 0x23663fa87f10fca)) (q (w 0x150414889810ac1 0x276a6f9c65107be 0x5d2701c2f70132 0xa5c6d541758aae) (w 0x170429e429796b6 0xf7432885691c0f 0x382e2a781a10c9e 0x279c3fe4e0f9772))))) (q (q (q (q (w 0x1f3c34e4e119096 0x384670882f90f9f 0x14a4709c4ff12b5 0xbe46f688f09c2b) (w 0xb5a70cc38b1c2f 0x29c17c88fb118a 0xf7c1488e190fd6 0x155c7088e159c2a)) (q (w 0x361a708c0050baa 0x212c3fe812b189a 0xfdc2a08b2e989b 0x2cbe27f838b1c26) (w 0x38442ab8e151899 0x1cc42b14c4d800a 0x384e27f8a6c9c23 0x3124434883d0bee))) (q (q (w 0x155c0028c4d0fde 0x281c703417582ea 0x6843278dff0ca2 0x17aa70acbb90a9e) (w 0xb4c3b44e1985f2 0x386e05382f91c32 0x2d8270ec5d50766 0x190431f8c5d0b62)) (q (w 0x38742ed8b451b56 0x38761d989b90bba 0xa845fd4e1f800a 0x16c40be8d390276) (w 0x2d1420f8641009a 0xf7c08a83b31372 0x34c4294854b099e 0x26ec70a86510c9a)))) (q (q (q (w 0x133e66a84d50766 0x247c2f685110ac5 0xfe437a86f7137a 0x86c1bc451185f2) (w 0x388e005800f1c43 0x367270fce1f099d 0x36761d989b90276 0x3674712c6b51019)) (q (w 0x133c1d989bb0bba 0x26ec70a820b1c3e 0x155c26a81750766 0xce455a8c609b3b) (w 0x2ad649b83dd0eb6 0x87c0218d1701a5 0x23bc3148417091e 0x34d416685df0596))) (q (q (w 0x193c4dd8231058e 0x352c11242cd8ca2 0xdec1be832b0eb6 0x389e70d871c9c3f) (w 0x17541668e1f0276 0x155c29481af0ca2 0x389a166c9371376 0x387e63085d5055a)) (q (w 0xce41958ab51276 0x1416683df07ba 0x28d2166c9bb0aae 0x317c69c4a35814e) (w 0x24ec5718d490656 0x218c4dd86b5101a 0x3674707820b059a 0x28ba713c1750aae)))))) (q (q (q (q (q (w 0x2ad44898e298a52 0xebc1d28e2b926e 0x5d46ce8e2702d6 0x5d65238e1882d7) (w 0x1582523c2f91891 0x18042e947398e72 0x158449088f09b3b 0x270c6f382d89243)) (q (w 0xbdc37c895f0d42 0xa5621f82949bcf 0x2e9221fc5571b69 0xac41f74db59bce) (w 0xfe416b839b072a 0x389e37c895f1386 0x38b62ab8e0f0415 0x19c4377443f887e))) (q (q (w 0xda44af8d8e8ce3 0x361c39e8123024e 0x17543e743698ac2 0x15040dd865103b6) (w 0xe0c1c383f906d2 0xbe40538e171bda 0x21043f987db06d3 0x21ac43a881310be)) (q (w 0x19c633883fa9b1f 0x204c43a886b06d1 0x1c126f6c0051082 0x1f6a717c5450a86) (w 0x37b642f87f31bda 0x10fc0ff81f90aaa 0x15042b0443f82d6 0x38ce2ab820a9c63)))) (q (q (q (w 0x15541d989bb1c2a 0x14a46f94e35887e 0x386c17c85d50ca2 0x1442f87f3014e) (w 0x7e421f83b302d6 0xdf271ac5551c6a 0x38b25f3c73d17ce 0xb4c5d24e2d9c6a)) (q (w 0x38de05386710702 0x38dc71cc2f90009 0x38ee00281f90fe6 0x199c3988dc71c5d) (w 0x19c40ed839b1142 0x29c1f583ed0376 0x943328e2e9c7b 0xb646e380e3030e))) (q (q (w 0x2284462891f03b6 0xfe448b86ef0dee 0xbe471ec0a71c7a 0x7e43ed87f31c76) (w 0x217c43e8e2d03fe 0x10fc43588751026 0x5ae71a816b000a 0x376221fc2f71c4d)) (q (w 0x15540b54e279a72 0x9de1c1827682d7 0x288e34e83cd1445 0x17dc17b82771b4d) (w 0x213c42987a10256 0x75461f883b100e 0x2e2c1e682d684ef 0x2a1c3d44b8b85ee))))) (q (q (q (q (w 0x1c5c5c587ab0962 0x1a743228a150d8a 0x195409585f70d36 0x21226d3c1d5187e) (w 0x153c6d386451bfe 0x7541058da784ee 0x155c3f64e2d8046 0x19146ff87fa9c6b)) (q (w 0x38d42ab820b0a9e 0x38b60b580051c5a 0x33661208cd91881 0x214c427880706d1) (w 0xda641d87ed0faa 0x38ee1e683cb1625 0x29c71d82f9122d 0x2eba71fc12b122f))) (q (q (w 0x2a1c03f87f90ace 0x191437787fb113a 0x1f2c1f482f907f2 0x1bbc6cc4e419c7e) (w 0x6240ed8e439142 0x1fac3e980a707d2 0x7fc00283691c82 0x5ac0118e2d03f2)) (q (w 0x1eb471d872a9c5b 0x228436286ef1716 0x30fc09585f70d3a 0xf3c7014b8b83aa) (w 0x1e7c4b68a7107aa 0x9de01182771716 0x1e5c27f88bf0ec5 0x1faa3b1c5570ffa)))) (q (q (q (w 0x9dc3b18b8b8aae 0x38b40b58023000a 0x310c075856e84ef 0xbcc45b894b0c66) (w 0x26ac623869b05de 0x29c27f838b0bee 0x245c179c12b10b6 0x199c717456f8256)) (q (w 0x157c1cd839505de 0x1bbc39883f707f2 0x6244cc81db1142 0x25b43e980a707d2) (w 0x200c41f883b1096 0xbbe011856f1086 0x1fac3f683e9165d 0x7e417787cb0ffa))) (q (q (w 0x14716827703fe 0x219213bc16b0046 0x1c5c2b7ca870962 0x1a744338a150d8a) (w 0x19542fb86450d36 0x155c3f74763907a 0x1d8e04c8763122f 0x1a842ab85f70fdd)) (q (w 0x13fc04c85630e7a 0x20f4002876310d2 0x9dc01187a3109a 0x15bc433476382d6) (w 0x285432a8c490c8a 0x1a7438b86c50d36 0x1fbc41e8189154e 0x21a427f8a8a8adf))))))) (q (q (q (q (q (q (w 0x1f5c0c4812b0ade 0x7fc0fc87ef107a 0x1413b884d0ec6 0x158a13bc16b0046) (w 0x15be27c816d17ce 0x339c1418a2f18a5 0x18fc30a854f1b56 0x754105856f0c82)) (q (w 0x9dc04c82f70766 0x1fb40b580050f42 0x122a2b7c16b0aae 0x368c36384d90e32) (w 0x8e417c80a705b2 0x13e44bd8dab19ce 0x1a7a3b1c3b3000a 0xb641f583ed04d6))) (q (q (w 0x1b1c37b83f907f6 0x20d4597c2f90d3f 0x56c3b1c76317cf 0x214c403862b06ca) (w 0x1fb405381ff0faa 0x8c2b7800503f2 0x1aba2b7c27702d6 0xf3c6b746af9372)) (q (w 0x1eac40f88711106 0xd5432283e51bfe 0x153c57381d5187e 0x140ea83b30416) (w 0x5ac01182770ade 0x191423f89a69adf 0xecc4dc80a706aa 0x2d8e5b1855e86ab)))) (q (q (q (w 0x7fc1aac2f906a9 0x9dc0b580051ade 0x167c5c64d6f8ade 0x1fec4bd8d1909f2) (w 0xecc322855705f2 0x1413b856f1ade 0x1f2c1f485108adf 0x1bbc1ea8df68a23)) (q (w 0x1cf26b7c3f913b6 0x82c0d98563087e 0x214c40381d50f42 0x23442af443f814e) (w 0x199c1be8e2f022e 0xfb41c0839b0472 0xfe41fd82d907d6 0x1bdc36382f91bef))) (q (q (w 0x10fc0ff87d5106a 0x214c27f80a71332 0x8c42d8807109e 0x288c1e781da887f) (w 0x29c6b74835814e 0x15c43174835906a 0xbe441a45758aea 0x5ac002843f0c5f)) (q (w 0x333a21fc56f04ee 0x1ff427f8a238a9e 0x15bc21f8e3303e6 0x256a6b7c16b0046) (w 0x13fc4998e038a82 0x7e43e587fd07d2 0x10fc71a8d6f03fe 0x5ac00280230ade))))) (q (q (q (q (w 0x219a21fc00505f2 0x9dc1d9864508fe 0x5ac21f884d10c6 0x8e463e886484ef) (w 0x265416d88df0916 0x1cf4398886712be 0x29c42b183d50c8a 0x29ba2b7c4ff0caa)) (q (w 0x7fc3eb8c7d8312 0x13fc624856f0f46 0x140ea827710d2 0x5ac21f884d0046) (w 0xdf20b5c43f122e 0xb641fd82390702 0x5ae2aa816a84ef 0x111221fc5dd1a6d))) (q (q (w 0x1d6a2b7c3db1a6a 0x245e49b856f16ae 0x370c5abc2a316b9 0x245a69aca87122e) (w 0x245e5ad86511bfe 0x38526b7cdd507dd 0x1c9e0d0854f0e4e 0x37fc32883410af1)) (q (w 0x120c23e80d48af3 0x147c5a28ac50bbe 0x34e455140d592f6 0x120e0ce8dd288fb) (w 0x26ba6e1c089039d 0x374e0bf8177099a 0x158a6eacd3907b9 0x1f9a14ac48b052a)))) (q (q (q (w 0x17dc34e86c505f2 0x38b602e868a8fcf 0x13be1ee84ef11f9 0x1c9e0b587271c1d) (w 0x1e943cc8b330025 0x77466880e30252 0x19ec336867303b6 0xe8436386df0dc6)) (q (w 0xb5c38d873d069a 0x29c169867113b6 0x14a448b42d386ca 0x3040de85608743) (w 0x19ec48f87d30f3e 0xb5c4ed86c71626 0xc6c1488ae7014e 0x140dec3dd07be))) (q (q (w 0x225416b46718742 0x37fc1a083db0522 0x76c34e86c5000a 0x29c0c18529035a) (w 0x19c40de822d000a 0x150c14a41bd800a 0x36d438d873d0a8a 0x1e9c42087db1bce)) (q (w 0x56c0de886b10ea 0x18ac3938005014e 0x14a40ea8578837b 0x1c9c1d0822d035a) (w 0xa8c3ad4295837a 0x150436783df07ba 0x26e432a8b13122e 0xf7c14883dd0636)))))) (q (q (q (q (q (w 0xf7c1518bb68af3 0x26e42bc82970ce3 0x36ec27c8be68af3 0x1f9c42188030fa6) (w 0xf7431580a702b6 0x1c9c00282950af2 0x311c33841bd837a 0xe8405383dd0636)) (q (w 0x6f41c083b90782 0x140ea8d8f000a 0xd6c3ad41bd8e4e 0x37b40de8c4c852b) (w 0x1a7a0dec72703aa 0x4c108871105ee 0xbc6e943a18e7e 0x15e609d8ae306fa))) (q (q (w 0x6bc0ed866d0741 0x2b9c16943a18306 0x18ac002815b04d2 0xf7c14883b31376) (w 0x1451a89fb1a72 0x56c1d083b31372 0x18ac1b28005014e 0x6f41d985791376)) (q (w 0x2cba169c16b0e4e 0x387426743a18cda 0x6f4169800503aa 0x13fc538801285a7) (w 0x60c2bc8741059a 0x15ba166c1ad035e 0xe943288e2b06ea 0x14a44a482cd075e)))) (q (q (q (w 0x387c1ef42cd82d6 0xce42bc89bb03aa 0x133e0028a350656 0x133c1d783a51569) (w 0x1c9c0b582d3059a 0x17546f942cd837a 0x6bc70d82f905a7 0xecc4dd8579123a)) (q (w 0x38f471b44cf814e 0x1f6c267887d05f2 0xb3443588751026 0x140b58727037a) (w 0x134312863e837b 0x193a166cd05168a 0xee431182cd0aa6 0x5fc0058158859b))) (q (q (w 0x188420f804d0b62 0x133e5a286410c7e 0x189639d86451011 0x312a338c6550b9d) (w 0x133c1e08c530c8a 0x28bc15786710bb6 0x14cc29a833f122a 0xb340ea819f0336)) (q (w 0x362338c54f1292 0x32ec0b98d370512 0x34644bd898b1576 0x5cc2578e0482e7) (w 0x133c20d808b0a9a 0x370c4a482cd067e 0x6020b9c1d50a9e 0x72c025808b168a))))) (q (q (q (q (w 0xb340b9810b0022 0x5ce2a78dc31292 0x29644c583230e75 0x1d6c007800b0256) (w 0x314c5db8d370022 0x370c0b983810782 0x25246d382cd0ce2 0x140b580a70a9e)) (q (w 0x2a8a0b9c1bd0046 0x26e401485b10eb6 0x4340bb433f8766 0x2a8c1bb817e899f) (w 0x188420f802908b2 0x26e45a286410c7e 0x154c418454d8766 0x1abc2a68ce68ce3))) (q (q (w 0xecc118822b0ce2 0x18fc19f8b608a9b 0x26e45a28dab0c82 0xa0c673433f8766) (w 0x19a338c64112f6 0x2c10d4067821a 0x25ec3388ce7001e 0x1d6c71146739372)) (q (w 0xd0c1418d188d5f 0x72c0b4837b06fa 0x1abc49d8225010e 0x154c1d989b90ce6) (w 0xdf41408176810f 0x21c08581310022 0x2c01784ce810f 0xbe09d893b06fa)))) (q (q (q (w 0x66c0b4c21f1c41 0xa041be41cb833e 0xecc4dc80868503 0x21c1668066810f) (w 0x153419f802f0396 0xbe2a783b31372 0x19e0de816b02e6 0x1f4c0c483a103b5)) (q (w 0xda472088431006 0x140ea815b014e 0x19c31581bd0046 0x1f540538762810f) (w 0x18ac0ad880710a6 0x21c1aa800506ca 0x6f4011800500ce 0x21e179883a80cf))) (q (q (w 0x153c71f896d12b5 0xbbc0118005010e 0x28041fd4087800a 0x257c6fb8d6e82e7) (w 0x1cf42b141cb8df2 0xe541cd81cb059b 0x214c427880702e6 0x22fc1fc41cb814e)) (q (w 0x29c4cc84ff0396 0x120e5c85b05f2 0x72c177ce39106a 0x8c0338087000a) (w 0x2a8a033c555037a 0x21e116832b074a 0x35820dec9cf06e1 0x16520e5c6550ad6)))))))) (q (q (q (q (q (q (q (w 0xbce32a828d04fe 0x36f21aac04b02ed 0x236432843698caa 0xe6e0d085290f96) (w 0x1ff427f838b02e5 0x3cc07c817682e7 0xf0402580d50682 0xe6c1ee89fb18ba)) (q (w 0x1fcc61f8173052e 0x155c0488937000a 0x194206ac06702d6 0x167c2ea8433152a) (w 0x247c3ae85ed1c32 0xb5c1e086c7118a 0xf7c4fd8291088a 0x1fcc0b982970736))) (q (q (w 0x3542ab8b8b126e 0x35603380051716 0x31820b9c8df1119 0x36ac6e7439b984a) (w 0x1fc2ee85db168a 0x38d21d0c6150f22 0x1c7206ac06701aa 0x26ec70a85790d6a)) (q (w 0x4c438e44cf8766 0xce41568dd90276 0x31822a6c8ef1b2a 0x2e0470c45798926) (w 0x13fc2a685790baa 0x24dc3f984cf0ffa 0x5ac03380050aae 0x155403380d51c6a)))) (q (q (q (w 0xee430c863e81ab 0x26544a880e4899f 0x1417c80d481cb 0xe2c27f863481ab) (w 0x15e621385868a9b 0x1f8a339cc3f19b1 0x380c49046cf8e8a 0x2c008873e8dbf)) (q (w 0xe0449046e3801e 0x19141d087fa8e23 0x22ec70c43a18fee 0x194430785d50c66) (w 0xe2c2a787278c9e 0x153c328473f89fe 0x8c39f87ea8e8b 0x2d8a39fc7fd0792))) (q (q (w 0x24fc37b860f123e 0x1cfc3e583e907ee 0xe843fe838b09fe 0x8c03380050fd6) (w 0xe862ab80d50792 0xf241d9802f0a21 0x39425a84da805f 0x1b4c2f6875d12a2)) (q (w 0x144621384ff0b42 0xc43fc87f10fca 0x1ff432282f90ff6 0x5ac0338005005e) (w 0xe8406a83c90046 0x404487402f8aae 0xba033c6070c12 0xa040bf402f8aaa))))) (q (q (q (q (w 0x5ae543886681ab 0x1fbc32a8c490961 0xe8632a8c888503 0x9e32a80270ba5) (w 0xf04258ca1f197d 0x191442683a118c6 0x1fc5a288671b56 0x236c14046d390c6)) (q (w 0x1ca4392895f0e2e 0x195453c86d28503 0x1d441c08da48da7 0x159c2b68baf12f6) (w 0x13e427f88690da6 0x90463a828109be 0x1fbc09584d510ca 0x155442f4281907a))) (q (q (w 0x20ac2ab82810da7 0x2cec44b4281805e 0xe84631473f8caa 0x218c322884d052e) (w 0x1cfc2d7816b0ec7 0x5ae01782810aaa 0x34d239fc4950a79 0x25ac58147e790c6)) (q (w 0x1f9c5c4851f168a 0x219c322884d052e 0xa04431816b0ad6 0x31242fb416b805e) (w 0x1fbc2aa885f1056 0x155442f84ff14da 0x155c0b58869107a 0x155c624416b805e)))) (q (q (q (w 0xa5e24b86fc8503 0x1d8c1158153067d 0xbc433802f02d6 0xab453e44978ada) (w 0xebc49d89bb101a 0x21340438d0718c6 0x15b443386550c8a 0x21e017816b092e)) (q (w 0x11fa24bc6010c79 0x5ac01783b310c6 0x1bf608b896288ff 0x1c5c16d8291004d) (w 0x183c46640278d8a 0x1c9426d84950c0e 0xdf411c80270efa 0x219421384d50dfa))) (q (q (w 0x13544b1402789fe 0x310237ec865084e 0x8e42c3874f0e32 0x159c37e811706fa) (w 0x13fc4328427004e 0xe5e32a8396804f 0x173a37ec7171881 0x183c488864b0a4e)) (q (w 0x177437e877d0c66 0x318c27f88650caa 0x9c1c083af074a 0x21c23f828110d2) (w 0x1b4c017882b02d6 0x2c0c19f4027805e 0x218c014896b145e 0xa60b58027005e)))))) (q (q (q (q (q (w 0x191442689bb1c49 0x219c013816b1b92 0x19144264087805e 0xe946838c628503) (w 0xbc0b58087075e 0x17741cb40298052 0x21e2b586b118c6 0xbc32a8dc91ac2)) (q (w 0x9c014856b02d6 0xcfc1d78086867f 0x9c014802f02d6 0x4fc30f8086867f) (w 0x9c0b58029067e 0x7ec2014027805e 0xbe16184448053 0xf7a043cc410ff1))) (q (q (w 0x1504294855f17ea 0xcfe0c481da82d7 0x11fe42b88df0f41 0x187e42b8d3f10b5) (w 0x19542da800b04c1 0xa2413e859484c3 0x24dc2b78d308ec7 0x76c04387f28adf)) (q (w 0x1cf439886a1132a 0x1abe00886ae8efb 0x104e30e84130c9d 0xc4a3f3c45d0a79) (w 0x1942418c22d0462 0x29c3f648359c62 0x236613e837c912f 0x336a46dc3ab0051)))) (q (q (q (w 0x19cc3fc890f8062 0x32345a88d848ce7 0x158c21084f909fe 0x1c5c39882d90916) (w 0x245e34e88a10d8a 0x19ca49fc403004d 0x19ce3f587ed1ab2 0x233e3e988cf19d9)) (q (w 0x245a4adc401004d 0x19442ee83130512 0xb642b082390a82 0x1a7445086c50e62) (w 0x81400281fb187e 0x33f441d491785da 0x19cc48b85f703b6 0x7ec1028c3f0402))) (q (q (w 0x155400f4917800a 0x24fc4ad8027122e 0x24fe22e881c922f 0x814202495b8312) (w 0x4a4ccc02712c7 0x3c37185d312b6 0x15ec222800b0022 0x314c62e8d371a46)) (q (w 0x62446740138caa 0x155400f877d0ce6 0x158439a88b70c3e 0x183c506856b187e) (w 0xe5c328864d0a82 0x101410080130bba 0x141da83bb0702 0x155c0138917077e))))) (q (q (q (q (w 0x19a400f40139332 0x117412085a10aaa 0x3c13085d30e5e 0x15ec222800b0022) (w 0x33fc69b8d2b1a46 0x24ba130c655061a 0x98418982c10a4e 0xeec1da801307fa)) (q (w 0x1432a8917077e 0x14d41604013804e 0x1004102831313f6 0x4c01386550806) (w 0xe5e71489fa84c3 0x4c01382611232 0x9841dd802884c3 0x26042b14029804e))) (q (q (w 0x2d445ae84f90522 0x187e20082ed1a32 0x13fc5ce816b1411 0x5ae2aa87fd0fe6) (w 0x14a429a8d9d0c9d 0x19541ef8b5d07b6 0x17ac0c182d28ce7 0x19b430f816b03b6)) (q (w 0xb5c462875d0d8e 0x1461f86730522 0xa24116840105da 0xeec0148bcd0802) (w 0x4e013801304c2 0xbec3d081890f29 0x9866ed88508053 0xb4e16580830581)))) (q (q (q (w 0x100c20082050626 0x9c00983ab0caa 0x26b46d1871c8c3f 0x2b8c4bf81170472) (w 0x34e2339c37b06f2 0x119411246e3926e 0x1ff427f8b8c919f 0x1ff248bcd590fe6)) (q (w 0x1fc43f987f90a22 0x2fac2e7495b8fca 0x26f436282d70522 0x19544ad81dd0d3a) (w 0x72c4678b51187e 0x4fc098816d0bde 0x9f41be8ce7022e 0x100c20082ed0512))) (q (q (w 0x24ec11683ab000a 0x4c30f88db179a 0x358c1be4999804e 0x7724e7c3ab027e) (w 0x5ae61f816b0f9e 0x17540b589bf1739 0x45c0b68b510736 0x9f43398a9b06fa)) (q (w 0x100c20082ed0512 0x236c4cc89bb139e 0x4c1d5861f179a 0x5b41be4013804e) (w 0x5ae264864e804f 0x3464673439b8c46 0x1aba30fc2550b5e 0x81c187830d0736))))))) (q (q (q (q (q (q (w 0x1aba46dcb170806 0x29b46cb4999926e 0x1eec0538c7c937f 0x28064df89cf8f5e) (w 0x351c1bd88af0ce5 0x37f2339c40105da 0x8d420986731402 0x81c186830f1332)) (q (w 0x4c57f84030802 0x33dc46d4413859e 0x104e16780130826 0x19ce16780131401) (w 0x15bc2948a2f1a71 0x2bfc3398937156a 0xeb41d482cf0026 0x1b32339c4130746))) (q (q (w 0x98453748db9a9e 0x2bfc33980a711b6 0x104c1d183ad0752 0x104e2aa82cf0026) (w 0xe8c62e83ad1a9d 0x1de450c46738752 0x19342a0860f0abe 0xe043f985dd0ca2)) (q (w 0x143c1d483a318ba 0x15543d883ad0ffa 0x236e66d87ec8ef3 0x175432684930c3a) (w 0x158c39b89bd0bd6 0x124e00987b10a1e 0x124c3fe85550735 0xbb4186830f18ba)))) (q (q (q (w 0x4c2018401040e 0xb4616885848737 0x21c4ad84270b42 0x22743fd80310ff2) (w 0x158c3988645132a 0xc63f987fd0fda 0xe6a043c5d51589 0xb3c00984130ef2)) (q (w 0x1f244df887c8737 0x4c57f88cb15fe 0x153c327860f059e 0x124e1018bd08827) (w 0x104a4adc50f10b5 0xe6c1c083ad0aaa 0x28060e286508827 0x257c350868505b1))) (q (q (w 0x20d616588348d0b 0x282639e8769189d 0x80c1768c3f0d0a 0xe6c20984030802) (w 0xb3c00987788827 0x26540e946858826 0x20d439e873112be 0x1fdc32a86af0596)) (q (w 0x100417684030406 0x1de62d08b8c83a7 0x166c3fe87f90a1e 0x195427384eb0c82) (w 0x33cc51144eb86fa 0x74c13e828909d6 0x100417680130f62 0x100c20082031062))))) (q (q (q (q (w 0x104c167839b0d0a 0x1a846cb86d283a7 0xe6e2a08a2e8407 0x1cf42b185010da5) (w 0x74c3f787bd0406 0x2e420e9c2cf0026 0xc346c94203874e 0x13ae22283da8827)) (q (w 0x79c46c46859a72 0x1b4e1d484030802 0x21920e9c55703a5 0x256c3dd48358b42) (w 0x256e2aa8afe91b3 0x21f2506c3d505b5 0x361a0b9c7ad02e6 0x30843ad4a23822e))) (q (q (w 0x2a5618683fe946b 0x262a55dcc3f1211 0x13246ff4ae78eb6 0x74c59f4b138c2a) (w 0x14044df4b2f87e2 0xb2c3a28206937f 0x2cce2018401061a 0x11f259dcd471545)) (q (w 0x2e5a23ec9371666 0x153c66f83dd1872 0x30025b0c2070342 0x2d8e1be84f7007a) (w 0x14dc0c185410bfd 0x10dc2c8860c9703 0x125e2c48496886f 0x1626284858b1121)))) (q (q (q (w 0x18dc1bb84e90b31 0x10dc24b8b710b12 0x2e0429f4437894e 0x15043be8560892f) (w 0x13a629f85370306 0x5340a288cf092d 0x129c59f8b63022e 0x18f428b85b28b13)) (q (w 0x18f22c5c3ad15ca 0xdf45b182831572 0x2cfc2c5459986f6 0x18de0538bca8b17) (w 0x2b9658f825f130d 0x1dd458f803d1839 0x13e427884f51703 0x2f9e0538908972f))) (q (q (w 0x1cf44af80ed0801 0x174a076cc3f0ac6 0x2c5124beb855a 0x129c5b14bf58eb6) (w 0x3c0058d3a984b 0x31364fe83429897 0x1634589843706f9 0x1d45fd44379a32)) (q (w 0x148a2c6c4970a72 0x13dc225858f0946 0x163455144a389e2 0x53408b8589094e) (w 0x45c5f345898a82 0x30946b186cc8b1b 0xdf41f881d31666 0x26fc0ad837b065e)))))) (q (q (q (q (q (w 0x148a2c7c58d165e 0x31f627884f70896 0x32ee43c8a7510f9 0x112c65fc96b145d) (w 0x26c427884f717ea 0xfc40e989b1894e 0xea41d1858d059e 0x163c1c083ad1976)) (q (w 0x361a2c7c9bf165e 0x25ec57f85898b12 0x13e41f881d3059e 0xe6c6c34cbb822e) (w 0xe8c1d683a91a56 0x2bfa1cdc1171976 0x32ee27c897b184a 0xeb41d489b115fd))) (q (q (w 0x26c61678cbb0746 0x2cbc1cd83f103a6 0xe6e0ad858f0a1e 0x2a8c2c5835b0685) (w 0xa0c27285088b17 0x8b44678ce70a6e 0x1cc42af85410b16 0x5340a28d911142)) (q (w 0xfc40e982cf022e 0x2d8c3ba858a89cb 0x74c16784e50b32 0x191469344e587e2) (w 0x26f416c85e9112e 0x175439e873712be 0x150432682ed0abe 0x2ae41a18c4d048e)))) (q (q (q (w 0xdf45b182390eea 0xfc40e9858d06f6 0x3602272c4e5059e 0xea462f858b9ae6) (w 0x37f427283a3075a 0x2a8c00483428b1f 0x188c673828304ca 0x223a2ccc5090c7e)) (q (w 0x317e46c8c4d8c8a 0x143c62f83ad0b31 0x56c167858f09f2 0x163e597839b137e) (w 0x317e4fc8d2d0c51 0x1dd41d48d490439 0x17145918a53088a 0xf7403989371b2a))) (q (q (w 0x3b2591c8ef0672 0xdec1be8d470472 0xeb458b858d01db 0xc3c59d458d926e) (w 0x100407681171576 0x1a12076c937059e 0x341c07683a30752 0x1636597858d126e)) (q (w 0x81c51781c513f5 0xa245518d471a72 0xeb458b84f30a12 0x15045a14685926e) (w 0x5340a28d870e82 0x34e258bcaff022e 0x10041bd837d04fa 0xea45fa4b3b926e))))) (q (q (q (q (w 0x2c5c59d83a317eb 0x13e428786851a0e 0x74c1678b2f0b1a 0x163c49b815b07e2) (w 0x21c5c1439b8736 0x1d4c27c84550fee 0xeb430a8d1912f6 0x1fb45978cdb0ff2)) (q (w 0x1dec5c140878736 0x2cbc3fc85a10a1e 0x21e1cd80870ffa 0xf6c1bd80f71751) (w 0x163619c8d4907ba 0x1a14187851316c1 0x10043fb847d02a6 0x1ff223ec58d0806))) (q (q (w 0x74c23e858f8ef2 0x21c20082ed07e2 0x2cbc3fc82cf02b6 0x1a143fe447d8736) (w 0x2cbc23e84f90a1e 0x21c1cd815b059e 0x21e1cd80870ce6 0x29521cdc2cb0625)) (q (w 0x16844f4447d8262 0xf40808c1c8ce7 0x34cc27a84f106fa 0x34546734685827e) (w 0x226c3c947539546 0x1dee2008b6f05da 0x14da4f4c6450f8d 0x9f455785b91572)))) (q (q (q (w 0x153c189864f0ca2 0x74c16786571666 0x2c345b7840107e2 0x2a8e2a78a2e94ab) (w 0x29541d183a90f86 0x273a52ac087161a 0x21c3d8897b09f2 0x45c2c44aaf94aa)) (q (w 0x2cfc4e78aff1976 0x1ec41f881d3059e 0x27a4557808714aa 0x288a2c4c0870f76) (w 0x273c32889b10a82 0xfc40e98b3f0bba 0xea43e18a550f62 0x27a404385890746))) (q (q (w 0x2d2a2c4c0870f76 0x25ec28e8d1b004e 0x4fc61240278756 0x9c2d68df09363) (w 0x2242013c3ab1a32 0x158c210887d09f2 0x1c5c398848b1882 0x29c0ed869d1142)) (q (w 0x1f8c0c48b3f111a 0x2954610802710b6 0xfc40e985890756 0x27a627f8c80939f) (w 0x2aec511c2050805 0x1df44af8a0c955f 0xdf411c85630e7a 0xeac0538aaf022e))))))))) (q (q (q (q (q (q (q (q (w 0x2ca2506cb2f0b12 0x76c2b0869d137a 0x21d443c80a70efa 0x142c27f826110d6) (w 0x273c52a8a0d0a0a 0xeac4d84261965e 0x21444f48c409363 0x26c4130889710ae)) (q (w 0x273c2c483f103a6 0xbec5c64261965e 0x222c0538c40939f 0x215c44b8c40941b) (w 0xb62506ca0d0c8a 0x81461f81db0052 0x45c1be82390806 0xeac4af86a11b22))) (q (q (w 0x1c6c5068dfc8053 0x16241308b2f0052 0x13e4272402994aa 0x74c16780290d0a) (w 0x162413083ab07e2 0x313442d4029965e 0x13fc4d887f284c3 0x26c401844e58ffa)) (q (w 0xfc40e9802709ca 0xa459787f70b12 0x1652014c02911b6 0x241c16b40318512) (w 0x2c844be844489cb 0x2a6c477811b0b22 0x100449b86570672 0x19440e283de8237)))) (q (q (q (w 0x1004189839b0586 0x3b22c4c403040e 0x3b6014850909f2 0x90c02e80e30d15) (w 0xb643bd81db03ba 0x19cc3b4895f0d42 0x2cbc3e280ed0f92 0x6cc04a85890512)) (q (w 0x1ecc3df82070f26 0xbb41e48087059e 0x3b601484030802 0xf7c121c52f0f39) (w 0x16261cd82c30ca2 0x74c167811b0626 0x46e014840107e2 0xf7c61f8d4d09d1))) (q (q (w 0x142463085bb0b72 0x2cec1bc813f02da 0x8ac11684030cae 0x2cfc13e8a9b0512) (w 0x46c1f881d301da 0x1392076c0290802 0xf741488183014e 0xbb40768d4707b6)) (q (w 0x3b601489370802 0xeb41d48d4f0f85 0x21c07683a30756 0xeac51140ed8052) (w 0x20c42c48c5c8237 0x14240b68b3a89d3 0x2cea2c4c3ab0806 0x1ff42d08917027e))))) (q (q (q (q (w 0x13a411582890b12 0x46c2008b2f0ff2 0x3b43d883ab0b1a 0xa616780870052) (w 0x2142043c47f10a1 0x1f6a076c7bb0a02 0x306208dc7af0a02 0x97c61b447f8152)) (q (w 0x51c57c44e982d2 0x31f45698bba8b1b 0x2e22c8c4a7020a 0x99455b468580da) (w 0x30ac0f7477b8012 0x1eb23fbc14b0ef6 0x2643d549078132 0x4162aa8104922f))) (q (q (w 0x2eaa4d8c2cf1129 0xd946b84a0d8bc2 0x295632a8d9e9447 0x28b2485c6551215) (w 0x155c23f4a2d83ea 0x2abe07c88ae88ff 0xe1255bc5e31ad1 0x195421543858bca)) (q (w 0x16ae2b885aa8857 0x19c22ecc5730bb1 0xec430f46718762 0x2ae629783de8c3f) (w 0x246a3fbc5590fed 0x2aee0fd891b8ab2 0x19c2569c5e317c9 0x8b430f4671845a)))) (q (q (q (w 0x51c0a0821c8c3f 0x2c5e10f83e295f3 0xcac63085bb0cad 0xfc40e983df07ba) (w 0x30da590c0290356 0xa2431e8a0713ba 0x33d4222833704fa 0x100449b83df07ba)) (q (w 0x100459088310356 0x7f41f881d3059e 0xb1c22249dd8052 0xeb4630826f1643) (w 0xa44ee83a90746 0x1d6c27549dd926e 0xea41d18d4f09d7 0x24dc4ee840309e6))) (q (q (w 0x1e8417d877893bb 0x222a3bcc85710b6 0x26f43d5888f0ce6 0x1de42b187370c8a) (w 0x2cbe1f881d3167e 0x7ec57f81fd13ba 0x162a599c4030052 0x341c59983a90746)) (q (w 0x20c41234b3393ba 0x1eac46f888a9697 0x26540438dfd0c8a 0x166427c85630e62) (w 0x74c16781fd167e 0xeb44ee802907e2 0x21e59984f31666 0x14422ccc33914b9)))))) (q (q (q (q (q (w 0x1684620842705a2 0x1e9c3d287990f52 0xf341ea807a85a3 0x122c16b85410852) (w 0x1f7c2ea80990ca2 0x2e743e2886f1036 0x257c33989cf0b52 0x1cc44ca873d0d2a)) (q (w 0x1ee2b18737137a 0x1ea2d4c67310f1 0x15d416885a905f6 0x22744de88b702e6) (w 0x1cc439b8735132a 0x2bfc59f87790ac6 0x7ec0fe81f70bde 0x21c1f881d30b32))) (q (q (w 0xeb4589407b8052 0x21c01481fb00f6 0x7de54c8afe80f7 0x100a168c30f1549) (w 0x18cc0b945758746 0x1cc439a8995116e 0x2d942a0860f0ab6 0xea42028313145e)) (q (w 0x7dc59f84030702 0xb3c1f881d300f6 0x1444176840482e7 0x11fc39782110dda) (w 0x104c1688d2b0ef6 0x2c8c0b9858d0dae 0x17bc01482cf167e 0xfc40e980870cae)))) (q (q (q (w 0x14720b9c07b0aea 0x26e42038027086e 0x195c03d8173075a 0x9e1f881d3010e) (w 0x24dc6a78bf51675 0x7f45a58b2f00f7 0x2cfc16780290296 0x2e5c01383f103a6)) (q (w 0xfc40e98b3f00f6 0xa40a581fd1696 0x300203dc2cf004e 0x195c03d84a70b22) (w 0x52c1f881d3167e 0x1ee01481fb004e 0x52c59d81ab19e9 0x3407e8ca0810f))) (q (q (w 0xdec04383430012 0x7f45a5814b075a 0x195c21b8d1a810f 0x1ec1d6837d010e) (w 0xfc40e982cf03f6 0x1ee01480270296 0x10141658c9b1615 0x15d46308c150806)) (q (w 0x30ac1d48732810f 0x5ce0a581ef0fee 0xeac63e841d0021 0x1ccc07f841305a2) (w 0x5cc5928ae50d0a 0x7bc0368575010e 0x261a043c14b03d6 0x7bc03687331a2e))))) (q (q (q (q (w 0x2c3a0b9c14b03d6 0x1b44c381f7894e 0x8460a581eb03de 0x84425584a30ef5) (w 0xea40a580870cae 0x5cc1d681730756 0x74c014802700f6 0x3102013c3f1059e)) (q (w 0x1fe2014c5ed11c6 0x29c453407b884e 0x5ce32287a0810f 0x19143dd42118f56) (w 0x29ca1a1c7c705a3 0x34e41ed4437823e 0x14462c988568947 0x31c20c7c18f10d5))) (q (q (w 0x2c00780110436 0x331445d88cc8b1b 0x166619b821e8b23 0x17322d4c4ff10a1) (w 0xbec3d446858bc6 0x1b5e2108aec8d2b 0x113a399c29f05cd 0x1de61d4844f845a)) (q (w 0x33a43bdc0270009 0x1b3427f8d2a8fef 0x22ee322885690a3 0x16a246fc64510b5) (w 0x277613084ff1bf2 0x101a54cc5a910b5 0xb741ed4aa5860e 0xa6c2224ae586f2)))) (q (q (q (w 0x2b9669c8ae495db 0x125e2538465092d 0x2612585c0ab1bad 0xe744084b13828a) (w 0x1cbc40687b51647 0x20341ce87b4965f 0xb5452382da9667 0x23c441a863485ab)) (q (w 0x1cf439a86f9116e 0x255c51848358ac6 0x5145124a478672 0x7e44bc4b4b866e) (w 0x29ee0588a7a96c3 0x1f4619b89570fa1 0xa9e15381af07c5 0xf724abc46515a9))) (q (q (w 0x2e5e7128337035a 0x37525d4c3af17bd 0x2e5a150c3df0542 0xe743c94b978fee) (w 0x2eae2d08811139e 0x2eac3e2839d1069 0x23ec45081dc9757 0x1ec45ddc2f9014e)) (q (w 0x45c408839d17bf 0x2f945dd87f897cb 0x2fd62ea865297cb 0x2ce4597833707b9) (w 0x2cba60ac0050fee 0x1fdc60a81af035a 0x52c5ef4b2f800a 0x305608b850f15fe))))))) (q (q (q (q (q (q (w 0x23ea60ccca503e1 0x1ec4053848b132a 0x108428782f91832 0x6bc27c8aff09ea) (w 0x2bfc5a587b5182a 0x2e5c0028b2f0a1e 0x255e0068956965f 0xcdc10e46978d2e)) (q (w 0x2ce460ac3df07ba 0x261a612c1af183b 0x6ac38e8a8b022e 0x30740c18c25035a) (w 0x4dc5dd87f2983b 0x82a5ddc117027e 0x3561d780d51752 0xa842bd84650f39))) (q (q (w 0x13c425089af01aa 0xab41f18bb912ae 0x1fdc5dd8a471832 0x13e45978b97000a) (w 0xfd206acc1d09fe 0x35460a420b827e 0x82c0d6898681ab 0x307427f80d5035e)) (q (w 0x31d453340d5965e 0x52c011811707eb 0x2ab42a08b40965f 0xe743dd87af172f) (w 0x1f7a408c2f91022 0x28b44088857172e 0x2bfc59782f91756 0x35400287f70296)))) (q (q (q (w 0x143c62489089023 0x242608b87bd0fde 0x2f9408b850f17bd 0x143fb88111212) (w 0x150452f4811822e 0x242629f853b092a 0x4fc01184ff08ca 0x3543fb81171022)) (q (w 0x21944d283f89023 0x1cdc37c89bd1132 0x14ec2a085610e7a 0x2a40388895185e) (w 0x1df244ac7f703e2 0x31242af87d70312 0x2fe429d85410a9e 0x218c322886708ca))) (q (q (w 0x1914433477d8fde 0x13fc0118bf91133 0x1df6431884d0efa 0x168452fc2f91719) (w 0x13d42538b80965f 0x13fc0118b8189e2 0x2e5e0028b2f09f2 0x15042a789a51265)) (q (w 0x2eae22e86369753 0x2eee17c8ba90a76 0x8c27884a71ae9 0x1fe45dd84f909fe) (w 0x22543be8b9710ae 0x35400287f71022 0x191441288668efb 0x7e43de8a750702))))) (q (q (q (q (w 0x2e3c0a081f10172 0x20463fb880d109a 0x8c3de813f1309 0x225627c84ff0a1e) (w 0x191429f84ad10cd 0x22546248bcb08ba 0x203442680051022 0x3543fb88650fee)) (q (w 0x7fc0bb48118efa 0x26165978004912b 0x8a41058bf90b15 0x1ed440c8225044e) (w 0x13fc28780231626 0x8a63fb898509f2 0x13e427f8b790045 0x222c25685391752))) (q (q (w 0x8a442b872f0c8a 0xbe43be80d50fee 0xe7a114c0051022 0x76c03c86e10232) (w 0xbc435082230cee 0x2a2c39e834f05ea 0x158c5658835171a 0x1684405886110ba)) (q (w 0x2cdc3de434f90ca 0x13e427f850f0046 0x219c0d487ef069e 0x60c00283650c8a) (w 0x13c4011434f909a 0x2b2a1cfc4f909fe 0x1914433860b0c1e 0x3f407b80ff073e)))) (q (q (q (w 0x1684426834f101a 0x354597834f90ca 0x19de11487f7000a 0x1bbc45080a703b5) (w 0x1fe44d286e187f2 0x6a417c81830cee 0x1406a834f033e 0xd0a33bc2290fee)) (q (w 0x45c09f87b1092e 0x13fc28780231702 0x8a40d4867709f2 0x1fe209fc7f701aa) (w 0x2ea40d28bc51756 0x1417c8b2f0e5e 0x69456089868cef 0x3dc10587b48efb))) (q (q (w 0x3fc25386249023 0x143c0118811073e 0xd3c09f867709fe 0x3563fb80d50452) (w 0x4fe39889510e91 0x92a114c5bd0ca1 0xaac53e434f9b82 0x352312c5e3073f)) (q (w 0xcdc1f140d599d2 0x153c29c46778552 0x20662a787e29023 0x20e441ac5e31615) (w 0xbb418082f90f5a 0x15042a787e3125a 0x1a5c42d84650a76 0x1fdc60a869790d2)))))) (q (q (q (q (q (w 0x265c531498581aa 0x14fc2a0845d0ac2 0x261413084ad0a72 0x223443e86970e82) (w 0x98234bc7f701aa 0x2d2a472cb3911ca 0x2fe413049858cee 0x23943a08145130a)) (q (w 0x1a5e06a88890d2e 0x3540d681af0e81 0x1c6434f48e58d2e 0x1a7e17c80a71882) (w 0xbb42c3889f07f1 0xbac17385670472 0x1a7c41c85e31aae 0xd9443e84270e26))) (q (q (w 0x1a7e44688871046 0x105450b8117092d 0x1a7c25389f50a6e 0x67c3fe87e307d2) (w 0x1d403680730352 0x1ce3fb88691112 0x20e20cfc2f90dc1 0x1fdc434819f19d2)) (q (w 0x66c3fe87e307d2 0x98403987411326 0x1a5c0c188e510b6 0x1ce3fb80d510d2) (w 0x35633b82a9162d 0x305403b800d15a9 0x22c439e407784de 0x13540d4877c833f)))) (q (q (q (w 0x3f407f860c892f 0x1a5e44c884c81ff 0xa5a34fc4c1083d 0x5145fc42978936) (w 0x1b8659187b08937 0xba4175828515d9 0x2c7c0d586ca8efb 0x5340048259016a)) (q (w 0x22660d081d09073 0x14ec2548071130d 0x52c24b8c0103e2 0x227e0a28c02892f) (w 0x24d221cc44d0871 0x280a458c8f105f2 0xbb417148e58952 0x1565118054926b))) (q (q (w 0x29ea4c2c1ab17dd 0x1be43b249978272 0x288e0d48b409407 0x35c164c2c9011d) (w 0x306c4484a7d81a2 0x2bb607a811295ab 0x5e40bf835d0229 0x2c4e508883c822b)) (q (w 0x2c5e01b803309e9 0x2fb2591c14917f5 0x4744524b378722 0x4746c348a59b36) (w 0x2a961dd8aa49683 0x7625bcc43111ed 0x33a40024b81928e 0x1cb60a6872c972f))))) (q (q (q (q (w 0x1e225d4c239007d 0x1e2639e87311bea 0x27224cbc559132d 0x94468e49c98ab2) (w 0x9742ce4bab8bca 0xf6a5ddc5e5086a 0x67447e8199043a 0x2f7e08e8d908333)) (q (w 0x20825f2c2ed15e5 0x251c6c848218716 0x1bcc2d08820928f 0x26c404c8bf697df) (w 0x4744a34c038f46 0x2f965f283fa9833 0x1d6a60dc56718fd 0xf6c5798333060e))) (q (q (w 0x147260ec9370552 0x34dc573451d850a 0x325c0a2821c95cf 0x323c1bd4c2586fe) (w 0xdf2615c9131a72 0x1954615824d18f2 0x87c01982ea9857 0x355261bc33706ee)) (q (w 0x1df40024c7f8066 0x35ec02a87ea8efb 0x28d61978a3480ab 0x13820dec2410379) (w 0x311c4234c97929a 0x99a623c8790ff2 0x360c43c4ca1806a 0x1e9a65dc7f31082)))) (q (q (q (w 0x2a0c6204cd19b62 0x21ec4458a83812e 0x77266dc7fb0f56 0x1b5c2454cdf812e) (w 0xbb41c280048daf 0xfe46cc83f70702 0xfdc45181da99cf 0x158423685ea9147)) (q (w 0x122a676c7310eba 0x6bc1504cf7814e 0x33fe4cf848899fb 0x227a2d9cc270b65) (w 0xa14227489f8aaa 0x24e04981dc9a2b 0x340a84d1d812a 0x9ac6044d23800e))) (q (q (w 0xb5c071805d004a 0x257c0ee81db05b2 0x1992604c34d0d42 0xb5c071802500ba) (w 0x23146c881db05b2 0xfe2012c0a71142 0x302637c83fb1812 0x4640b080dd03b1)) (q (w 0x1be44af827681bb 0x9de1da8d808233 0xffe1ff8d2d8776 0x21221aac3551b01) (w 0x13dc43d4d358716 0x222a69dc11714a2 0x21ec01f8a6304ba 0x34ec3e388c30086)))))))) (q (q (q (q (q (q (w 0x45c21086a1132a 0x2a2c28a873d0e62 0x18dc04880050ac6 0x1fec40e87ab1796) (w 0x11740c181970e76 0x22144fa88110336 0x130420d841709f2 0x35361d28d809a77)) (q (w 0x2326a7cd271705 0x35560e881cd03ea 0x12bc28985931a9d 0x16f42dc8d5501ea) (w 0x13e451786510baa 0x221420f84550896 0x30bc0cb84631022 0x2c1462145939a76))) (q (q (w 0x254444589a11092 0x1cf439884270d42 0x18dc00285630a2a 0x118c20f844b08aa) (w 0x34ec22e84f9110a 0x2c1643d85930ff6 0x2862621c6a103b9 0xe7434d88b713e2)) (q (w 0x1cec5dd8d4e9ac3 0x14e425485bd000a 0x13e40ec81831b22 0x22dc57a4bbb8baa) (w 0xd7c1bd4af58d36 0x13dc327856918be 0x45c08e88490896 0x13e41ce8af51776)))) (q (q (q (w 0x107c44785930ff6 0x11dc46187c71a76 0x15a658288850ca2 0x183c5ddc3911195) (w 0x219c3fb864f1092 0x11dc46187c70ad2 0x13e4442888f0ca2 0x118c2894477960a)) (q (w 0x11de582888508ee 0x1fdc424811d17cd 0x20dc2ed88c30f8e 0x13e44428ce90ca2) (w 0x11dc2b285930ff6 0x27c446545699a76 0x1f1c447839d0b27 0x13e444288c30a26))) (q (q (w 0x15942b488671606 0x11de6618d3b08ee 0x13341ac81710225 0xf7403481d1039e) (w 0x1a60ce800d07be 0x2d3a0b8c39d0dbd 0x25ac2aa85370942 0x2c1c272419d910a)) (q (w 0x175422e879d0522 0x76c1ea86a8899b 0x257c350802505ae 0x13342f587690eba) (w 0x1336244881f10e2 0x1cdc4de8bf51c31 0x1b4419445698ac6 0x191c4b943298c26))))) (q (q (q (q (w 0x1b460fd81ea8c8f 0x195a4f8c50f0abd 0xaa442c4b038026 0x226e17d889a960b) (w 0x2e1c27f8dab111d 0x155443d4b0789f2 0xdf269dcb0717eb 0xaa41268379186e)) (q (w 0x22142514d4f8bc6 0x31e43568d4e8947 0xaa432a84a3049a 0x91c6c044a3872e) (w 0xe1469346ad8ef2 0x17541af86231706 0x1de658386510c9e 0x223c08f8d6103b9))) (q (q (w 0xebc1d880910f8e 0x3604126844f05d2 0x28bc35688670ef2 0x155443d86550a9e) (w 0x1de625185570ff6 0xba41c080911145 0x228e32a824d089e 0x223c32785411661)) (q (w 0xe941d3835f0f8e 0x109c53b87c69663 0xe1439d888b08fa 0x1eac5858b311216) (w 0x228c6c08b0714e2 0x19543568867134e 0x1f840c4855510f6 0x155c3fd88590ef2)))) (q (q (q (w 0x96c2b646ad8946 0xa7c2ee82e30d0a 0xb4a356c6550d5a 0x29c435d42d38caa) (w 0x153c3f08189155a 0x2c1c66782ed0a82 0xbb468a82d31b02 0x155c43d87fb0d5a)) (q (w 0x128e25188590aaa 0xf8a356c55712ad 0xcdc1bd833701ee 0x19de0d686768ef3) (w 0xdea451c8e30911 0x50c40648e38762 0xe941bd490b8292 0x6660cc84ee92af))) (q (q (w 0x13be32a825f1561 0x195404880a70ef9 0xc8c0c48b4c8efb 0x188c1c7863e8647) (w 0x121c4cf8aa6955b 0x14dc29c845d0306 0x3c0058d289563 0xf041dc8444960f)) (q (w 0x2cc66478b5c9617 0x18f2694cde30ad9 0x48441e463d88aa 0x2e8c5894d4f8f7a) (w 0x358e550863a9627 0x18fa6b4c5290cad 0x35c63118d6f991e 0x35d61d8824d0855)))))) (q (q (q (q (q (w 0x360e281811f09b9 0x16526c7c3010bd5 0x19542da8369157a 0x351614f8d4486d3) (w 0x22d635088b514a1 0x100269ec3a91a79 0x8d45eb8d3d15ca 0x1ebc08f8cde95cb)) (q (w 0x366e2ea89888f5f 0xfb4135808111cd 0xb6406085eb069a 0x19f43ae88f107f2) (w 0x1c6c4ca86f912be 0xdf441986408103 0x24742418cf09067 0x28b45b0891c99e3))) (q (q (w 0x33e2516c01318f6 0x65405881e9026a 0x2c3400f41e9945a 0x3486690801e961b) (w 0x4d46cecca51239 0x34844bc81eb03da 0x345c0f74d2183e6 0x7c48e8ac10756)) (q (w 0x6540c981910046 0x8a0c8c1f31a42 0x1baa0c9c1a1161a 0xeec5344195856e) (w 0x22ce45981da8dd7 0xb9a586c1a1003d 0x371432a801f0552 0x2472690c22d0026)))) (q (q (q (w 0x7c0ff854f17aa 0x2ac057891d0216 0xfda6cfc0131a42 0x26ac45086ef032a) (w 0xe0408b81dd14b2 0x204c43a818102f2 0x9a40d983c91082 0x1fcc00f86eb10be)) (q (w 0x15046a141958122 0x1c41c0882f1242 0x564112817f0156 0x367c00f86eb10be) (w 0x7fc02581950216 0x76c0918e2c832b 0x231416b88a11b22 0xf0443e82f911f6))) (q (q (w 0x2bc019882f02fe 0x21ac4098195002a 0x7fc0d983c91082 0x7c375885f0096) (w 0xb320cac0910fe6 0x21ac40988751812 0x369627c86eb10be 0x217c057882f05f2)) (q (w 0x2f526d3c0910dd6 0x302439e855f0a82 0x21e4648882f05f2 0x204c43a86350b42) (w 0x15040e64bd590d6 0x2f543bf891f0abe 0x2d14085887d12ce 0x21dc032808b044a))))) (q (q (q (w 0x7c375885f03fe 0x13e40488d9f161a 0x1963f981951b4e 0x19406c847b039d) (w 0x2c3402581ff10ee 0x36944174065832a 0x65403282ed0612 0x3022032c7f30122)) (q (w 0x21d42b1873d014e 0x1bac42f886b1026 0xc2441782ed0fe6 0x23c43208966832b) (w 0xe042cf877f90be 0x217c17c88f10bda 0xfc0b3828e97ab 0x8942298449049e))) (q (q (w 0x367e087810b083e 0x841a985f5042d 0x232c1b6836f00ae 0xfdc43e8a8b03ba) (w 0x5e41c083c1022e 0x2f540028d9f0302 0xf24420887710d6 0x1cf436e86a10df2)) (q (w 0x217c2b18737137a 0x7321a9c01f0dd6 0x11ec228841f021e 0x33c042808b06a6) (w 0x7fc43b819501ae 0x1943f98b0d0096 0x32b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,14966702233),(13,1188999232510689289),(15,117660227911766),(17,117660630597718),(18,124836680609126723541549087),(19,12953509935),(20,468430991934226446),(23,1026919682966642856),(24,8781690634856362746022),(35,55616823422433217888854151),(42,963870386419859479),(44,91284893901607603404111910),(49,126033247002113479417102347),(50,4340886316438703106139413774721110),(51,9003105606937009922230),(52,990911227583766667),(53,111611974123661),(57,1117019166324744326),(59,599230082293161402264364204166),(60,122406174417886809864421391),(61,1035914781552861214),(63,136905506963638),(64,6794854824877982335933985341972494),(65,15839518923),(67,3247018808626523660313),(73,1771099123350428106766),(77,8966189603542111928454),(80,9187442420744721891414),(93,95668115996815),(94,963870386419859607),(106,6899906538516784431238),(110,86448526675474818955157523),(114,1022572930636008767783925465122),(116,34457485285851971472023562),(118,963872585039945786),(127,133605830647955),(130,133605160050823),(131,123615100178952994481725446),(138,534854175943384603354314457224),(140,130872972157190267312922638),(141,963856092365529116),(150,963865983540518927),(159,1589827299216908370),(169,205),(170,963870386017198219),(171,9150679562278284099782),(180,828762946549137542),(181,1121530461996646552),(184,544983937785913369),(185,102264246001680),(186,59379802447919),(199,188030850195478),(200,8191318226469009956950),(201,963856642323193942),(202,4340886316438703106139413774270550),(204,133603213418630),(206,1089989320881274994),(207,194075681103928),(222,31131869222130632009891854),(229,73450766941771153106346118),(233,122607827943471),(244,529894859999884003820482732118),(251,1094496769671291015),(257,136903694672053),(261,6752197464743073595478),(264,133053390389264),(267,282270278373146871828672757766),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,15235514571),(283,23757471843),(286,13208413748962376736809),(289,1090000867028189339),(291,106115154485424),(292,10847144907794660253702),(293,113652751966364216383176756),(304,136355683713144),(305,1035927981531660455),(306,1035923583082487942),(307,1035927981128999046),(310,716156463526002742),(311,12550750367),(315,73147133363158017295720562),(320,105565599457344),(329,958573),(330,1103507265045233832),(331,19109680895795185690677187267669344262),(332,1342104577746755594),(334,4929100957977402469016370397888576),(336,8412557571358463312011),(339,102816284008587),(343,837765199746654346),(345,16712097965),(348,133605830910133),(349,824254950418882710),(352,130855441146029),(356,918831641232777354),(358,3539032),(360,102264782872600),(361,14966726829),(362,11142698198513597366310),(375,95661874176031),(377,1040455773703315625),(392,133605830877331),(394,105564995960976),(395,6288294749438710112992674367979542),(401,34759827313132582266462237),(403,282280554095039643588122443794),(404,35365286459710967164330002),(415,1288061931101593614),(416,1089971177462849682),(417,133053390454808),(423,62476170255734852596618491993629532194),(426,40212879281571180919325734689263722610),(436,74961924229805188339589286),(441,71937986182620551457398954),(450,1040432681274704047),(455,15839207605),(459,14966808749),(461,1067450430144184464),(463,130857051742347),(464,124259780747437),(503,247606446115881701997610811420),(506,69521130699044238039449622),(511,73147133322625620112515186),(521,106114483216529),(533,8228076619823022727334),(534,12027736550504451858438),(537,8560117999400060117022),(539,10551929455767118389273),(540,128108541304966),(543,130307363078312),(546,1026919682631098536),(551,8929061902373466005673),(560,181424519471114),(563,999887088878010507),(569,544998783743361111),(570,14905428604010761609222),(571,8929224051753542197362),(572,128108541313191),(573,125359158403281),(574,828762948898070675),(575,87971601719435),(577,7896048723000072126550),(578,12618099930801560543254),(584,1712272),(585,106114483200145),(587,69521425973120032390242438),(589,8966144558747664728211),(590,4362534960),(591,1522279351851835410),(593,1089993717652512882),(600,75264118800224048507191465),(609,1089992620221554834),(612,9187577548526832779416),(614,6774924037702172115092533458231310),(615,1121529912375025817),(617,9150404799260976144438),(626,1771099123350428139534),(628,8523224525001234464906),(629,1026923531458674856),(631,8523413698177427456135),(633,136902151168160),(644,1121523865061171383),(648,71939646574243017046933562),(649,1121521666105204940),(650,5906186310),(653,1121523864993988761),(654,1121529913314517161),(675,30226576963107594317611036),(678,13872496536164938293303),(690,8929224051753341321418),(692,1098999261263568943),(694,16242229475),(695,1004405533321871528),(698,106115154485408),(700,1612345298024849446),(704,15237528576022754820183),(708,75264192429558412059443353),(709,1089973376486047912),(710,589329282578656984473988858024),(711,9150296685931816943646),(712,4464634542775027302448),(713,120954399948856),(716,842273747645841542),(722,93696068076206599713513494),(724,963872582959571002),(725,297137347494716228791800496162),(729,8597218688323166732438),(730,9150657044280012767398),(748,4021809089018348453932),(760,931039112868091513011654033446),(763,1288077325875011598),(764,1433759),(767,50579615465494),(776,13872496542212319518776),(777,1675403390463148084),(779,1589801458478759958),(783,1121523313292009641),(786,15168037003),(788,1117027414004367540),(791,35738087710751),(795,48383478063135),(798,1121530462198112440),(801,75264635327079107953885337),(803,34458075586175828362805306),(812,14351864145614343323654),(813,4464580488031405129753),(814,14647012050793696149510),(815,14315123789751604543522),(816,2312442300355490579888528234397714),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,468430991934439462),(821,57178967179312),(822,3514655),(823,3547451),(824,1121515066954801321),(825,1657391190238421009),(826,3350793),(827,102816619552915),(828,3481873),(829,3514641),(830,3547409),(831,14647165183078376472610),(832,3350805),(833,87421510402190),(834,129757540114602),(835,3514649),(836,3547417),(837,163425615864559321056148537350),(838,1071983720075436198),(839,1071953479478657070),(840,3416349),(842,1035907085977919535),(843,133053793386560),(847,1026940026213728456),(848,3547423),(849,14794739135668052885538),(850,26576044090),(851,26844479546),(852,27381350458),(853,3187043),(854,8929188004810689036427),(855,8412544060560386654376),(856,133606166421685),(858,1532043),(859,3186987),(861,8929021365024385925136),(862,3187015),(863,828762948495417479),(864,8781690634856899731625),(866,3481903),(868,136349643120727),(869,968374535870169230),(870,963869287847886934),(871,9150404801458388541468),(872,8191223650876633850006),(873,1004408832058007711),(874,616568195199871395230107009238),(875,12323424959116941123598),(878,3547447),(879,48382874157103),(880,391234996059901507758966824990),(881,842273747646120104),(882,3383611),(883,3416379),(884,13872496542762075086873),(885,106114214764697),(886,80273610948675),(892,3547457),(893,3252579),(894,233653133828110),(895,14647165200672710262850),(896,3285347),(897,14942313105852063088706),(898,15052993570294320398402),(899,3318091),(900,3187019),(902,3318099),(904,101711000117295),(905,47833453682713),(907,3481935),(908,3514703),(910,711649014735487006),(912,396364600662482969),(913,3514711),(915,8117112376369988698159),(917,1441218405574606903),(918,8191327264457543311495),(919,1035908187906162790),(921,1071953480082890894),(924,6980075568),(925,1089951383434608754),(927,120959836307539),(928,1116972981198831736),(929,117657945710681),(930,1933469),(932,1540287703315832914),(933,2941263),(934,31435871654542306642878486),(937,599232499111769452597506064552),(938,102816082608270),(939,586850075887736166076705276042),(940,414363603391717398),(941,1026919683100868776),(945,1071983720075239593),(946,1441187618846343197),(949,238054401105946),(952,222109201236019),(954,1035943925054292115),(956,842274297670353043),(957,12953510062),(958,564568062428492469396113186831),(959,6490945542636653282556492466798639),(961,21542830128),(962,59377990467632),(963,4464634531228745654297),(964,13023667059206975119382),(965,133605831123122),(966,40684010815502),(967,333304857412976654),(968,16712098028),(973,1012721393541574235948121825294),(974,133056746307754),(983,86443952171191957568323601),(986,684627416971264024),(987,87971601793166),(993,810742502202212376),(999,19261128752),(1000,69520134534379144305860742),(1011,120960373178443),(1012,127004197142558),(1019,14899749047),(1023,7248609372),(1024,999917878962176135),(1026,4503145590547870250863577975439414),(1028,837749804301860922),(1030,864771402066083904),(1032,122059884830874),(1034,64684431147823790921138262),(1035,1121529912375042229),(1036,136354273886236),(1038,40684010815505),(1040,1042418959786412277015595376678),(1042,1094475876803010707),(1044,1121523865061089449),(1048,99517682008208),(1049,75264192524140601371189414),(1050,96768768483467),(1052,8929192506212366934151),(1064,9150548929847785488473),(1088,1035926881885814886),(1096,133605160050886),(1097,8191142586633432547473),(1098,55616380669045303128760456),(1099,837756396002205711),(1100,990894732896010380),(1101,1360112928807968785),(1102,3383655),(1103,1035946124077326470),(1104,3383583),(1105,24763777038),(1106,2398346975798534291481),(1107,3247018808625449869326),(1108,1117019161626460249),(1109,1035911485299957849),(1110,1445681871819456526),(1111,102816283811987),(1112,292764765259087886),(1113,2398328957551734112270),(1114,15975722638825163579417),(1115,3449209),(1116,544999332760977464),(1117,126456320385126),(1118,1117012018828288152),(1119,2629720),(1120,133606233923782),(1121,1026940026482163865),(1122,3383599),(1123,23019094104),(1124,66527433523256),(1125,66528238829624),(1126,1693419988130259032),(1127,111611772813446),(1128,194065882857486),(1129,7084297404314104045593),(1130,15906660574),(1131,102816283877533),(1132,1116994972370542650),(1133,133053390503966),(1134,1116976274834137143),(1135,136351925076083),(1136,1094496770007425226),(1137,1121496924475957398),(1138,999920077985243283),(1139,32946918275615548856664098),(1140,11142297321521979711530),(1141,12550619179),(1142,12550750235),(1143,133603213631658),(1144,175926222979119),(1145,1292558934397468686),(1146,770202401591640094),(1147,68916963040788673358667911),(1148,1657518185039470640),(1149,226507516026928),(1150,1094477525801844870),(1151,11437526296992653131814),(1152,711652312129151006),(1153,999917328803635350),(1154,4464598511777978187824),(1155,1116971880478531599),(1156,8191264180520071389206),(1157,7932964730244871307328),(1158,1288059732078305294),(1159,127004196691998),(1160,16375980203),(1161,68915671624575129729958038),(1162,136905506832562),(1163,1089950282311655439),(1164,869297544836251801),(1165,968361891486441614),(1166,963850593868234838),(1167,3514721),(1168,50581897412655),(1169,2629724),(1170,333292763858944014),(1171,3449143),(1172,2351196),(1173,86322065752122),(1174,414366903805804573),(1175,120959232483488),(1176,8781690611216795689130),(1177,414379548592275504),(1178,1071952929991475249),(1179,229),(1180,7822338331537795268742),(1181,100616656593031),(1182,3383607),(1183,111602510807057),(1184,2398346976349900914710),(1185,2398324453952576495638),(1186,1544765462205054998),(1187,2066283060076048801814),(1188,1876188),(1189,3449175),(1190,2810143),(1191,1292581477405999126),(1192,3383639),(1193,8523395679382683443335),(1194,1292563883072307222),(1195,824258249557745814),(1196,1292563332980850710),(1197,136354408366169),(1198,819735405792378934),(1199,3547439),(1200,23018946630),(1201,106114684493969),(1202,106114617548960),(1203,9150548936445525671993),(1204,1040432131183337622),(1205,15302631624),(1206,1117010367546597430),(1207,2809944),(1208,12550750347),(1209,14315123807345938333762),(1210,71937986182620551390273670),(1211,87971601784979),(1212,8191196629828960985235),(1213,136905506881720),(1214,869297544769192109),(1215,12550815883),(1216,1589797059895312398),(1217,999901932284985486),(1218,122058341351583),(1219,824241204979908742),(1220,129755929600175),(1221,136905506963634),(1222,133606502359210),(1223,2398346971951317434382),(1224,118208238706835),(1225,9150301218122102784120),(1226,3383631),(1227,968370137823649937),(1228,828762948831117480),(1229,125358554308808),(1230,136905507012824),(1231,2744607),(1232,1044962120432017583),(1233,1040432130981970062),(1234,8486340029205837258813),(1235,8929061886975671803965),(1236,1612355193964904486),(1237,2398328957551734079502),(1238,783706608773414958),(1239,116560246309013),(1240,105562780344367),(1241,8781492448984833335435),(1242,1771099121151404851214),(1243,8486340030308973068315),(1244,16711983288),(1245,842274297670213779),(1246,3481969),(1247,47831910178841),(1248,1116994424628682904),(1249,1441187618644942865),(1250,6899807449979200667792),(1251,8191070527389791625366),(1252,968361341596418201),(1253,12550750259),(1254,102816753819802),(1255,57180510609425),(1256,7121280982050149761170),(1257,2028404384168011861222355525255174),(1258,1693488165703065656),(1259,1693419988129865753),(1260,869297544567840928),(1261,2398346971951317467150),(1262,1117025762857664601),(1263,999886538785611791),(1264,13208332681418425950255),(1265,55012581810496695578968118),(1266,130857051480203),(1267,1288077325875142687),(1268,22482460759),(1269,1693419987257720888),(1270,22482321456),(1271,2744412),(1272,193522167414809),(1273,7084261359569871495198),(1274,1026942774925672648),(1275,999917328333758611),(1276,1117027414004408500),(1277,12550774938),(1278,14765433011),(1279,130857051988138),(1280,129753177890971),(1281,1950094376739209245),(1282,1071952929991499918),(1283,1103514963975757970),(1284,3538992),(1285,102816283967647),(1286,133606166577322),(1287,1693488158186602552),(1288,1116998270905163831),(1289,133605092835482),(1290,3449191),(1291,68916963067816319242567830),(1292,13872496542762007986201),(1293,7896075755043464855568),(1294,1734183115005848895502),(1295,136904634466517),(1296,122059885076619),(1297,122060555935883),(1298,8486326530506415587462),(1299,6308998163283954548750),(1300,9150454355355659141272),(1301,1049464071731683532),(1302,529894860516392837884350177366),(1303,1802413),(1304,1094477526070509718),(1305,1094477526070542490),(1306,73449032767664997121982584),(1307,87971601817742),(1308,1094496769738989718),(1309,14899847322),(1310,1094498969164882074),(1311,193520221216793),(1312,136905573990569),(1313,999917328870744214),(1314,6715398548333900587023),(1315,73450729886136376067539078),(1316,3247018815222519644182),(1317,18112759891526742782501742838389424141),(1318,6174621766),(1319,122059885224090),(1320,1288077324264357913),(1321,1094498968359362743),(1322,8228072111824878878862),(1323,134156727935186),(1324,2066283061724846407694),(1325,130857051963501),(1326,12550815903),(1327,57180510756911),(1328,1022432576684834975),(1329,183625354764362),(1330,50583441063950),(1331,48384350666774),(1332,106115221397657),(1333,134702725243050),(1334,2351192),(1335,48380592209934),(1336,48380592209937),(1337,1288061931101593622),(1338,66527366152217),(1339,391851652568793113),(1340,15973761229),(1341,8191142586083274047633),(1342,515044717463179285298995609736),(1343,12550815901),(1344,6604186610205802545166),(1345,463918592455524369),(1346,3247018808625449877526),(1347,136905507004598),(1348,414378999171719190),(1349,48380592209942),(1350,4464634531777360658457),(1351,3247018808627060531226),(1352,1998957),(1353,1288059732078313497),(1354,869295894763405457),(1355,396364598044999705),(1356,1117010367815032890),(1357,1094477526137757862),(1358,69521130545932846966063134),(1359,5839069206),(1360,8597218688323234226386),(1361,1417373),(1362,869290946692645017),(1363,1288077325875011610),(1364,1612355193965133894),(1365,824256049930616982),(1366,136905037119669),(1367,12550594707),(1368,67103500501808106600587295),(1369,9187550532427432263849),(1370,9150427334307650797722),(1371,8375664084311025746090),(1372,121509659500714),(1373,968380033428299918),(1374,1071984816164249742),(1375,6174621710),(1376,824246153117778006),(1377,1121529911972389045),(1378,1121529913717588168),(1379,8781668103664690380938),(1380,1892567),(1381,66528238960728),(1382,175934276116540),(1383,50582501187601),(1384,5906153486),(1385,842269348726972551),(1386,73450766964290252902662348),(1387,157232243359761),(1388,11437373169657520209951),(1389,22415990798),(1390,12212194982943049449538),(1391,4464580488581832212536),(1392,1441187618577834009),(1393,101167352135815),(1394,7121285486749557366959),(1395,9187573048773214306472),(1396,47833453879321),(1397,14765695187),(1398,954879131560116373),(1399,1540278906819895321),(1400,100948995664980432971677762),(1401,1071959527463968938),(1402,1292654047455281208),(1403,1544855626588028984),(1404,824252750724522122),(1405,999920077112828063),(1406,183640588386374),(1407,136353804386393),(1408,1121529913180627159),(1409,15973335193),(1410,1089967328567640122),(1411,71939498793112199188775054),(1412,1121526064889823432),(1413,9187505471138766872729),(1414,963870386352775254),(1415,999917328870269063),(1416,12323893270797368246344),(1417,1116998272919207993),(1418,16309387445),(1419,999917878961627271),(1420,8412683683694915084441),(1421,71939646596776408078729384),(1422,133606502359242),(1423,8929061901822569136274),(1424,1067478468093370536),(1425,968372336846889098),(1426,8929264565456209174663),(1427,123624987795925331175727122),(1428,911160442720562915138123399234),(1429,1121530462130856089),(1430,1949911),(1431,544992185666773039),(1432,1089973926577488042),(1433,58034047809302028981575737),(1434,1094492920508293259),(1435,4827785482278861670450123669446678),(1436,12550619275),(1437,7121285486749557293206),(1438,133603213631642),(1439,1892574),(1440,414361405442220057),(1441,122060556165259),(1442,1121521666105114777),(1443,1121529911972421813),(1444,100948110158209000021352466),(1445,69521167570066619963170950),(1446,3209985700644520189978),(1447,125359091253448),(1448,1121523865061171353),(1449,1094496770006950035),(1450,28790308934),(1451,1089973926376145069),(1452,136904768413877),(1453,16711909557),(1454,1089973926376145066),(1455,8929300622291043270836),(1456,8191196629278802469009),(1457,69521425950599285541626006),(1458,1999021),(1459,102814673199251),(1460,23690313776),(1461,7248511024),(1462,15089887047994768236578),(1463,106115221397649),(1464,134156727894231),(1465,1071983718196101225),(1466,869297543158374545),(1467,133603213631627),(1468,68916963040788673559994503),(1469,16616688715106468934918845048620662790),(1470,194068164837424),(1471,1094477525197996179),(1472,2066283055127776673814),(1473,7248609368),(1474,23623311447),(1475,1089954680358510679),(1476,1121523315305160857),(1477,122607760752670),(1478,6980042800),(1479,8191178615430451511443),(1480,136903694680245),(1481,2066283061724846432270),(1482,16309256373),(1483,1818670),(1484,136905506562221),(1485,12953518129),(1486,7248478256),(1487,183632065781847),(1488,8191327264457341853834),(1489,1116992773347090489),(1490,3539036),(1491,102816284008602),(1492,7305586271207541497895),(1493,1121523314097250473),(1494,6789090952341407989849),(1495,13208332681419566800943),(1496,8781672607813335302286),(1497,1441187618846318617),(1498,999914579554689183),(1499,819754099772031030),(1500,12550750365),(1501,544999332492271641),(1502,8781442908838773792903),(1503,12550791322),(1504,133606166700245),(1505,87421443268750),(1506,122060556288147),(1507,8781695141208057569449),(1508,133603213615274),(1509,5906186254),(1510,106114214731921),(1511,106115020095641),(1512,106114483224721),(1513,133603213394067),(1515,106115221545133),(1516,73450582312183234219262006),(1517,1040428282691272873),(1518,12550750355),(1519,1288059733152096281),(1520,197369317138502),(1521,1026942774925656218),(1522,96722847061618768717815864),(1523,48381665992726),(1524,1103514961828012178),(1525,1071980969685639307),(1526,4827785482278861670450123736801302),(1527,97025262686685998235443238),(1528,8523422700980447428758),(1529,1950085030084952078),(1530,133055873171542),(1531,468400752680026126),(1532,1094500068206264470),(1533,98416425255046),(1534,8966135548799832473746),(1535,8486502191235264069775),(1536,8486502191235264069766),(1537,7084198299829709168678),(1538,133605831139506),(1539,8966135551548611543186),(1540,8782530966338704686193726175043598),(1541,1040432681274695830),(1542,8781438389294415822982),(1543,8006751720834031911056),(1544,71939609680754869359984774),(1545,1441187618846277661),(1546,842273745968119942),(1547,1121529912039489715),(1548,2066283060076048801817),(1549,1589895470011703334),(1550,8966189582649579135148),(1551,837748699420827695),(1552,15369437304),(1553,11031603344631304355874),(1554,64986515114354248252702858),(1555,1049460773398061206),(1556,1445686270402904102),(1557,564568062428483459448483168406),(1558,1071983720074961031),(1559,13557293213),(1560,106115020071065),(1561,67102135213099909569921110),(1562,122606015725596),(1563,589315982734222566295573029002),(1564,14899912858),(1565,999886538786652175),(1566,16376389843),(1567,86871082655759),(1568,183625354764302),(1569,238046347968526),(1570,19647110851798349423779854),(1571,569517102317950776764696772622),(1572,864777994169081871),(1573,1026919682631073959),(1574,136355683172411),(1575,24698945584),(1576,68915892971992665942253714),(1577,837768498281513018),(1578,8191142586633432539271),(1579,71939498793112749145948328),(1580,102815747006603),(1581,1071959527463968941),(1582,810742502202261534),(1583,74962440810696296556298390),(1584,136355684122804),(1585,864790096045736000),(1586,824256600088977543),(1587,7084337941660231131200),(1588,8191196629278802469006),(1589,815247750492995727),(1590,7084391984856363483200),(1591,122059348205715),(1592,8781690634858845749382),(1593,1094505566838505638),(1594,1035945574924869696),(1595,1094505566905884838),(1596,1071958427885191337),(1597,999886538719502471),(1598,74961592138866218084008086),(1599,8781474434036232544391),(1600,2744408),(1601,1117025760575856811),(1602,1071953480082833547),(1603,1071952930192801934),(1604,130857051840685),(1605,15168037037),(1606,127558852591782),(1607,102816753819818),(1608,15503966383),(1609,73450730043779953600913542),(1610,788217355763310608),(1611,1292580927314640918),(1612,9187505475537685807239),(1613,7932924197847889485967),(1614,968383331963191431),(1615,8929066406522781909138),(1616,1035927981128999055),(1617,102815948292235),(1618,102814673133707),(1619,999901932352168075),(1620,1035927975692394550),(1621,1094492917286953099),(1622,869297544567799968),(1623,1071980969685639343),(1624,1071983720276967638),(1625,1071959528067948713),(1626,66527701631001),(1627,549710667370013839713662861458),(1628,8781690634856295686279),(1629,4665484102188652691194403675619342),(1630,1121515067961442473),(1631,15302459565),(1632,102816082411559),(1633,122060555919499),(1634,1657391190574424112),(1635,1292624905967648790),(1636,134705611301043),(1637,396364601467945030),(1638,24697864240),(1639,14764671024),(1640,7895918111459421577231),(1641,7490215850328657715346),(1642,16712040629),(1643,136902151110825),(1644,3800421122591540240398),(1645,73148498552816162803957782),(1646,16376430792),(1647,157232243326993),(1648,136355079987368),(1649,133606166700233),(1650,1288108114348269599),(1651,1441278886633021500),(1652,1818799),(1653,1116998266677551168),(1654,27649482800),(1655,9187478466036227449016),(1656,64684431246904081698046038),(1657,1044952773643403353),(1658,869297544769151130),(1659,183623139844127),(1660,842269347921715334),(1661,130857723052075),(1662,1026923531659968651),(1663,19260850190),(1664,65288783476248604570755208),(1665,121508249124892),(1666,75263159357832243644145800),(1667,16644980909),(1668,119311374590104),(1669,837756402579759239),(1670,127008022847647),(1671,9150454355355390812312),(1672,828762948898119827),(1673,1949855),(1674,8929061901823307538601),(1675,101167351849095),(1676,136905507012792),(1677,1121529913314574503),(1678,1771099123350428106769),(1679,9187577528183787217046),(1680,552185941768005020555530059862),(1681,963857191877664907),(1682,106115221414045),(1683,1117025763930816617),(1684,9187568544626247278776),(1685,1116991675178483832),(1686,8929093428119875035250),(1687,6715326496793754263686),(1688,129757338886322),(1689,968375087236792473),(1690,8929043853335708835897),(1691,124806650757288),(1692,8412557571359201657000),(1693,1089993717517795417),(1694,106115154436265),(1695,1693419988130259000),(1696,12550799535),(1697,999920077112828061),(1698,1071952930192629902),(1699,68915893003520062491336849),(1700,1094477526137757831),(1701,68915671629080378624761991),(1702,73146838206245638688153714),(1703,7084369463005371957271),(1704,136904030462136),(1705,136903225057464),(1706,544755278848763787062361096330),(1707,124258371362986),(1708,711647909250457630),(1709,819741997224288271),(1710,1040432681274720431),(1711,69823878640316744065187990),(1712,10589421956753596620825),(1713,75264635318068610969821394),(1714,968375087236694151),(1715,11437499272096421175318),(1716,15973720219),(1717,1121521114201645228),(1718,133605092581515),(1719,9187577545776241746090),(1720,1121515067021893802),(1721,837768498281513075),(1722,9187482952041386860713),(1723,133056343523430),(1724,133053390700598),(1725,963870386016215063),(1726,995384038939361424),(1727,7896044219949998620695),(1728,1089970077414260850),(1729,12618117929806504124441),(1730,9150620988537844391975),(1731,50580689248278),(1732,1504242962169978911),(1733,1000285777286411091199117246489),(1734,11437373169657520111647),(1735,202317387800593),(1736,157233317142550),(1737,106114684543121),(1738,133603213631661),(1739,1288077325338140697),(1740,175926223011887),(1741,111063225196653),(1742,64684431125300844780634198),(1744,968367938397724810),(1745,216198623187427350),(1748,1999005),(1749,136903694655641),(1750,864792845160399020),(1751,1099011913835569335),(1753,12550791325),(1755,911230258850741961273679347778),(1756,69823362077430136337154134),(1758,8781690634858845749391),(1759,9187528012779088347305),(1762,7896017208799139078230),(1763,23623311433),(1764,1040432681274515591),(1765,6863017558368784269427),(1766,74962182506741865060286606),(1768,963857187447627791),(1774,202317119365137),(1775,1396207697397170198),(1776,1071953480082833423),(1778,1071953480082866215),(1780,117570471175457090184601610),(1781,7896075756693806645334),(1783,50579615465489),(1786,1860019085119840278),(1789,134155385397418),(1790,133055269781590),(1791,16712098012),(1792,14765465781),(1795,1067474072060125338),(1796,136902151151776),(1797,136351992602781),(1798,1360122824748253222),(1799,16644530333),(1800,3375192),(1801,19261235287),(1803,4362534959),(1804,202317387800623),(1811,68915671624570731414888598),(1815,15052993575241854238749),(1816,2883805),(1825,157784281153583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8402b834916f5 0x1b740ee836d06de 0x15842ff873d0d42 0xfdc15b81cd0a82) (w 0x39c345434987f6 0xdb41b7802100ae 0x228449e81dd03b2 0xe0408b83490dde)) (q (w 0x204c43a818102f2 0x6cc1e4884110d6 0x217c025826903fe 0x1fcc586801f0dd6) (w 0xfa010c19509f2 0x22c112841f0892 0xa1413f80cf010a 0x43c02581ff02ce))) (q (q (w 0x22c51540e78216 0x36420b3c0cf051e 0x20bc3bf86ef1142 0xe40b383090512) (w 0x39c0bf811702b2 0x12c37581ff10ee 0x65427c80650fe6 0x39e010810b021e)) (q (w 0x89420f803b08b5 0xa24042808b02fe 0x39c06b80d1050a 0x13e4010810f0216) (w 0x7fc43b8065032a 0x2c469040218096 0x7c0108191145a 0x12e0ff81e88043)))) (q (q (q (w 0x1960c98bbf003d 0x7240858ca31239 0x7fc0c9801f0112 0x157c0cf80d68117) (w 0x35e2a084f908f6 0x4340e4808519e1 0x840ff81930d9a 0x1b32042c08b003e)) (q (w 0x64c0e48089139a 0x22e00f802103fe 0x29a442f896701ad 0x1b34682808b1a02) (w 0x7340e484810112 0x7fc0c9802110ee 0x361a045c0850086 0x1b3404481cf0a82))) (q (q (w 0x1fcc08b808b021a 0x20bc00f80210096 0x22e0ff80650326 0xc340bf871110bd) (w 0x344067854108f6 0x4343668089039e 0x217a073c1ff10ee 0xe0436683b501ae)) (q (w 0x7240bb81790112 0x10c04580e7039a 0x20bc0108877010a 0x10e0ff80650326) (w 0xcc2418b6702b1 0x196021801f0096 0x18d415b827507dd 0x1be445b83fb07ee))))) (q (q (q (q (w 0x217c2af873d0e6a 0xed427c838110fa 0x5e40bb83451a0a 0x120404480c50d9a) (w 0x21d40e681c90a82 0x7fc0d983c91026 0x194021801f0042 0x1cf417c8c0880cb)) (q (w 0x2bc41780858ac2 0x244435881310ea 0x1504249885f1b3a 0x4343668089039e) (w 0x10c58680650216 0x7fc010804b0fe6 0xc0c5794021803e 0x2d1426440438536))) (q (q (w 0x29c456404b92f6 0x166a032c2f911e2 0xbac144809115b6 0x22612885e517b6) (w 0x1002045c5e51a25 0xae436682f30ec6 0x3162f0856b0742 0xccc1ee85330c19)) (q (w 0x3160628b3e81af 0x4c57f81710f81 0x31442f882f10fa 0x31600f8b3f150e) (w 0x1b34128803117b5 0x35c06282a90742 0x7c2b58b3f0bc2 0x8e449a8cc48063)))) (q (q (q (w 0x1bcc37a8821137a 0x217c4b385a117ca 0x175403f8c1d10fa 0x7c42082a90b9a) (w 0x31632a803110f2 0x21f44b385a10cd5 0x39e42f830110be 0x2082062c22b0189)) (q (w 0x1e9c3798dc51bca 0x259c07385a117ca 0xc443c884110fa 0x1b34021885f0536) (w 0x7c32a80d7018a 0xb9c65082e2821f 0xa6c0878b9902b3 0x7c06b80c50d9a))) (q (q (w 0x2d92062c6550062 0x7c15483db1992 0x7c1548bc881af 0x35e06b86cc821f) (w 0xc1c1448d1901cd 0x37143d380d718f2 0xaa432a8879021e 0x31600f8031018a)) (q (w 0x259c43e8bef17c9 0x210460e8d1b10be 0xb8c13f823910f2 0xaa406281590456) (w 0x3160188655003e 0x35e41785571ba1 0x1f044a181171305 0x7b2073c2f90122)))))) (q (q (q (q (q (w 0x31a40fc8c7b102a 0x43c04c87a6821f 0x20bc420824101ce 0x39e00f80d70122) (w 0x43e4af86dd062d 0x7f43d382fb1412 0x6ac0f881ed022e 0x90400f80e710be)) (q (w 0x35c048882f1082 0x37a206bc82f1ba2 0x1fcc65d81db030e 0x39e420886b1026) (w 0x25e463d8ca71239 0x197c07381f90026 0x19b401087db07da 0xe1c1c186c70f82))) (q (q (w 0x22c416c898f0712 0x21d400f885f05f2 0x2104120857f1026 0x2e6c65d4021905e) (w 0x100c0fe820500aa 0x35c417857f0042 0x9ec22380408043 0x1b1c33d80c317ee)) (q (w 0x1c12020c2fb05b2 0x57425c80410cea 0x2fdc2b08019088e 0x21d467680c30ac6) (w 0x1b1c48f867b10d6 0x1e9c17d82d9118a 0x292a00cc82f0482 0x30413d84470972)))) (q (q (q (w 0x158c5fb85eb0ac2 0x247c33d8ced0186 0xb64462875d0d8e 0xdbc1b8834705f6) (w 0xb6436189270032 0x35c01087a705f6 0x21ac40988750482 0x2cfa00cc82f1082)) (q (w 0x6443c80218aae 0x31842ea8cb48083 0x2eb42b140d790fa 0xf7448f834101e6) (w 0x60c08b80550d8e 0x1394049889b050e 0x20c45ae8291005e 0x1e9c66882fb0802))) (q (q (w 0x1043f9882f10ee 0x6443c801f0062 0xa44053809281cf 0x16aa0b3c3df02bb) (w 0x8ec3a1850d056a 0x2f9c04985eb0bda 0x1a744de80a71b46 0xd140b3818303b2)) (q (w 0xbb4187830d0d9a 0x8143e088130802 0x100c10280550806 0x20bc420801f01ce) (w 0x39e02087f30032 0x1f0402a83891355 0xd020b8c7f31082 0x2cfc43c41778202))))) (q (q (q (q (w 0x29c0b840198032 0x643f9882f0026 0x39c42f82f90082 0xe0470b4019905e) (w 0x2f42020c82f0032 0x2cc2073c919040a 0xbec5fb41719906 0x21f43d38cd10b42)) (q (w 0x251a073c3bf01ce 0x21e412080e700aa 0xe0441788410062 0x7c020885f0032) (w 0x22dc4eb40e783aa 0x2e4c0ee85f50d36 0xe04420887d025a 0x1f0400c80e710f6))) (q (q (w 0x1112096c1d500aa 0x4b41de83b70546 0x640738b3110ee 0x4b600f804110be) (w 0xefc1da81711231 0x217c00c80e7025a 0x2612073c01f0082 0x10442f801303f6)) (q (w 0x4b607387f3003e 0xc40b8ca7510f1 0xc643e87c10702 0x5e617682fb1435) (w 0x35c65a85d5071d 0x1f0400c803110fa 0x39c3f98179025a 0xc6417804110be)))) (q (q (q (w 0xb0c16587911661 0x1e441518b3081af 0xef41db86cd003e 0x4b4163826e825b) (w 0xc41de83b70d9a 0x10442f80e70fe6 0x33a200cc019003e 0xc600c887b018a)) (q (w 0x10615485e317c9 0x39e2ed84631311 0x4b63428d291611 0x39c5a28d7116b9) (w 0x17bc00c88770552 0x21041c487c112ce 0x2d720bcc01f10be 0x606154817f8462))) (q (q (w 0x3772018c1790061 0xaa44e541798b3e 0x1020c8c93d06d6 0x6442f80310dde) (w 0x644208191003e 0x3072018c031003e 0x640c8c5e30086 0xbaa0c9c01f0062)) (q (w 0x6560d381e31b72 0x1d5412e81af1239 0x67e1548bbf17ba 0x60c048892903b5) (w 0x6540cf87f30a82 0x37ac5df85e317ba 0x174a0cac2a907b6 0x27f40ca856d0a5e))))))) (q (q (q (q (q (q (w 0x64c5df83db16ba 0x6401882a90bc6 0x2a442f54031803e 0x1fcc0ed869d137a) (w 0x2f745358c6b0306 0xbb418386cd177e 0x1d5402182e30122 0x7c00c82a90bc6)) (q (w 0xc62021c0310472 0x2474116823115a6 0x2efc5ee8b5d00da 0xaa417187550086) (w 0x178c0188239003e 0x31432b401f8032 0x6600c85e3003e 0x318200fca6b0c99))) (q (q (w 0x14b43054031871e 0x1874021c3dd0c9e 0x19d471740c58666 0xf74296860c8327) (w 0x212c4f58846832b 0x12dc2f98612833f 0xba0e4c77309b6 0x73e2028403050a)) (q (w 0x99a0f4c5010ac5 0x20ea0f6c2eb140a 0x12645a4423b8c8a 0x254407284db0822) (w 0x109c2b18731132a 0xadc1a889d284eb 0x3740b08273002e 0x9ce0ee816307f6)))) (q (q (q (w 0x3042b186790e6d 0x14dc669853884f7 0x9ce13983f6856f 0x321417580ab0631) (w 0xbac0368c36858f 0xe2c426431786ee 0xe2c478434990b6 0xd464248867111e)) (q (w 0xdca1a9c3a315c9 0x19545eb83030536 0x15044918d988537 0xfe41e688e886e7) (w 0x276a223c6f912be 0x1182224c4e5079e 0x162a028c70900a2 0xf3472144818b62))) (q (q (w 0xf3617c844903b6 0x1222224c8a30bd5 0x11a46748837014e 0x2a2c2ff85070a8e) (w 0x1a7438b888310e2 0x153c6a1448383b2 0x1f1c08b84828927 0x10f42188b7909ea)) (q (w 0x6cc2628a07083e 0x14dc5e28477110a 0x14ec0c18c2f0ff6 0x193c3ce85db0a9e) (w 0x11de2a78bc50e76 0x11dc5178ce9055d 0x1240be42af8a9e 0x195c2dc865088ef))))) (q (q (q (q (w 0xabe157854f0907 0xd0c46c839d1195 0x16ae0538b968933 0x21544fa845d0892) (w 0x236c57585d505da 0x23233ac54f032e 0x131c0e881cd0196 0x153c2ee86751022)) (q (w 0x194420d82af0c8a 0x153c5a744c78a9e 0x93c172467590aa 0x18dc002424f815e) (w 0x27745388211049e 0x17042dc880111b6 0x60c495819708ba 0x132c29c89f50b16))) (q (q (w 0x153c26286210c4e 0x1d1432785dd10aa 0x19142a78675098e 0x3d40be42e5855e) (w 0xf0428d84af01f6 0x105c20a804f168a 0x65c6aa404f8b62 0x2340ff849881eb)) (q (w 0x23613081d1039a 0x225224cc49904c1 0x29c45458211022e 0x277409e817c898b) (w 0x12426244c789f2 0x60c4958049098e 0x105407a88db011a 0x124618884c8093)))) (q (q (q (w 0xabc322854f145e 0x18a41b0835f0c1e 0x20ea024c2e5082e 0x126442687f71776) (w 0x183c157864511b2 0x126024834304c2 0xfbc493831f06d9 0x19140ec88a50d36)) (q (w 0x93c404408d823a 0x204429d84a90b82 0x142f1808d0306 0x83424e82f905fa) (w 0xe041de8285109a 0x214c2a781b30c82 0x20ec0ea8269100e 0x215a106c6451052))) (q (q (w 0x16f42dc84271566 0x93e6fe85650e26 0x162c1a185b1041a 0x153c20b8a2f0c46) (w 0x19143a282e50092 0x109c288420d855e 0x159438985bd0b72 0xc7e28b844b1bfa)) (q (w 0x188c2c585b1041a 0x1242a78417145e 0xabc32282e50e8a 0x12a4089420d8686) (w 0x2340c18811039a 0xef4426849d05fa 0x153c0d986410702 0x20ec134880710a6)))))) (q (q (q (q (q (w 0x162c12786451052 0xd0c322854f145e 0x162c2d8820d063e 0x153c20b8a2f0c46) (w 0x19143a282e50092 0x2042046c343055e 0x236c0cb80f515da 0x105c5178415011a)) (q (w 0x124311854f05ca 0x236c2138ab0811b 0x65c42b883b1bfa 0x14e45c4882919de) (w 0x2340278b450782 0x124311858b0b62 0xb94517841510aa 0x36a415786450a9e))) (q (q (w 0x23620a8b788093 0x3112042c0a70109 0x11746cd40f58712 0x302438d84cc841b) (w 0x220c438881f014e 0x193c5358b5c849f 0x82e09d820a855f 0xd02172cd270bd9)) (q (w 0x73a18fc0271062 0x5ea1b0c40306ae 0x1392063c17d018e 0xf741ed81830522) (w 0x64c00d417b85f2 0x30c2b085630882 0x19e448f82d90916 0x1bd437b88c5132a)))) (q (q (q (w 0xab462c401b8dde 0x110630788b88327 0x12662fa85fd0f0d 0x335431185db0c85) (w 0x1e042f844c58772 0x325c2fb44c78ea2 0x178c65744cd8256 0x345c1bb87548a23)) (q (w 0x7322f8c3750b32 0x344164854f0342 0x32c2a7889881a3 0x32e18780d10412) (w 0x32c00280270629 0x354c20a8d17051e 0x280410340cb88aa 0x33d420084030736))) (q (q (w 0x32c644800a81a3 0xce422a8c8d0ada 0xec016814706ee 0xdd42f889b90caa) (w 0x166409d84170226 0x3222065c32b066e 0x16c42d6800b0ada 0x195419c80cb0c82)) (q (w 0xcac2cc83751372 0x21e21380868197 0x107c089c62119b9 0x32c32a8a79051f) (w 0xce42b683751372 0x16bc65f8d368593 0x32c164859d191a 0xdd419586551372))))) (q (q (q (q (w 0x32e2cc803b06ee 0x192a164c5010f25 0x14e429d8a070b72 0xf7c2e3853e862b) (w 0xc5618a8d51095e 0x90e26486490485 0x90c32886d50c9d 0xce432b831507b2)) (q (w 0x53409d8375066e 0x1fba065c5990196 0x2d140a8424385f2 0x155c03b43158a26) (w 0x69e0d386ac80ef 0xdde06583390296 0xc52034c55300d1 0x1d6a20ac00702a6))) (q (q (w 0x194451785db1b7e 0x105431f86210c82 0x32c1bb89b90656 0x32a2a9c375066e) (w 0x16c44b545f192e2 0x154c2f883d90542 0x32c19b84150c82 0x10561bb83751372)) (q (w 0x154e6c8899f1b11 0x33f22f8c0a70ff1 0x1a410346279372 0xa242848589062a) (w 0x26e400386270456 0x10046a384030802 0x26e41bb80cb066e 0x79467a406986ea)))) (q (q (q (w 0xce41d68d068197 0x10046a380d083cb 0x4c119822b03ca 0x32c27940d18536) (w 0xce40688d07075a 0x1a470782068197 0x100c2008b3b1a8e 0x34f436983a90026)) (q (w 0x32c19589370eb6 0x32e154868480d3 0x3461a9824d0d5d 0x25fc55780271359) (w 0x3440348ae306f6 0x24dc034837912fa 0xea41d1856e804f 0x1732013c02700d2))) (q (q (w 0xde46ae82dd0ada 0x18741c7824706b6 0x1aba034c64d0caa 0x195459640d197ae) (w 0x3441c0844083cb 0x3441d581e515fe 0x1934328854100d2 0x181a034c9371a7a)) (q (w 0xea421540d18a4a 0x1f0a14dc307049a 0x1abc17683ab196a 0x2daa16ec65518ae) (w 0x1a412382ed0baa 0xe8c1bc89fd0a82 0xd8c3248756862b 0xdec10380f701de)))))))) (q (q (q (q (q (q (q (w 0x5a41968d1108fa 0x18742b6839e81df 0x81a196c6550c9e 0x19241b181c702ca) (w 0x5961bd81e7065a 0x5944fe854116d5 0x964077825b05da 0xe8c123830b062a)) (q (w 0x175469e82dd0aea 0x1a42ee80690af6 0x1ff421b881880d3 0x1cf43508d1310fa) (w 0x9c42d86550abe 0x2bfc03485410f92 0xeac2ee865103ca 0x7643fe40ef97ae))) (q (q (w 0x31320b2c11703ce 0x1a840b2837b146a 0x15d41d185610e7a 0x1a442d8d3d1a56) (w 0x333a0b2c0ef004e 0x71e618854f12b6 0x5942a08b9504c1 0x1ff40e387e30312)) (q (w 0x34ac12382ed0aae 0x1a442d80ef1a7a 0xcbc4ab4027804e 0x9c1d68bd680d3) (w 0x59614f82e281df 0xdec1ad8d1f004d 0x5b40b541c78746 0x9c101862309ce)))) (q (q (q (w 0x5b62ba81c70746 0xeb4610829b0d5d 0x5b407780270c56 0x48426f40278ef6) (w 0x2ae44fe40ef8a02 0x10541be416d87b6 0x6560ca8650838f 0x6520f2c52d0ca1)) (q (w 0x23bc19c85c50b76 0x6bc39d41958cae 0x91e27f88cc83cf 0x79a14dc0a702f5) (w 0x30a447841e7835a 0x44e20b811285bb 0xde218ac4ff0abd 0x254424241c7838e))) (q (q (w 0x105c2508be2865b 0x107c289872c86a7 0x94c1d881c686eb 0xc043e78ad686ef) (w 0xf740bb8538873f 0xea62bd8b208747 0x6d4403884f0d15 0x5841e78057002e)) (q (w 0xfdc0ee80dd02c6 0x1ca437c86a10d12 0x5e08f8a4909ba 0x2382013c0270fed) (w 0x185430341b58aaa 0xeb62ab8afa8757 0x239220bc5e118ed 0xe9423e44418aaa))))) (q (q (q (q (w 0x12160048b4a88fb 0x2612273c009113d 0x155c5da44f38aae 0x44e20e81128a13) (w 0x1f422bac5e5178d 0x10741a9457b8012 0x1de0d5807686a7 0x13a18bc3d9062d)) (q (w 0x8d4262404f845e 0x125e2aa8496883b 0x6a14bc40d052d 0x178c173401b8132) (w 0x18ac03944c58552 0x23620c808c8b13 0x2a1a9c55506a5 0x17da2e6c3bb076a))) (q (q (w 0x12313c68b00ae 0x37c1944629814e 0x5841b6834b097e 0x140c09083910dd2) (w 0x1ddc39486dd0d12 0x65c4e3432992a2 0x2bdc26e44bf8aae 0x9042d0865a8c6f)) (q (w 0x196e27f88b88c87 0x77200bc503002d 0x27cc3f5450399fe 0x1a161768de08ceb) (w 0x1ab66188201039d 0x24405387330009 0x13ae49b84ea8d5f 0x1b4e0a68145044d)))) (q (q (q (w 0x1d6a36ac9f10ff9 0xe7442d46eb93fa 0x8044b247118f76 0x15d41448bda8e5b) (w 0x1cce14f81588aeb 0x12ae255833d0c19 0x2da3a2c27d1555 0x85a3abc009001a)) (q (w 0x19d43fe4217868e 0xd261a4883a8ceb 0x2e4a3b1c39d14e9 0x1dee41e87bd1892) (w 0x21944348a750f79 0x1dee3bd87ee8eff 0x1b863fc86e10ff9 0x337c35783050f41))) (q (q (w 0x1e5a357c65503ba 0x19545de47878602 0xc0424e47a78612 0x1f461c88a748f9f) (w 0x14fa3fbc38b1281 0x174a261c53b0986 0x26a22e5c5cb0752 0x2032409c48b0e96)) (q (w 0x5a240ac1a9034a 0x11f61d2847d0d7e 0x1afe423812b0ff1 0x8d411782330b15) (w 0x2d143908342845f 0x8ce0a984f9045e 0xdc4331838d08e9 0x62c0c686dd15b2)))))) (q (q (q (q (q (w 0x2a2c5f3873d07a6 0x54c5a283430ac6 0x2cfc2ab88db0256 0x8cc21384291116) (w 0x207c43884f9045e 0x118c0ce423390b2 0x236a0cec5130a2e 0x21642ab84a305de)) (q (w 0x299a177c02710ce 0x35dc1c6c42704ea 0x8cc42482ef167e 0x21c440f819d1bfa) (w 0xa5a0cec4f9045e 0x29404f846b0b46 0x298c3a485811c32 0x33a46bb80051882))) (q (q (w 0x214c40384f9167e 0x25444ca819d0c8a 0x213439b89bd0e62 0x158c0ce8645004e) (w 0x54c2898dfd09f2 0x2cfc42b40a5845e 0x122119ca67084e 0x8ca024c54f1986)) (q (w 0x2d146fe83430242 0x35e427c822f0a26 0x54c0ce8645014a 0xc2c1db8400814b) (w 0x20ec4fe8d5c8467 0x9cc1c083890992 0x2c1c3118233109a 0x1abc048809d0f42)))) (q (q (q (w 0x1a8434481dd19be 0x1cf40028bab0df2 0x109c2b18be710ae 0xd0c6bf87130842) (w 0x201c27c822f168a 0x1fb432a8853109e 0x37f40ce86450aae 0x2960a980a50aaa)) (q (w 0x10842138bab1aed 0xba42808091114e 0x2c2c13f82850686 0x188420f85b10c82) (w 0x8bc14f858b1482 0x236c32a8153014a 0x6762aa8dfd0aae 0x1400989bf0685))) (q (q (w 0x15546fe855711b6 0x1acc13582488467 0x1b743318ad906e2 0xf4c0c584270852) (w 0x2a2c533873d031a 0x207c438812b0ac6 0x120420f42498c8a 0x18fc09686210bba)) (q (w 0x54c052822f0c82 0x31e4517858a825b 0x2d6c1198655025a 0x9ae5ad8233033a) (w 0x1e746ab8c79087d 0x1954119819d025a 0x2e0a096c26b0a4e 0xd0c31d85010b3e))))) (q (q (q (q (w 0x2ab46d586230baa 0x2942aa8dfd025a 0x17542a087fe825b 0x18ec1c7859f0c9e) (w 0x67631180a51722 0xa3a119c5fd09b9 0xd0a135c153045e 0x35e42ad83b30a02)) (q (w 0x19a44ca82410e62 0x14ac2768dfd14c6 0x18fc3ce854108ba 0x4b405289110c9e) (w 0x14ac328428f8bba 0x19a400c8aa1052f 0x11743a98d790482 0x17746bb859f0f3a))) (q (q (w 0x15b42c58c8b000a 0x2d040a488da85df 0x1b4c1a182271af2 0x2a842d98da10952) (w 0xa942b68c8b000a 0x26406982108853 0x27bc620443f8122 0x15042148dfd087e)) (q (w 0xbbc01782c50ca2 0x1774002828f0c72 0x15b46bb858b1916 0x114c22684590b62) (w 0x8bc2cf826b0b5a 0x9ae0ce812d014a 0x2132147c1211511 0x269c1b942c59242)))) (q (q (q (w 0x191416242ef90ce 0xb162a0804905de 0x158404c82fb1301 0x2d0446d8d930422) (w 0x9c5a88d790686 0x2943208381058a 0xa442a0826b025a 0xa7c002822f005e)) (q (w 0x6742c585dd0ca2 0xbbe0968b3e8423 0x4b4162c2c50ca1 0xbbc2b68c8b000a) (w 0xdce0ce858b0bba 0x19441a18541051d 0x2946fe837316a2 0x6742c585dd04d6))) (q (q (w 0x3622147c4211af2 0x236c36c83738e2e 0x13c408b814306de 0xa3c21882270952) (w 0x2c2409680a50842 0x119422e822f02a6 0x9042ee82110f3a 0x162c2b68c8b000a)) (q (w 0xbbc6bb8d79033a 0x8be14b84ec844f 0xd0c1df88f110cd 0xdac5d781210bf6) (w 0x1be436e8a1506de 0x37f45cf871b0e2a 0x141208227045e 0xbbc2b68d771916))))))) (q (q (q (q (q (q (w 0x1e7409680a51af2 0x6742c585dd0422 0xb1400242118702 0x4b4108802719d2) (w 0xe040ce858b0bba 0x67613580a50c82 0xe046748e170009 0x4b40ce83bd0d2e)) (q (w 0x296052826b0c82 0x8e01180270031 0x12096c93712d5 0xd5c69b419d8bc6) (w 0x1ffa108c3ab122a 0x89e052899d0b3e 0x137442381210f89 0x1254463822f8e92))) (q (q (w 0x2941168b590422 0x235403f426b8a82 0x13241358ae70762 0x147c28b84550046) (w 0x177411384f919c6 0x106405286150a82 0x2943c885d5025a 0x9ae2328b34844f)) (q (w 0x18544bd8a410421 0x14490877a851f 0x35ac3c885bf18f2 0x13241c08211077a) (w 0x1504159828f168a 0x3442bb85550caa 0xc6c2ab854b0c2a 0x2941138525122a)))) (q (q (q (w 0x3dc110860c8423 0x1194278853917f6 0x15540da84a71002 0x11a42058af0844f) (w 0x8446ff428f890e 0x1a7c30540a5814a 0x24e2108c61d13fa 0x2c69b80110f16)) (q (w 0x3e108800f0eb6 0x137426d84270d7d 0x4fe09f85628423 0x28da14bc2ab058d) (w 0xe743fe41f383e6 0x41401142c58f62 0x732163c4f909fe 0xa20cdc10b0336))) (q (q (w 0x4ac3a640298b42 0xbec66c42ef884e 0x185452043438132 0xef6128836886d7) (w 0x2b9a20cc0271451 0x9540e3436b86d6 0x35140348d2a8853 0x2b5c3e487ad04c2)) (q (w 0x29542aa887d086e 0x2440c481d9022e 0x19543f1885b067e 0x2a9c2aa802280d3) (w 0x216c0c480691096 0x216c19f86290fc6 0x155464940698fc6 0xd741e342618012))))) (q (q (q (q (w 0x9c5c7810302de 0x20940a0837f04fe 0x5be15d8e268207 0xf741ef8333039d) (w 0x24f42d284dc86bb 0x110c2ec437f92a2 0x15840dc80c0886f 0x3fa0dcc67b123e)) (q (w 0x1b042da443f8ad6 0x338c5d0868c889b 0x17842b58555085e 0x11ae37e869c88b3) (w 0x359c0488cc11099 0x1a8436e890d06de 0x21a428782cd023a 0xb363de8b13107a))) (q (q (w 0x1dc223ac50f0ac5 0xdb44eb861100f2 0x1b7445b890d01ba 0x1cf439a86a10d12) (w 0x474166800508ea 0x1ef4287880b10ba 0x1e6589883d10d2 0xb36099813d1019)) (q (w 0x284c2538b0f1029 0xb8405c44758aae 0x15ac037859d185a 0x11d463a85e1141a) (w 0x27bc245406f8842 0x1be2a0809100de 0x1bc23ac45d157d 0x1832037c5410122)))) (q (q (q (w 0x2992240c8fd14c2 0x3e45fc885f09fe 0x1d2c5d744ed90c6 0x2fe22adc85f0912) (w 0x21942ad85819216 0x20f430685670ad6 0x29443484ed0206 0x12b429f845d0902)) (q (w 0x2c44068815000a 0x218c03780ad0152 0x1be2ab85410122 0x1672081c8630b01) (w 0x2cf405244818bc2 0xd0c014883d10d2 0x13b643287a31362 0xd401b80ad0902))) (q (q (w 0x12b4633880d000a 0x155c048806f0a72 0x15ac276448190be 0x1400380910902) (w 0x120642f80ad016a 0x2194276c5e118e5 0x205465581028ab7 0x40e2ab84a7161e)) (q (w 0x155c038806f0a75 0x12b403785388b03 0x155c2408581101a 0xa42ad406f8206) (w 0x29400288691362 0xd401b80b5015a 0x217c03788150356 0xa62037c0910206)))))) (q (q (q (q (q (w 0x197c33086b70006 0x13e4448885e8007 0x1a7438b8a6f1882 0x15540fb410383b6) (w 0x1fbc048810283ef 0xdc276886500de 0x2946754481806a 0x310438a894b0e92)) (q (w 0x156e266883d1462 0x1cc40ee84d70abd 0x123438d89950d42 0x14fc29c845d0a82) (w 0x2b4c3d14581892a 0x1ef454180a50026 0x13fc28084d710d2 0x135c6408c4089af))) (q (q (w 0x12040c1855b0b02 0x1bc3f780330122 0x7dc63a886510be 0x7de01a803709da) (w 0x20f2240c8fd174d 0x150423a44cd899a 0x40a23ac5390a7e 0x11ac3cd41038312)) (q (w 0x40c405885d0d52 0x1fbc2f780910fae 0x15fc0fb843b00de 0x664426410389aa) (w 0x13fc568419983ee 0x6641e480a510d2 0x13542bf8c750122 0x177463141038206)))) (q (q (q (w 0xd6c1708251131a 0x295c3068c71017e 0x15ac4f2880d095a 0x135408188650bc2) (w 0x2fe2081c06f03ee 0x301440680f9087e 0x218c2f0856b13ca 0x666081885f03ee)) (q (w 0x1b440680f717fd 0x217c253855503ee 0x22e20ccc1990206 0x183c4348b130a1e) (w 0x126c3de860b014a 0x20341668bfb0902 0x14e40388541017e 0x129c0cc8bf91426))) (q (q (w 0x1bc081885f0aaa 0x335a037c1f710c6 0x10c5e4875b0a3a 0x185402540bf8c2a) (w 0x2f04671841e8097 0x6664a486ea8207 0x2232166c4ff09b5 0x2a3221dc879170a)) (q (w 0x254426d446b8e86 0x135e21080ee8937 0x136e616825d1b99 0x113612f844d06f9) (w 0x156e2ca828d0b69 0x160625383df17f9 0x127a2c5c1390da1 0x3ac2cac7710e1a))))) (q (q (q (q (w 0x1b740908aef06da 0x3ae39889510e7a 0x9c69683b516ad 0x16766968400876b) (w 0x3407c80b90d05 0x38c429d45a38012 0x2494363845d123e 0x1eac48b82fb05ae)) (q (w 0x23ac2ab81ab106e 0x17f627981fd0356 0x14fc2a0845d159d 0xa4468e46118a72) (w 0x4c3e3811d07be 0x212441b82fb0c22 0x40407e87fb004e 0x34b2308c5fd0f56))) (q (q (w 0xd5231cc20517a2 0xd561028639152a 0x18e66c0830f0801 0xdb436d866d17bd) (w 0x27ec31c4661823a 0xd543e386610702 0x3e419880f30c22 0x9c424883701fa)) (q (w 0x3ce2fe87fb0636 0x47420082ed02cd 0x17f43fd8849106e 0x9c079834106ae) (w 0x13940dc86c682cf 0x6e604a82fb1136 0x1eac3f083df0522 0x100c3fd82050402)))) (q (q (q (w 0x17f441b81670f8e 0x9c079834106ae 0x3342108ba882cf 0x1f1c53b8da30192) (w 0x35ec05e820705da 0x1554200801310f6 0x17f43fd8837195a 0x9c079834106ae)) (q (w 0x79c0d083d90306 0x2cfc44540bd82ce 0x249c1b88241019b 0x212408e8a930d36) (w 0x81418f41e7804e 0x20dc20181e70f8e 0xd5c2fe87fb0636 0x60c01380f30682))) (q (q (w 0x255205ec0bd02ce 0x59e08e8a930722 0xd041ab80bd0801 0x1eaa05ec02701e6) (w 0xa4420181b9040a 0x20dc05e83b507b6 0x221435683da81e7 0x3cc3f040bd817a)) (q (w 0xed420140bd817a 0x2f605e87fb03f6 0xa079c12b10f5 0xdbc17882f5068e) (w 0x207c4da8a1d06e2 0x77434d89271106 0x21ec5c38be68007 0x212408e8b3f0aaa))))))))) (q (q (q (q (q (q (q (q (w 0x90444587c7004e 0x9c424811d0006 0x1fea001c7c70792 0x20dc05e80030bfa) (w 0x2f670481ce8007 0xc2fe80a70ff5 0x25dc39d4003906e 0x17542f08cfa8373)) (q (w 0x32d469382d703cf 0x18d422e888f05f6 0x257c4ca88b70912 0x158c39e87310e6a) (w 0x245c3e3850f0722 0x21240fe81fb0f56 0x2944478837004e 0x34b4201431f8006))) (q (q (w 0x3aa1a3c0a51a0e 0x1f4406640eb896e 0x223c18f83470f8e 0x9c4248557014a) (w 0x143c5f3431f8006 0x212408e80a5111e 0x2ca40664347804e 0x371c2b185610a0a)) (q (w 0x1a7445089bd0e62 0x12444787e1067e 0x21644418871014a 0xd1c3e38013019b) (w 0xc18f87fb014e 0x1b7c41b4003906e 0x143c0018867073a 0x199c354431f8f8e)))) (q (q (q (w 0xe641c98175057a 0x220c40f88f11b32 0x1be40018867106e 0x1f1c5d280a50792) (w 0x1da1a3c31f111e 0x28bc3fd8d4b092e 0x1504442824f167e 0x20dc001886705f2)) (q (w 0xe0403bc0a5038e 0x360427c882886ab 0x247c5ad8a2f0ac6 0x23c433586f70b3e) (w 0x20dc001886705f2 0x21ec08f8da28727 0x155c2aa82390ff6 0xe4c1c08355038e))) (q (q (w 0xc433883705f2 0x191a1aac0a50a82 0x158c23685070a1a 0x219c44188711c32) (w 0x26f448f88370006 0x212457086f50dee 0xd1c05283c906aa 0x1f1c41b831f111e)) (q (w 0x93a18fc00310ce 0x21c440f80850a82 0xbe418f80131106 0x93e41b800310ce) (w 0xd1e21384ff09bd 0x11743988e310a6d 0x60c0ed878d1142 0x11fc0dc435588ea))))) (q (q (q (q (w 0xc7c00981f918f6 0x151a0dcc24f0ff6 0x11b425c84430036 0x1e142b085ed0ac6) (w 0x1bd437b89bd123e 0x6e43d582f707f2 0x56c41b888310e2 0x6e0018867063e)) (q (w 0x17b425c82bd086d 0x1da42b085631c32 0x223a0adc2f70e7a 0xe0427c862d0c82) (w 0x6c0ad86f91386 0x20dc001886710e2 0xe4e2cf81b90f56 0x2e7415e846d11cd))) (q (q (w 0xbdc441881f0726 0x1be44e18279069a 0x219c438801b02b6 0x6e43d588370006) (w 0xf2402489a68727 0x386415e86670d52 0xe4c2b08737137a 0x4c441881f04f2)) (q (w 0x1be44e1834d063e 0xc433887102b6 0x6c0dc87ab106e 0x4dc48b81188727) (w 0x93c3fd831f06a2 0xc43387ab05ee 0xe8a1a8c6f9106e 0x1dc05286230356)))) (q (q (q (w 0x1ce42a083510c9e 0x1be44e183810726 0xc7c009887102b6 0xbdc00d824f0ff6) (w 0xc43381b90f56 0x6e6748003906e 0x2a94201896504ed 0x216203bc00303f6)) (q (w 0x5b45ae415b977e 0x9c154816d8a22 0x207c1f9834e8373 0x93e1f285ed1106) (w 0x2e9a13bc5c10ca1 0xcc3aa42f797f6 0xaa4535431f8072 0x96406d873a869f))) (q (q (w 0xf5c1c58849064e 0x1d4437c866f07ee 0xbfc3a382370b06 0x220c40f8b6d05fa) (w 0x1f821a8c2390006 0x219c2a0854f125a 0x128c69a849c8727 0x29444780030092)) (q (w 0x6fc06f81088733 0x38bc28782bf0d02 0x247c6e385630bb2 0x150c37886f70d22) (w 0x24b41fc878507ae 0x1b941cc87e1134e 0x219c441887111f6 0xf24052888f068a)))))) (q (q (q (q (q (w 0x194206fc2ed1b02 0xbb406f82cb0726 0x2124251801a81bf 0xc3e7838b0213) (w 0x219c1e480a5111e 0x37c00183090f56 0x21ec2aa801a81bf 0x17541768b9d09fe)) (q (w 0x193c311888f0ca2 0x37c18383031b02 0xe4407541bf8006 0x1f1c43d89d715de) (w 0x2b5c3fd80771a1a 0x2124176862b05ca 0x254439e86a1004e 0x22dc39b89bd0e62))) (q (q (w 0x6fc2a085610e6a 0xc06f83f10d76 0x37e052888e80ef 0xdea03bc3c900ee) (w 0xf2405240eb8766 0x6fc3e8888e837f 0x2cb443d42bf9116 0xe4e00185e3154e)) (q (w 0x178c1c98d130ff5 0x167443343938006 0x22dc4de83d7049e 0x1a6434d869d0dce) (w 0x1dc15f87c70726 0x6fc4478c8b1a4e 0xc084856d0006 0xba4057873a8213)))) (q (q (q (w 0xc9c1a887ab01b6 0x9c41ca830105fa 0x1dc441876507f2 0x6fc4478d271116) (w 0x18942f181090796 0x1f8401388670ada 0xc42484a30092 0x27742b1424f8792)) (q (w 0xe743e38d3304e3 0x9c433888f0702 0x1dcc5b682e4857f 0x12ec1a5861305cb) (w 0x247c15f86350c62 0x1bd437b88b7137a 0x9c433824f0de6 0xf24441881f1092))) (q (q (w 0xc6c0df888f1a4e 0xb94125424f8212 0x1bcc37a88b7137a 0x220c40f838b07ee) (w 0x1d7a15fc88f1a4e 0x175c22f85e700c6 0x1964381809100fa 0x91421286a305d2)) (q (w 0x160c554823d0472 0x1db43b786ab046e 0x18c412584bb0ee2 0x21c440f88b7142a) (w 0x18e00185e31106 0x2ca43f084710385 0x1c0c2aa80490bce 0x21c4213842510f6))))) (q (q (q (q (w 0x1f634987611106 0x1f45548be115f9 0x1db438386ab046e 0x18c412584bb0ee2) (w 0x244245407d8e2a 0xc2c2823905d2 0x220c4388db68387 0x10943b08735111e)) (q (w 0xc2f187150386 0x222c03b81bf1a4e 0x12e425e81c0847b 0x155402487e1047a) (w 0x22740e1842710f6 0x1c54349807d0eee 0x222c03b83c900c6 0xf2c0df8d27111e))) (q (q (w 0xc8418e80030bc6 0x223c69388c90212 0x25c0664063837e 0x1eac66d87fb0aaa) (w 0x101c3e3820503f6 0x18c1c0839106ce 0xf2418e82bf10ce 0xf2c0df888f00ee)) (q (w 0x2122031c24f0212 0xc251855501e6 0xba412d806280fb 0x76c55380911092) (w 0x9c2031c0770006 0x18c4508731014a 0x2fd442c865509aa 0x18e00182910552)))) (q (q (q (w 0x3604447834f0c7d 0x158c04484f909fe 0x31e46c040778006 0x33632a8003191e) (w 0x222c2b68b9f0ba5 0x1cc40bf80cd00ee 0x76434e88a10e2e 0x195400184a300fa)) (q (w 0x37a031cbf500c6 0x76203bc56309fe 0x1dc39e86a100fa 0x18e031855510f6) (w 0xc6c1e98ba710b1 0x1a6c424892706e2 0x8e403e81dd0946 0xc17382e30122))) (q (q (w 0x1de03181830caa 0x2941e7872b111d 0x212415486ef10b2 0xb840ee842b1142) (w 0x37e03180030122 0xf3c1e987f7111d 0x13144248859014a 0x1dc06f80030946)) (q (w 0x18c0ff83ff10ce 0xebc6a6407780fa 0x4342a781cc81bf 0xf4c58240f38306) (w 0x31e4174809114b2 0x21240798d8104fe 0x1dc1c0807d01be 0x18c32a800303fe))))))) (q (q (q (q (q (q (w 0xaa406640778f56 0x18c0c488590006 0xc6c66381dc819b 0xaa45d3809105c6) (w 0x37e424812b098a 0x60c3d3873b1376 0x21ec32a80031366 0x18c0c488590aaa)) (q (w 0x360423e80de81e7 0x26cc43d80cd01e6 0x1f840c488590aaa 0x195400187ab00ee) (w 0x2b7203bc0630306 0x11a4066c46109f6 0x12242b0856300be 0x1a7445087170e62))) (q (q (w 0x21ec54f809719be 0x21c403b855500fa 0x33202fc0631106 0x15842b1805308de) (w 0x1c5c39880c10912 0x337c34e88a10cf2 0x9240ad4053812e 0xc246c08d3b00ef)) (q (w 0x21ec54f80530f56 0x128c2aa807d1092 0xc167888310e2 0x17c17680630306) (w 0x17e02b80e880a7 0x212443d8b8700ed 0xc16784a30aaa 0x14e02980630306)))) (q (q (q (w 0x21640c48aa30fc1 0x18c32a800318b6 0xe02982d300a6 0x1fea029c35712d1) (w 0xe00d80030aae 0x10b4588800108c1 0x25cc57886bd0e12 0x371c28285451652)) (q (w 0x26f448f85630ac2 0x1bbc37a86f7132a 0x6e12e8ad28003 0x3234244859f13d9) (w 0xb044ba845d006e 0x24443182851a72 0x179417182ed0eaa 0x18e01382a904b6))) (q (q (w 0x18c6058317177d 0x18e15483db0bca 0xb8c01382c10631 0x17946ae8c7904b6) (w 0x20344d180710156 0xc1405b4071804e 0x182c34b4077801a 0x3ec03b8c6306be)) (q (w 0xb8c63c80710282 0x18c2f2825b1346 0x1c64b48d5d004e 0x14f42a088d10629) (w 0x31c46b585c910d2 0xa7c08b8d5d0bca 0x3ec12d8c2510be 0x2be43f7880d01ee))))) (q (q (q (q (w 0x9c4b480710556 0x295c34b40778122 0xba4142844506be 0xaac40680fb00ee) (w 0x96c4318071053e 0x25a401380630bca 0x13b434b40719aba 0x9c4b480710076)) (q (w 0xa7201dc06304b6 0xe141718cb9051a 0x1c62f2825b004e 0xbc63182cb1319) (w 0x15ac19780710512 0x96c0138863082e 0x20ac03186970076 0x178404d402f804e))) (q (q (w 0x18e31381d88077 0xa038c4ed0005 0x3014001407780fe 0x1d743988c4e80fb) (w 0x7140d582068137 0xc2c5df834f0c9e 0xc0c18384eb13b2 0x25c3cf40c19a82)) (q (w 0x37e04b87ac819b 0x3a629686030c9d 0x2e72079c1af177d 0x81c0be80fb89f2) (w 0x9743aa81e30056 0x15b4079821f063e 0xf6c5ee83590372 0x17545df82a9038a)))) (q (q (q (w 0xbb40c8864d0c9e 0x13ac4ec83fd0616 0xc1c275834f060e 0x100448c80c081e7) (w 0x9c0c8818101e6 0x3ce38d848a8183 0x42601382a302fd 0x244416186151a1d)) (q (w 0x35c514410d804e 0x8c40138403080a 0x37fc1cd8d0e81af 0x50611580270ca2) (w 0x24dc0fd81ab06b9 0x2d343fe415b8212 0xc6c307865b1096 0x60c2a083db0c9a))) (q (q (w 0x73c1c083bf0596 0x100c202835d125e 0x42411889370032 0x76a0c0c15b004e) (w 0x13fc4654191948a 0x6e601383810032 0x2e720c8cb4d0321 0x1cf435081911ab2)) (q (w 0xf7c0c1831509fe 0x24442ea85410636 0x183c326864f0086 0x1408480190372) (w 0x8140ad80c1004e 0x226a021c3810302 0xc6c36283db0522 0x2540ee8a590d3a)))))) (q (q (q (q (q (w 0x212c3fe87ad0256 0x641c083bf0086 0x56c0608027000a 0x1742021c181040a) (w 0x19443268ab90c02 0x100416182cb012b 0x10e084804312fa 0x5040e2826f040d)) (q (w 0x35c0608401061a 0x424021810d07be 0x8c415983c481af 0x42402180d70456) (w 0x16fc05f4043804e 0x9c3c88a8700fe 0x35f203fc043126e 0x10c2758cd7061e))) (q (q (w 0x1fc0138b5d039e 0x35e31180bf926e 0x35c05f83570991 0x13440788110817f) (w 0x4361db83628213 0x13ac66b830f040d 0x2f40e28109021a 0x35c05f83dd07b6)) (q (w 0x142205ec043126e 0x9c5ae81770b82 0x7f41cd40bf8c9a 0x8b41ab84010806) (w 0x2fe3268a5d017e 0x29745f483d90b45 0x188c5ae81cf03fa 0x24dc01380bd017e)))) (q (q (q (w 0x271205ec07f0182 0x24dc0e783dd14ba 0xc3c03f802716ba 0x2f45ad84eb19ae) (w 0xf6470340bf8086 0x2d6c5ae80bf02ee 0x9c03f80bd0ca2 0x2d7c2dd8a6a817b)) (q (w 0x2fe013864f0ca2 0x1fac3fe86430ff1 0x16ec6b440d78f62 0xe3c64789cd0c9e) (w 0x9c2018a2906be 0x2bfc5f34109817a 0x30400280d700aa 0x35e0138019017a))) (q (q (w 0x1f243c986730f89 0x211c339879e821b 0x44608681211096 0x1a5437482930bd5) (w 0x109c0868847111a 0x26f445b811114ce 0x7f42b187370e6a 0x9c00c800501ae)) (q (w 0x30405e810915fe 0x4362138a6681af 0x4460d58c6f0985 0x35c0ea8b8b167d) (w 0x29b466f4141804e 0x134c0a080550fd6 0x1e7c01380bd0032 0x167c58d4141804e))))) (q (q (q (q (w 0x17542df85bb120a 0xbb41428c8f071e 0x100c2028a290702 0x212c00c84d301ae) (w 0x56e0608027017a 0x7f402a8be70fd5 0x134c413814102b6 0x2f406080270032)) (q (w 0x1ec424c87fc8283 0xc6c1ee8183154e 0x1ca435086dd06da 0x16fc2cb842109be) (w 0x105c0018b310062 0xe0413f828d0bc2 0xc6013830f0802 0x1b6c3d8891f0da9))) (q (q (w 0x156a0adc36f1702 0x16fc2a0815b0472 0x323c1c781830c9e 0x7f41c089cd06be) (w 0xaba0adc5e109d6 0x2cfc0ae83df0a52 0x3140ad840105da 0x154018800509d6)) (q (w 0x35c0a081fd15fe 0x640608043017a 0xdfc398415b804e 0xe440aec8cb0ac6) (w 0xc0ad87b10ffa 0x15401884eb018a 0x35c0a081fd15fe 0x10c0138019017a)))) (q (q (q (w 0x383c01082068063 0x42401880d7017a 0x840608b028043 0x107c07d845a8063) (w 0x176c24886070c36 0x25449b85d50b6e 0xa1c144803105da 0x2d741ed80e90626)) (q (w 0x10040608831004e 0x10c48c8403040a 0x1c5c67b40958042 0x2b4205ec1db0d3a) (w 0x108461f80bd0866 0x9c0028019012a 0xc4c144818303f6 0x10040608403040a))) (q (q (w 0x25602180211232 0x139439e84330ab9 0x194461f8bf30a82 0xa2404a82910b76) (w 0x9c00280190626 0x81420082ed0182 0x10c48c840303f6 0xc601881830042)) (q (w 0x26c4628c3f05ad 0xf7c14882ed000a 0x100c10281fb0062 0x10c01089190802) (w 0x2ffc0f840218182 0x15f414a40318ab2 0x25630680028087 0x318204dc61d0005)))))))) (q (q (q (q (q (q (w 0x245400140bd8bde 0x26e428984b0818b 0x3a62898b9081af 0x302c2cf83810cd5) (w 0x3ee167802f1342 0x1f24350811d19bd 0x33842f6817d0ed2 0xbb42f1859b0b3e)) (q (w 0x2cc43d6831f1a82 0x2d741ac822d1096 0xbb407d82a909da 0x3ee3fe831f1a82) (w 0x426154856d02d9 0x21a440e820d073d 0x2224084833318a2 0x2efc6a080fd0306))) (q (q (w 0x1442084c7ad0ffa 0x424477856d127e 0xac3fe87ad01f6 0xb7c05a80af006e) (w 0x60c07e8d410e82 0xf6c1548bbf00da 0x2dfc00140fb8552 0x50613080028213)) (q (w 0x75c0838a9f1c5d 0x17bc13a415b8146 0x155442f885d1016 0x155442f8c7514ce) (w 0x5b60e9802f10ca 0x21a43de83b312f5 0x5b427c84ff0a02 0x21920b6c55510be)))) (q (q (q (w 0x20f40958a83150e 0x19020c0c55510be 0x351463183c1157a 0x195403781810f46) (w 0x21a43de8013099e 0x5b427c84ff0a02 0x6063f7855510be 0x60c0c48bbf1099)) (q (w 0x2f9c00241919516 0x4ac0c081910373 0x1f5c3f7816d107a 0xf0a0b6c55510be) (w 0x177c62d804b0026 0x34dc327864d0596 0x155403f85770caa 0xba43508ce48097))) (q (q (w 0x2f9c2b180050e7a 0x2c1a03fc12b0caa 0x60632a8309060a 0x215a0c8c6551261) (w 0x7f43d041bf9552 0xa0e0c8970132 0x176c07441c3931a 0xedc11a8cd50042)) (q (w 0x73632281c1038b 0x38220e2c1c50149 0x20c20e6c003039a 0x2b2401041cf859e) (w 0x1ec43e887f911b6 0x9c6ad80a70ffa 0x83648087fc83c7 0x7340fe820503c5))))) (q (q (q (q (w 0x129c00141cd839e 0x8d6197800283c7 0xa11ec3350005 0x182400142458c32) (w 0x92e30380028493 0xa127c60b0005 0x23f400142618ad6 0xa16302800284e3)) (q (w 0xa143c5ef0681 0x1294001428d8c2a 0xa762f784ae852b 0xa157c4ad0005) (w 0xcf400142bf8672 0xb0e19d80028583 0x281a165ca130005 0x17bc2b642df8bde))) (q (q (w 0xb962f789f885c3 0xa183ca530005 0x2b0c0014313947a 0xc664608002862b) (w 0xa18ecb1d0005 0x17bc59243219122 0xcbe5808002864f 0xa199c5ef0ac9)) (q (w 0x55c0014335902e 0xce65a9800282af 0x2c7a19dcc070005 0x2f64001433d8bde) (w 0xd2e5e980028683 0x341a1a8c5ef193d 0x262c001435d8bde 0x416082800286c7)))) (q (q (q (w 0xa1b3cb710005 0x23bc00143859a92 0xe4e54d8002871f 0xa1ccc7910005) (w 0x3464001439b9b5e 0xe8e5a38002873f 0xa1dacbfd0005 0x2b1400143b79ada)) (q (w 0xf0e6ca8002877f 0xa1e2cbf90005 0x17bc3ce42b98572 0xf666ff800287af) (w 0xa1f2c97b0005 0x2a1c00143f18d62 0xff6506800287ef 0xa1ffc5ef16b9))) (q (q (w 0x72c001406780ce 0x10162f78c5e8397 0x113a203ca570005 0x291c001442b8bde) (w 0xc461888002885b 0x20e221bc5ef11b5 0x17bc4ee444f8bde 0x3fe07f800288db)) (q (w 0xa0dac1b50005 0xacc001446f96ee 0x11c656a80028567 0xa23fc8210005) (w 0x14740014491982e 0x69e2f781a6892f 0x345224eca330005 0xeac00144a38bde)))))) (q (q (q (w 0x12962f78be88757 0x13a20bc4170005 0x654001404f8bde 0x3460688002832b) (w 0x5fa253cb3d0005 0x17bc261417f8bde 0x12be5738002895b 0xa1b5c36b0005)) (q (w 0x2e540014227844e 0x1262f780488963 0xa163c2c70005 0x12ac001426b84d6) (w 0x3e00780028957 0xa22cc4590005 0x40c001443f887e 0x1be03780028207))) (q (w 0xa240c4810005 0x17bc0bb44bb9472 0x12f62c0800282ef 0xa0fbc1f70005) (w 0x3b8076 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11843354685857797259293),(1,1982578),(2,1425454),(5,1026919682631073927),(7,564567156841017982235245346930),(8,1026919682631073939),(9,14966702233),(11,460550267830307604527801688089),(12,14362787926),(13,1040434330005020807),(15,129754922918058),(16,14362878139),(17,14362820694),(18,124836680609126723541549087),(19,1581239),(20,544992185599524878),(23,127005874454574),(24,8486470663285670887574),(29,1040449172807925874),(32,1441254696840339512),(33,134702188298408),(35,55616823422433217888854151),(36,122058274218099),(37,5050924179499056568940736298778792),(39,9187428918740993122419),(40,213864340357195),(41,8523229028602338467990),(42,963870386419859479),(44,91284893901607603404111910),(47,34457485285851971472023567),(49,389297484450790414671770269821276755476486),(50,292764765259120671),(51,9003029023753044934770),(52,86447346691911527884062751),(53,111611974123661),(55,105562713768000),(56,127006881923186),(57,1117019166324744326),(59,136904365752434),(60,74960485185570016082788383),(61,1035914781552861214),(62,124259243802738),(63,67404108445075444746084383),(64,6794854824877982335933985341972494),(65,15839518923),(66,30226539988548604613902367),(67,3800425643783286415385),(68,1504329280880197801),(69,15503581343),(70,999917328266371207),(73,1771099123350428106766),(74,124258908258418),(77,16443154546),(80,9187442420744721891414),(82,2039994),(93,95668115996815),(94,136355281010803),(95,1090002516228710587),(96,12953542831),(98,136903291977842),(99,65288783350142316842197135),(101,129757540212911),(102,819734300642762767),(104,1099002568859426930),(106,6899906538516784431238),(107,9187514494832843620521),(110,86448526675474818955157523),(111,1116971880478400527),(114,1022572930636008767783925465122),(115,13758849199),(116,9187505487633588879541),(117,1121496924475826326),(118,963872585039945786),(119,1540278906014588953),(121,28991602702),(122,2398324453952106733582),(125,1116995523670302840),(127,124255217016946),(129,1040456872812445810),(130,118761685311602),(131,123615100178952994481725446),(132,842266599142613106),(134,56630755123222),(135,1072112596985051201050039861270),(136,8929224048454000926879),(137,2040021),(138,534854175943384603354314457224),(140,130872972157190267312922638),(141,963856092365529116),(150,1810632),(159,56630755123282),(160,1035946121862733938),(169,205),(170,963870386017198219),(171,9150625517431609147506),(172,71939572589096243238879400),(173,2028471243509045823101202283585551),(174,36574249190844085454692374),(178,1071953480082890918),(179,4464359791307088150553),(180,828762946549137542),(181,1121530461996646552),(182,8966122028103466451008),(183,68915671624572380950765718),(184,8486466110752876331033),(185,102264246001680),(186,59379802447919),(187,950359589014364275),(188,202325776408593),(189,6899883960038326525966),(191,842273197487636595),(192,68916999776635988869259406),(199,188030850195478),(200,8523400165387843002538),(201,12550660235),(202,122058341539954),(204,120958292951208),(205,990879889489076371),(206,1957934),(207,113648177664763678119362614),(211,963873135265931379),(218,120960709116018),(220,95663417450518),(222,31131869222130632009891854),(223,108207347195519275251580986),(224,7121280970497156571151),(225,129757875617906),(226,16711688373),(227,1121499123901980838),(228,123323051700608133906350132),(229,69823694294472646213025906),(230,73147133345146367094677519),(231,99517681762351),(233,122607827943471),(241,14430134386),(242,15839420571),(243,127007149891627),(244,23623032857),(246,71939572589095693147291782),(249,87421711753358),(251,864769752597151808),(257,136903694672053),(261,824242854582894678),(262,1116979579207753758),(264,103371643899066700337438802),(267,282270278373169389826809610246),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,120960776331378),(276,15235514571),(279,103371643899063401802555474),(281,12618090908758831423510),(282,100617462112370),(283,23757471843),(285,102266796138550),(286,99517816004722),(289,864777993162448926),(290,136905640812658),(291,1693419988130259031),(292,134155586650226),(293,134155586912370),(295,134154512908402),(304,15504007282),(305,1035927981531660455),(306,1035923583082487942),(307,1035927981128999046),(309,118208037216370),(310,716156463526002742),(311,12550750367),(312,842271545871089778),(313,29233222134314316329596799643072931737703702249482),(314,34458186284660716040634391),(315,14765613227),(317,396343156628635660),(320,105565599457344),(322,124808731189362),(323,819754100241612915),(326,16712114290),(327,12322875452333645955142),(329,958573),(330,14295916658),(331,71938170605019244428312715),(332,1342104577746755594),(333,842270991215616031),(334,963886882650996851),(336,8412557571358463312011),(339,102816284008587),(343,14161174642),(345,16711524466),(347,67103500501862538332569746),(348,124257364779122),(349,824254950418882710),(351,102816619585650),(352,102816350888050),(353,100617327632498),(354,9150296712868308394014),(355,837743755846893657),(356,684626314170916880),(357,118211057238130),(358,1540297598853333062),(360,102264782872600),(361,14966726829),(362,11142698198513597366310),(366,2398328961401300049958),(367,1103499570611110003),(368,15436898419),(370,1117027412326383731),(375,31435871731103500308176927),(377,1040455773703315625),(379,6899870498174692049030),(387,1017928977057505394),(392,124257096065138),(393,1017935575871864946),(394,1121511768218574962),(395,71937986173611153112129687),(396,127558852591730),(398,129757875880050),(399,102816082485383),(400,118761685827698),(401,34759827313132582266462237),(403,8523233532200489115763),(404,103669853657478479611355161),(406,15237537589268316872726),(407,1121521666105204850),(409,8191345278307035332723),(410,1121515066753458290),(412,999920074092601458),(413,8338896697503398379634),(414,6863013045421294633075),(415,1288061931101593614),(416,68311208710241123220471862),(417,463918594066341905),(419,1540297599927115798),(420,9150449853955188408377),(421,102814673166450),(423,134702725243055),(424,6899915549564329934963),(425,14430150810),(426,122059883798542),(430,16644415603),(432,1026926829926441120),(433,136904365719666),(435,134155586953330),(436,74961924229805188339589286),(437,9187505488181733982322),(441,1914070528260694047),(442,616563056527160169971571941511),(443,1121499123834757255),(447,1022573837773095336522956595222),(450,842274297670066290),(454,4206321567951747563554),(455,102816619511922),(457,842274297670320242),(459,14966808749),(460,16712040562),(461,1098993770350174322),(463,136904768422002),(464,124259780747437),(465,1121511768487010418),(468,130304208887976),(469,136904365981810),(470,120959836577951),(474,8338874179505261527154),(475,118208976740466),(478,74961924229805188339589289),(479,1121526064889790578),(481,102816619536498),(482,1026938922876452978),(486,2398342467800860409870),(491,129755929460851),(492,16711909490),(498,136903694680178),(503,247606446115881701997610811420),(504,127005875413106),(506,69521130699044238039449622),(507,136904701296754),(510,127007150391410),(511,842273197957398643),(514,74962440720620453369135219),(515,134155922456690),(521,106114483216529),(522,1121499123834839191),(523,127558852329586),(524,1116998822540869784),(526,136904768397465),(532,9187518983037966016681),(533,6863017558368448749683),(534,69520134534379144305754226),(537,8560117999400060117022),(539,102265185525790),(540,128108541304966),(541,1585403423713050726),(543,127003996086386),(544,120960708993171),(546,1026919682631098536),(547,130870020295329207393058863),(548,59378594349070),(550,74962182506741865597026439),(551,7932924206644854841459),(556,1040449724912582770),(560,181424519471114),(563,999887088878010507),(565,64683139704580399499280409),(566,1117010367815245913),(567,102816619257970),(568,69823878770938177635582066),(569,544998783743361111),(570,122059884806158),(571,65289410679054060817121415),(572,128108541313191),(573,125359158403281),(574,824258249356419210),(575,1042382087290659613793833115686),(576,6899870498173819601010),(577,14899970251),(578,8486470650642897944723),(584,1121512317907263602),(585,122059348205725),(587,1121522762932101234),(588,4464630027627306311705),(589,1860035030454779974),(590,842273747041992818),(591,1522279351851835410),(593,6863013051470286495859),(594,1103481976277581939),(595,102816619380850),(597,1017931725836279922),(598,8191318250108308570227),(599,9187505468389987778674),(600,14765432946),(605,999917878961684594),(606,68312241727926844483846258),(607,87421711753366),(610,102816149790862),(611,130568453148416927244681254),(612,9187577548526832779416),(614,475423984420481293670821388302),(615,1121529912375025817),(619,1540340479806595097),(621,9150657044280012824711),(626,1771099123350428139534),(627,126458267099283),(628,8523224525001234464906),(629,102816418201768),(631,8523413698177427456135),(633,12550668447),(641,40684010782734),(644,115462278439071),(648,124258371461295),(649,1121521666105204940),(650,5906186310),(653,1121523864993988761),(678,13872496536164938293303),(681,333304858486759446),(692,1098999261263568943),(695,1004405533321871528),(698,1040455770481967273),(700,1612345298024849446),(701,8486344547653704138899),(708,1035949972367917177),(709,8191322748760469225625),(710,589329282578656984473988858024),(711,9150296685931816943646),(712,4464634542775027302448),(713,120954399948856),(714,4317051569790614134802),(716,842273747645841542),(722,93696068076206599713513494),(724,963872582959571002),(725,14898421775),(729,8597218688323166732438),(730,9150657044280012767398),(741,1071980969685581992),(742,8412584594056007590023),(748,4021809089018348453932),(760,1035914782559297551),(763,1288077325875011598),(764,1433759),(767,50579615465494),(779,1589801458478759958),(783,1121523313292009641),(786,15168037003),(788,11677196303),(791,35738087710751),(795,66495384587235043788128278),(798,1121530462198112440),(812,14351864145614343323654),(813,544999332760969272),(814,14647012050793696149510),(815,14315123789751604543522),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(821,57178967179312),(822,3514655),(824,1121515066954801321),(826,9150449851754554531870),(827,102816619552915),(830,3547409),(831,14647165183078376472610),(833,87421510402190),(834,1071952929722081295),(835,3514649),(836,3547417),(837,163425615864559321056148537350),(838,1071983720075436198),(839,1071953479478657070),(842,1035907085977919535),(848,3547423),(850,26576044090),(851,26844479546),(852,27381350458),(858,1532043),(866,3481903),(868,136349643120727),(869,968374535870169230),(870,963869287847886934),(871,9150404801458388541468),(875,12323424959116941123598),(878,3547447),(879,48382874157103),(880,614087778550032180345963929630),(881,842273747646120104),(884,13872496542762075086873),(886,80273610948675),(892,3547457),(893,3252579),(895,14647165200672710262850),(896,3285347),(898,15052993570294320398402),(904,9150422813657874776121),(905,47833453682713),(907,3481935),(908,3514703),(910,711649014735487006),(913,3514711),(915,8117112376369988698159),(917,1441218405574606903),(918,869290946961055897),(919,1035908187906162790),(921,71939572589096243238903976),(924,6980075568),(927,120959836307539),(928,1116972981198831736),(930,100617193595030),(932,1540287703315832914),(938,102816082608270),(939,86871284777103),(940,414363603391717398),(941,1026919683100868776),(945,66527366225945),(946,1441187618846343197),(949,238054401105946),(954,1035943925054292115),(956,842274297670353043),(958,564568062428492469396113186831),(959,9150620994037550153784),(961,21542830128),(963,711647910324215838),(964,13023667059206975119382),(966,40684010815502),(967,333304857412976654),(979,1004398935513636999),(983,86443952171191957568323601),(986,684627416971264024),(987,87971601793166),(993,810742502202212376),(1000,66527366144025),(1011,120960373178443),(1012,127004197142558),(1023,7248609372),(1024,999917878962176135),(1026,4503145590547870250863577975439414),(1028,837749804301860922),(1030,864771402066083904),(1032,122059884830874),(1033,544992184458592270),(1034,864778550032515136),(1036,136354273886236),(1044,1121523865061089449),(1049,75264192524140601371189414),(1050,96768768483467),(1064,9150548929847785488473),(1088,1035926881885814886),(1097,8191142586633432547473),(1099,837756396002205711),(1101,1360112928807968785),(1102,3383655),(1104,3383583),(1107,3247018808625449869326),(1108,1117019161626460249),(1109,1035911485299957849),(1111,102816283811987),(1112,292764765259087886),(1113,2398328957551734112270),(1114,15975722638825163579417),(1115,3449209),(1116,544999332760977464),(1117,126456320385126),(1118,1117012018828288152),(1119,2629720),(1121,1026940026482163865),(1122,3383599),(1124,66527433523256),(1125,66528238829624),(1126,1693419988130259032),(1127,111611772813446),(1129,7084297404314104045593),(1131,102816283877533),(1132,1116994972370542650),(1134,1116976274834137143),(1135,136351925076083),(1137,1121496924475957398),(1140,11142297321521979711530),(1142,12550750235),(1144,175926222979119),(1145,1292558934397468686),(1146,770202401591640094),(1147,68916963040788673358667911),(1148,1657518185039470640),(1151,11437526296992653131814),(1153,999917328803635350),(1155,1116971880478531599),(1156,8191264180520071389206),(1159,127004196691998),(1161,68915671624575129729958038),(1165,968361891486441614),(1166,963850593868234838),(1167,3514721),(1168,50581897412655),(1170,333292763858944014),(1171,3449143),(1177,414379548592275504),(1179,229),(1181,100616656593031),(1182,3383607),(1184,2398346976349900914710),(1186,1544765462205054998),(1187,2066283060076048801814),(1189,3449175),(1190,2810143),(1191,1292581477405999126),(1192,3383639),(1193,8523395679382683443335),(1196,1292563332980850710),(1198,819735405792378934),(1199,3547439),(1200,23018946630),(1201,106114684493969),(1205,15302631624),(1206,1117010367546597430),(1207,2809944),(1209,14315123807345938333762),(1211,87971601784979),(1217,999901932284985486),(1219,824241204979908742),(1224,118208238706835),(1225,9150301218122102784120),(1226,3383631),(1227,968370137823649937),(1228,828762948831117480),(1229,125358554308808),(1232,1044962120432017583),(1233,1040432130981970062),(1234,8486340029205837258813),(1236,1612355193964904486),(1237,2398328957551734079502),(1239,116560246309013),(1240,105562780344367),(1242,1771099121151404851214),(1243,8486340030308973068315),(1245,842274297670213779),(1246,3481969),(1247,47831910178841),(1248,1116994424628682904),(1252,968361341596418201),(1254,102816753819802),(1255,57180510609425),(1256,7121280982050149761170),(1258,1693488165703065656),(1261,2398346971951317467150),(1263,999886538785611791),(1264,13208332681418425950255),(1265,55012581810496695578968118),(1267,1288077325875142687),(1268,22482460759),(1274,1026942774925672648),(1275,999917328333758611),(1277,12550774938),(1278,14765433011),(1279,130857051988138),(1281,1950094376739209245),(1285,102816283967647),(1287,1693488158186602552),(1288,1116998270905163831),(1290,3449191),(1291,68916963067816319242567830),(1292,13872496542762007986201),(1294,1734183115005848895502),(1295,136904634466517),(1296,122059885076619),(1297,122060555935883),(1298,8486326530506415587462),(1299,6308998163283954548750),(1303,1802413),(1309,14899847322),(1311,193520221216793),(1312,136905573990569),(1313,999917328870744214),(1318,6174621766),(1319,122059885224090),(1320,1288077324264357913),(1324,2066283061724846407694),(1325,130857051963501),(1326,12550815903),(1327,57180510756911),(1329,183625354764362),(1331,48384350666774),(1334,2351192),(1335,48380592209934),(1337,1288061931101593622),(1338,66527366152217),(1340,15973761229),(1341,8191142586083274047633),(1342,515044717463179285298995609736),(1343,12550815901),(1344,6604186610205802545166),(1345,463918592455524369),(1346,3247018808625449877526),(1349,48380592209942),(1351,3247018808627060531226),(1352,1998957),(1355,396364598044999705),(1356,1117010367815032890),(1358,69521130545932846966063134),(1359,5839069206),(1362,869290946692645017),(1363,1288077325875011610),(1364,1612355193965133894),(1367,12550594707),(1370,9150427334307650797722),(1371,8375664084311025746090),(1372,121509659500714),(1373,968380033428299918),(1375,6174621710),(1376,824246153117778006),(1379,8781668103664690380938),(1380,1892567),(1381,66528238960728),(1382,175934276116540),(1384,5906153486),(1385,842269348726972551),(1388,11437373169657520209951),(1389,22415990798),(1391,4464580488581832212536),(1392,1441187618577834009),(1396,47833453879321),(1400,100948995664980432971677762),(1402,1292654047455281208),(1407,136353804386393),(1411,71939498793112199188775054),(1412,1121526064889823432),(1413,9187505471138766872729),(1417,1116998272919207993),(1418,16309387445),(1419,999917878961627271),(1420,8412683683694915084441),(1425,968372336846889098),(1427,123624987795925331175727122),(1428,911160442720562915138123399234),(1429,1121530462130856089),(1430,1949911),(1431,544992185666773039),(1433,58034047809302028981575737),(1435,4827785482278861670450123669446678),(1436,12550619275),(1439,1892574),(1440,414361405442220057),(1441,122060556165259),(1442,1121521666105114777),(1450,28790308934),(1452,136904768413877),(1453,16711909557),(1456,8191196629278802469009),(1457,69521425950599285541626006),(1458,1999021),(1460,23690313776),(1462,15089887047994768236578),(1463,106115221397649),(1465,1071983718196101225),(1466,869297543158374545),(1470,194068164837424),(1473,7248609368),(1474,23623311447),(1476,1121523315305160857),(1477,122607760752670),(1478,6980042800),(1479,8191178615430451511443),(1483,1818670),(1485,12953518129),(1486,7248478256),(1487,183632065781847),(1489,1116992773347090489),(1491,102816284008602),(1493,1121523314097250473),(1495,13208332681419566800943),(1496,8781672607813335302286),(1497,1441187618846318617),(1498,999914579554689183),(1499,819754099772031030),(1500,12550750365),(1503,12550791322),(1505,87421443268750),(1506,122060556288147),(1509,5906186254),(1510,106114214731921),(1511,106115020095641),(1517,1040428282691272873),(1518,12550750355),(1523,48381665992726),(1525,1071980969685639307),(1526,4827785482278861670450123736801302),(1528,8523422700980447428758),(1531,468400752680026126),(1533,98416425255046),(1536,8486502191235264069766),(1537,7084198299829709168678),(1540,8782530966338704686193726175043598),(1541,1040432681274695830),(1542,8781438389294415822982),(1543,8006751720834031911056),(1544,71939609680754869359984774),(1545,1441187618846277661),(1546,842273745968119942),(1548,2066283060076048801817),(1549,1589895470011703334),(1551,837748699420827695),(1553,11031603344631304355874),(1555,1049460773398061206),(1557,564568062428483459448483168406),(1559,13557293213),(1560,106115020071065),(1561,67102135213099909569921110),(1562,122606015725596),(1564,14899912858),(1565,999886538786652175),(1566,16376389843),(1567,86871082655759),(1568,183625354764302),(1569,238046347968526),(1571,569517102317950776764696772622),(1572,864777994169081871),(1573,1026919682631073959),(1577,837768498281513018),(1578,8191142586633432539271),(1579,71939498793112749145948328),(1582,810742502202261534),(1585,864790096045736000),(1586,824256600088977543),(1587,7084337941660231131200),(1590,7084391984856363483200),(1591,122059348205715),(1592,8781690634858845749382),(1594,1035945574924869696),(1596,1071958427885191337),(1597,999886538719502471),(1598,74961592138866218084008086),(1599,8781474434036232544391),(1603,1071952930192801934),(1604,130857051840685),(1605,15168037037),(1608,15503966383),(1610,788217355763310608),(1611,1292580927314640918),(1612,9187505475537685807239),(1613,7932924197847889485967),(1614,968383331963191431),(1618,102814673133707),(1620,1035927975692394550),(1624,1071983720276967638),(1625,1071959528067948713),(1627,549710667370013839713662861458),(1630,1121515067961442473),(1634,1657391190574424112),(1637,396364601467945030),(1638,24697864240),(1642,16712040629),(1644,3800421122591540240398),(1647,157232243326993),(1651,1441278886633021500),(1652,1818799),(1657,1044952773643403353),(1660,842269347921715334),(1665,121508249124892),(1668,119311374590104),(1669,837756402579759239),(1673,1949855),(1675,101167351849095),(1681,963857191877664907),(1682,106115221414045),(1687,6715326496793754263686),(1688,129757338886322),(1691,124806650757288),(1695,1693419988130259000),(1696,12550799535),(1701,68915671629080378624761991),(1703,7084369463005371957271),(1709,819741997224288271),(1710,1040432681274720431),(1711,69823878640316744065187990),(1712,10589421956753596620825),(1713,75264635318068610969821394),(1714,968375087236694151),(1717,1121521114201645228),(1719,9187577545776241746090),(1721,837768498281513075),(1722,9187482952041386860713),(1727,7896044219949998620695),(1729,12618117929806504124441),(1730,9150620988537844391975),(1731,50580689248278),(1732,1504242962169978911),(1733,1000285777286411091199117246489),(1734,11437373169657520111647),(1735,202317387800593),(1736,157233317142550),(1739,1288077325338140697),(1740,175926223011887),(1745,216198623187427350),(1749,136903694655641),(1750,864792845160399020),(1753,12550791325),(1758,8781690634858845749391),(1763,23623311433),(1764,1040432681274515591),(1765,6863017558368784269427),(1775,1396207697397170198),(1780,117570471175457090184601610),(1783,50579615465489),(1786,1860019085119840278),(1789,134155385397418),(1792,14765465781),(1797,136351992602781),(1798,1360122824748253222),(1799,16644530333),(1800,3375192),(1801,19261235287),(1804,202317387800623),(1815,15052993575241854238749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568235 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44205fc5ef017d 0x2c5400141118bde 0x133e26780028987 0xa0b6c16d0005) (w 0x17bc0e640038096 0x73615a88e88097 0x148c2718457007d 0x8741ef445798fa)) (q (w 0x134e0d58bbe89a3 0x138e0d284a917e1 0x1c05982ab03d9 0x25640ef40b38bc6) (w 0x21142a5851283db 0x2484020800489db 0x1ce2283c83d1626 0x67c2d083811736))) (q (q (w 0x14642838b3f108e 0x155437c88b712d6 0x15042af873d0e6a 0x13b4422884b09f2) (w 0x193c1a782e4833f 0x39c28944ed833e 0x144a276c84509da 0x1642283c84502a6)) (q (w 0x17541af840105da 0x193c328860f05ca 0x20f2172c84b09f2 0x2b2442382e5165e) (w 0x13b400285071096 0x67e11d84f9033e 0xb960cf80210475 0x1762276c4f90ac5)))) (q (q (q (w 0x17b42f583ed0b4e 0x108c717450787f2 0xe54048866715a2 0x178c02082a905ce) (w 0xbe417f82fd000a 0x210c425850705da 0x6427c883f1006 0xbf6010883d0a86)) (q (w 0x2f6c0488c41108d 0x142f182a905ce 0x2edc66682ed05f2 0x20f417e8b5b145e) (w 0x19144de883b0042 0x1cc439b86f9132a 0x67c00c84ed0e7a 0x44217ec7d30a82))) (q (q (w 0x7c40488abf08ba 0x8ec0d381ab04da 0x9ea088c19f05fa 0xc046f78933036e) (w 0x69e27c879f019a 0x211c0d7801b043d 0x16841ed8bbf17ba 0x157c39b89bd0bda)) (q (w 0x350200dc2a909f2 0x214002801b05da 0x200c4218b451096 0x8ec0d38845107e) (w 0x1f4c17e82e5107a 0x118c2a583328037 0x2cfc65441a78836 0x75400d805509be))))) (q (q (q (q (w 0x69c2af873112a2 0x13e40cf801905fa 0x125422e8bb4834f 0x2cfc423822f14c6) (w 0x8ec0d387eb0222 0x157c3988951132a 0x13e40cf801905fa 0x69e0c18bbe8223)) (q (w 0x39c00d87b914a2 0x1a840cf80190476 0xbf427c855f0e7a 0x1ee200dc1111716) (w 0x6c00280131b2e 0x1cf435081111716 0x67c00c84f90abe 0x8441e401b85fa))) (q (q (w 0x67e2808a6c8223 0x31720dbc1830e7d 0x23dc107426d954a 0x249422e8c2f095a) (w 0x218c1ef82911476 0x7dc2ab81ab03d6 0x26c401b80330122 0xde0568c671056)) (q (w 0xdc4068c6d1949 0x159c3078366806f 0x10844238aa9119a 0x7de422832108e2) (w 0x168446682931705 0x152c0fb8103108e 0x1cc444e88450a92 0x15042af8735116e)))) (q (q (q (w 0x12dc3a441f79096 0xf12072c95101ca 0xcec03e80ff01f2 0x155424181b484f7) (w 0x414510895c8527 0x78c2aa8a4f0a26 0x211413d807d0582 0x1cf43b58a1685cb)) (q (w 0x41427c855f0a96 0x6bc0d583410fd6 0x211413d81e30aaa 0x13e40fb42fd8a82) (w 0xb96172810503ef 0xb944ae83b70979 0x211413d807d0582 0xb040c182fc8583))) (q (q (w 0x108428a42938526 0x11740f1855509ee 0xb0608284f9036a 0x1cc4172c4ed0209) (w 0x5243f581d91142 0x14e40c182c1022e 0x266a160c55503c6 0x12ec127844b0996)) (q (w 0x257407b80fd09ee 0x6d429c80750582 0x1d60f18555108a 0x7da160c84512d6) (w 0x7de03a82c10a2e 0x1f4a160ca731a05 0x9ac41d87eb0eb2 0x3dc4ae8a210352)))))) (q (q (q (q (q (w 0x45c08280750a82 0x78c2aa81f70976 0x1a7438b848684d7 0x1204160883a85fb) (w 0x1d417e8d91104e 0x117419081170842 0xa4c11081430fd6 0x12ec13582cb08ca)) (q (w 0x1d60fb81050aaa 0x9d40fbc0a512d9 0x1d400c883f1006 0x1cc44b6849a84d7) (w 0x11a424f856100ee 0x1c3c38f84610822 0x121c2458b2700b6 0x1d400c883f1006))) (q (q (w 0x7dc2b1405b84c2 0x211c02d89950e62 0x64092807504d6 0x14ac329405b80ea) (w 0x1754307831d080e 0xfdc4258b831596 0x211c18c859f09b2 0x108403a8019084e)) (q (w 0xd341f7405b80b6 0x366452f82bd04f2 0x1cf437c8e1911e2 0x7de2b18737137a) (w 0x29fc32784410949 0x209c0fb883d0042 0x8ec322854f1b66 0x6cc401884309f2)))) (q (q (q (w 0x19540b2401b8036 0xebc0b2c25b18ae 0xaac60641b38caa 0x9ae2bb8cb083ef) (w 0x59213cc1d3005d 0x16320b2c65504d6 0x9ac1d883a71ad6 0x22e045800484d7)) (q (w 0xa4e0d281a91011 0x260a155c2b50531 0x25bc26e42bd8aae 0x1e603c87ee8583) (w 0x107a17ec1e31021 0x24dc4614319926e 0xc8649b88f6863b 0x2a008c9370021))) (q (q (w 0x24dc584400b926e 0xcee49b85128667 0x11ea197c937065d 0x24dc5a24395926e) (w 0x55e49b815687df 0x1d6a208c9371631 0x24dc4fa441b926e 0x108e49b8c98883f)) (q (w 0x285a225c9371a95 0x24dc6af4471926e 0xefe49b83be88f7 0x244a1e2c9370789) (w 0x24dc2224483926e 0xa8649b82a0888b 0x2c2a24dc9370ef9 0x24dc615449f926e))))) (q (q (q (q (w 0x12f649b8b06894b 0x173226cc9371895 0x24dc1ba4507926e 0x5be49b816e86eb) (w 0xdaa257c937095d 0x24dc007436b926e 0x40e49b8102801f 0x6021b0c93706c1)) (q (w 0x24dc0744181926e 0x138e49b84e281d3 0x6ca13dc93704f5 0xc6c1ee41b3926e) (w 0xe9c22581c68a1b 0x4ac0c745138462 0x16fc179451790d6 0x148e05288728a3b))) (q (q (w 0x14de207840913c1 0x1bd4205840906e5 0x121a1b9c2f907f6 0x10241fd86ef132a) (w 0x21cc1c582f90816 0x102c2048d888a8f 0x167c2f6455b932a 0x4ac2a9451b8a36)) (q (w 0xe043df851b10d6 0x102c204837315c2 0x156c3ae86ef05f2 0xdce42e87f1105a) (w 0x257c08789df05b1 0x21bc12085370ea2 0xdcc2ab81ab167e 0x20b442e82f90a8e)))) (q (q (q (w 0xdce5aa874e821f 0x178428dc86f0a6e 0x8229bc40b0812 0x20b429b8547965a) (w 0x98428d410f821e 0xd94205840904f6 0x213c322810f105a 0x1024166451b821e)) (q (w 0x21cc4b0886b081a 0x102c204851b014a 0xdcc554410f821e 0x102c20480a510e6) (w 0x2cb2166c86f081e 0x33a408743738bc6 0x1504526451b8aaa 0x2d5229bc40b0812))) (q (q (w 0x12022adc40b0812 0x2cc05a86ed0346 0x1c544a585170fe2 0x102c3aa8091091a) (w 0x146c166810f06ca 0x156c3a785870472 0x68e4378409081e 0x2b4c18480110dd9)) (q (w 0xb8c5ad8d8f0f4a 0xaa464485370baa 0xb8406586250bc6 0x8e4060885d0346) (w 0x1d9c554858710e6 0x21bc166855b0e9e 0x46087840f0812 0x22c3f889610a2d))))))) (q (q (q (q (q (q (w 0x44167840b0812 0x442f28b2d021e 0x13642da4011821e 0xfdc15c8c890aea) (w 0x22e13085e50552 0x3aa060c463158d 0x63c3df8873022e 0x332c4a5850109fe)) (q (w 0x102c20484870e2a 0x21ac008883f081a 0x3ae008883f057e 0x102466584ff0a45) (w 0x21ac075840d0816 0x43e29b83d881d7 0x1bb41db846507f9 0x21bc4a982610622))) (q (q (w 0x285408788731552 0x102c20484870e2a 0x1554008883f081e 0x288a075c0eb03c6) (w 0x47c2a9410f8aae 0x102441680130f7e 0x57c1fd41a38816 0x9c42e83010186)) (q (w 0x19f437c8011107e 0x102c204848d0e36 0x1efc0fa87a50a2a 0x1b2c4e481eb0122) (w 0x52c2ac840b0812 0x30e0cb8011107e 0x103420584091995 0x12fa0afc0c310d6)))) (q (q (q (w 0x57c28087bf026e 0x30c4358011107e 0x102c20485148187 0x150408784e882bf) (w 0x1cc42c3856110de 0x121c38a8995142a 0x20fc207840b0812 0x8e405289bb0022)) (q (w 0x1efc09b83b306fa 0x57c27f850110e6 0x1e9209bc011107e 0x326c17c84870102) (w 0x134c365882d0122 0x191442781ab066e 0x203c436840b0812 0x20fc075802710ba))) (q (q (w 0x1f6409b886b0022 0x297442740818186 0x20604080eb0c8a 0x1c544a58555031d) (w 0x30e2058409090e 0x213c15483a10949 0x3ac008883f0c8a 0x3ac17080c3022e)) (q (w 0x15540d1886a8187 0x30e06180810fe2 0x189418f86770dd9 0x19144278553105a) (w 0x1fc42058409022e 0xb84008883f0102 0xbe408c413781d6 0x29c6c4871b02bf))))) (q (q (q (q (w 0x102c2048ce9105a 0x9c42e80810fe2 0x4dc0618011107e 0xfec34281dc8187) (w 0x1e3a09bc6f90d42 0xaa43aa809111da 0x1fc4205840904b6 0x191442780c30102)) (q (w 0x30e008883f01d6 0x29c38d811702bd 0x30c4168d890aa6 0x102c20480810fe2) (w 0x4441f802710ba 0x3540d6821a8023 0x722040c2590c4a 0x11b41238347164e))) (q (q (w 0x227438c87230eee 0x109c2c283450e9e 0x322c01185a11ae6 0x29406d84e711be) (w 0x93404088071012 0x1894322823904b2 0x30e008857f05c2 0x11b409f85f31595)) (q (w 0x8c05288df0b42 0xbb422440d586e6 0xb8c2ea845d0122 0xaa406585110eaa) (w 0xb842f180c301aa 0x154432940c38afe 0xddc00540d58996 0xdf418b83de81b7)))) (q (q (q (w 0xbb4459838106f2 0xaa43aa82e30122 0x178c12d82cf005e 0x30e06188ba81d7) (w 0x22e42af85f50c2d 0x63e1c8811d02bf 0x524056c0ad03e1 0x155461d41978356)) (q (w 0x237c00088f08347 0x19143ea8853014a 0x31ec38880110502 0x70404c82810f42) (w 0x12405284d5000a 0x19144c181a30526 0x7062aa809103de 0x72645d87d105a1))) (q (q (w 0xba43d0825d132e 0xd241fd82ed0602 0x113c11d85e30502 0x214c02487d50002) (w 0x29446f84d50c8a 0x7220f7c0110aaa 0x237c0f78c911576 0x1554227823b014a)) (q (w 0xa4c0e085551306 0x155432289830346 0x2f140d841a38122 0x14ac23841b18a76) (w 0x191444b80048383 0x7be0d181c986e6 0x10c40f8c0a70e39 0x101419d833309ea)))))) (q (q (q (q (q (w 0x16e4220801f0c96 0x195c0e080050b8e 0x7bc0d1855519d2 0x12c27541c188c6) (w 0x29f40698209061e 0x12e0478091187e 0xb82069c0a70dc1 0x1d54606851104ba)) (q (w 0x128420f41f58bc6 0xd7402542cd8632 0x10c4022845b0676 0x30fc4818c27011a) (w 0x140d18153059a 0x124c04889f703ea 0x7c42aa81ef0382 0x7044fb81f5000a))) (q (q (w 0x2442aa81a303de 0x86c3aa86288383 0x8320f7c0910e3a 0x1342069c0d3014e) (w 0x143c0c741f18356 0x1fb41688541031f 0x50c09985390476 0x202425480f7028a)) (q (w 0x155432280a511be 0x3e42e383e2828b 0x1c720fac1ad13ee 0x1405381f503e2) (w 0x15540a28b2d0bc6 0x14341b841458382 0x1b7405387f90482 0x14ec2a085610e7a)))) (q (q (q (w 0x356c08b83df0b8e 0x5340a4831f000a 0x15542f081c1028a 0x12c1ca8cb683e3) (w 0x16ec32881f58a5a 0x5240a680090546 0xc7c002813d005a 0x15540a981c1028a)) (q (w 0x7d2106c1f10342 0x190406941f58342 0x33c22984511b5a 0x2440258209091e) (w 0x2fc624808f187e 0x684106817f03ea 0x15542f0815303e2 0x4f4016814d0012))) (q (q (w 0x5140a4831f000a 0x27f4143402d8382 0xb60168b2c8097 0x41c332832502cd) (w 0x38bc0c740bf8022 0xc6421e80bf0022 0x1f541a98a3b013a 0x342c11d87ed05a2)) (q (w 0x237c40388530092 0x52409e802d014a 0x7040a28015029a 0x57a00ac5550c8a) (w 0x150411d839111b2 0x43c365811705a2 0x7240d481a30272 0x24432280a511be))))) (q (q (q (q (w 0x5600a86b5002a 0x85a016c22b0e65 0x17dc1b88d8d00ae 0x4435086dd154e) (w 0x2fe32a8cb280af 0x33e08b837d00a9 0xec412a88330b35 0x1582069c5af0caa)) (q (w 0x2754124410796fa 0xc6c11c8261082e 0x249c45b836d06de 0x12ec53c8102821f) (w 0x40e2f082610aaa 0x1c412f807702ad 0x984003843508b2 0x1f444e78826827b))) (q (q (w 0x24220a2c5a10a1e 0x144c06d4157822e 0x57e04d840681b7 0x5fe32a82d30059) (w 0x84c10c85791035 0x25464580428343 0x16d410d82af0496 0x195413084db0c4a)) (q (w 0x26dc27f8a6e8087 0x2e1403441a3911a 0x1c6c4ca86a10e62 0x68e62081a28383) (w 0x109c0c482751509 0x1e843cc879509fe 0x68c04b80df0f52 0x155401181c10022)))) (q (q (q (w 0x13fc1c640df8aae 0x37c3fc87fd0fca 0x442ab85550046 0x9841de804281bf) (w 0x10e009855501be 0x4c21584a30365 0x25c0b941b3845a 0xba0d1c4370346)) (q (w 0x108411d89a102f2 0x5cc04b848b0bee 0x1cf439b86a1137a 0x10dc23682cf0ac6) (w 0x10dc0e080230346 0x4c2ab85550046 0x30d2021c0a50086 0xcfc6bf41798f5e))) (q (q (w 0x37a04bc09719be 0x25c3f68645121e 0x8c39e86a102f2 0x155402180a50aae) (w 0x15540528aff0ac6 0x62454b40978086 0x1e4c3d087970f2a 0x155c02180970592)) (q (w 0x362a04bc5550046 0x9cc1f380a30cc6 0x7740c5818d1766 0x2a2c4df802f19ce) (w 0x1f543e687d3023e 0x15540118c350fba 0x1cf434486a10df2 0x71a017c0110ac6)))))))) (q (q (q (q (q (q (q (w 0x37e1d888290506 0xd0403e83111239 0x69c553407d84e2 0x177429783d682f3) (w 0x144c0058a2f0546 0xb3c512418b86ee 0x70607b81408347 0x96c1828757190d)) (q (w 0x19720b2c65502ca 0x4433141c98022 0x7d60088b2883e3 0x25ca106c0110dfd) (w 0x4438242178022 0x92600886588433 0x37a2125c01115e1 0x442ec42558022))) (q (q (w 0xb260088e2e8507 0x3022166c0110d15 0x4401242d38022 0x9ce0088272804b) (w 0x9d2042c0110109 0x4400042758022 0x18e00880628003 0x3920adc01102b5)) (q (w 0x155425d40118022 0xba601389d081cb 0x72a016c5e30059 0x140404341cb8aaa) (w 0xc162f284da810f 0x2a9a14bc5e3052d 0x17b218bc12b192e 0xbb44de842116e6)))) (q (q (q (w 0x158c03f87370e26 0x78c29c407f8caa 0xcce0958a82864b 0xcfe1c585a50c65) (w 0x18a18fc31f1815 0x58c06e84df003a 0x1b6c343866d0e46 0x197a00ec11d15b2)) (q (w 0x155c53d40638492 0x58e13083b481bb 0x229a1a0cd370b95 0x138a1bbc4270a02) (w 0x14c605438d8286 0x187c1d8842880a7 0xede06f8670872b 0xef61af8357049d))) (q (q (w 0x13da1f1c42f0631 0x11a1f3c42103c6 0x2e4283800b1a4a 0x15542c5891b00da) (w 0x10165528d7280db 0x10262aa8a430631 0x282a099c1330281 0xa242cd41419646)) (q (w 0x7d42b0427d84fa 0xa261c08a0e83eb 0x102e254814309e1 0xf5a206c0210149) (w 0x192429380a50546 0x28bc2aa8aff051a 0x34c424d8a80881f 0xe0413f832301da))))) (q (q (q (q (w 0x1542d8811b19e6 0x155c096854f0f62 0x1f0414686230c92 0x155457f83b70f72) (w 0x32f418c40ed89f2 0x1f9a08dc0e7017e 0x140c0bb828701fa 0x46c00280a70536)) (q (w 0x15405280210f7a 0xedc07685570f62 0x1884311840f0f86 0x155457f84f9051a) (w 0xb8452d87fe81db 0x1954293812d0b5a 0x193c2a0863b0b3e 0x13e42aa8aff01da))) (q (q (w 0x15540528afe81fb 0xe9c1d4838e84ff 0x273429683a28647 0x34432683230006) (w 0x193c07e827f0007 0x3b427c863f1482 0x18fa076c55515fe 0xe8c1228533139a)) (q (w 0x1554101801881fb 0x9fe0d782a08407 0x24740c5c18b13f5 0x1b342b7833704fe) (w 0x6401180df0406 0x155457f80ed0a02 0x62c10f420389f2 0xa0c5c56f066e)))) (q (q (q (w 0x37c1ec83e5051a 0x14042aa80190046 0x155427c8aff01da 0x2eac00240df8406) (w 0xaa41a78d6e81db 0x87e6c880048407 0x157c39e8bbf0d42 0x12150c5410a52)) (q (w 0x36440ec81a7834e 0x1fcc01182a115ea 0xc8e1ce85570aaa 0x2ad4326851d07bd) (w 0x14a445c89cd0c1e 0x23c21c7c39d0a82 0x1470787db0002 0xe3c7008483017e))) (q (q (w 0x45c43a802308f6 0x9c42f839d0646 0xd740b8855510fa 0x155443e885f073a) (w 0x69c5284323804e 0xea653683a79b2e 0x155c06f87fd10b6 0x17cc46543b78c8a)) (q (w 0xcb4398440f8c6e 0x103a196ca3f0cb6 0xe7406f832d0a82 0xede13c83b7065b) (w 0x22341d38427129d 0x191419687fd10b6 0x1c4a207c0df0aae 0xedc20787ef18ea)))))) (q (q (q (q (q (w 0xede01385570aaa 0xf1c05f87270009 0x37c23d838f1c02 0x9c3f782c50ffa) (w 0x1fe2162c35d0aae 0x35fc3fe82c508e6 0x19141db8117023e 0x155c06f85550646)) (q (w 0x252c119836c858b 0x8434d8b13124e 0x1ff442d884b074e 0x8ce32280550032) (w 0x740b3815b14b1 0x214c24c818f0722 0x191411d8437100e 0x841968078803b))) (q (q (w 0x6402a8233003a 0x155c2aa80df058a 0x1a843448272803b 0x2a2c39e818d0df2) (w 0x1554088407983d2 0x177415281c28223 0xfc401d81cb09b2 0x9f20adc0070aaa)) (q (w 0x9d4533418d8842 0x183c24a839a831f 0x1ca43c08d831432 0x70e1ce82bf116a) (w 0x72e5f383050009 0x9840ad83110e82 0x1c4a0f4c5570ffa 0x9ce4468233884e)))) (q (q (q (w 0x155c3fe811f03d2 0x7406f855510fa 0x984277807c83d3 0x8c23782bf06ca) (w 0xe7400e81710aaa 0x7a42aa802710be 0xf3c0dd805e80fb 0x12d43508a5103ba)) (q (w 0x18cc23588b90f02 0x5c24a84070c1e 0x9e43f4811f073a 0x1e200bc0df0aaa) (w 0x29d442b887f1036 0x155c00b811f073a 0x37c00e81e900fa 0x17c3b187f880bf))) (q (q (w 0x155c0f4807d002e 0x47c1fa405f803a 0x37c2aa805f0fde 0x7a403e8017004e) (w 0x1fe200bc01d0aae 0xe740e187e914ea 0x36cc002405f8aae 0x5c02f81d302da)) (q (w 0x7a42ab8027003a 0xf4c4a2401780fa 0x1a6c2108aa701de 0x1954130810f166e) (w 0x2fb202fc3910242 0x1e203ec65504c2 0x15400c80df1746 0x210c40185550aae))))) (q (q (q (q (w 0x1e600b8b8b1076 0x7740178b6f0199 0x1cf454586a10312 0xbe5c5883b0ac6) (w 0xbcc033835f176d 0x211c130802f1382 0x7403c883d0466 0x642ab80551716)) (q (w 0xbe06f80170aaa 0x19e3f4807b14cd 0x8e436e8df506e1 0x158c03f873d0e62) (w 0x1ff413985570ffa 0x135a03cc55710b6 0xe4402f807d0652 0xca41a3885680bf))) (q (q (w 0x1f43c4856280fb 0x155c033839100be 0x15400c80df00f2 0x5c00e85550aae) (w 0x35841d3402f805e 0x15400c80df0542 0x2e2c42585550aae 0x17e00b802f0222)) (q (w 0xea2033c1810989 0x5c2aa801901be 0xca40774079805e 0x1e43fe87e900f6) (w 0x15542ab8019003a 0x17c01783c9002e 0x760bc821e802f 0x6e46ae831f17f5)))) (q (q (q (w 0x37c2aa847b1a46 0x1f12017c2d10f62 0x1f2406f805f88e6 0x1e600b85550f82) (w 0x96c1548ab706d1 0x1203ec35d0aaa 0xe0403fc07d0dbe 0xb441ae8079005e)) (q (w 0x1372017c01701be 0x22dc493894b067e 0xb4400e869b00f3 0x3bc01787b881df) (w 0x1f242aa87c101be 0x1ed2017c0170f62 0x9840ad83110396 0x1f0406f810d0f8a))) (q (q (w 0x5c3d880170aaa 0x1cd42b140ef805e 0x4343e2810f0223 0xbc07787b91626) (w 0x15543e087c901be 0x2faa017c0170f7a 0xcdc1708599119e 0xdec23d844b0dc6)) (q (w 0x15408b8655019e 0x37c03f40ef8aaa 0xe042aa80550f7a 0xbc168835d01de) (w 0x1f0406f805f002e 0x17e2aa80170f92 0x1fe0ad825f1665 0xb0c03f82750f89))))))) (q (q (q (q (q (q (w 0x37c1c080cf06f6 0x5c3e487c10f66 0x15540178055022e 0x11343da407f80be) (w 0x1954130815b0622 0x4446540cf802e 0x33c3e285630e62 0x1ecc06f805f00fe)) (q (w 0x45c00b87c10f92 0x155c2aa802f00aa 0x37d46ef8368805f 0x1cf439880050dba) (w 0xb44130856317ce 0x1ec402a810d0f8a 0x1ee43e080df0aae 0xbc01087bb004e))) (q (q (w 0x2a2a00bc0170aaa 0x8c06f8be7034e 0x28423d402f8aaa 0x62a02fc0230032) (w 0xe5402f827f0462 0x15540118019002e 0x322405080ee80bf 0xbc08b805f05c2)) (q (w 0x640ea80170caa 0x5a017c5550046 0x22bc0b4405f814a 0x36c13586e308f6) (w 0x9fc1ca85550caa 0x67c1d3407f872a 0x14a44e684c88143 0x5c2aa8b5b0c46)))) (q (q (q (w 0xbc050805e819f 0x31429984a6805f 0x6401182bf002e 0x3a017c02f0aaa) (w 0x2d64684852508aa 0x15542578335062a 0x273431e400f802e 0xe8c26085330a42)) (q (w 0x5c2aa824501fa 0xbc05080a481fb 0x9344cc402f802e 0x33c02f40a1838e) (w 0x1b7c21080ec819f 0x34c3f5838915d2 0x37c02f839718ba 0x155c2aa87f3002e))) (q (q (w 0xbc2ab87ef019e 0x1541d880ee80bf 0x2941cb8c5d14ce 0x33c2ab87f300f6) (w 0x17c017801701be 0xc05240cf8aaa 0x155414683d90992 0x13242b44003802e)) (q (w 0x125c6ba83b1000a 0x37c2aa828d001e 0x8ac001400f802e 0x155c3f7800f0007) (w 0x3e02f80cf005e 0x155c5c5807b15d1 0xbc2aa800f0032 0x103400b400f80be))))) (q (q (q (q (w 0xb2007c555001e 0x72016c0270606 0x1fc35087b900aa 0x158c052873d072e) (w 0x15543e0801701be 0xbe00785570f62 0x117405385110009 0x109c052851515a2)) (q (w 0x1ec401787c505c2 0x1f0400b80df0aae 0x29202fc00f0aaa 0x289a03fc01701fa) (w 0x8e43bc8117014e 0xe4c3da88e3000a 0x11bc15f80a101b6 0x5c3e183b1014a))) (q (q (w 0x3c03f85570f62 0x72001c05f0006 0x137c05287290d42 0x109c00187b900aa) (w 0x155c3d8802f0f8a 0x15543e0801701be 0x4c40fb4003801e 0xe044d18dc91816)) (q (w 0x19540ee81370122 0x33e2007c25b0006 0x1f425281831b92 0x643f9801781d6) (w 0x11b41ae82a90aae 0x7600180130aaa 0xc00982a9002d 0x97410d401786ba)))) (q (q (q (w 0x2efc3aa81ad035e 0x11b400e84ff01f6 0x7600180130aaa 0x6401180170fe5) (w 0x314a017c5570aaa 0x45c029833d02ca 0x158c39e86a1001e 0x9e412d80170366)) (q (w 0x155c00180130aaa 0x1e4088400f8c8a 0x5e11d88df0502 0x14e15488ed03b1) (w 0x37ea00bc01714da 0x2245db805f869e 0xaa41ae8e11132a 0x3c00b812b0476))) (q (q (w 0xbc00e80030026 0x1b8c0c68a66801f 0x5bc0c88379022e 0xc32a825b00fa) (w 0xd7432282cf11ea 0x10200bc557086e 0x10dc00b8675117e 0x74017800f0fde)) (q (w 0x3e2ab80030026 0x12f469b84d91b79 0x39c1f78b890406 0x195400780a5072e) (w 0x3e00180130aaa 0x5e54581b70581 0x1554011820b02dd 0xebc629401d8006)))))) (q (q (q (q (q (w 0x62017c0031b96 0xba00ec555003a 0x1d52017cc53049a 0x2040b78c7f016e) (w 0x195423e802f0552 0x1e82017c6250006 0x1e642b883b0666 0x1f62888535177d)) (q (w 0x75401782e100f2 0x322c1708625003a 0x191417080030026 0x2b4c17b401d801e) (w 0x1444040816f0a6a 0x30c31280030742 0xbe17080030026 0x215c42d85a908e5))) (q (q (w 0xb84001801300fa 0x3c00e802f0032 0x310200ec6450aaa 0x29400e402f819a) (w 0x287c08d841a80f3 0x149c5ad83ef174e 0xe8428889ff0a6a 0x195400e80790552)) (q (w 0x3c17080030026 0x742ab8436803b 0x145405f843280f3 0x1fcc03d81990b3e) (w 0x17542ab8ba7153a 0x32c22e85350a4e 0x7403c83a10a22 0xb8400180130aaa)))) (q (q (q (w 0x84c16d400f801e 0xc2c4b1401d842a 0x3c00180438086 0x2c26c8c7080f3) (w 0x101203ec5550caa 0x1e4618872d0402 0x840018013001e 0x193a007c555001e)) (q (w 0x1e6007809b01a2 0xabc1fe83050439 0x9840af86250a62 0x2940018013001e) (w 0x984645807c80ff 0x1fc0018013001e 0x1554130836880fb 0xc0098251001e))) (q (q (w 0x16bc1cf407f80fa 0x3c03e807f0782 0x30f4127407d8006 0x1fe00782350136) (w 0x106c1a085310129 0x20600786551a6e 0xa7c2ee80830b9d 0x4c32a807f0102)) (q (w 0x874171407f8006 0x4c32a8309106a 0x2a0c3d640838006 0x5c27f8089911a) (w 0x1e1c27f858e802f 0x5e00b87fd0ff2 0x1fbc3d18a8310c9 0x25c2a78017802e))))) (q (q (q (q (w 0x45c09888cf0106 0x1fc15d893b049a 0x8c2ab80030026 0x16a03fc07d0aaa) (w 0x42c0e840838256 0x5c29a88cf00d6 0x8c00780030106 0x155c03f807d0aaa)) (q (w 0x13fc2c9406b812e 0xed204ac7fd0cea 0x5c00485310452 0x8c04a808300d6) (w 0x155c03f807d0aaa 0x153c2588a2f0102 0x93a00bc00f012e 0xa5c11082af047a))) (q (q (w 0x3c118809b00f2 0x4a035c0030026 0x1aa04bc00302fe 0x1ae04b808104ce) (w 0x11dc27c8b690abd 0x56417582ed0072 0x130c1ac85d50b7e 0x149409683bd049e)) (q (w 0x1e404d86550a82 0x1ac05780970102 0x1fc00b80030026 0x12c201cc07d001e) (w 0xe404b8081001e 0x26da01cc07d00fe 0x20c0ec8069068e 0x15540118557001e)))) (q (q (q (w 0x1cc44a8873d0d42 0x1fe42d0854c80d3 0x22dc03487fd0fd6 0x155401185570e6a) (w 0x16fc07f853c80d3 0x1ae00782af0b82 0x3c407b84ed018d 0x3c15780030a7a)) (q (w 0x140a03cc5610a82 0x8c041807908ba 0x155c0b680690aaa 0xb9c04a8091001e) (w 0x1504328806b18f2 0x8c32a80690ac2 0xc2441a82250aaa 0xc00980170f4e))) (q (q (w 0xe42ab800f02da 0x66a034c07d00fe 0x894034854f03fe 0xe418487a7106a) (w 0x5e0018013002e 0x147c1f785db077d 0x3c00183e50073 0x5c00183b300d3)) (q (w 0xf041dc808080d7 0x1a6001809700d2 0x5e03e801700d6 0x87418385330939) (w 0x129a035c00f0442 0x31940358079835a 0x4c00782bf054e 0x384c66f406b8006))))))))) (q (q (q (q (q (q (q (q (w 0x19c05789e280fb 0x2bc055827080ff 0x22a033c00f00ce 0x1ac0018013001e) (w 0x2534029408b802e 0x640018013068e 0x2e12029c55500d6 0x27a401740958e62)) (q (w 0x4c154805e805f 0x6b4084405f8006 0x3c154805f00fe 0x211c01780030026) (w 0x1ac2aa80191096 0x1ea2007c08b002e 0x64044807d00a6 0xf6a017c55500d6))) (q (q (w 0xaa402f802f00ce 0x4ac04580030026 0x5c0358019001e 0x247c5c2400f8aaa) (w 0x4c02086f7005f 0x155403580190006 0x3c3f787fd0cea 0x3e00b806b0aae)) (q (w 0x5c045806b00d1 0x10c009400f801e 0x20200bc00f0006 0x30c43968201154a) (w 0x5c00780030026 0xe2aa800f0042 0x2cfa007c5050431 0xbc00040138006)))) (q (q (q (w 0x28c62140018dee 0x158412a82490e7a 0x5e0dd8187030a 0x17fc545850b0591) (w 0x117c285800e805f 0x95404e878d14de 0x2db432f8017005e 0xfec1f683eb05fe)) (q (w 0xc32b400f8e56 0xa5421f8162802f 0xbe00182610626 0x1062b885730bcd) (w 0x772021c0031921 0xf140114053824e 0x19e1098e0c80bf 0x14ea034c00319d1))) (q (q (w 0xc0c181891032 0x2fdc11c833c80d7 0x2409d889705f2 0x7540618589000a) (w 0x215c3b187bb0b42 0xd24007407d8006 0x1f54000807d1076 0x201c42988df0092)) (q (w 0x41a007c0030026 0x1914007407d8602 0x16841f985ec801f 0xa0203fc39d0f8a) (w 0x5342c4400f801e 0x28c28140818006 0x61c0c286a50392 0x204408b845d0faa))))) (q (q (q (q (w 0x60c0f183c50596 0x299a044c003100e 0x22e27f8ad103ae 0x8c42b8097884e) (w 0x4c007885b0112 0x28604083c48113 0x4ec37c8acd06f9 0x4fc53186c90e36)) (q (w 0x14011874104b2 0x18bc1928339092a 0x1174232854f1022 0x60c446806b0fc6) (w 0x1ae00183cf0312 0x25e0ea8097136d 0x11745e581d70581 0x153c408853b092a))) (q (q (w 0x2841638023012e 0x1ac00181830b12 0x1ae044800f0026 0x17e08b812b00bd) (w 0x25e36787d31282 0x1384392871714c5 0x2234425812b084e 0x254404a40a188ba)) (q (w 0x8c05084ff0422 0x204429d8325092a 0xf3c03580970a9e 0x60c044818907a6) (w 0xc007801303aa 0x26f448f81f480d7 0x1bd437b85050a16 0x2262d0872b15be)))) (q (q (q (w 0x1204bc3010cd5 0x35420440a180d2 0x107c15b84630b7a 0x39452181c1025a) (w 0x2be00183548157 0x107c210845d0a29 0x39452184f709f2 0xc42d81e30102)) (q (w 0x8dc38086a6816f 0x76c34d8a15037e 0x2a640928a84817f 0x8c40386a50392) (w 0x109c05f809d0146 0x216c42b80b70046 0xc1e68b96813b 0x2fe00185aa816f))) (q (q (w 0x1ac009809d016e 0x78c057409d801e 0x13e42a08226816f 0x1cc4061c5630ac2) (w 0x107c01e8bb0818f 0x45c52184f71802 0x178c06388a103b2 0x2dc04880a7000a)) (q (w 0xf600181e304f6 0x12cc2b08a9f051d 0x212c2138317151e 0x2740098887111a) (w 0x2284398869d0e2e 0x1cc45c2806b03b2 0x8c04181d91142 0x2740358013007a)))))) (q (q (q (q (q (w 0x31d4045403d801e 0x6243eb82fd0046 0x1ae001884d0306 0x78c0578c490141) (w 0x22e01e800f03aa 0x27627f82751515 0x1ac04e808b0045 0x2194434880b001e)) (q (w 0xb4a007c03d0026 0xfea00ec95f003a 0x14a01ec38705fe 0x1b5c0ee40538146) (w 0x1cc44ca873d0d42 0x1094106406b8006 0x118438b870b0916 0x22e0ee85030d3a))) (q (q (w 0x358a04ec0a5001d 0xc0f1828d065e 0x13d425083e28147 0x1eec0a9831d09e2) (w 0x4ac08e80230c8a 0x6c205bc003022e 0x150c22e821700a2 0x158424485410a8a)) (q (w 0x228438b87311b8e 0x146c888970d3a 0x216c02487d50086 0x75405b864510a6) (w 0x40c01140518006 0x2de02881170256 0x32e16d83d106e1 0x31c418c80070181)))) (q (q (q (w 0x9ec06582390d1a 0x9c2f08261005e 0x98413d4007800a 0x2e14011402f804e) (w 0x1cc4003885b005e 0x1a7445089270d8a 0x146c880a70d36 0x29405b80510086)) (q (w 0xbe013823b000f 0x146013800700b6 0x25b402880430371 0x9c003802f00ea) (w 0xf444794007814a 0xbe05381ed03be 0x31a021c18300bd 0x14605381dd1142))) (q (q (w 0x6f445080951119 0x14401180a70bee 0xf5402183d3014a 0x78c05540438c8a) (w 0x754013805f04f6 0x4ac0118117000e 0x30a028c6450006 0x76445087310c8a)) (q (w 0xbc5c28d8480b7 0x8c0ec88a10e62 0x144052800500b6 0x1a400280270086) (w 0x20c5f3402f800e 0xbc03a802312da 0x1a40028645014a 0x13408a402f804e))))) (q (q (q (q (w 0x128460f8319040a 0x2bc5fb831d0952 0x1684024801502a6 0x1412080a510b6) (w 0x45c003885700d2 0x4743dd812b0046 0xc01780271076 0x225c1f388128087)) (q (w 0x45c09580230086 0x904052885b03aa 0x9c41d8069000a 0xc003802f10ae) (w 0x11a4030808a8087 0x2f9c50e85030972 0x75402188971b0e 0x1a4002824110a6))) (q (q (w 0xbc42b80271076 0xd0c3d04007800e 0x404174402f90ae 0x10da021c3630756) (w 0x104147404d800e 0x13f427d8561084e 0xbc03680228083 0x35cc5528bcd000a)) (q (w 0xd743e882d1179e 0x29432288bb11be 0xc233402f809a 0x16e62a874080a3) (w 0x12b2017c013005d 0xc00681a908ca 0xb6016826c80bf 0x1a60618c1b04f5)))) (q (q (q (w 0x8c03d84ff031d 0x904041c06900db 0x1ec45e7802d000a 0x9c3f287d10b42) (w 0xb600387e90ff2 0xbc01680a50ff9 0x4e420c402d800e 0x93c2a584710136)) (q (w 0x2cb42e182e9036a 0x9c13d81e31322 0x44123408b8006 0x3842ca401189fe) (w 0xe4425b816106da 0x8bc04ac1210dd2 0x6a40ab40ab8f8a 0x11c11288cf00a2))) (q (q (w 0xc4bb83bb1a4a 0x2d941448402808f 0x13fc5e780471102 0x22dc0d080110156) (w 0x1a2436e8951113a 0x158c39e87310e6a 0x22c01184ff004e 0x16a008c02f005a)) (q (w 0x2142023c0030166 0xd0c3d68413179a 0x2f3c4bb8047000a 0x8c213818f15fe) (w 0x4444688230116 0x46017802d004e 0xb602185b70731 0xc01780110cae))))))) (q (q (q (q (q (q (w 0x20a008c003167e 0x1fe401387e50b42 0x8ea017c0070fd2 0x344a021c0270022) (w 0x109c0c7896d005a 0x1fac40180750046 0x2cfc0138847000e 0x4600180110086)) (q (w 0xe4453a8b3f1175 0xc3dd80a511be 0x4402681fb0c8a 0x178c596806c805b) (w 0x1fe40178241000a 0xb400387e50ffa 0x107c0f08a42805f 0x78c59685c30a7e))) (q (q (w 0x63a021c00304f6 0x2544464047884e 0x684023822f0f8a 0x1b744a8889d116e) (w 0x1cf439887350d12 0x1360118aff0ac6 0xbc0fd80270086 0x4c052802d0022)) (q (w 0xbe1b98004805b 0x13da021c00309e9 0xc29f40518006 0x1b600181ea80b7) (w 0xc82041c0031009 0xc51d408b8006 0x2ae0018800812b 0x2e3a05bc0031685)))) (q (q (q (w 0xc61940c18006 0x32e001841e818f 0x3002066c0031871 0xc63d40cf8006) (w 0x34e0018a2081a3 0x2d8a06ac00318dd 0xc2c440df8006 0x1ce001807281c3)) (q (w 0x2c5a073c00316c1 0xc04640eb8006 0x3b60018892811b 0x652077c0030b65) (w 0xc1ba40f18006 0x3ee00184ac81ef 0x11d2024c0030091 0xc22b40fd8006))) (q (q (w 0x406001819681ff 0x2b2081c0030925 0xc20540ad8006 0x41e16782628007) (w 0x2e205ac0b50009 0x2c400240b9859e 0x42616782648163 0x12085c2cf0ee9)) (q (w 0xb3c608410d981a 0x44664a8004821f 0x10b205dc2cf0175 0xb3c2424115859e) (w 0x47e167857a8237 0x12076c0ed0009 0x2cc00240dd81ba 0x48616781448167))))) (q (q (q (q (w 0x211a002c5f90009 0x4845ce82d703ce 0x2645e5845d05f6 0x143c2b1873d12be) (w 0x1e7c05081fb0f72 0x1c3f5801103fa 0x212a003c027005a 0xb40138007014a)) (q (w 0x462d088c8800f 0x89c1f4854f0f95 0x13e427f87f30112 0x1fd43f684370022) (w 0x19d43f787f90ffa 0x3e1b28007001e 0x1a3a016c4211351 0xa02044c23905da))) (q (q (w 0xa4c0764099800e 0xb440b980d103f2 0x43e888f1012e 0x215c2d080490faa) (w 0x191404c838b10a6 0x1bca076c8df001e 0xd2442688f108fe 0x216c2d0800706ca)) (q (w 0x2cb442f41218482 0x2f0c40682c7008e 0x21943e887bd00de 0x432037c0071016) (w 0x2c406e80d1025e 0x1d8c04b87bb0f42 0xfea058c8570b42 0x1be436e88ff0112)))) (q (q (q (w 0x153456f87810796 0xd94596801909fe 0xabc07e40898716 0x24408880dd834a) (w 0xe2c2d080970112 0x1cf450187de8113 0xbc026843b03e6 0x25e007836501da)) (q (w 0x24405a80dd0e5d 0xe2c0588089012e 0xd9405980ed00de 0x132037c00f033a) (w 0x3f40488bc3005e 0x2cc4c98741055e 0x1bc1b2800f01da 0x15144ca824a8113))) (q (q (w 0x1eb43b2807d0dde 0x13f40f980d10fc6 0x134213804709f6 0x22405a802f0032) (w 0x221c411800710d2 0xd9400780ed111a 0x3f2017c06f10b6 0x1d041578bc30122)) (q (w 0x10400c404d9326 0x247c03ec5630186 0x1bd437b8995137a 0x1f8c1808c130dde) (w 0x2d406881f30f5a 0x3b401788dd009a 0x216c00783650166 0x1bc446800710d2)))))) (q (q (q (q (q (w 0xbe27f8046801f 0x1684120806910be 0xd94003880b10ca 0x23a41e882dc809b) (w 0x231417c82410242 0x10ea034c8f10dde 0x1bdc48f80690186 0xe2c00780ed11e2)) (q (w 0x13600780ed009a 0x1c6c39e876900f9 0x223442d8365088e 0x134003886905f2) (w 0x142007c0ed001e 0xdbc4f08421022e 0x136120893d113a 0x14615984cf06d5))) (q (q (w 0x3a034c09d0fd9 0x552007c013014a 0xbe42f4406f83f2 0x1a6003806880fb) (w 0x5d2044c4210085 0xe6404bc5410baa 0x2ce3f780b187b2 0x1faa05ac00f0475)) (q (w 0x30e0078007013a 0x1fba034c64500d1 0x2e3206ec007013a 0x1ff403985a1058e) (w 0x1fa417c80b30ff2 0x1a406180dd013a 0x14034c0070142 0x1da447c88f0800b)))) (q (q (q (w 0x1f5408c80010e7a 0x1914024801510a6 0x1404c82f911be 0x29405a80690296) (w 0x27608c80f28093 0x237c23684731175 0x2f0a061c0490046 0x3040fc80dd8172)) (q (w 0x1c4402f82931012 0xc9c322846d0dbe 0x2d400280690186 0x1605280990092) (w 0x37a024c00f00e9 0xb1c0f180110702 0x1c434800710ca 0x1b7a02fc0730296))) (q (q (w 0x39406f84f90702 0x12402f814b03c6 0x28c0508069000a 0x2c44b64049800a) (w 0x20f44018847008e 0x284002800f000e 0x21a2007c0490046 0x1c4058865005e)) (q (w 0x2bfc0688906800f 0x1684411402f89fe 0x274017804714be 0xbe17c8147084e) (w 0x36644d284bf00fd 0x1cdc36f86f9137a 0x223421d84ff0e7a 0x1cc0a38007005e))))) (q (q (q (q (w 0x12401180a1000a 0x4c0528069001e 0x1e2cf807c800b 0x3e02d810b01f5) (w 0x12011c3c90009 0x382c002402f8a8e 0x1261958004808f 0x1202fc3310009)) (q (w 0xab400240698546 0x1fe138800480e7 0x1204cc1af0009 0x6ac00240a5835a) (w 0x2d61ef80048163 0x12060c3e10009 0x8c14c40c387ba 0x3b619b800481bf))) (q (q (w 0x12041c0230105 0x8c35240b7816e 0x3f601186a681e7 0x12086c0230d51) (w 0xd44002411184de 0x4965dc80048243 0x12093c9cd0009 0x34c002412d8dc6)) (q (w 0x4be225800481a7 0x12098caaf0009 0x8c02c40d581aa 0x4de15c800480b3) (w 0xb3209dc3db0009 0x2ae4002413f8046 0x45608a8004828b 0x1208dc11b0009)))) (q (q (q (w 0x39c002411f823e 0x52e60a800481cf 0x120aac3ff0009 0x13cc0024157875a) (w 0x7e00f800482b3 0x120adcb390009 0x1424002415f8326 0x3c6078800482c3)) (q (w 0x120b1cc890009 0x10540024165838e 0x5b6253800482d3 0x120b7c8d70009) (w 0xa6c002417182f6 0x5d6275800482e7 0x120bcc4ab0009 0x84002417b88de))) (q (q (w 0x5fe1e180048043 0x120c0ca0b0009 0x8c1554189870a 0x6365ba80048317) (w 0x120c7c34b0009 0x16640024037806e 0x36e06d80048323 0x12080c1010009)) (q (w 0x40c0024193857a 0x6560f780048207 0x12011c02300ad 0x9fc002405780f2) (w 0x160a0800480f3 0x40e081854f04ed 0x1ff433a84ff0021 0x3843a040118ff2)))))))) (q (q (q (q (q (q (w 0x10602085628283 0x10020cbc1030249 0x8a0ccc28706ae 0x1cba011c12b00a6) (w 0x18a0cdc0a50132 0x24067405380a6 0x84143817701f2 0x170405e40638186)) (q (w 0x2f6061828701aa 0x312463a84cd0fdd 0x23a42f840d58032 0x26a207cc2f905ae) (w 0x6450a831d0112 0x47409586c30f7a 0x90450e82d5022e 0x2194434883d1892))) (q (q (w 0x2d2044c0a10fde 0x108440940bd817a 0x6408b831d0086 0x306417789470f7a) (w 0x1684050883d0482 0x18402e878c833b 0x4fc43f800080c3 0x90411f812300ba)) (q (w 0x23c445889ab1166 0x28417c82150716 0xac461180588003 0x6424f80d680b3) (w 0x287408e812b0f7a 0xa440348c631892 0x9043f78095017a 0x284031883d10ca)))) (q (q (q (w 0x279c00c405d816a 0x1bbc478838101ae 0x23a436388c50cda 0x18e05082f9012a) (w 0xfb40c2818700a5 0x19b44ed84e50706 0x1b1c05380650fbe 0x206c43f80f90206)) (q (w 0x1a4222826900c6 0x17417c80bd0522 0x7c2029c0b50142 0x35c11180190252) (w 0xd340c380e307da 0x139404987d30702 0x356c081806513b6 0xa440348bb704d2))) (q (q (w 0x17417c8095017a 0x14c42188030142 0x45c56d804280a7 0x2d2031c2f91356) (w 0x2e7c02d405380a6 0x1ec406b804f0032 0x23c457083190702 0x231438c86ef019a)) (q (w 0x1a44748c5d0d8e 0xbe404a80bd0522 0x14c3f587f900ba 0x22744f0404f8142) (w 0x23c416e86ef0bf6 0x308c0c540538482 0x13c05a405d856a 0xdbc08b80ee809f))))) (q (q (q (q (w 0x3a419d83810c76 0x1072032c623045a 0x1f43e280bd8b3e 0x336093840080fb) (w 0x7407a876900f9 0x71466a88650baa 0xfa03ec87f0142 0x10c402281170192)) (q (w 0xc6410e8093039e 0xd8414880730802 0x2d4093835300be 0x25405080210186) (w 0x231400082d6807f 0x21941c588f10dde 0x41c03e888d007e 0x1fe405f80a1045a))) (q (q (w 0xbe40668864808b 0x116050804505da 0x36ac021802d10d1 0x212016c7bd063a) (w 0x2d408186cf0376 0xe2c07488871046 0xb41fd83f90702 0x19b4377801903b6)) (q (w 0x45c08e812b142a 0xfc36186c7118a 0x90404a82d9136a 0x8b408380a70142) (w 0x2a44662402d8142 0x71406187fd06b6 0x10742ea8006810b 0x2b8433a87b119aa)))) (q (q (q (w 0x1d7404287ef1162 0x90416c88c50dde 0x25c5ad40078142 0x1fbc029867519aa) (w 0x5400c802100f6 0x114050802d000e 0x2f43de4007809e 0x17542a08b410ffe)) (q (w 0xb60508cd516b6 0xb4044806101bd 0xbd4178867f0d72 0x2541a2880b10c2) (w 0xbe405082ed019a 0x28402780a70142 0x334121402d800e 0x28400382ed005a))) (q (q (w 0x5401f4007809e 0x175470c402d8042 0x16842f6403f99aa 0x743b4803f1096) (w 0x356c050401d9086 0xb400e883c807f 0x33441e402d8142 0xfc01682ed05f2)) (q (w 0x41c00388470fd6 0x1e050804f045a 0x1ba2016c2050319 0x1f140b385f51152) (w 0x66409d403f805a 0xb6416d82ed0522 0x2ac2dd81e4808b 0x840e2833b02aa)))))) (q (q (q (q (w 0x5542ea801e809f 0x1a5427282910bd6 0x5c0278d85007e 0x1b1402282410336) (w 0x1a6c34e88b7137a 0x8400a815303b6 0x7e05281830142 0x223201fc08b1421)) (q (w 0xbe4000828700fa 0x284432817301f2 0x6003801f014a 0x9040f685fb175d) (w 0x285409580a10002 0x2a9c34e86c50d36 0x28405380070306 0x54c032815480c3))) (q (q (w 0x674210803e80cb 0x203403288691352 0xb6416d829105f2 0x285436280010482) (w 0x76c34d869d124e 0x54c0308019002a 0x2840528099003e 0x17b2000c0070306)) (q (w 0x131c1c0840105da 0x13c596401f8b42 0x257c3ae801f0ffa 0x54c38e8045118a) (w 0x8400a80a50132 0x43fc8241000e 0x1646cc401f8142 0xf617c803d1c1a)))) (q (q (w 0xc64620808d0031 0x1c6408987b102a6 0x22c436386750712 0x1fbc17c824105b2) (w 0x1743c1403f8142 0xf617c8e0d007a 0x1c6448f875d0081 0xe0c01e86c7118a)) (q (w 0x6403d8053070e 0x1c7401f8015013e 0x7c3f780a50132 0x1f943fa87f90482) (w 0x600380a10002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1035927980457484343),(1,118761685508243),(2,968367389044564106),(3,1035927980457803891),(5,98967590600839),(7,69521130744132465612185647),(8,74961887183172109842702366),(9,231),(10,14429347855),(11,238),(12,14362787926),(13,119309226369078),(14,3691846713291063499844968018862094),(16,1753281),(17,130876772024351959992811551),(18,15238852603523117629471),(19,1581239),(20,544992185599524878),(22,12953264273),(23,1949889),(24,8486470663285670887574),(27,864778549428609088),(28,136903761535090),(29,1040449172807925874),(33,118761685827734),(35,16644399261),(36,12282405043),(37,990891985593319539),(38,1022603459960624828984276213807),(40,136903694426226),(42,963870386419859479),(43,12282126450),(45,14094516378),(47,12148170899),(49,827009236169285930068415340558),(51,1360122824748253219),(52,1417387),(53,1589889430146244622),(54,87971601793174),(55,64684246689392452439253131),(56,127006881923186),(57,1400971),(58,118209714733110),(59,136904365752434),(60,12282298507),(63,98415552807026),(64,1035946124077359225),(65,55012028466725677159202870),(67,463918593529339929),(70,118210990121095),(74,1679514),(76,1269899),(77,16443154546),(78,55313890585879108873740302),(80,46),(81,136904634458226),(82,1269907),(85,118761685926023),(86,716157013214765191),(87,14093115406),(88,1302683),(89,9187343326704881229854),(90,1392794),(91,1802379),(92,648596970684858415),(93,86871083442223),(96,11946770586),(97,1458330),(98,136903291977842),(99,6752224487990373728342),(101,14094516424),(103,1035946125889290374),(104,87421443252359),(105,1720459),(106,569517102686993775418015219759),(109,136901479989383),(110,48060446695476384140148783),(112,126456119214201),(114,118761685434482),(115,87421443268753),(117,118761685377159),(118,12282388627),(120,1499250),(121,3244146),(123,9187446939189165613191),(125,963881381267652723),(126,3276914),(127,5030574912670249091632906623893639),(128,118208171483271),(130,118761685311602),(132,1035920284480225327),(133,1035943925054070831),(134,3342450),(135,71939609680754869359657007),(136,1392799),(138,8486326515110568149039),(140,130872972157190267312922638),(141,1035946124077326383),(143,1035928529676689455),(144,833265996957630579),(146,1392797),(150,100617327837352),(151,828762948294205575),(152,1237139),(153,1035946122064060530),(155,15168086130),(157,1458346),(158,127008022519922),(160,9150620989089345781894),(162,14832722090),(165,100615649837190),(169,205),(170,100067639115891),(171,14765605023),(172,1310879),(173,1261707),(174,36574249190844085454692374),(175,1302667),(176,14094516383),(177,15973761197),(178,136901547188390),(180,136901480046743),(181,1121530461996646552),(182,12282183794),(183,11946680477),(184,801676470954221582),(185,97860897333279),(186,12081004712),(187,950359589014364275),(188,124259243548786),(189,12282060914),(191,12282339442),(192,11946770591),(196,101167351783538),(199,10335969394),(200,100617327558790),(201,10671538318),(202,711649014735486991),(203,157),(209,8486326530504804843567),(230,91277921235013572783104045),(231,99517681762351),(241,14430134386),(270,94018043199622),(275,120960776331378),(283,23757471843),(304,15504007282),(321,490943492311810092),(322,124808731189362),(323,819754100241612915),(326,16712114290),(334,963886882650996851),(357,118211057238130),(367,1103499570611110003),(370,193528476000370),(396,14228750536),(398,119311441690777),(413,136903762043084),(425,14430150810),(430,16644415603),(435,134155586953330),(443,463918592455548942),(447,1022573837773095336522956595222),(454,127008022716563),(478,115461137539186),(482,118207835979890),(491,129755929460851),(492,16711909490),(503,136903761952921),(507,136904701296754),(520,968386083359547545),(524,1116998822540869784),(525,98968060395688),(529,1121502422503882887),(540,128108541304966),(569,544998783743361111),(572,128108541313191),(584,1121512317907263602),(692,1098999261263568943),(821,57178967179312),(833,87421510402190),(848,3547423),(866,3481903),(868,136349643120727),(879,48382874157103),(893,3252579),(896,3285347),(910,711649014735487006),(919,1035908187906162790),(930,100617193595030),(959,9150620994037550153784),(987,87971601793166),(1012,127004197142558),(1030,864771402066083904),(1034,864778550032515136),(1044,1121523865061089449),(1101,1360112928807968785),(1108,1117019161626460249),(1109,1035911485299957849),(1113,2398328957551734112270),(1118,1117012018828288152),(1122,3383599),(1125,66528238829624),(1129,7084297404314104045593),(1144,175926222979119),(1167,3514721),(1170,333292763858944014),(1181,100616656593031),(1198,819735405792378934),(1199,3547439),(1219,824241204979908742),(1224,118208238706835),(1237,2398328957551734079502),(1239,116560246309013),(1240,105562780344367),(1246,3481969),(1295,136904634466517),(1303,1802413),(1324,2066283061724846407694),(1331,48384350666774),(1338,66527366152217),(1376,824246153117778006),(1380,1892567),(1384,5906153486),(1407,136353804386393),(1417,1116998272919207993),(1429,1121530462130856089),(1474,23623311447),(1505,87421443268750),(1533,98416425255046),(1537,7084198299829709168678),(1543,8006751720834031911056),(1548,2066283060076048801817),(1571,569517102317950776764696772622),(1572,864777994169081871),(1594,1035945574924869696),(1614,968383331963191431),(1642,16712040629),(1644,3800421122591540240398),(1675,101167351849095),(1687,6715326496793754263686),(1695,1693419988130259000),(1703,7084369463005371957271),(1709,819741997224288271),(1714,968375087236694151),(1730,9150620988537844391975),(1731,50580689248278),(1736,157233317142550),(1745,216198623187427350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568235 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4ec025852d0155 0x212a00fc021014a 0xe0421187b914ea 0xbb43cf8401005a) (w 0xa4403482d71136 0x76c34e86c5003e 0x6c0c18021002a 0x264052895d0142)) (q (w 0x7414381708037 0x356c05082f9108e 0x1fac052801b107a 0x1c0508001108e) (w 0x854033880a8003 0x60098000800f 0x49200dc541016d 0x6c406401d808e))) (q (q (w 0x128403580f70ac2 0x31240a980af0676 0x284009811b004e 0x20a403c401b8002) (w 0x10c07b8439130e 0x5c419d8169143e 0x28408d801502a6 0x6e00080130036)) (q (w 0x1ef41c0812f11a5 0x128418c808d0efe 0x21a40708081015e 0x36405d401f804e) (w 0x18c1a988bd01fe 0xe0414588b30306 0x1d146b282090e36 0x534129893b0232)))) (q (q (q (w 0x46c0138141011e 0xb605082f9003a 0xf603980990169 0x7c0b8802d0259) (w 0xf400a835d02a6 0x4c000801b0142 0x7e03480b48037 0x20a40b285b108f1)) (q (w 0x13e4595402d8762 0x2b4408582df0f7a 0x217c63a80af06ee 0xfe01388651892) (w 0x1774517814507ad 0x4c40ca404180d2 0x36c0c880a102e2 0x36c0c881a30002))) (q (q (w 0x28401e803f0082 0xfe00980010036 0x217c022c4ff08e5 0x15a2023c86510d2) (w 0x2bc16f829d0a92 0x106c49d80a715fe 0x5cc02480ed0322 0x11c050803d06ba)) (q (w 0x6c0098001004e 0x13e4021401b807e 0x27439e84210ac6 0x5438e814d0232) (w 0x9c3f782f90236 0x64405280c2802b 0xf402080db0e3a 0xfc02287fc807f))))) (q (q (q (q (w 0x401e80150fe6 0x6c00987f90142 0x561d981648003 0x2d200dc5c90181) (w 0xcec001803f843a 0x405880190202 0x2b408f89868007 0x2c405080031582)) (q (w 0xcc05c40038002 0x2e2019c7b700da 0x4e42088683193a 0x345c08440418142) (w 0xecc00a80c7005a 0x83c1f780410032 0xf400980030066 0x2840588197012a))) (q (q (w 0x52405640038002 0x2e45fd8682802b 0x1404533402d8142 0x135463a87bd1a9e) (w 0x5542e380168083 0x17c061817702c2 0x40ad803f0186 0x335414380c28087)) (q (w 0x2405a80fb0b82 0x2c400184d50086 0x2f0c10740438002 0xb405c803f02de) (w 0xb605080010066 0x3c0c885c70181 0x36a007c0a1007a 0x5c058800f003e)))) (q (q (q (w 0xc26a80130086 0x1bc3db40038002 0x1a0a007c0a90d06 0x28405c803f0286) (w 0xfa00fc00102b6 0x12a4018403382b6 0xc60008143071a 0x353c589837f1195)) (q (w 0x13fc398802d01ce 0x441e8869170a 0x1b7a016c00d0006 0x37201fc6c91626) (w 0xb2006c00d01ce 0x40068003007e 0xc400c400d8142 0x572006c033001a))) (q (q (w 0x4d400c8aff1626 0xdc34181170292 0xb6004883d10d2 0xc744d7812102f9) (w 0xd4c061802b041e 0x1a0c036801d012a 0x240008149002a 0x1a0c04889248057)) (q (w 0xb417c803f026a 0xac00c80fb08ba 0x2d414880030142 0x2c4000800d0012) (w 0xf40a5400d8002 0x74607402b801a 0xb601a80eb1aca 0x442018c71b0911)))))) (q (q (q (q (q (w 0xd64af82d70522 0xb407d845d0062 0x244056806d0012 0x2b44d881470d06) (w 0x4050802b028e 0x4058800d0006 0x7c0fe89908007 0xc01080330002)) (q (w 0x10040e78286801b 0x5401380c30242 0x400680a10012 0x2c400180210006) (w 0xa1406040018002 0x19342de85bf00b6 0x1ee2001c001051a 0x29c52c8c47010e))) (q (q (w 0x2cc146816b0702 0xc6c00c80550142 0xfdc0518001018a 0x14b41ec40098002) (w 0x403b80090006 0x36c0a881148007 0x4c0bf80570146 0xe00180010142)) (q (w 0x53c5fd801b02f1 0x78c16583c501a6 0x417240098002 0x1dfc47886f7123e) (w 0x2c4c0508009027a 0x33a004c0010006 0x45648d2f03c6 0x943fc40098012)))) (q (q (q (w 0x43437d8237009a 0x2840f1807501e6 0x1bbc46280070002 0x4f43bf82f911e2) (w 0xc58980010012 0x356c0ee40078142 0x137c39486a10046 0xec08782390842)) (q (w 0x2842f082610fd2 0x1dfa004c0190002 0x3642006cb130dbe 0x108426f87290d42) (w 0x58c005825700e2 0x9843f48009026e 0x15457f800d0bc2 0x405080070032))) (q (q (w 0x407840038006 0x4c05140038006 0x4c3bf40078002 0x102003c0071626) (w 0x1e00380190026 0x2601b88150f6d 0x4006c0b102d9 0x6e2a08156802b)) (q (w 0x1c00ac0150005 0x52410e8004800f 0x78c0c783c501a6 0x12440c040058162) (w 0x170c2e280b100b6 0xc000801700ee 0xa0c0e6884a8007 0x22a425c84431156))))) (q (q (q (q (w 0x158436f85eb0cd6 0x26f437788c505f2 0x23c437b891f0dea 0x2c4c00380a10026) (w 0x100a001c0150006 0x2ba003c419077a 0x5605087f9014e 0xd9a00bcc190ff9)) (q (w 0x84017864d0b6e 0x34fc00b87c8803f 0x5e120804d0eee 0x1004187830d02e9) (w 0x183c04d80170702 0x1c1038015003e 0x78c07e8701046e 0x8405180a1003a))) (q (q (w 0xc000802f0bc2 0xc010802700ea 0x400240078002 0xc0108007000b) (w 0xc00080508007 0x1e00180010072 0x45c2a08d870e39 0x5e05389aa802b)) (q (w 0x312406a8495015d 0x54113401d8142 0x34c05080e5020a 0x32a00ac00103c6) (w 0x5418e851908c6 0xc00081e30266 0x368a00fc013002b 0xbe400b838b1b0a)))) (q (q (q (w 0x64050812b003a 0x4c00f80190022 0xa400c4011800e 0x212c4238d5b05f2) (w 0x284008883d00ea 0x4600380130002 0x24ec1d2817f0015 0x5ec02b81410312)) (q (w 0x400980070022 0x1684601400b8006 0x158422e801a8023 0xd438d873d0912) (w 0x14005401785f2 0x20c0488cd8800b 0x28400787b70e5e 0xc07380d103f2))) (q (q (w 0x2417c80b10032 0x7e406880e7000a 0x4c00580030142 0x21a41208010800b) (w 0x30a004c83d10ca 0x3e058800100fe 0x4d40c98091002d 0xc050815f001e)) (q (w 0x28400380090016 0x2c0068013000a 0x5401040018002 0x562002c0130002) (w 0x4001800503f6 0x0 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h39 h48 h55 h56 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568235 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3982,(R u1 Z8 1),(R u1 Z8 1)⟩,Z815,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2947⟩,⟨⟨Z262,Z4142,Z262,Z262⟩,(R u82 Z999 82),(R u98 Z1949 98),Z3420⟩,⟨(R u65 Z452 65),(R u56 Z1202 56),(R u48 Z2230 48),Z3635⟩,⟨Z617,Z1394,(R (R Z2615 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z866 65) 82),Z1746,(R u126 Z3003 126)⟩,⟨Z317,Z1057,(R u109 Z2091 109),Z3467⟩,⟨Z522,Z1247,(R Z2271 u112 112),Z3716⟩,⟨(R u109 Z654 109),Z1418,(R u56 Z2652 56),Z3902⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4039,(R Z165 u2 2),(R Z165 u2 2)⟩,Z935,(R u34 Z1803 34),(R (R Z3122 u123 123) u128 128)⟩,⟨(R (R Z377 u16 16) u40 40),Z1100,(R u98 Z2145 98),Z3538⟩,⟨Z550,Z1285,Z2329,Z3769⟩,⟨(R Z694 u16 16),Z1440,(R u117 Z2736 117),Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4071,(R u1 Z213 1),(R u1 Z213 1)⟩,Z964,(R (R Z1877 u45 45) u53 53),Z3324⟩,⟨(R u1 Z415 1),Z1167,(R (R Z2196 u47 47) u59 59),Z3582⟩,⟨(R Z588 u16 16),(R u82 Z1334 82),(R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64),Z3828⟩,⟨Z751,(R (R Z1498 u94 94) u125 125),(R u127 (R u117 Z2843 117) 127),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z826 u112 112),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z287,Z4150,Z287,Z287⟩,(R u82 Z1009 82),(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3439⟩,⟨(R Z483 u2 2),Z1214,Z2239,Z3661⟩,⟨Z621,Z1400,Z2621,Z3869⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z903 82),(R u39 Z1764 39),Z3015⟩,⟨Z328,(R u117 Z1064 117),(R u109 Z2103 109),Z3493⟩,⟨Z530,Z1260,(R u109 Z2306 109),Z3724⟩,⟨(R u109 Z659 109),Z1425,(R u56 Z2665 56),Z3912⟩⟩,⟨⟨⟨Z176,Z4047,Z176,Z176⟩,Z940,(R u98 Z1826 98),(R u126 Z3220 126)⟩,⟨Z387,(R u82 Z1114 82),(R u98 Z2154 98),Z3543⟩,⟨Z556,(R u18 Z1293 18),(R u126 (R u109 Z2361 109) 126),Z3784⟩,⟨(R Z718 u94 94),Z1447,(R u117 Z2745 117),Z3938⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,Z970,(R u34 Z1910 34),Z3333⟩,⟨(R u1 Z424 1),(R Z1180 u95 95),Z2205,Z3596⟩,⟨Z595,Z1349,(R Z2513 u53 53),Z3832⟩,⟨(R Z771 u95 95),Z1503,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z830,(R u34 Z1723 34),Z2968⟩,⟨Z300,Z1023,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3452⟩,⟨(R Z507 u66 66),(R Z1230 u120 120),Z2247,Z3672⟩,⟨Z645,Z1404,Z2633,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),Z1781,(R (R Z3093 u59 59) u64 64)⟩,⟨Z334,(R u18 Z1081 18),Z2117,Z3500⟩,⟨Z541,Z1267,(R u109 Z2313 109),Z3758⟩,⟨Z665,Z1429,Z2693,Z3919⟩⟩,⟨⟨⟨Z194,Z4054,Z194,Z194⟩,Z950,(R u98 Z1836 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z401,Z1135,(R u98 Z2161 98),Z3561⟩,⟨Z560,(R u18 Z1305 18),(R u126 Z2374 126),Z3792⟩,⟨(R Z722 u94 94),(R u61 Z1465 61),(R (R u117 Z2751 117) u125 125),Z3943⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4097,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z981 18),(R u34 Z1924 34),Z3341⟩,⟨(R u65 Z437 65),(R u56 Z1186 56),(R Z2219 u123 123),Z3615⟩,⟨Z604,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R Z776 u95 95),Z1606,(R u61 Z2917 61),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),Z2995⟩,⟨(R u39 Z310 39),(R Z1048 u53 53),Z2068,Z3462⟩,⟨Z513,(R Z1234 u120 120),Z2258,Z3686⟩,⟨Z650,Z1411,(R Z2644 u123 123),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,Z917,(R (R Z1795 u97 97) u103 103),Z3112⟩,⟨(R Z349 u103 103),(R u18 Z1089 18),(R u34 Z2128 34),Z3521⟩,⟨Z545,Z1274,(R (R u109 Z2325 109) u125 125),Z3762⟩,⟨Z680,Z1436,(R u117 Z2729 117),Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,Z960,(R u98 Z1841 98),Z3317⟩,⟨Z405,(R (R Z1154 u31 31) u55 55),Z2179,Z3577⟩,⟨Z564,(R u82 Z1322 82),(R u127 Z2427 127),Z3817⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1490,(R (R Z2778 u53 53) u62 62),Z3947⟩⟩,⟨⟨⟨Z247,Z4118,Z247,Z247⟩,(R u18 Z985 18),(R u98 Z1938 98),Z3395⟩,⟨(R u65 Z446 65),(R u56 Z1191 56),Z2223,Z3619⟩,⟨Z613,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z808,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 Z2929 61),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3983,(R u1 Z12 1),(R u1 Z12 1)⟩,Z817,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2948⟩,⟨⟨Z267,Z4147,Z267,Z267⟩,(R u82 Z1000 82),(R u98 Z1950 98),Z3422⟩,⟨Z455,Z1210,Z2233,Z3639⟩,⟨Z618,Z1395,(R (R Z2616 u55 55) u59 59),Z3865⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4013,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R Z900 u2 2) 18),(R u39 Z1751 39),(R u126 Z3004 126)⟩,⟨(R u39 Z318 39),(R u117 Z1058 117),Z2093,Z3488⟩,⟨Z524,Z1248,(R Z2275 u112 112),Z3719⟩,⟨Z656,Z1421,(R u56 Z2653 56),Z3903⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,Z936,(R u34 Z1813 34),(R Z3123 u128 128)⟩,⟨(R (R Z378 u16 16) u40 40),(R u82 Z1103 82),(R u98 Z2148 98),Z3539⟩,⟨Z551,Z1286,(R u48 Z2342 48),Z3771⟩,⟨(R Z695 u16 16),Z1441,(R u117 Z2738 117),Z3933⟩⟩,⟨⟨⟨Z218,Z4072,Z218,Z218⟩,Z965,(R u117 (R u109 Z1886 109) 117),Z3325⟩,⟨(R u1 Z417 1),(R Z1177 u95 95),Z2198,Z3585⟩,⟨(R Z590 u16 16),(R Z1337 u94 94),(R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64),Z3829⟩,⟨Z752,(R (R Z1499 u95 95) u125 125),(R u127 (R u117 Z2847 117) 127),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z827 u112 112),(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z288,Z4155,Z288,Z288⟩,(R u82 Z1010 82),(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),Z3445⟩,⟨Z486,Z1216,(R u48 Z2240 48),Z3665⟩,⟨Z630,Z1401,Z2626,Z3870⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4019,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z906 82),(R u39 Z1765 39),Z3071⟩,⟨Z329,(R u117 Z1065 117),Z2106,Z3495⟩,⟨Z531,Z1262,(R u109 Z2307 109),Z3726⟩,⟨(R u109 Z660 109),Z1426,Z2671,Z3915⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z941,(R u98 Z1827 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z393,(R u82 Z1115 82),(R u98 Z2157 98),Z3553⟩,⟨Z557,(R u18 Z1297 18),(R u126 (R u109 Z2363 109) 126),Z3787⟩,⟨Z719,(R u61 Z1454 61),(R (R u117 Z2747 117) u125 125),Z3940⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4081,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z972 18),(R u34 Z1911 34),Z3335⟩,⟨(R u1 Z426 1),(R Z1181 u95 95),Z2214,Z3602⟩,⟨Z597,(R (R Z1363 u31 31) u59 59),(R u117 Z2525 117),Z3833⟩,⟨(R Z773 u95 95),Z1512,(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3995,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),(R Z2990 u62 62)⟩,⟨Z303,Z1025,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3454⟩,⟨(R Z509 u66 66),(R Z1231 u120 120),Z2252,Z3680⟩,⟨Z646,Z1406,(R Z2641 u123 123),Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z912 82),Z1782,(R (R Z3094 u59 59) u64 64)⟩,⟨Z340,(R u18 Z1082 18),(R u34 Z2119 34),Z3505⟩,⟨Z542,Z1268,(R u109 Z2315 109),Z3759⟩,⟨Z671,Z1430,(R Z2696 u120 120),Z3920⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4057,(R u1 Z199 1),(R u1 Z199 1)⟩,Z951,(R u98 Z1837 98),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z402,(R Z1150 u31 31),(R u98 Z2163 98),Z3572⟩,⟨Z561,(R u18 Z1306 18),(R u126 Z2375 126),Z3800⟩,⟨(R Z723 u94 94),(R u61 Z1466 61),(R (R u117 Z2752 117) u125 125),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4099,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z982 18),(R Z1929 u40 40),Z3355⟩,⟨(R u65 Z440 65),Z1187,(R Z2220 u123 123),Z3616⟩,⟨Z606,Z1369,(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨Z804,Z1617,(R u61 Z2918 61),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R u126 Z2997 126)⟩,⟨Z314,Z1051,Z2080,Z3463⟩,⟨Z516,Z1235,Z2259,Z3688⟩,⟨(R u109 Z651 109),Z1412,(R Z2645 u123 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,(R (R Z1798 u97 97) u103 103),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z350 u103 103),(R u18 Z1093 18),(R u34 Z2131 34),Z3524⟩,⟨Z546,Z1277,(R (R u109 Z2326 109) u125 125),Z3763⟩,⟨Z681,Z1437,(R u117 Z2730 117),Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4063,(R u1 Z207 1),(R u1 Z207 1)⟩,Z961,Z1850,Z3318⟩,⟨Z406,(R (R Z1155 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3578⟩,⟨Z565,(R u82 Z1323 82),(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3823⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u126 (R u117 Z2787 117) 126),Z3950⟩⟩,⟨⟨⟨Z249,Z4121,Z249,Z249⟩,(R u18 Z986 18),(R u98 Z1942 98),Z3397⟩,⟨(R u65 Z447 65),(R u56 Z1192 56),(R u48 Z2224 48),Z3620⟩,⟨Z614,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨Z809,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 Z2930 61),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3984,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z820,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2958⟩,⟨⟨Z275,Z4148,Z275,Z275⟩,(R u82 Z1007 82),(R u39 Z1971 39),Z3428⟩,⟨Z460,Z1211,(R u48 Z2235 48),Z3641⟩,⟨Z619,Z1398,(R (R Z2619 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z901 82),(R u39 Z1752 39),Z3007⟩,⟨(R u39 Z319 39),(R u117 Z1059 117),(R u109 Z2096 109),Z3489⟩,⟨Z525,Z1251,(R u109 Z2303 109),Z3721⟩,⟨(R u109 Z657 109),Z1423,Z2656,Z3904⟩⟩,⟨⟨⟨Z174,Z4043,Z174,Z174⟩,Z937,(R u34 Z1814 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z380,(R u82 Z1108 82),(R u98 Z2151 98),Z3540⟩,⟨Z554,Z1288,(R u48 Z2344 48),Z3773⟩,⟨Z701,Z1444,(R u117 Z2739 117),Z3934⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4073,(R u65 Z221 65),(R u65 Z221 65)⟩,Z966,(R u117 (R u109 Z1898 109) 117),Z3327⟩,⟨(R u1 Z421 1),Z1178,Z2200,Z3589⟩,⟨Z592,Z1341,(R (R u48 (R (R Z2461 u16 16) u40 40) 48) u64 64),Z3830⟩,⟨Z754,Z1501,(R u127 Z2850 127),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z828 u112 112),(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z296 u66 66),Z4156,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1011 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3446⟩,⟨Z497,Z1222,(R u48 Z2241 48),Z3668⟩,⟨Z632,Z1402,Z2627,Z3872⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z907 82),Z1770,Z3091⟩,⟨Z331,(R u117 Z1069 117),(R u109 Z2109 109),Z3496⟩,⟨Z534,Z1264,(R u109 Z2309 109),Z3745⟩,⟨(R u109 Z663 109),Z1427,Z2681,Z3916⟩⟩,⟨⟨⟨Z185,Z4050,Z185,Z185⟩,Z948,(R u98 Z1828 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z396,(R u82 Z1121 82),(R u98 Z2158 98),Z3559⟩,⟨Z558,(R u18 Z1299 18),(R u109 Z2364 109),Z3789⟩,⟨(R Z720 u94 94),(R u61 Z1456 61),(R (R u117 Z2748 117) u125 125),Z3941⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4087,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z973 18),(R u34 Z1922 34),Z3337⟩,⟨Z429,Z1182,(R Z2217 u123 123),Z3613⟩,⟨Z598,(R (R Z1364 u31 31) u59 59),(R Z2538 u97 97),Z3842⟩,⟨(R Z774 u95 95),Z1514,(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨Z88,Z3996,Z88,Z88⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),(R u126 Z2992 126)⟩,⟨Z308,Z1037,Z2064,Z3458⟩,⟨(R Z510 u66 66),(R Z1232 u120 120),Z2253,Z3683⟩,⟨Z647,Z1407,(R Z2642 u123 123),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z914 82),Z1792,(R (R Z3096 u59 59) u64 64)⟩,⟨Z343,(R u18 Z1083 18),(R u34 Z2122 34),Z3506⟩,⟨Z543,Z1271,(R u109 Z2317 109),Z3760⟩,⟨Z677,Z1432,(R Z2699 u120 120),Z3921⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4058,(R u1 Z200 1),(R u1 Z200 1)⟩,Z952,(R u98 Z1839 98),(R u127 Z3260 127)⟩,⟨Z403,(R (R Z1151 u31 31) u55 55),Z2170,Z3574⟩,⟨Z562,(R u18 Z1308 18),(R u127 (R u109 Z2420 109) 127),Z3813⟩,⟨Z724,(R u61 Z1467 61),Z2753,Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z983 18),(R u98 Z1936 98),Z3359⟩,⟨(R u65 Z441 65),(R u56 Z1189 56),(R Z2221 u123 123),Z3617⟩,⟨Z610,Z1370,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z805,(R (R Z1628 u31 31) u64 64),(R u61 Z2919 61),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4006,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R u126 Z2998 126)⟩,⟨(R u39 Z315 39),Z1052,(R Z2085 u45 45),Z3464⟩,⟨Z518,Z1236,Z2265,Z3704⟩,⟨Z652,Z1413,(R Z2646 u123 123),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4035,(R u65 Z130 65),(R u65 Z130 65)⟩,Z926,Z1799,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z351 u103 103),(R u18 Z1094 18),(R u34 Z2132 34),Z3527⟩,⟨Z547,Z1280,(R (R u109 Z2327 109) u125 125),Z3764⟩,⟨Z691,Z1438,(R u117 Z2732 117),Z3925⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4065,(R u1 Z211 1),(R u1 Z211 1)⟩,Z962,Z1852,Z3321⟩,⟨(R u1 Z411 1),Z1156,(R (R Z2193 u47 47) u59 59),Z3579⟩,⟨Z574,(R u82 Z1328 82),(R u48 (R (R (R Z2457 u16 16) u40 40) u47 47) 48),Z3826⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u126 (R u117 Z2788 117) 126),Z3953⟩⟩,⟨⟨⟨Z257,Z4122,Z257,Z257⟩,(R u82 Z997 82),(R u98 Z1943 98),Z3399⟩,⟨(R u65 Z449 65),(R u56 Z1197 56),(R u48 Z2228 48),Z3632⟩,⟨Z615,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨Z811,Z1649,(R u61 Z2931 61),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3985,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z825 u112 112),(R (R Z1657 u95 95) u128 128),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z282,Z4149,Z282,Z282⟩,(R u82 Z1008 82),(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3437⟩,⟨Z471,Z1213,(R u48 Z2236 48),Z3642⟩,⟨Z620,Z1399,(R (R Z2620 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z902 82),(R u39 Z1763 39),(R u126 Z3010 126)⟩,⟨(R u39 Z320 39),Z1063,(R u109 Z2102 109),Z3491⟩,⟨Z529,Z1259,(R u109 Z2304 109),Z3722⟩,⟨Z658,Z1424,(R u56 Z2664 56),Z3907⟩⟩,⟨⟨⟨Z175,Z4044,Z175,Z175⟩,Z938,(R u34 Z1815 34),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨Z384,(R u82 Z1109 82),(R u98 Z2152 98),Z3542⟩,⟨Z555,(R u18 Z1290 18),(R (R Z2354 u45 45) u62 62),Z3774⟩,⟨Z710,Z1446,(R u117 Z2742 117),Z3937⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4076,(R u65 Z225 65),(R u65 Z225 65)⟩,Z967,Z1905,Z3328⟩,⟨(R u1 Z423 1),(R Z1179 u95 95),Z2203,Z3591⟩,⟨Z594,Z1344,Z2488,Z3831⟩,⟨Z757,Z1502,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3989,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z829 u112 112),(R u34 (R u1 Z1669 1) 34),Z2965⟩,⟨⟨(R Z298 u66 66),Z4165,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1021,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3449⟩,⟨Z498,Z1225,(R u48 Z2242 48),Z3670⟩,⟨(R Z643 u45 45),Z1403,Z2632,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z909 82),Z1780,(R (R Z3092 u59 59) u64 64)⟩,⟨Z332,Z1070,(R Z2114 u97 97),Z3498⟩,⟨Z539,Z1265,(R u109 Z2311 109),Z3756⟩,⟨(R u109 Z664 109),Z1428,Z2682,Z3918⟩⟩,⟨⟨⟨Z187,Z4051,Z187,Z187⟩,Z949,(R u98 Z1829 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z400,Z1129,(R u98 Z2160 98),Z3560⟩,⟨Z559,(R u18 Z1303 18),(R u126 (R u109 Z2365 109) 126),Z3791⟩,⟨(R Z721 u94 94),(R u61 Z1457 61),(R (R u117 Z2750 117) u125 125),Z3942⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z974 18),(R u34 Z1923 34),Z3339⟩,⟨(R u65 Z434 65),Z1184,Z2218,Z3614⟩,⟨Z603,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R Z775 u95 95),(R Z1525 u62 62),Z2912,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4003,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2994⟩,⟨(R u39 Z309 39),(R Z1046 u53 53),Z2067,Z3460⟩,⟨Z512,(R Z1233 u120 120),Z2257,Z3684⟩,⟨(R u109 Z648 109),Z1410,Z2643,Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4031,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1794 u97 97) u103 103),Z3111⟩,⟨(R Z348 u103 103),(R u18 Z1087 18),(R u34 Z2125 34),Z3517⟩,⟨Z544,Z1273,(R (R u109 Z2323 109) u125 125),Z3761⟩,⟨Z679,Z1433,(R u117 Z2727 117),Z3922⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,Z953,(R u98 Z1840 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z404,(R (R Z1153 u31 31) u55 55),Z2174,Z3575⟩,⟨Z563,(R u82 Z1316 82),(R u127 (R u109 Z2424 109) 127),Z3816⟩,⟨Z735,(R Z1468 u31 31),(R u56 Z2769 56),Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4117,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z984 18),(R u98 Z1937 98),Z3363⟩,⟨(R u65 Z443 65),Z1190,(R Z2222 u123 123),Z3618⟩,⟨Z612,Z1381,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z806,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2922,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4011,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3001⟩,⟨(R u39 Z316 39),(R u117 Z1053 117),(R Z2089 u45 45),Z3465⟩,⟨Z519,Z1239,Z2269,Z3706⟩,⟨(R u109 Z653 109),Z1415,Z2647,Z3901⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,Z934,(R u34 Z1801 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z352 u103 103),(R u18 Z1095 18),(R u34 Z2137 34),Z3536⟩,⟨Z548,Z1282,(R (R u109 Z2328 109) u125 125),Z3765⟩,⟨(R Z692 u16 16),Z1439,(R u117 Z2733 117),Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,Z963,(R u39 Z1856 39),Z3323⟩,⟨(R u1 Z414 1),Z1161,(R (R Z2195 u47 47) u59 59),Z3581⟩,⟨Z585,(R u82 Z1329 82),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3827⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u126 Z2799 126),Z3955⟩⟩,⟨⟨⟨Z261,Z4141,Z261,Z261⟩,(R u82 Z998 82),(R u98 Z1948 98),Z3403⟩,⟨(R u65 Z450 65),(R u56 Z1200 56),(R u48 Z2229 48),Z3633⟩,⟨Z616,(R (R Z1393 u95 95) u123 123),Z2594,Z3863⟩,⟨Z814,(R (R Z1653 u94 94) u95 95),(R Z2936 u59 59),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
