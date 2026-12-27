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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15436914790) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466419) (lf 121510733439131) (lf 3490135)) (node (lf 113809185431687) (lf 1414163272302936090) (lf 62129454243881) (lf 10939924496)) (node (lf 120409073885339) (lf 58829979623499) (lf 1666395641519816786) (lf 15704342558)) (node (lf 1400875) (lf 981902380739747986) (lf 3227913) (lf 119859250413626))) (node (node (node (lf 10134610055) (lf 136355548954736) (lf 10134610055) (lf 10134610055)) (lf 133602945163411) (lf 14832853197) (lf 3408231)) (node (lf 5570453523) (lf 1441222253865304112) (lf 1630362445917470762) (lf 10200834072)) (node (lf 157232243359758) (lf 7315497035) (lf 13724918087123332661300) (lf 14362632278)) (node (lf 1417261) (lf 14832836821) (lf 3522847) (lf 126456722931776))) (node (node (lf 5033271307) (lf 20804198438) (lf 12987084341976316444752) (lf 3408241)) (node (lf 100615582834823) (lf 1630279) (lf 16175177963) (lf 133051108442136)) (node (lf 1466531) (lf 1712209) (lf 16712114393) (lf 100067235512366)) (node (lf 1360113478899417102) (lf 118211594469526) (lf 3408183) (lf 1687653))) (node (node (lf 86321394720907) (lf 16711688373) (lf 1892455) (lf 3424633)) (node (lf 10805780631) (lf 5436416071) (lf 1695919) (lf 133051376877596)) (node (lf 56628003266567) (lf 63227757764691) (lf 8657969217) (lf 105565330604086)) (node (lf 62126769446953) (lf 136903762043081) (lf 3178821) (lf 14630518874)))) (node (node (node (node (lf 1204363) (lf 16108003440) (lf 1204363) (lf 1204363)) (lf 63225475784723) (lf 120960977617050) (lf 3342685)) (node (lf 10035389090457605750796) (lf 12550815898) (lf 108807751488355205353373736) (lf 105562780467216)) (node (lf 981870491076804746) (lf 129206509478091) (lf 134706483716275) (lf 11677319203)) (node (lf 58827831894059) (lf 5973385299) (lf 3522833) (lf 126456320278586))) (node (node (lf 13355901063) (lf 8929043885775664726162) (lf 14832738461) (lf 3309929)) (node (lf 12013723795) (lf 581699) (lf 15906726091) (lf 102264782405656)) (node (lf 88521223381137) (lf 15906480331) (lf 16443662517) (lf 1335392)) (node (lf 11879686315) (lf 1761367) (lf 3309861) (lf 136352327729216))) (node (node (lf 9597722763) (lf 12282290327) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 118209782145159) (lf 12027736542807803314182) (lf 16175177901) (lf 95667980976156)) (node (lf 1384611) (lf 53331750363153) (lf 16376496348) (lf 13825851438)) (node (lf 11745452175) (lf 66526963769431) (lf 3522871) (lf 16107815024))) (node (node (lf 95118293082253) (lf 16711688345) (lf 1612345848116068390) (lf 3219847)) (node (lf 17044376608779) (lf 7047094345) (lf 62129722695729) (lf 11677319198)) (node (lf 6715398561535624495238) (lf 50033618214931) (lf 3195139) (lf 119858981978166)) (node (lf 97318524526737) (lf 136903761928345) (lf 3293509) (lf 128657491050586)))) (node (node (node (node (lf 1105927) (lf 128658296356966) (lf 1105927) (lf 1105927)) (lf 63225878437907) (lf 53332555817045) (lf 3473761)) (node (lf 7674638247921714299016) (lf 35738222026805) (lf 9150666052579048063144) (lf 9664462864)) (node (lf 121506840682651) (lf 120410416439435) (lf 134156727894194) (lf 12482723875)) (node (lf 102815948431499) (lf 6241853525) (lf 3424537) (lf 136351925076026))) (node (node (lf 40133852274697) (lf 7852171315) (lf 6510338079) (lf 3441003)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 15772442827) (lf 117657945423896)) (node (lf 88521156264080) (lf 15906611405) (lf 2039929) (lf 15704342563)) (node (lf 15906250925) (lf 1540282755446358086) (lf 3440943) (lf 786499))) (node (node (lf 10403045515) (lf 16711606453) (lf 827491) (lf 3506547)) (node (lf 963870386017198214) (lf 118210990497927) (lf 1974503) (lf 13825703964)) (node (lf 1482925) (lf 132505178595529) (lf 16376496348) (lf 11677769774)) (node (lf 62125695688749) (lf 53332287332377) (lf 3244349) (lf 14362083414))) (node (node (lf 17043571204103) (lf 1116998272785121432) (lf 15504007367) (lf 3408255)) (node (lf 50031738724379) (lf 15638012103) (lf 13577380161132188991536) (lf 548894)) (node (lf 3288670217) (lf 102158438020455122562727954) (lf 3326211) (lf 126456051843126)) (node (lf 106114751766673) (lf 51133398278171) (lf 3342663) (lf 827488)))) (node (node (node (node (lf 4765048839) (lf 131957099724906) (lf 4765048839) (lf 4765048839)) (lf 133602945179827) (lf 53332555702301) (lf 3162467)) (node (lf 1812111379) (lf 11658617006051033448476) (lf 1925227) (lf 133050571571216)) (node (lf 8117288054694580748428) (lf 1053962173263995018) (lf 2007157) (lf 1335363)) (node (lf 129205167022219) (lf 14564368595) (lf 3408159) (lf 119859653066816))) (node (node (lf 110510650499207) (lf 2007221) (lf 53332555800657) (lf 3244397)) (node (lf 10182981059645553156114) (lf 1745101) (lf 62129722712141) (lf 15369175064)) (node (lf 417827) (lf 14027448523) (lf 1693423836756607064) (lf 16241279011)) (node (lf 26941189349391) (lf 118761685926086) (lf 3244337) (lf 16643981379))) (node (node (lf 13624369291) (lf 12282306713) (lf 1876195) (lf 3309941)) (node (lf 153937533673480) (lf 1035945575865450695) (lf 1925327) (lf 10469810204)) (node (lf 30239724216359) (lf 132505178546321) (lf 8658034801) (lf 131953073193006)) (node (lf 62126769446959) (lf 66526963769369) (lf 3440961) (lf 128657222615126))) (node (node (lf 25840603750407) (lf 33539064422427) (lf 1044962122311188646) (lf 3539327)) (node (lf 50031738707979) (lf 15638143177) (lf 16175177905) (lf 786462)) (node (lf 1450153) (lf 133605361377491) (lf 3514795) (lf 136351656640566)) (node (lf 132504104607913) (lf 12765570287955625000986) (lf 3244369) (lf 16107044960))))) (node (node (node (node (node (lf 1138823) (lf 15704342629) (lf 1138823) (lf 1138823)) (lf 32439284441139) (lf 121510733373595) (lf 3391835)) (node (lf 113811198697611) (lf 1414162721943142426) (lf 66527500755017) (lf 95667175669776)) (node (lf 120409073868947) (lf 58829979607051) (lf 1666395641519816754) (lf 16107044894)) (node (lf 32438747504683) (lf 1089988771796639890) (lf 3244303) (lf 12483035194))) (node (node (node (lf 11208351879) (lf 136355683172466) (lf 11208351879) (lf 11208351879)) (lf 133603213598867) (lf 121510733389981) (lf 3424615)) (node (lf 10109185075051814354963) (lf 175930450911280) (lf 1630362445917274154) (lf 10939990040)) (node (lf 157236471259162) (lf 6241787981) (lf 16712114419) (lf 14630469667)) (node (lf 4094042157) (lf 16443449557) (lf 3178789) (lf 128655746220096))) (node (node (lf 1812062219) (lf 170427993702438) (lf 1859683) (lf 3457393)) (node (lf 118207768879239) (lf 56630687899719) (lf 15906726093) (lf 136349643374616)) (node (lf 1859747) (lf 62128917192781) (lf 16712016089) (lf 102266258800686)) (node (lf 1360113478899384334) (lf 1777753) (lf 3424567) (lf 1876174))) (node (node (lf 95117487743115) (lf 16711590041) (lf 57731273482311) (lf 3449251)) (node (lf 14563942553) (lf 7047028807) (lf 1080992568866095278) (lf 136349911810076)) (node (lf 56628540137479) (lf 63228026200147) (lf 8657838145) (lf 12214362166)) (node (lf 62126769446929) (lf 119311441666201) (lf 3195205) (lf 14630559834)))) (node (node (node (node (lf 1335435) (lf 16242221170) (lf 1335435) (lf 1335435)) (lf 32439284424723) (lf 120960977551514) (lf 3318163)) (node (lf 10035389090457605750792) (lf 12550750362) (lf 136904835915977) (lf 13825605648)) (node (lf 1286173) (lf 113813212455051) (lf 134706483585203) (lf 11678277678)) (node (lf 58827026554891) (lf 6241820755) (lf 3490067) (lf 128655343566906))) (node (node (lf 13356032135) (lf 8929061900174174208146) (lf 995415378645057692) (lf 3342697)) (node (lf 14161207443) (lf 614467) (lf 15906726059) (lf 105563317338136)) (node (lf 106113677893785) (lf 13758980237) (lf 16712114389) (lf 1335397)) (node (lf 11611234445) (lf 48934106587207) (lf 3326245) (lf 1687619))) (node (node (lf 10403029131) (lf 100617260679318) (lf 133606435250403) (lf 3359091)) (node (lf 819738705199775878) (lf 118211393167559) (lf 15906480301) (lf 100066027552796)) (node (lf 1482915) (lf 62128917192721) (lf 1999084) (lf 117659421818926)) (node (lf 792729753094504590) (lf 53332287348761) (lf 3391803) (lf 16242032754))) (node (node (lf 112710479126669) (lf 16711491737) (lf 1612345298024710182) (lf 3416479)) (node (lf 32437673631771) (lf 5436416009) (lf 62129722499121) (lf 12214255646)) (node (lf 8486285992611741450374) (lf 63227757748243) (lf 3227907) (lf 12214599734)) (node (lf 106114751783081) (lf 1117012018828214424) (lf 3342661) (lf 131956025983066)))) (node (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (lf 92484965266054652776169490) (lf 53332555817037) (lf 3490145)) (node (lf 7674638256168252850316) (lf 35738222026797) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 121506572230797) (lf 129206509461643) (lf 134156727763122) (lf 12483584058)) (node (lf 129205167038635) (lf 7852466261) (lf 3490073) (lf 12885450816))) (node (node (lf 9740205152083120300038) (lf 7852236853) (lf 6376087639) (lf 3457387)) (node (lf 1220629) (lf 1679561) (lf 15772442795) (lf 119856968712216)) (node (lf 105563922071704) (lf 15906480269) (lf 66528306077785) (lf 15704809578)) (node (lf 15906218125) (lf 119311441748119) (lf 3457327) (lf 15435874371))) (node (node (lf 11476787339) (lf 12953510057) (lf 860261) (lf 3539315)) (node (lf 963870385950048390) (lf 127008023109831) (lf 1974479) (lf 117658213859356)) (node (lf 1876141) (lf 114912858284177) (lf 16376496348) (lf 15369355310)) (node (lf 35737416622121) (lf 66526426865689) (lf 3277117) (lf 14362124374))) (node (node (lf 25839664226311) (lf 1531963) (lf 15504007335) (lf 3441023)) (node (lf 32437673615379) (lf 13490512009) (lf 13577380161132188794928) (lf 1687582)) (node (lf 7046832169) (lf 120410953392339) (lf 3350935) (lf 128655075131446)) (node (lf 132504104607917) (lf 51133398212635) (lf 3162443) (lf 1876064)))) (node (node (node (node (lf 10134560903) (lf 133056611369066) (lf 10134560903) (lf 10134560903)) (lf 133603213615283) (lf 12839352759550854397980) (lf 3309923)) (node (lf 5570207763) (lf 11658630518499183001628) (lf 59930565173323) (lf 136349106503696)) (node (lf 990879889489084564) (lf 1679437) (lf 66528306159701) (lf 1687587)) (node (lf 8633913991695816810658) (lf 14832804051) (lf 3440927) (lf 12885688384))) (node (node (lf 110511187435657) (lf 1499191) (lf 12987084341976450695256) (lf 3342701)) (node (lf 954862087250813074) (lf 1876173) (lf 62129722712109) (lf 126454038577176)) (node (lf 811043) (lf 14027448519) (lf 1693423836756508760) (lf 16241680498)) (node (lf 26941189316623) (lf 118761685926038) (lf 3277107) (lf 14362984534))) (node (node (lf 13624500363) (lf 16711606441) (lf 1908965) (lf 3342709)) (node (lf 88520954929301) (lf 1035941177416278150) (lf 1925295) (lf 126454307012636)) (node (lf 56628003282983) (lf 941365585509941392) (lf 8658034785) (lf 133052584837166)) (node (lf 62125695688721) (lf 66526426767385) (lf 3506497) (lf 131955757547606))) (node (node (lf 9961448974183116652550) (lf 32439015923739) (lf 1908841) (lf 83572547584016)) (node (lf 102814874558611) (lf 14564270217) (lf 1085497268139327664) (lf 827422)) (node (lf 11879653513) (lf 120410953375891) (lf 3547567) (lf 105565599039546)) (node (lf 132503030800529) (lf 12765570287955624935450) (lf 3162451) (lf 16241279072))))) (node (node (node (node (node (lf 1204359) (lf 15705350250) (lf 1204359) (lf 1204359)) (lf 63225610018867) (lf 120410684874907) (lf 3490139)) (node (lf 783705509597364358) (lf 102816351084699) (lf 66527500754985) (lf 100065222246416)) (node (lf 120409073868939) (lf 12175256454401242972170) (lf 1666395641519685682) (lf 16241279006)) (node (lf 58827026571307) (lf 1089990970819895442) (lf 3326223) (lf 12483076154))) (node (node (lf 13355835527) (lf 6863008549520194945170) (lf 14832853149) (lf 3457383)) (node (lf 14161191059) (lf 12953460897) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 1288081172555055118) (lf 7315628109) (lf 136905641320629) (lf 14631067738)) (node (lf 7315267629) (lf 16443482325) (lf 3227941) (lf 131954281152576))) (node (node (lf 5033287691) (lf 12282388647) (lf 63229100089443) (lf 3482023)) (node (lf 118209782161559) (lf 56630687883271) (lf 15906726061) (lf 10469228572)) (node (lf 434217) (lf 53331750395921) (lf 136905574121688) (lf 105564793733166)) (node (lf 1360112928808026126) (lf 53332287348821) (lf 3473719) (lf 15436726374))) (node (node (lf 112709673787531) (lf 12953395353) (lf 1612345848116297798) (lf 3539321)) (node (lf 1269787) (lf 4899528713) (lf 1974385) (lf 286750)) (node (lf 100617059360903) (lf 63227623530515) (lf 3162371) (lf 13825916982)) (node (lf 91882494649641645356941328) (lf 136903762043033) (lf 3227973) (lf 15369715802)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 63225878470707) (lf 120410617757850) (lf 3375457)) (node (lf 6493974569610265067656) (lf 102816283967642) (lf 136905372803273) (lf 117657408552976)) (node (lf 51129237069845) (lf 120410282221707) (lf 133605898215603) (lf 12214255651)) (node (lf 58827831861259) (lf 7852433491) (lf 3178773) (lf 131953878499386))) (node (node (lf 7305658333200028598407) (lf 4094074931) (lf 6510338139) (lf 3359083)) (node (lf 12013756563) (lf 680003) (lf 130307900334251) (lf 10201096216)) (node (lf 106113677893777) (lf 14832771277) (lf 16712114357) (lf 15435874339)) (node (lf 15906218155) (lf 1540282755513507922) (lf 3359023) (lf 14362001475))) (node (node (lf 11476770955) (lf 12953510069) (lf 1053968771944571042) (lf 3391859)) (node (lf 963853893275631750) (lf 113812943986823) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 1417385) (lf 12396716465226405969936) (lf 1999068) (lf 119858445107246)) (node (lf 1450033) (lf 66526426882073) (lf 3473723) (lf 16644685944))) (node (node (lf 918828892453707914) (lf 864791196094234776) (lf 15638257891) (lf 3359103)) (node (lf 50029859676187) (lf 14027399367) (lf 62129454063665) (lf 12482723870)) (node (lf 1384489) (lf 63228026183699) (lf 3260675) (lf 12214640694)) (node (lf 106114751783057) (lf 1794139) (lf 3162439) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 133056342933606) (lf 2617368583) (lf 2617368583)) (lf 92487031319405306755432466) (lf 53332555816989) (lf 3514795)) (node (lf 7674638256168252850312) (lf 35738222026781) (lf 9150634525732254580904) (lf 128652524994576)) (node (lf 121506840682637) (lf 129207314768011) (lf 1099011914909499570) (lf 12885426211)) (node (lf 102816082649227) (lf 7852499029) (lf 3391773) (lf 13825998912))) (node (node (lf 84122371432583) (lf 1482931) (lf 6376087583) (lf 3539307)) (node (lf 46731190509587) (lf 1745097) (lf 1062978719843958954) (lf 10201333784)) (node (lf 319523) (lf 8707854109071898132620) (lf 13872528070710125199448) (lf 16107044899)) (node (lf 1062946280693907596) (lf 119311441649815) (lf 3506479) (lf 15704342595))) (node (node (lf 13624270987) (lf 12953510041) (lf 893029) (lf 3178869)) (node (lf 1253401) (lf 118211393151111) (lf 1974447) (lf 119857237147676)) (node (lf 1026919682631073954) (lf 132505178595473) (lf 1056863) (lf 126455514972206)) (node (lf 62125695688745) (lf 66526963769417) (lf 3350935) (lf 15369683030))) (node (node (lf 25840603766799) (lf 33539064487979) (lf 127008828350631) (lf 3473791)) (node (lf 32437673615371) (lf 14564335817) (lf 13577380161131920359472) (lf 14362001438)) (node (lf 7046766601) (lf 133605092925651) (lf 3449251) (lf 131953610063926)) (node (lf 132503030833297) (lf 50033349713947) (lf 3195211) (lf 15435874400)))) (node (node (node (node (lf 11208302727) (lf 136355146301546) (lf 11208302727) (lf 11208302727)) (lf 102816619585683) (lf 14832853205) (lf 3342691)) (node (lf 3422773267) (lf 1581121) (lf 59930565173291) (lf 85772107743256)) (node (lf 990879889489084556) (lf 5436448843) (lf 66528306159669) (lf 1687715)) (node (lf 8633859947400709554314) (lf 16443416787) (lf 3473695) (lf 12885729344))) (node (node (lf 900812294652502150) (lf 170427993702438) (lf 12987084341976450695248) (lf 3285391)) (node (lf 100615582834835) (lf 1876181) (lf 13429720636300764741676) (lf 128653061865496)) (node (lf 1368227) (lf 13893198023) (lf 13872528070710125199448) (lf 16643981347)) (node (lf 25841409253391) (lf 972895731106496662) (lf 3309875) (lf 14631419994))) (node (node (lf 7453250302387237781643) (lf 16711606425) (lf 1941733) (lf 3252619)) (node (lf 84122774184073) (lf 1035945575462789254) (lf 1892559) (lf 128653330300956)) (node (lf 30239724199943) (lf 1728595) (lf 8658034753) (lf 136351119769646)) (node (lf 62126769446957) (lf 136903762043093) (lf 3522881) (lf 133055269191766))) (node (node (lf 113809185431691) (lf 1414163272303001642) (lf 66528037642343) (lf 85771570872336)) (node (lf 102814874558603) (lf 8560262142083443769480) (lf 1990771) (lf 1875998)) (node (lf 1384585) (lf 133605092909203) (lf 3383707) (lf 13825949754)) (node (lf 8855301943827497320616) (lf 12765570287405265141786) (lf 3342675) (lf 16643981408))))) (node (node (node (node (node (lf 1335431) (lf 16107044965) (lf 1335431) (lf 1335431)) (lf 63225878454323) (lf 120960977617098) (lf 3244381)) (node (lf 1187857) (lf 12550815914) (lf 66528037642281) (lf 102264245534736)) (node (lf 837755303000948874) (lf 120410416455883) (lf 1666395090623021106) (lf 16643981342)) (node (lf 32438747488267) (lf 1089990970954113170) (lf 3490065) (lf 15369453626))) (node (node (lf 11208417415) (lf 8929061901273753084066) (lf 14832803997) (lf 3539303)) (node (lf 10403111059) (lf 12953452704) (lf 15906726115) (lf 100065759117336)) (node (lf 157236471259150) (lf 14832738507) (lf 16443662549) (lf 786467)) (node (lf 7315365933) (lf 16443416725) (lf 3260709) (lf 133053792796736))) (node (node (lf 5033385995) (lf 12282388631) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 118209782145171) (lf 12027664485213765386246) (lf 16175177933) (lf 10469269532)) (node (lf 10773348927599370633250) (lf 62128917192777) (lf 16443613405) (lf 11677491246)) (node (lf 11745452199) (lf 53332287348809) (lf 3506487) (lf 15705161834))) (node (node (lf 95118293049483) (lf 16711688361) (lf 1612345848116297766) (lf 3187075)) (node (lf 17044376608787) (lf 5973352521) (lf 62129722695761) (lf 1335326)) (node (lf 127005875298439) (lf 63228026216531) (lf 3187075) (lf 117659958689846)) (node (lf 106114751783085) (lf 136903762026649) (lf 3260741) (lf 126458467762266)))) (node (node (node (node (lf 89070240874630) (lf 16644874360) (lf 89070240874630) (lf 89070240874630)) (lf 63225610002451) (lf 1810525) (lf 3440993)) (node (lf 7674566190327676371080) (lf 102816283967642) (lf 136904835670185) (lf 119856431841296)) (node (lf 10478164980977407000588) (lf 129207314800843) (lf 134156727894226) (lf 12215148598)) (node (lf 102816082665643) (lf 5704933397) (lf 3227925) (lf 133053390143546))) (node (node (lf 1122313) (lf 3557187605) (lf 6510338135) (lf 3391851)) (node (lf 14161240211) (lf 811075) (lf 130307900137643) (lf 13825671192)) (node (lf 106113677861009) (lf 15906513101) (lf 9150688575524852891828) (lf 15436374118)) (node (lf 11879686285) (lf 1540282755513507910) (lf 3408175) (lf 14630469699))) (node (node (lf 13624254603) (lf 12282405017) (lf 1089999767986790562) (lf 3424627)) (node (lf 963870386017198226) (lf 127008023060679) (lf 1974507) (lf 105563585773596)) (node (lf 1482921) (lf 114912858316945) (lf 1933532) (lf 11677728814)) (node (lf 35737416622125) (lf 66526963769429) (lf 3522875) (lf 119861129461846))) (node (node (lf 1171471) (lf 1116992775226982552) (lf 128108608643271) (lf 3383707)) (node (lf 32437539397651) (lf 14564270279) (lf 13577380161132188991568) (lf 12885426206)) (node (lf 3288670247) (lf 102157552558725185994768402) (lf 3293443) (lf 15369420854)) (node (lf 132504104607919) (lf 51133398278219) (lf 3211591) (lf 136354072559706)))) (node (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 102816619602099) (lf 53332555767837) (lf 3539297)) (node (lf 1204243) (lf 35738221977629) (lf 9150666052578913616040) (lf 131951059927056)) (node (lf 720662262378037388) (lf 1053955576194228362) (lf 133605831098546) (lf 12886237248)) (node (lf 129205167055019) (lf 6241820693) (lf 3359007) (lf 117660629778496))) (node (node (lf 92918464454791) (lf 16443154611) (lf 6376054815) (lf 3178861)) (node (lf 46732801187861) (lf 1876169) (lf 1941613) (lf 10201374744)) (node (lf 352291) (lf 114912858300615) (lf 1693423836756607080) (lf 16107462768)) (node (lf 1433647) (lf 118211661586583) (lf 3522863) (lf 16107044931))) (node (node (lf 11476885643) (lf 16711688375) (lf 958565) (lf 3277173)) (node (lf 153937533673492) (lf 127008023044231) (lf 1925351) (lf 10469769244)) (node (lf 1368103) (lf 132505178579089) (lf 25636634718) (lf 128654538260526)) (node (lf 35737416622097) (lf 53332287234073) (lf 3375425) (lf 126458199326806))) (node (node (lf 25840603750411) (lf 33539064487963) (lf 15503777959) (lf 3506559)) (node (lf 50031738740763) (lf 15638077641) (lf 16175177937) (lf 14630469662)) (node (lf 1384615) (lf 133605361361107) (lf 3482023) (lf 133053121708086)) (node (lf 106114751733905) (lf 12765570287955625001034) (lf 3244363) (lf 15704342624)))) (node (node (node (node (lf 13355786375) (lf 133057014022256) (lf 13355786375) (lf 13355786375)) (lf 133603213631667) (lf 121510733455517) (lf 3359079)) (node (lf 5570256915) (lf 175930450911292) (lf 1630362445917470794) (lf 10200793112)) (node (lf 990878240020267148) (lf 6241755211) (lf 13724904574675183108148) (lf 14362001443)) (node (lf 8633913991695749628042) (lf 14295916693) (lf 3490079) (lf 15369502784))) (node (node (lf 1138699) (lf 20804198450) (lf 12987084341976450662480) (lf 3375473)) (node (lf 118207768879251) (lf 125358554317000) (lf 13429734148748914294828) (lf 131951596797976)) (node (lf 1400995) (lf 936862535504150670) (lf 16712114409) (lf 16644333688)) (node (lf 1360113478899417126) (lf 118761685827734) (lf 3359031) (lf 1687648))) (node (node (lf 1155085) (lf 12953493657) (lf 2007269) (lf 3375481)) (node (lf 10268893333) (lf 1646665) (lf 1892527) (lf 131951865233436)) (node (lf 56628540203047) (lf 50033618231379) (lf 8657969249) (lf 102266795671606)) (node (lf 35737416572945) (lf 119311441764505) (lf 3547567) (lf 136353804124246))) (node (node (lf 96216999387271) (lf 1414163272303001626) (lf 62129454243913) (lf 9663922192)) (node (lf 120407060603019) (lf 1663051) (lf 63228563054643) (lf 15435874334)) (node (lf 1908905) (lf 133605361344659) (lf 3211529) (lf 117660227125306)) (node (lf 8855301943827497287824) (lf 121510733439179) (lf 3424599) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a412c3790771 0x1d12413c69103b6 0x1a22414c1db03c6 0x20a6414868303b2) (w 0x20ae15482af08c9 0x20b609a813b08cd 0x702417c2f5057d 0x19bc30f483180ea)) (q (w 0x165e33785969067 0x1ff241ac6630b61 0x1aea41bc7f508fa 0x19bc2eb483987b2) (w 0x1fe41ec86be9077 0x3dc091483d9042 0x1c1c3c8842d107f 0x29c14448418fde))) (q (q (w 0x17762bd85dc9087 0x20e640b88390fe9 0x167c15185790bb5 0x211e0728288908b) (w 0x1764424c6630cc1 0x213607b87829097 0xafa427c2f507d5 0x19bc2d643e387c6)) (q (w 0x2146331860e8b5b 0x214e21f86618cc2 0x11f429a48558a72 0x1f9c07b878890af) (w 0x216e2cb860c90b3 0x19b42ab485d824e 0x19bc32f485f8afa 0x218e337866c90c3)))) (q (q (q (w 0x10fc432c5570c1a 0x204c1a5869290cf 0x1c0c1a5867e90d3 0x17a430585a890d7) (w 0x1892436c2b1028e 0x21c6235886f8aee 0x155c431c8630cbd 0x16fa43ac85710e7)) (q (w 0xde4203486190c2 0x21e6337863e90ef 0xd4c15f487b8cda 0x15ec2d0487d869e) (w 0x179432e863890ff 0x161a25ec2b1097a 0x57c0df45878c2a 0x220e2d6863e9103))) (q (q (w 0xa8a442c21f050d 0x105436f488783b2 0x19dc2ab48898fd6 0x155c2bd86788cef) (w 0x16722d0c5a11117 0x1b7a446c5b30c8a 0xd2c21f488f852a 0x224e06183be9123)) (q (w 0x6d244ac0f70249 0x20c03e804903fe 0x126005815500a6 0x7fe21684310ded) (w 0x7fc3f084350df1 0x1bde0c481c083ff 0xa8a44bc6e90dda 0xb4c34948998bae))))) (q (q (q (q (w 0x88c007489b8d1a 0xbd41df489d8282 0x21e430f489f85da 0x21e623b83be8c3f) (w 0x892450c88d0249 0x6b42a548a3846a 0x163e32e858e914b 0x552453c5230a25)) (q (w 0x1c8400748a984be 0x22b630a86129157 0x15d42e148af8bb6 0x172e33585ca9163) (w 0x3a392c725001d 0x1ca400747178e2e 0x1c4e389800e9167 0x16ac15885730bd5))) (q (q (w 0x19ce3398556916b 0xa9a445c88b0b91 0x22a245bc54f0362 0xc1c20548a984ca) (w 0xf7c1f148b98842 0x22be45782a087c7 0x152a45dc5770b65 0x22fe22e88bd88be)) (q (w 0x23063ca84e10e89 0x902461c66f0b7d 0x230c2eb48c590c2 0x9042bc85c69187) (w 0x117c2a448c78b3e 0x198c2ff48c988ba 0xebc466c59b1197 0x2346458859a919f)))) (q (q (q (w 0x234e27a857b0c91 0x19d2387c70f001d 0x155c2d988d58c8a 0x16da46bc1c30b67) (w 0x79c15348d98af6 0x237621082be91b7 0x1dac3b383c90ef1 0x23862bc859e91bf)) (q (w 0x167c0e185790b69 0x1f5439081548af3 0x1c862f082b08b3f 0x238e09f8141050d) (w 0x22a647188bf1151 0x15ce0a385730b55 0x1be22d5c3110815 0xa1a217c437085e))) (q (q (w 0x1832471c28900ae 0xeea472c1c30b5a 0x50412548e786f6 0x148c28848e9827a) (w 0x23b6335860291d7 0x1c1a477c5230a89 0x1ff2478c6f90ab6 0x1ea2479c5590abe)) (q (w 0x1ff247ac79b0ab6 0x23d647a85630aba 0x170a090c5790241 0x7cc1534579906a) (w 0x23de4678126906b 0x1f9a47cc311080d 0x19b247dc81506ce 0x19b62ab82a11076)))))) (q (q (q (q (q (w 0x20ee3c482950db5 0x49a47ec47d08d1 0x187c27a4845908a 0x1c2e385800e91ff) (w 0x3a474c8e9001d 0x10c437a471d8e3a 0x1bfa480c42f0fa2 0x1c02481c7f50862)) (q (w 0x241e3828905888a 0x1fec484c4450fed 0x1fca483c9070862 0x1b9a485c6fd0862) (w 0x1f82394c7290862 0x143a486c6d701da 0x49a487c45908be 0x5aa488c1c3111a))) (q (q (w 0x3ac36d416b827a 0x49a489c7890dfe 0x156c41049158b42 0xa1a479c8f30ff2) (w 0x15dc3214917842e 0x1d2c1e4875c8c87 0x18b6337862c9233 0x246e0a6815104dd)) (q (w 0xa8a48ec2890f05 0x220c278491f83ae 0x2486331864e9107 0xc5a325c66f0c95) (w 0x19be204840d064e 0x1f9a491c2d50059 0xafa492c76902be 0x1702493c2fd06e6)))) (q (q (q (w 0xa22494c64d0cd6 0x15e40e2492b846a 0x24b633385648af3 0x24be0a380010b46) (w 0x14e20c5c1850316 0xf6429c49318a36 0x1936335864c9267 0x71249ac64b0cbd)) (q (w 0x159400049378312 0x218429d45658ace 0x19ac2d745678482 0x1e440c4875c90c3) (w 0x24ee0af81c49273 0x11aa2bdc57b0b9d 0xa3c3c145cf82be 0xd2c0ed84f4927b))) (q (q (w 0x14ea4a0c555127f 0x10c4379494388fa 0x7fc18789458f7e 0x252628c8548928f) (w 0x1ad24a5c5190a99 0x1baa4a6c69f0862 0x23724a7c76b0862 0x254620388dd883a)) (q (w 0x1d3c41388830381 0xdec20648838aaa 0x1ca400749538206 0x25561d1852e8e53) (w 0x1532461c8c3047d 0x12dc4a44957846e 0x100414549598a02 0x1d3c21886e892b7))))) (q (q (q (q (w 0x257e207894a92bb 0x23724b0c1030811 0x259620389638596 0x259e3fb84310e01) (w 0x9fa319c6450c65 0x19ac3174645841a 0x152a4b5c5c112d3 0xe0a4b6c4b70a32)) (q (w 0x1114252496f873a 0x25ce25b854e92e3 0x129432786630c61 0x15ec13e464f8a02) (w 0x25de321894092eb 0x12940e088610c5d 0x21861d2854e8c5f 0x17ca2fdc6670bf5))) (q (q (w 0x14ac2a645f38cce 0x1d640eb869692f3 0x25f60db81d912f7 0x250a4bdc82912f5) (w 0xb2c1df497f8aaa 0x260e1bc840c9303 0xf02311c6630c45 0xafa4c2c0270056)) (q (w 0x227c1dd89878742 0xac19f489f865a 0x127427849898046 0xafa4c5c1bf08ce) (w 0xf024c6c3a305f6 0x804125498f85aa 0x264e0a682709323 0xa3a4cac39b057d)))) (q (q (q (w 0x11143d149978402 0x256424f49998f42 0x16c4312898a9337 0x15f42ba85770c7e) (w 0x9042df85c30b8a 0x15d60af855508fa 0x124a2bbc23504d9 0x15d22bec54502fe)) (q (w 0x234c2db457583b6 0x5ae0bb816a8b6f 0x1a8c00745bf8496 0x449685e08b87) (w 0x136c22645e18562 0x82c49746a389be 0x23fc23348d38406 0x23fe2aa847d02be))) (q (q (w 0x9ba0a4c149001d 0x1442496c2a702f2 0x87c125498b8886 0x267e1d18548933b) (w 0x134c34581d70e91 0x1164226497b92f6 0x22be457843a889b 0xa22323c6150c8d)) (q (w 0xf8c44949a1843e 0x268e1d2850e9127 0x15124d2c3770812 0x1512247c48f07c2) (w 0xbbc1dd49a782fe 0x1d434249a98782 0x216c21d49ab8e82 0x26be20789ad8246))))))) (q (q (q (q (q (q (w 0x10224d8c40701ca 0x48a4d9c40d064e 0x87c28b49b5886e 0x26e63358598936f) (w 0x218e2ab88630a71 0xc5a4ddc8650875 0x26f6204840700b2 0x26fe11f88d1024d)) (q (w 0x270611b850b0a5d 0x270e252827b0a0d 0x7e00f82f30079 0x1782301c9b90c05) (w 0x48a1afc36906be 0x214c29d436981d6 0x21b2429c47d07b2 0x184a4dcc361040a))) (q (q (w 0x87c28846138c8e 0x11fc1a384ee8c8f 0x51c1c988b4938b 0x222e445823e916b) (w 0x8fa4e3c5a10245 0x214421d48d191a2 0x233409345ff8bfe 0x233c0914851875a)) (q (w 0x233e2d0883e919b 0x1532338c6710aad 0x103c2a649c98742 0xac24e6c9bb1397) (w 0x235431245eb8bd6 0x1d6423e84650aae 0x180630a86008c4b 0x155c141857b0cf1)))) (q (q (q (w 0x17262ef85c891ab 0x273e1dc80290775 0xee201bc0370121 0x23524e8c9cf05b6) (w 0x21ec2ab49d381ee 0x275623e846490f7 0x183e30788cb0759 0x275e29282190a21)) (q (w 0xac24ecc39b0a99 0xe744ec45e58bca 0x276e291850e93b3 0xa0a4eec5230a91) (w 0xf0c4dd49df81ee 0x152a4f1c40f13c3 0x17a415849e58a46 0x279e26c87488bd3))) (q (q (w 0x1a9225ec1a50979 0xf0c1ec83bb017e 0x181630a860493d3 0x1d624f5c1050819) (w 0x18943aa49ed90ea 0x27b64f687548c4b 0x10f24f7c40f1375 0xb4c1dc486590ca)) (q (w 0x11360a1844c93e3 0x5a2115c1410455 0x117c2974169827a 0x113e0a1844e8a5f) (w 0x66a114c1410451 0x4fc0ce419b827e 0x89e0a08226833b 0x67a112c1410449))))) (q (q (q (q (w 0x1174266419f827e 0x124622d8490899b 0x125a249c45b0925 0x116c24a449788b6) (w 0x228e0a088a2892b 0x25524c6c45f1319 0x50c351495588be 0x270622f89c08d47)) (q (w 0x147a42bc55910ad 0xaac182451f88ae 0x12262298488860b 0x852290c4570a41) (w 0x4e410942158272 0x12fe22a84be8427 0xdba1b8c2ad06e1 0xaa4164436f855a))) (q (q (w 0xb1e15482c68593 0x111a224c13b0891 0x156c49944478276 0x20fe21a883e9267) (w 0x22424bdc29d12f5 0x4dc0c548918abe 0x22be2b188ae8317 0x214a1afc2ad06bd)) (q (w 0x157444c48538ab6 0x26e615689b89133 0x22b7c56f0001 0x15a400045718ae2) (w 0x15ae2b580008ad3 0x28a000c56d0001 0x168c0a340a38b16 0x162e2d281468adb)))) (q (q (q (w 0x51a2d1c5a7028d 0x178c15841478b52 0xac62f382b08b4b 0x155a2d3c6790aad) (w 0x19ac2ca45578cea 0x164633185908b2b 0x28a2c9c6150b25 0x177c2c440a38c2a)) (q (w 0x16a633386188b13 0x17d22efc6670bd9 0x19a42b445e38cd2 0x169633485a48ad3) (w 0x15aa2c0c65d0b01 0x19742c5456b8cba 0x179632e85e48b17 0x168a000c63d0001))) (q (q (w 0x18f415845a38c7a 0x15be305856e8563 0x16122f3c60b0bd1 0x17542b845858baa) (w 0x4f609e800e8ae3 0x3a0a5c14b001d 0x4fc00741438286 0x5060a0800e827f)) (q (w 0x3a2eac719001d 0x1b9c00745e98e56 0x17d6397800e8bdb 0x3a305c73b001d) (w 0x1cfc00746158e6e 0x18f6399800e8c33 0x552007c681001d 0x2c0aa4007800e)))))) (q (q (q (q (q (w 0x3600681548017 0x111a0aac2af0891 0x11440aa4447855e 0x111e228844682ab) (w 0x1a8a224c459089d 0xe744e0444f88b2 0x198e09c89b88cbb 0x502333c2471145)) (q (w 0xa7a334c00b000e 0x1214436466b852a 0x15c0ce46758906 0x1405585be8cf3) (w 0x1a8e02b81088d03 0x175a373c0af0511 0x21ec279471990be 0x16f62b785bc8e57))) (q (q (w 0x268a397c5c9047d 0xe7428b47338736 0x2c41c047378a22 0x5542b8861c8e77) (w 0x1cfe38c82a28c3b 0x212e151884b0a75 0x1c2a4d1c5710bf9 0x26e6005800d000e)) (q (w 0x2124c5c2011315 0xd74204408580a2 0x27ce1d689c181ca 0xf024fac37d0781) (w 0x48c37449f785ae 0x27ee28c850093f3 0x2142314c5e70c51 0x29c38549fd879a)))) (q (q (q (w 0x1c2a4ffc3bb139e 0x101c20480a700b2 0x102a500c3bb139e 0x3944da4a0381ca) (w 0x281e1ae83ba940b 0xa22340c0b10d01 0x7341534a098402 0x9601283c09417)) (q (w 0x153a506c40f0a9d 0x1d4c4dc44c7898e 0x283e293854c9373 0x28462138429057d) (w 0x1d4c07686c90a9e 0x284e2b9863a8d93 0x1d3a4cfc3a1133d 0x285e1e18a159376))) (q (q (w 0xefc1dc80ab0709 0x286e15187449433 0x287629383750a1d 0x144250fc94b10c5) (w 0x86610c8a218a52 0x106a511c329062d 0xdba303c5e50c0e 0xdbe28185010142)) (q (w 0x13bc27a83250979 0xc7c24f44bd88fa 0xde4500431f864a 0x289616783b89403) (w 0x140c1b780a11345 0xfc29981630a02 0x1c2c3a0846508d6 0xee44e780c50582))))) (q (q (q (q (w 0x1c243a389e90776 0x1a941e783c90786 0x142c144436f87b2 0x183c21d49a38a9a) (w 0x27a625b85488c1f 0x152a513c1010511 0xb5c1df4a298a12 0x28ae100823e85af)) (q (w 0x28b6294821b0a21 0xa2a517c059051d 0x28ce0cc8a3181fa 0x28d606180bf0e15) (w 0x28de20580af0705 0x1b9a51cc4e90a6d 0x28ee1c186e78162 0x28f614481a90cf1))) (q (q (w 0x28fe15a82ed1431 0x2bc18bc3170815 0x29064de83830012 0x108e211841f057d) (w 0x102c1ae82ff1335 0x8d4115499b8812 0x9a43524a438496 0xf7415f4a458e8a)) (q (w 0x32416b4a4787c2 0xfa41f382be85af 0xe84196882e87cf 0x20be51b840687d3) (w 0x13ba51bc4c50a9d 0x9240b44a4992e6 0xefc23c802702ee 0x1532525c2cf02d3)))) (q (q (q (w 0x130c2a74a4d8a5a 0xa2c0568228949f 0x24842804a51850e 0x8741254a538ce6) (w 0x295e52782be94ab 0x283252cc60d0879 0x297624f8a5b896e 0x13ea52fc37f0a2d)) (q (w 0x12dc2a54a6183ea 0xcc4194840694c7 0x299421089dc94cb 0xafa533c379148e) (w 0xf2c21f4a69865a 0x144a535c25d0d4a 0x152a292c5250436 0x1cec2884a6d8992))) (q (q (w 0xc065473b8a1e 0x29c607b86e894df 0x15f2539c307105d 0x1d0253ac2b50a56) (w 0xc0c12b857102c6 0x139c151849f0e8a 0xdb42f5843d09da 0xc6c28c850106c6)) (q (w 0x11ac15f857d08fe 0x286416082cb08ca 0x1d543ac844514ea 0x136426e84d30eae) (w 0x1834311892112d2 0x217c33986710bae 0x1c243a387510ea6 0x285c3ad83ed0e92)))))))) (q (q (q (q (q (q (q (w 0x1f438543038e9e 0xb1423243638102 0x2742a2856508f6 0x111428085070a32) (w 0x141c118852088ff 0x11fc390470b8a02 0x13743ab87550602 0xfdc1fc804709b2)) (q (w 0xf1430286231242 0x26ec33b8673078e 0x1d2438487470ea2 0x286a180c75b06ce) (w 0x13142a5447f84d2 0xc0c180874a8e13 0xafa180c74f142e 0xae4539430392f2))) (q (q (w 0x25e626e87488e8b 0x14042d283931375 0xee4163835d0bde 0x119423382c10032) (w 0x188c3a587470ea2 0xee250dc6731242 0xbfc280835d12ca 0x139c2a2849f0a32)) (q (w 0xd0c1a38a1b08f6 0x25a421e84d30eb2 0x19cc338860d1242 0x13643ab844510be) (w 0x1d343a487530e96 0x151c2a249658eb6 0x1bc48a86e89437 0x29ce1608749067e)))) (q (q (q (w 0xbfc24f853f14c5 0x111423d846514e6 0x19c44b486730c46 0xa8c5224a638eb6) (w 0x10f44dd84ed0796 0x119442f860d0bae 0x2916339862314e6 0x1d02539c3ab1375)) (q (w 0x1204273866314d6 0x12ec16f8a7308ca 0xc1c24f82bf0972 0x14042818a4505fe) (w 0x29d453185450a32 0x1d443a984d30eb2 0x188c42f860d088a 0x19c44b486731242))) (q (q (w 0x1d544b284d90eae 0x198e3ad87490e9a 0x183433183410879 0x1d3c180897910be) (w 0x184c2794301942e 0x2596211840a8cc7 0x285e15a82cb1431 0x101a2a8c65d0aa1)) (q (w 0x198421d4a45866e 0x28644ec83b88cc3 0x1d5422286250582 0x26ec26983c30eb6) (w 0x1692312c75d0e92 0xb1c3ac85ef0686 0x119c00c843d09a6 0xd74280853308ca))))) (q (q (q (q (w 0x26ec1ea83cf06de 0x1d1c3a8862507da 0x217c30684450e92 0x1d5433989210c46) (w 0xdbe1d4875b0eba 0x217c32f89430eb1 0x246426985338eaa 0x1d5c3ae874906de)) (q (w 0x18962d285ee86df 0x1d3c4f3897906dd 0xad421543018602 0x7740f0857286df) (w 0x298e19389869287 0x29ae29183ff0a99 0x29ce15381f11151 0x29de1be80c70775))) (q (q (w 0xbfc53583f70e99 0xd2c3418363067e 0x217c33b8a590c0a 0x2c41ae87590e92) (w 0xbc417b850f0a22 0x279c4bc857d089a 0x1d4c3ae85230a8a 0x28541e183010e9e)) (q (w 0x49c0b1807a94b3 0x1ba43a0803f08d2 0xee40628a350582 0xcc44d144698776) (w 0x29c437487430d92 0xbfc19f82cb057e 0xfe41fb836301ca 0x1614234835d06fa)))) (q (q (q (w 0xd2c1a186830bd6 0x1d443a988650682 0x113450e847d0e8e 0xf541e7875513ce) (w 0x19dc30288e10eb2 0xf6435286730c46 0x1d241e185311232 0x258c500436392f2)) (q (w 0x1d321fbc753104a 0x14c448c83f706c6 0x1d2450a83c314b2 0x1d2426983010e9e) (w 0xd8e19389948603 0x84a1fbc8730a75 0x80428342138b76 0x16162f3865888d3))) (q (q (w 0x153a2ddc3990709 0xfcc52e46838652 0x1d5c222874d13f2 0x19dc33888e112d2) (w 0x1d244f384dd0eaa 0x2922364c3010eb6 0x127a374c85f0c7e 0x101c3a1c2ff12e6)) (q (w 0x1d36222840f06ba 0xe542c2c5850e15 0x14cc1a3874d0a02 0x25a4326843f063e) (w 0x111442f86710c1a 0x136426987570eb2 0xc043a787470ea2 0x25e43aa87490d92)))))) (q (q (q (q (q (w 0x23e44ff45338eb6 0x1194274847e8e9b 0xbfc385849f0756 0x179c352882f0cb2) (w 0xf241e383cb14ea 0x1d443a9874b1232 0x11143ac83c30e8e 0x14021d5c7550eb6)) (q (w 0xeac3a6835d1296 0x1934311831f1336 0x19c433985d712d2 0x134c3ab844510be) (w 0x14cc1e1839109b2 0x1d6c36489790eaa 0xc04207874f0e92 0x148c4f6875c8757))) (q (q (w 0x11f4374447f8a32 0x1d5421c840f0eb2 0xc02299c3010e9e 0x14cc3ae43019396) (w 0xeae1d5852308fe 0xc0223fc2b90999 0x1d2426e84d30756 0x14ec27682a28603)) (q (w 0x22b442485d7087e 0xeae33b867310be 0xd2c448861309e9 0x14ce291854c89db) (w 0xa22309c3670759 0xd9c42846a5913a 0xde416583b88d93 0x1d36296854a8dd3)))) (q (q (q (w 0x1d462a483e90a89 0xa023a9c3e90a9d 0x134c3ac47558af6 0x1d3c3a483010abe) (w 0x1d3e0d8854a8603 0x198e1a586631121 0x4f2078c0f107f1 0xefa3abc0270156)) (q (w 0x654145475985aa 0x3cc07a857090a3 0x73c0e9856c90e7 0x25e6148829e9233) (w 0x26560e781d3028d 0x1dbc006800b0e1d 0x272e080828a9347 0x143a4d1c0071345))) (q (q (w 0xe024f3c3a30732 0x2bc20349ed8732 0x86c14349f98816 0x268e3b789a293ff) (w 0xa22500c1f1054d 0x158c33b4a158446 0x24c0bd801e946b 0x11f4425401f811e)) (q (w 0x212442b484b83b2 0x1c3c44e8a5e9493 0xa2c056828694b3 0x3b421a812494bb) (w 0x29c6028872894d7 0x25fc53cc4d30e05 0x12dc24f86311092 0xbfc1e184450a9e))))) (q (q (q (q (w 0x1c1c4a389670806 0x7fc4a28307148e 0x29ee218890b1202 0x1464499872f0cc9) (w 0x1c1428b850f0402 0x251c230844d14f6 0x25345238707080a 0x7fc4a2830707c6)) (q (w 0x2536218890b1202 0x253453dc4dd0dfd 0x253a4a6c431128a 0x1d4c1df4a7d9322) (w 0x2514485890105aa 0x194c4a485008ea7 0x1d4e19787529293 0x17c4a485890111))) (q (q (w 0x253a02fc34b066a 0x57c53e40898496 0x236432581c30a0e 0x17a2c4c6490c7e) (w 0x162427984b711ba 0x20433f834b03b6 0x1d4c19f898900de 0x1be448585550566)) (q (w 0x1c0c382835d05aa 0x241c270895d09a6 0x7fc4c7837909b2 0x251426e89031202) (w 0x76c2c4894080bf 0x262403780810cfe 0x1c1c427847d067e 0x241c02f8a4707c6)))) (q (q (q (w 0x1364381890312ba 0x242c26984dd09c2 0xd7416a83bf0df2 0x263c1bc870506e6) (w 0x17e48081ff128a 0x16261e0889f1489 0x7fc15f837312a1 0x253a3a9c90b1202)) (q (w 0x29c4a687290192 0xcdc1dc83e90812 0x25142c487530622 0x242c15f83730df2) (w 0xd3c1a981ff1202 0x29c3944589928a 0x263c010833e8ea7 0x242c4a8489f85aa))) (q (q (w 0x1d4c206494983fe 0xb2c1e0833f00fa 0x2514480889f1292 0x27ea4a4c58903fe) (w 0x1284318854d1242 0x1bb4318c4b70312 0xd742008105066a 0x241c03288b913f7)) (q (w 0x136415f895d12ce 0x1f419f82cb09c2 0x251426e89031216 0xde438283730b12) (w 0x291648081ff1292 0x29f616a8081067d 0x24040ff837b1291 0x252452287289293))))))) (q (q (q (q (q (q (w 0x16244a2890114fa 0x291646e84089293 0x25fa53fc4d31289 0x240c4ae815f118a) (w 0x23164a284dd09c2 0x1c1c1e18a7f0e06 0xc1c48083b9148e 0x242c0ff89451292)) (q (w 0x31c06487289503 0x2a044a74a839202 0x252418883c11506 0x24044a282cb03fe) (w 0x25a4326899a9503 0xbf452387069337 0x253a542c47b08fa 0x57c4918a879506))) (q (q (w 0x1884542846702ae 0x240c4ae89071336 0x20401c84dd09c2 0xde41ff87290e0a) (w 0xb2c540837b080a 0xc1c2c489011216 0x259c4a281ff0622 0x29fc3818949128e)) (q (w 0xf044a68a868b13 0x7fc18889010772 0x197c4bf4923928a 0x241c23e84651066) (w 0xf0c230844d143a 0x7fc48083730776 0x20cc16986fe9067 0x29c1dd83dd0e0e)))) (q (q (q (w 0x248c16082d50e52 0xafc46e83730812 0x1be4480890b0b12 0x25241888307128e) (w 0x29fc381894503fe 0xcfc44f808487bb 0x1384203840d07d2 0x12dc25040858772)) (q (w 0x252626c89448b13 0x22d24bfc2370451 0x12e425d823102ea 0x141c04584411282) (w 0x22b431f84a10a02 0x16b44b4864d0b0e 0x155444b85af0b6a 0xd2c37d86f10dca))) (q (q (w 0x22e376818903b6 0x2d407782110145 0xc142fb856b0bca 0x1464280864f0ca2) (w 0x11f425c87070ea2 0x1b942aa894109e6 0x76c1a586fb0de2 0x162c2fb40a38312)) (q (w 0x12ec1828231016b 0x1404283815b0972 0x192c0df84a1094a 0x192431f88d90c5a) (w 0x3bc17b80a281df 0x22c0378073067e 0x1bec37286ed0312 0x8a2039c2df03b6))))) (q (q (q (q (w 0xefc2968289048e 0x11f43838a470a8a 0x265c283408b88f6 0x18fc077864b0302) (w 0x1bec372808b1282 0x13ca045c1db0e0a 0x624051c4b701de 0x1b1404586ed00e6)) (q (w 0x100446e8421084a 0x1b941f68555081e 0x1c141bd835d0df6 0x1ce0ed834b06f2) (w 0x1bb40c480a30a9d 0xfc039840b020a 0x1bec37283ed0aaa 0xd2c1bc870506ba))) (q (q (w 0x24a4120407383b6 0x22e2a285190a02 0x11ec4a0861f08cd 0x57c2ba87070116) (w 0x17c06483b3129e 0x1c0c4ae80730e52 0x251448584d309c2 0x259c1ee867f0df2)) (q (w 0x241c382837b06ba 0x252448081ff06f2 0x27ec197854e80bf 0x1c144b3840b0096) (w 0x1ca44a48379120e 0xafc46e837b05aa 0xdcc4a2805f0596 0x17e48581ff1202)))) (q (q (q (w 0x17c039c4e112b9 0x13844a2405f928a 0x76c4b984f28147 0x190453c85550696) (w 0xffc051895d1336 0x1c14483805f080a 0x1be44a2890106f2 0x259c0ff83dd0cfe)) (q (w 0x1d4c1dd405f9292 0x1024491894d05aa 0x251448088f9080e 0x20cc38340a383fe) (w 0xb2c5418303057e 0xc1c491894f0582 0x23e420384090146 0x1be44a289011216))) (q (q (w 0x1c0c02f894903fe 0x2a144bb86108147 0xf0c1f482fb0882 0x237421082cb0772) (w 0x1c0c1a580a3081e 0x2404485855514fe 0x19fc37c81ff128a 0x2514039805f07ba)) (q (w 0xefa02fc94514f6 0x1022039c3b90eae 0xcf44a840a38742 0x240448583c10596) (w 0x1ff2077c94503fe 0x5d61e18a47118a 0xcf454183b9129e 0x242c4d9840d0622)))))) (q (q (q (q (q (w 0x134c3fc81ff1202 0x3bc02f8431128a 0x110603e872887bb 0xfa4042833f113e) (w 0x2514480890b076a 0x7fc20180ef014e 0x258c1dc408587ba 0x7fc480890b010a)) (q (w 0x5d44e74085928a 0x2a0c3948307129e 0x29c04288f9080e 0x134c3fc80ef07ba) (w 0x7fc4a289011216 0x1402042c05f0862 0x1ff44a58857126a 0x17c21887fb06ba))) (q (q (w 0xde426c89070786 0x240c48081ff010a 0x1532077c94509ba 0x222077c0ef0a82) (w 0x1374481815702be 0x2264a284e112ba 0x1fe20bac5b70385 0x17c21880ef14fe)) (q (w 0x12844b6850081df 0x7042d789690c9a 0xde43fd835d0312 0x10c448081ff010a) (w 0x22c3fe43dd80be 0x2a0c4a7815f11fe 0x1d41ee8783020a 0xbdc1a98691104e)))) (q (q (q (w 0xde43fd835d0682 0x17c21881ff010a 0x251416583bf12ba 0x8453845759202) (w 0xefc2ba8587867e 0x2141bd89450596 0x161a2bac90103fe 0x2141bd8945076e)) (q (w 0x1e0a2c3c90103fe 0x12c08283350c62 0x161c1df82d50e52 0x25743fd837b06ba) (w 0xde44838575057e 0x137448184d912ce 0x138420584d30ff2 0x2141b980ef128a))) (q (q (w 0x10c448581ff1202 0x57c090404b80be 0x1e0c0828a83129e 0x1a44413807507ba) (w 0x12c19d834f077e 0x3944838575057e 0x1fe4481895d12ce 0x137427084d90816)) (q (w 0x10c44a2890b09a6 0x2141b9837900be 0x12e07781ff1202 0x48602583391289) (w 0x57c233899b0c41 0x11ec481895d120e 0x48417e84dd09c2 0xefc541801b129e))))) (q (q (q (q (w 0x259c15f87290596 0x251c1838311080a 0x251448580ef0096 0xde43fd837306f6) (w 0x10c448081ff010a 0xa2c3c1404b80be 0x13844ae80ef8312 0x100402f8431128a)) (q (w 0x6040ff80850096 0x20dc52385448243 0x1404233851908f6 0x16bc2d8864d0c46) (w 0xb2c19f806f1276 0xd7448588b911ba 0x1fe420083790ff6 0x57c02f843109a6))) (q (q (w 0x137448184e112ba 0x21402583ff128a 0xcee090890103fe 0x251419d84d90fed) (w 0x12219dc05f0862 0x95c12d8a830a8e 0x291c12883bf0a8a 0x100445c847b106e)) (q (w 0x7fc46e82cb010a 0x24044a2804b1216 0x12602f84310ff2 0x6040c482011279) (w 0x19340e283dd8a0e 0x119c313862111b2 0x12c20087fb06ba 0x10c44a4890712ce)))) (q (q (q (w 0x7fc042837900be 0x1e0a2bac9031202 0x1f414788270dee 0x8040448a8300a6) (w 0x188446c864d0a0e 0x10043fd835d0c4e 0x252448389670096 0x24040ff808506f2)) (q (w 0x134c3fc806f1206 0x13844ae805f0862 0x6040774089928a 0x2144a489670802) (w 0x17c218804b03fe 0x2514040844081df 0x24040ff808506f6 0x10405b810e851f))) (q (q (w 0x16942b98595008e 0xc8425d85af060a 0x209c44181c10c5e 0x17c42f180ef051e) (w 0x22423282c70bde 0x1242ba815b02c2 0x138403787f912ba 0xb2c36b833f09a6)) (q (w 0x242c46e842505be 0x1fc43d883ed085e 0x253c4b3840f0e4e 0x10c44a489070676) (w 0x1374481837900be 0x21402583ff128a 0x702020c90103fe 0x140432988d90242))))))))) (q (q (q (q (q (q (q (q (w 0x13d441b85450a32 0xd043fd835d0aaa 0x1fe441382f707d2 0x1a444ae807506a2) (w 0x1364483896706a6 0xafc26e890306f2 0xdcc0258041065a 0x10c448581ff010a)) (q (w 0x1264a2890100be 0x236432583dd0381 0x241c02486490c7e 0x137426c890312ce) (w 0xd744ae882700ea 0x1fe420083790ff6 0xafc1a9869106a2 0x2141b9804b065a))) (q (q (w 0x10448581ff1202 0x138402f8431128a 0x28c15f4041928a 0xeec1778a448093) (w 0xe6c534404b8782 0x89202fc40d0816 0x21628b850f046e 0xf041dd82ef05b5)) (q (w 0x145a051c37b0113 0x8dc28b40b786f2 0x145a077c3790a1e 0x3be1bc80ef044a) (w 0x1fda024c9b30091 0xe641df410f8312 0x1e0a090c2d5131e 0x109436b410f821e)))) (q (q (q (w 0xa3e16782be83ff 0x1ff217bc16b1485 0x56c497433b90ae 0xcc421543dd82c2) (w 0x1a1a1ffc54d0a96 0x1894163442f83b6 0x193428242c78552 0x15562e0820d0883)) (q (w 0x8f22bac8d9037d 0x11444974587841a 0xbc41df4595855e 0x6cc02e45a585f2) (w 0xb3c024405d835a 0xeea024c3c10776 0x109420545ad87d6 0xe0c1cd840a8b63))) (q (q (w 0x25cc25145b593d6 0x178e1cd83828b6f 0x29122f7c15f0fe9 0x26422f8c2bf06ee) (w 0x11143f645f782ae 0x187e22285028c23 0x152a310c5230c8d 0x256c2a646258986)) (q (w 0x1cec451854b0956 0x143c0588625148e 0x18964f385230a22 0x1896312845d13c9) (w 0x8d422d87090cd1 0x2c431289a70a8a 0x189629185110a1e 0x189e37980750d15))))) (q (q (q (q (w 0x1b422f7c5ef0ed5 0x18b63be86f301d6 0x1e3438180eb0dbd 0x18c607586d68c5f) (w 0x190627881d90f29 0x182a323c9750b4d 0x1926405800b000e 0x192e0f581e70cd1)) (q (w 0x1e1c00580070e25 0x194637e800a8c9f 0x17b2329c6fd000d 0x26f2328c6530ca2) (w 0x34327465389c2 0x10041cd83848c9f 0x1bf400686508e53 0x152c1d2852e8ca3))) (q (q (w 0x1c5a3a8c54f0e77 0x1e7c003800b001a 0x198633085388ea7 0x28da3abc0af0a25) (w 0xe0239dc4c50e76 0x218429748338736 0x220e45281ad10c3 0x67419884d50999)) (q (w 0x225e452854d0a96 0x227e23c84d70891 0x1f2245ac235050d 0x113c28848c58696) (w 0x1b8c1ec869c91f3 0x1fbc1ec86b291ff 0x214e1a588529203 0x92a481c4cb0a95)))) (q (q (q (w 0x99c003490782ca 0x8a4144490b84c2 0xae41c285ac9247 0x24ac49145ad8566) (w 0x24a627c854a9247 0x24be26784d10899 0x279249ac5230e9d 0x17fc309493b835a)) (q (w 0x24f622287708bff 0x65c4a0c3310999 0x28524a2c54d0a96 0x25042a647578eae) (w 0x251e11c89418a96 0x32a4a4c4011065 0x72a4a6c3bb139e 0x2374215494f80fe))) (q (q (w 0x25761d28a6892b7 0x175c4b1c04110bd 0x13c24bac2a312cf 0x26460ec897788fa) (w 0x25762a5895d0a9d 0x41a1a8c3510de5 0xd444ae499780b2 0x12521a8c4c90dfa)) (q (w 0x26ea24ac4fb09a2 0x266e02086fd8ac6 0xafa4fdc4d30de5 0x291c4f64a1586b2) (w 0x5fc17c849693db 0x62425044978a86 0x29a650885528a87 0x21c622288710aad)))))) (q (q (q (q (q (w 0x29c61e483cd0d69 0x29c436183cb0ff9 0x1f441ec86b094f3 0x29fe1ec869e94f7) (w 0x8dc28580b10455 0x29e453d87de9503 0x1abc1e587ba94f3 0xee417889d09507)) (q (w 0x2a1e1e487a8950b 0x18f2544c0c50de9 0x2014485800b001a 0x1532485c26704c2) (w 0x1dc2b84a8b8746 0x2bc3944a8d8bd6 0x29c65388a7a8e53 0x184a334c00d0cd1))) (q (q (w 0x32448344338866 0x241e17a8a3e8c27 0x49a44ac4351129 0x10c451a4a3f886e) (w 0x4ee09d8594946b 0x26422cac1510e75 0x158c14f49918ab2 0x29d615e8a7494f7)) (q (w 0x194a534c15314d1 0x156443a465389b6 0x27f621b89fc90eb 0x1b22331c55f0cc5) (w 0x157c32046c9886a 0xf7609a83dc8c83 0x23da33ac4530ce9 0x1406848f7886e)))) (q (q (q (w 0x157c4e240cf819e 0x27161f08a1681a3 0x293a3abc2230ead 0x15844254a8f8842) (w 0x12f62ac84bc9097 0x1332548c2950cd9 0x160c03d4a93835a 0x100c18c407b8ad6)) (q (w 0x1e1c327440380b2 0x9601080248ad7 0x41a2c1c1651485 0xa9a327c003000a) (w 0x103c20441ed83da 0x2a5622284668f0f 0x283216dc2db077d 0xb0c1af4a0d8362))) (q (q (w 0x205423e882286bf 0x2c0068618952f 0x1f4254cc80f000e 0x1fec54dc7e10866) (w 0x2a7e1ce83ba953b 0x245c550c6790511 0x2a2434f491782a2 0x2a8e264854e9513)) (q (w 0x2186264886114d9 0x2a960e58245050d 0x1c005800d0285 0x85c3344aa788b2) (w 0x168e2d185d29553 0x143a2e9c47d0a6d 0xde44e74aab86f2 0x3a40738570955b))))) (q (q (q (q (w 0x3a6080840a81cf 0x251a2b8c9430bd5 0x1ca42a6494782a2 0xbbc4c34aaf8cba) (w 0x16524c3c3bb0782 0xe02558c193110a 0x11fc2974ab38802 0xcfa23fc9410ea2)) (q (w 0x6c43a842cd859a 0x76c33f4ab588fe 0x1e1e1ae8786956f 0x159a55cc21708fd) (w 0x83411f4567879a 0x94412d8aa69577 0x137c255819c957b 0x16c4c14abf835a))) (q (q (w 0x342e14ac180ae 0x1ae400386b90016 0x2c003863c9587 0x2972562c805001a) (w 0x1c09f4ac7831e 0x1c38e4ac9801a 0x2b2e3e1800d0016 0x2b363e2815f0ec9)) (q (w 0x2254567c0eb0da9 0x3dc5674ad1824a 0x150c4b5823c959f 0x13544dc496b82be) (w 0x99c13084c91373 0x834222896a95a7 0x25ac143856a92d7 0x4fc56984d10bea)))) (q (q (q (w 0x1c56288eb0c16 0x2a9c0058669001a 0x12dc26084c91346 0x99c12b826108ba) (w 0xc841c686288c17 0x140c17181730912 0x119c23584a50a0e 0x11140c4896b037e)) (q (w 0x1714319886f1176 0x83411e85c10c9a 0x133c485462982be 0x1924143856b0c52) (w 0x17a42ea85f511d6 0x14c42728141027e 0x99c55382571346 0x22f4003456b84c2))) (q (q (w 0x182c13382610ad6 0x15ac45e800a8ad7 0x15ae13082670c16 0x182c2b588bd0019) (w 0x26e4268826704c2 0xc022b5c26704c2 0x1d9a2eac04109aa 0xf2c36448bd937e)) (q (w 0x1da4364c76b0d4e 0x1dda485c041137e 0x80445e890b137e 0xa243138351120e) (w 0x10ac096811106b6 0x2794020826904ae 0x134c41a852b0baa 0x152c29f84fb065a))))))) (q (q (q (q (q (q (w 0x22f6305856b03e6 0x9a4098835911b9 0x14fc27d883502a6 0x15ac0f9860b0a96) (w 0x1e2a45ec8bd084a 0x22c2828445041a 0x9042e0864d0f96 0x155455d490782be)) (q (w 0x15564838789102a 0x1ddc3b486c90ecd 0x1e241ee82408d93 0x81415688b10f0a) (w 0x15542cd820d041e 0x1b243e58127137e 0x28640da819f007e 0x189c1768425022a))) (q (q (w 0x684020835b0262 0x45619681b713ca 0x454096835912b5 0x134c19682a706a2) (w 0x14ac26784fb09a2 0x152c28c853f0a82 0x7cc0a9826904ae 0x22f42ea860b0ad6)) (q (w 0x1d7c0c48772822b 0x182c08a854e833f 0x3400388b2822b 0x156c43341b58016) (w 0xd6e07686cc86a3 0x17d20dac7f30369 0x2004005800d000e 0x15ae00686488aab)))) (q (q (q (w 0x182e25b82ff0945 0x205a2bac5750b4d 0x12a324c77902be 0xbe4412404b86f2) (w 0xbd441242f185e2 0xc4454242ed85da 0x144c23780a90282 0xe943998aad104a)) (q (w 0x260c17882bf14c6 0xde420489b30096 0x119c28c898a85eb 0x22c43118537047a) (w 0x64c44242f99092 0x1cce0ec82a08d93 0x2a72459c0410ced 0x1d442248bd8c02))) (q (q (w 0x116c2a2484583ae 0x20a43d2490788be 0x5e40fe482992fa 0x256e0c8888483fb) (w 0x9ae131826b1595 0xeea4b5c21f0a25 0x12cc0ce497d8152 0x5444c9498b889e)) (q (w 0x3dc03a81249327 0x26e603a86f49347 0x196a531c3430bd5 0x18cc25049439286) (w 0x2b5607a856495a7 0xe023aac7550b4d 0x1f4256bc5170e6e 0xd0c2b84ad98696))))) (q (q (q (q (w 0x2a462b18a908ae3 0x3c256dca7910c5 0xe3429040f1882a 0x14860208670871b) (w 0xa7a56ec0410b4d 0x7344ba496792ce 0x1f7c0208ada95bf 0x2b8627087ba95b7)) (q (w 0x902571c5590ba5 0xb8c2444ae582be 0x150a244c46708d6 0x56411e4ae7896e) (w 0x2b560798ad495d3 0x61c0ae815911a5 0x6243234aeb8306 0x2bb62e48ae48c8f))) (q (q (w 0x2bc62b18aef8b4e 0x29ea579c5870fb9 0x158c02085a70bba 0x1f6a57ac7970fa2) (w 0x6fc0ec8af789a2 0x191c26b87d895f3 0x140c1c6850695f7 0x112e2258624871b)) (q (w 0x2be611e827515f1 0x11425f81d90ded 0x1f6425284a10642 0x1eb413a88d309ae) (w 0xa4c3e985730c76 0x55444582910e3e 0x5740ac856d0b52 0x25a446c85c915f2)))) (q (q (q (w 0x158c27e86710b4e 0x2bc43eb82910526 0x1043e8879715ea 0x1dfc3b38ae10e96) (w 0x222a578c7d30e3e 0x2bc43ee8af5841a 0x1f442b180410ece 0x25ca578c7970efe)) (q (w 0x11c3e784a3084a 0x3ac37a404781f2 0x172412040f98da6 0x2bda4b9c55b0b4e) (w 0x186c0aa85430976 0x3e4023856f11a6 0x2bac26b82810fb2 0x1c7c3e987ad0416))) (q (q (w 0x5640ae87d709fa 0x2bbc3eb897315f6 0x156c33889690b96 0x111c28e8502808f) (w 0x1bd207cc61b028e 0x57407c856f01e6 0x2ba40c381830b0e 0x834322864704fa)) (q (w 0x19342e480470fba 0x2bbc33885a70b96 0x1dfc38f87d30f5a 0x104570874b0ece) (w 0x11e3e887df0ab6 0x279447584c50899 0x99c11e859f0402 0x17240af846104c2)))))) (q (q (q (q (q (w 0x172457987670b4e 0x157c3b3815f0b4e 0x279207cc1150fb6 0x51e2218543096e) (w 0x143c0c1c0b11145 0x9f42e68633028e 0x1f640c485230402 0x2b843a5877f0896)) (q (w 0x51c4b48670830f 0x112c3ec818711d6 0x1f5c08a87db0abe 0x1043e88af101f2) (w 0x11c3bf8ae10e96 0x1f741068afa830f 0x1dfc07c87d7030e 0x2b843a580410ece))) (q (q (w 0x11c08a87db0abe 0x15ba023c7d115e2 0x2bba07cc07900ee 0x1f4402087df0ab6) (w 0x984133859e830f 0x2c41124447898a 0x23ac28781510b9b 0x111c226861b899a)) (q (w 0x148c4f285330662 0x11845788187022a 0x61e570874b0ece 0x111e2d385c90485) (w 0x118610687df0ab6 0x4543ed855f088d 0x61c3ee820d08c2 0x1d2c3b3877f02be)))) (q (q (q (w 0x2bc43e8804115c2 0x1f444b987de830f 0x1872223c7670082 0x1bdc2518543008a) (w 0x28e2230c1a3034e 0x152c25f86f70a32 0x129425b8321008a 0x16a431d81550a86)) (q (w 0x1184469856d0ae6 0x82c13a84d70fb2 0x1c7c3e987ad0406 0x13f40ac815d0fae) (w 0x236433889691116 0x55633988490b4e 0x5543ee855b15e9 0x1dfc3ef855b088e))) (q (q (w 0x104570874b0ece 0x11e0c380470fa2 0x1f6419881470c35 0x112c29189e50a66) (w 0x454570874b0efe 0x61c3eb804715e2 0x55455d87dc82ab 0x19c42d389690b92)) (q (w 0x157c02087670efe 0x2bc402381150fb6 0x22340e040478fa2 0x61e1ab8a1482ab) (w 0x152a13ec18904f9 0x111428343578472 0x112e42f8898888f 0x2502230c0bd1155))))) (q (q (q (q (w 0x221a2d4c1510a5a 0xe4c28f461b8e32 0x1a321c9c5370a76 0x284c25f451f9372) (w 0x191619084be8c3b 0xcfa323c1d90cd9 0x186c3ed46f785fe 0x11f443d84f492e7)) (q (w 0x19c44b484a490f7 0x134c3dd49b9888a 0x122250ac7db1427 0x25ca244c5730c56) (w 0x13743dd462b9426 0x2b84315874a92e7 0x1e5c3e885630082 0x3e607c89948c57))) (q (q (w 0x167a509c22114bd 0x18ac12682531402 0x16f410a4a39808e 0x16f642e843e842b) (w 0x71242ec1951461 0x2652446c127111a 0x27410a456f8ade 0x77c15142158272)) (q (w 0x234646889b483bf 0x19f214cc5a30531 0x231434545a380ea 0x265607689ac918b) (w 0x1aaa4d6c1110511 0x2c5644a318796 0x2b264f7854e94bf 0x2ba650884c7057d)))) (q (q (q (w 0x2a3246bc15f11ad 0xdb41c4831d00f2 0x21fc1fc83fb14d6 0x169c4dd88ed05ce) (w 0x3b420a867110ca 0x7d40fd866886db 0x1ed4398836c83f7 0xfee40d86dd1006)) (q (w 0xeb236ec4151329 0x26ec4e3860107e2 0xa1a401c67707e3 0x202c2b549959542) (w 0x2a3646288668ad7 0x12be02d84af1445 0x422511c9c70bd9 0x1f8c3034aa180a2))) (q (q (w 0x201c1b6881e95d7 0x1edc38187eb0e6a 0x105c2f54aef8dbe 0xa5c2b94af18832) (w 0x21860a8886095e7 0x1efa57ac0eb138d 0x114c29a4af78ac6 0x9e40e0453588ae)) (q (w 0x1f3c1b686d284f3 0x1f743d687d30e3e 0x1a6034811c95f3 0x2bee00180050211) (w 0x1d7a57ecaa90511 0x10842634aff81ee 0x2c060dc8754898f 0x28d2581c0751229)))))))) (q (q (q (q (q (q (q (w 0x20721f8c56307e2 0x8b411e49399272 0x16cc0e24a358532 0x2c162ae861a8b67) (w 0x23a2bcc5790485 0x15843234b0780c2 0x2c26212854e8c8f 0x2c003800d0c29)) (q (w 0x2c361e489ba9617 0x60e28781830a21 0x90a514ca29050d 0x1782587c2870402) (w 0x6244e94b1186c2 0x274e100821f0ef6 0x1dc1d6835f075d 0x19cc46583c900f2))) (q (q (w 0xd7c20989ba86bf 0x6244ef435f8792 0x2c4e20a86ce93bf 0x297a58ac42b0a9d) (w 0x57c54a4b178352 0x2c6e4ef86f29633 0x2c7640c81151039 0x218a4b7c96f0a99)) (q (w 0x268c3454b1f8792 0x174c3c849a38de6 0x1f32590c7890f1a 0x5444a04b238ab6) (w 0x2ade55b8702964b 0x236443f81c3024a 0x29ae53587bc8387 0x2c9e3c681891031)))) (q (q (q (w 0x1b32217c42f0f19 0x1f22535cad114d6 0x22fc5544ad18abe 0x54429489409653) (w 0xa2447181089657 0x1f6c1f887ea8213 0x200e1e5880287e3 0x3400580070e49)) (q (w 0x1fbc36e86e2801b 0x2c2e4048b0a91c7 0x2cb635783d90f99 0x19a4597ca5f050d) (w 0x2cce0968a009663 0x1e42006c7e50019 0x2cb421d47e587b2 0x2cde43f8126966b))) (q (q (w 0x22fc597caa9165d 0x2cee03a86869673 0x26d23f2c7e50d51 0x214c3e24b3d8c5a) (w 0x1abc3e6868b0f92 0x271c46589f2967f 0x23142de49f38ce6 0x19a447545bd8c4e)) (q (w 0x26ec20789f29683 0x200c3de89f38796 0x11f4424853a9687 0x1fac3f3853b8ce6) (w 0x134c26e89f30fde 0x95c1e588031686 0xa1c1268a5e93e7 0x22fc08a88611552))))) (q (q (q (q (w 0x48c42d8b349687 0x103420380e5081e 0x2d163168122966b 0x29aa51cc12d1471) (w 0x24430b806f10fe 0x29ae1e182fb0876 0x23fa5a3c5a508f1 0x47a5a4c7e506d2)) (q (w 0x3dc3434b4b80ce 0x49c09180750d1e 0x2d3e15c83ea969b 0x2d4606380c90285) (w 0xc364d9830d1361 0x268e3be89a30f79 0x290c12580b10091 0x126521824b015a))) (q (q (w 0x1a04521802b05ed 0x245e10b89169363 0xefa24bc49708f1 0x1c2df42d385a6) (w 0x100457d4b538cd2 0x51405c4b558222 0x17e42c0858f0066 0xe5c0868099069a)) (q (w 0x1e406c80d705d6 0x13944e3891500ea 0x219c33b85930646 0x94c5a140999376) (w 0x4542698b2c821b 0x24204cc0d50132 0x1542f8898d05da 0x144c0f8806300b2)))) (q (q (q (w 0x2a9c59a830d0772 0xde422c847116a2 0x1f1a02ac4dd016e 0x103c2a7877d15ce) (w 0x165c4b4860d0876 0x2a9c5998b450b32 0x1ef2031c5bd0886 0x48c0a2c77d01ee)) (q (w 0x14f423d816885d7 0x145c28c83b3076e 0x135c0db80630a9a 0x10ec207859b1092) (w 0x15417585970c1a 0x137412387bb0b7a 0x1561298257049a 0xbbc2388a1d07d5))) (q (q (w 0x70a031c3bb0782 0x10fc5a5861701ca 0x70e46281310c4e 0x29ac3de84150da1) (w 0xa940d981c31666 0x268a0e1c8b70a9e 0x10ec599861710fe 0x2c0e1840f0856)) (q (w 0xfac427845f0566 0x11cc09e88790a22 0x1374125815702ce 0xdd405d837904a6) (w 0x95c031837d049a 0xafc1678b468387 0x54c2a6854b0662 0x9142868a811282)))))) (q (q (q (q (q (w 0x1eec03183750386 0x137412b87cd00aa 0x2644f980d509ae 0x18e3a7894080ab) (w 0x1f9a0e1c5a11699 0x2cd2122c6db0dba 0xc361bc80b70962 0x295a1a6c4a70a9d)) (q (w 0x1cdc1d983b705fa 0xd04464834d0a2e 0x10ec21f802f081e 0x165c2c8860d01b2) (w 0x1eec18682eb0b36 0x124406a81b709c6 0x2c2c43a85f4861b 0x238a005c00b1532))) (q (q (w 0x70c0058b3310c6 0x117c56d80c9016e 0x145c28886810a32 0x91c18684d9089a) (w 0x6dc126825704a6 0x15404c89f301aa 0xc362d082ea8017 0xeec1e082ef07d5)) (q (w 0xacc18c8988869b 0xb5403983eb109e 0x237451b43978006 0xeec1e08b5305de) (w 0x2c5222cc379121e 0xadc5a984c51666 0x2cfc03983eb0566 0x92c2df80030056)))) (q (q (q (w 0x1ce0db84e308b2 0x1cc5658a810e11 0x93400580d506ea 0x1eec0db84e304a6) (w 0x27cc04c805504ae 0x13144cf83ea80e7 0xeec1e08b5305de 0x138c3dd8073121e)) (q (w 0x2644f980d5036e 0x95c126800b00aa 0x14ec3ef407384a6 0x16fa177c7d70fb6) (w 0x70a1cbc24b072e 0x2a041ff89411666 0x28741a68379072e 0x1cc26c844d05de))) (q (q (w 0x6dc02a800b04ae 0x2e04c89f301aa 0x137402ac2571659 0x17942e8407381aa) (w 0xfe4116829b0826 0x23b44ef828101e2 0x3dc41f85990b96 0x145c0d0890106ba)) (q (w 0x24e440e8a99016e 0x29e43f287b9101a 0x86412b8253048e 0x6dc02a84d9089a) (w 0x2a0448140f1853a 0xb2c1bc8397057e 0x2a641df83bb143a 0x95c1298a79101e))))) (q (q (q (q (w 0x15426c844d0432 0xf5c1ec807301e2 0x6dc00583c307a2 0x11ec1fb400b81aa) (w 0x6dc1db83b302d2 0x3c61da849680ab 0x1f0c38e80591489 0x2cd407883b9059e)) (q (w 0x1f3426b844900aa 0x92418687bb01aa 0x1eec06480c704ae 0x1374005809913e6) (w 0x13341cd855280ab 0x8ac2d6838502a2 0x2732078c0b11502 0x1220b4c3730a5e))) (q (q (w 0xf041a68477057a 0x25544e6404982d2 0x135c078824b10f2 0xd344aa89c881e3) (w 0x95c02480f10776 0x27cc06a87bb049a 0x137402a800b0132 0x1cec271404980e6)) (q (w 0x93412b82531596 0x1240058099036e 0x58420b82c680ab 0x28e423384650da6) (w 0xd0c2a1868d09ce 0xd1c4b486230696 0x19cc43389bb088a 0x1f6c3bf87d90ce2)))) (q (q (q (w 0x1ce3e987dd0fae 0x271c48a807910e5 0x150c25283210bd6 0x2074338844512d2) (w 0x1ee439e880d1272 0x13643f288391046 0xedc1d9892681e3 0x39401788b90812)) (q (w 0x19dc2c989c701b2 0x255454f852e82c3 0x23240b0854d02d3 0x46e096811a82c3) (w 0x238c444853b0489 0x394059811b1376 0x164c4e380d70386 0x5844dd840f0cee))) (q (q (w 0x219c4dd8341081e 0x124412684d900e6 0x3c2039c25704a6 0x1cc1e883d707b2) (w 0x2c024805504ae 0x2644f980d5036e 0x2afc4d7854e8017 0x87c144805701ca)) (q (w 0x94c52f4049910a 0x138c36484b30432 0x186202ac885117e 0xf6453c8a7705ae) (w 0x2afc02489e50786 0x15c06a81b700aa 0x126442821f0512 0x153c1538b55027d))))))) (q (q (q (q (q (q (w 0x6b40d4868100e7 0x1374226819d136e 0xa2402b804909b2 0x2640db821f110a) (w 0x261c2a640498016 0x2abc3dd80b382d2 0x6b4143828b048e 0x95c23f87510996)) (q (w 0x6dc26b8917117e 0x91c55783ba81e3 0x29e40d682870516 0x46e12b847f0ea2) (w 0x16541268253165d 0x95c45f81b709c6 0x2c04c89f301e2 0x22fc50840f18092))) (q (q (w 0x2abc05982ee82c3 0x6b4143828b048e 0x95c23f87510996 0x137445f84d9122e) (w 0x245c08d4169836e 0x3c40b483c309b2 0x27cc04c800b0092 0x1bcc005c0d5036e)) (q (w 0x1374379404989ba 0x3c62648ac88133 0xf64078853b0e05 0x1c1c12682530ca2) (w 0x2c02486ff04ae 0x6b405780728017 0x22144db82890352 0x1e02024c21f12b6)))) (q (q (q (w 0x24fa039c6cd01da 0x134c35740f188fa 0x2ccc581867a8237 0x1a7c12682531586) (w 0x1a720b4c00b04aa 0x1aa434f816915ea 0x13643e641698016 0x8660ed84ec8387)) (q (w 0x8ae1b4883f0da9 0x1faa0b4c25502d1 0x201c40f86df06da 0x702122c7b70e6a) (w 0x137435742499142 0x3940ed82488503 0x24bc14481810d7e 0x1d410f88850092))) (q (q (w 0x76c1a5872a8537 0x4343a886bf096e 0x93456182570536 0x2c12a816904a6) (w 0x124140844c8537 0x1aec53c853a8503 0x170c35784dd131e 0x29741238aaf020a)) (q (w 0x6b435982870516 0x1b043a886bf06da 0x2ccc34e8281021a 0x1b0c558829b0cf6) (w 0x2b0c35b86a10d5a 0x93412a825704a6 0x1a7a086c1690016 0x2e005810d04aa))))) (q (q (q (q (w 0x43635f83cb0fb5 0x20a20b4c3270805 0x116c17a4281836e 0xb3e21883688537) (w 0x210a16bc11510c1 0x158444342ef8152 0xe5e2ac897685eb 0x26fa078c55901e1)) (q (w 0x10dc46643b5886e 0x100e3d78aea87af 0x2152218c4550c39 0x157c27644378ab6) (w 0x116e09c88d288b3 0x17fa23bc42d0db9 0x10b41b64491885a 0x10b62ae891e86db))) (q (q (w 0x274a24bc55d0e7d 0xae418b4435886a 0xc5e33783830736 0x12c634784150cf9) (w 0x1162273c1ad14bd 0x6a40ce445988fa 0x143612981b489db 0x1efa29ec861122e)) (q (w 0x25b41cb455389a6 0x1efc26e87f510ea 0xe5e3fe885f0c7e 0xe5a2c0c4d90f7d) (w 0x1e0a1cbc1b7104e 0x271c07280eb1342 0x2c37c458f8dae 0xa2c54987508b33)))) (q (q (q (w 0x1e0c45c853d122e 0x26d40758a9d01ca 0x4bc0968a790dae 0x245403a87bf0d22) (w 0x1f4433b88e10c02 0x139a29ec00b036e 0x1d4445f828b04a6 0x160429e85988b43)) (q (w 0x2c2c0453d8016 0x1a44096858e8b03 0x14f42cc891500ea 0x8844cb453d8016) (w 0x163e28b8409080e 0x50229ec2570a79 0xa2c1438a5d01fa 0x143641a850c8b33))) (q (q (w 0x16b6538883707ed 0x221415381a91671 0x7c41cb45bd849a 0x1ff43fc81b514e2) (w 0x954129824d0016 0x934286853d054e 0x5021cbc53d0016 0xf243c1450d843a)) (q (w 0x4109453d8efe 0x1c0c1b486de8003 0x6416342138f1a 0x21b200cc9d508ce) (w 0x1b5a163c4b902b6 0x3ac13f45d191fe 0x17c651282be84ff 0xc022fcc3c3140d)))))) (q (q (q (q (q (w 0x2abc05945ff872e 0x132c2738287048e 0x168423f8751029a 0x2ce2059c8bf122e) (w 0x1654126861984a6 0x672059c5ff0166 0x136422680498092 0x221402a828900ae)) (q (w 0x245a059c0b3043e 0x94c4308b39099e 0xa2402b80488b2b 0x133c10f8885089a) (w 0x1efa024c0b30b2a 0x2b1c38e807f167e 0x139c55284e100a2 0x94c3a88b390b42))) (q (q (w 0x22fc152824d04aa 0x93455a40518092 0x12426d8051054e 0x28840c7861880a3) (w 0x136c10f8885089a 0x12602484d500a2 0x150c233851d058d 0x111429b83d307b6)) (q (w 0x1fdc0d088370a76 0x1fc43d887270d6a 0x1fe43fd87f50ffa 0x19c44b48783036a) (w 0x94c33986231092 0xc04005824d04aa 0x2c3df40518092 0x14602884d90602)))) (q (q (q (w 0x14443f0820113bd 0x212429b85191556 0x20dc2d386730af6 0x1fe43fe87f70df2) (w 0xe5c005844d0f06 0x160402880490602 0x19a428840518602 0x1c242a58aa708ba)) (q (w 0xb1e2708aca8167 0x16b429d88910d25 0xe5e53c8677115a 0xf4e3fe88910d35) (w 0x19fa1edcb3d0de5 0x116638386f908b2 0x20843ed83c90ff1 0x4b41cb83d28b03))) (q (q (w 0x19dc45688e107b6 0x4bc54687be872f 0x14ec3eb4397872e 0x84a1cbc3970fbe) (w 0x19dc46288e1025a 0x84e1cb87f910ce 0x29e21cbc53d0f21 0x124270821304aa)) (q (w 0x94c163421380a2 0x93402882c791b6 0x14ec3fa42138426 0x111428d801887a7) (w 0x15ac562847d10ae 0x1ecc43640198aaa 0x2a5c28e851b0e5a 0xfdc431853b090e))))) (w 0xc8c1a380190342 0x14d41e989bb10ce 0x6633986231092 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,7121267441558950232111),(6,981883686357368922),(7,657604719695413264),(12,2765621836833561014609884529134449101661470806),(15,62871485144761566481203340),(18,118211594018951),(27,62870636635062723996123271),(32,95),(35,117660227911766),(36,74961887187678459927199838),(37,8966144560948835467414),(40,614090803521097063351916167262),(42,601711403128301812896511746222),(46,8744666513181148037259),(47,8412701700842472407194),(49,134156526633137),(52,8117346603139205382289),(57,8043618171433854951451),(61,163421989087055435124835434502),(66,8966135548799832473746),(68,8486470663288824971398),(69,616564265231168433073143865382),(76,1892382),(81,69521315270132641979064454),(89,1099011915513233576),(90,12212194965348715659298),(91,1094498968963571890),(103,117659959230615),(104,13577312604388663763017),(115,123615100178952994481725446),(116,990912328102273181),(119,73450582456316567458594962),(120,111225640025575111036100625),(124,16616688747293212372292601788047179791),(132,981887535050621074),(134,8855401009271242760281),(135,1053944573828915243),(138,16712081601),(141,16174481432),(144,968391031765778567),(157,29922832695026112912244742),(158,91819019944070),(159,94018043199622),(160,98416089710726),(161,124804368777350),(162,981897980946931739),(163,109416974248172158869528623),(164,92918531571846),(165,99515601338502),(170,1292559484488859662),(176,14832697501),(180,128657693171867),(181,126455515504774),(186,316946806048744545341571121166),(193,1099011914909302966),(195,1085492868750647441),(197,2170465435547780508135207559380998),(205,1053944579064430763),(206,1053937981860438154),(207,8633913996085943459883),(218,98967590600800),(225,16644923512),(239,1441222253865148433),(246,106114617442449),(253,8892357563211104788625),(254,1080969475564880044),(255,121510732496924),(265,614090803521191644442253066334),(266,282270278373146871828672757766),(268,316946806048821131826755395601),(274,837769598330101906),(275,1089973376620331187),(276,1089971177462849682),(277,10552519480648845975583),(290,40214015190587591514503620668154044447),(292,28411527860067136033734670),(309,136903023493273),(316,91276150149420264703877134),(318,11585037196439035723823),(319,11584825526706189361181),(320,1080969473349263407),(327,8523422700980582056135),(332,247606446115881701997610811420),(333,1094502817254269082),(344,14794739153262386675778),(355,869295345477476512),(356,1468229558448218118),(358,7674777890850203615367),(359,1288082823701585949),(361,1040450275608486038),(363,133057081778349),(365,69521204589668203077222534),(373,10552519508142810972191),(374,1094495120404390089),(375,12550594707),(376,1094502817254269129),(378,175929444278319),(379,599232499111764944048062873734),(380,1042418960044743255793500348454),(384,11677712430),(385,1121521666306441416),(386,1486237360156401674),(390,8043708259923774914591),(395,599233709255209296722970951818),(399,1630361895557636173),(413,113648177151315388454928472),(422,9150553451042148909206),(424,544988887534731344),(427,1933493),(429,6862891406993494630427),(431,1427412406487388542154540009262380277995659279),(433,1026942225236975816),(436,1288081174434144285),(438,21269980657280401574366061467044929565),(439,995415378108162204),(440,12470512453668838203410),(454,112443752355270242096021554),(457,113652751997893262736949300),(459,1117010367815032890),(469,38690090848694061817856065),(474,391843407506694158),(491,396364600662286362),(494,2089335797133173826439968242941962),(497,1026940026482163865),(499,1121521666105114777),(500,125359158403281),(504,4868318111415193184503214920704031),(507,576527279736995928),(509,40213893342616941440632325605832384543),(511,134155050057884),(513,65889888668765151050661916),(529,1026942225773822109),(534,1441218405574500369),(535,8855274904080005603375),(536,33853944681719847509622818),(537,1540294300586934359),(538,40379195047750879291899890658758221855),(539,4464634536727109369936),(544,1878064824006098994),(547,13651108587333000773682),(548,16242262243),(549,576527279065669680),(550,15705358563),(551,1859759),(556,614061784984482826103185342494),(557,2028404386284037923462673126735878),(560,64684283546847403920375894),(564,1666430276136091730),(571,4722803382067185049629),(575,9150675063626861543596),(580,487304290122605574901487157182466651111458),(583,1121530462063894697),(584,38689869415704834284912727),(585,1080992019110232232),(586,74962293209714411527602344),(587,66526762246192),(599,130305953980587),(600,8043483056850581823504),(606,500915750973232424705161973518060919259202),(607,1639371844329504812),(611,16175030477),(614,1080994218401956012),(627,1067478468093370536),(630,1053939631262097546),(646,842273747645841542),(655,963849490866233359),(656,3408000),(658,1121529911972421813),(663,1117027414004367540),(665,16712098012),(666,1693423836756484184),(669,4722911480553876996184),(673,13355929156955920621615),(680,1117022464725639347),(681,1974368),(683,28455207006),(690,14351864145614343323654),(691,38690090808156164995727385),(692,14499438098204019736582),(693,1089970077414260850),(694,14315123789751604543522),(695,16616688747293212372292601787174699014),(696,153824247165813226898073070772647151149090),(697,15089887040847405711394),(698,4722789847626051567654),(699,864791196027125912),(700,2029367053930761338894),(701,3547451),(702,75264635363109006095352008),(704,1117024663345430617),(705,73146875099735434166681735),(706,61479228978961233119319965065135325250),(707,1396179110363324454),(708,1630433364417462314),(709,14647165183078376472610),(711,601707171519056836361146785948),(712,3449113),(713,3514649),(715,3383583),(716,102815746990214),(719,963869287847886934),(721,5756032695184325312527),(722,128107534688406),(723,28992077918),(724,136905305702581),(725,990912328437547147),(728,120410080518298),(729,4722789847075960176654),(730,599229175598864247485581377675),(731,1630424018568429610),(733,1089990971155439762),(734,8965986917367544086688),(735,8486326530506415587462),(737,684627416971264024),(740,3547447),(741,3416379),(742,950361788171845811),(743,13208332681418425950255),(744,1116978479696125980),(745,13872528070710125273191),(746,1974318),(750,3547457),(751,3187015),(752,2028448957264014187361744988487686),(753,1089992620221554834),(754,14647165200672710262850),(755,14942313105852063088706),(756,80273610948709),(757,15052993570294320398402),(758,80273610948638),(759,1035927976296177703),(760,69823878770938177635631308),(761,3187019),(762,1035908187906162790),(763,100615380688935),(764,118207567044691),(765,3187027),(768,3514711),(769,2842911),(770,3514715),(771,247616118703174372530829410332),(773,1630433370859986986),(775,38689205319407381657608274),(776,8929205975224974860378),(777,968374537145409671),(778,1080944184179867760),(781,576522881019158575),(783,13651113095330943262770),(784,1121529913046163639),(785,3449191),(786,1121529913650462902),(787,113259361722383),(788,19940752691209069401735408180678549551),(789,14362869846),(790,113262181187611),(791,1080966175620202523),(792,702614322387607579),(793,3481963),(798,1053922586415644778),(800,911186135677808726171221499951),(801,3481969),(802,1639371844329496620),(803,508958439301939247),(804,9150620988537844391975),(805,68915892971992665942253714),(806,3416435),(807,102265051635847),(809,990912328639283375),(814,136355885244595),(816,38690090862204860700000344),(817,34156139337734042256015377),(819,102266595106962),(821,1441222253865295901),(822,576512433712496688),(823,8634062630277010899082),(824,27918336094),(825,28186771550),(826,2454431560583041301546289728946210),(827,28723642462),(828,1053937981860438171),(832,1035943925054292115),(833,14765629643),(849,981878737481195666),(850,1094477524124123270),(868,1094503914618151085),(883,14161502355),(884,8966104026902922125513),(891,936862535235256395),(894,436900847076180033),(900,16376488109),(901,112443752355270242096283730),(903,819735405792378934),(905,837749804301860922),(907,864771402066083904),(908,21542994014),(910,113259496685702),(912,14315123807345938333762),(914,981864992377716826),(916,133055739748507),(919,29058588722),(921,11806492730053185994799),(923,133605831123122),(929,1630424025011150946),(930,8929215044004330725581),(934,16712040629),(936,136355684122804),(937,864790096045736000),(938,4722789854223926640666),(939,134156727574675),(940,972895730904776839),(963,120406858768467),(1010,9150422813660022513722),(1025,38689205319406831834226713),(1042,1094495120471548102),(1043,783705507583754289),(1045,196819561537603),(1046,196819561537571),(1047,8929215044004330766538),(1048,11142049619144025038865),(1049,995415378779332754),(1050,132504104575136),(1051,1117019159009239136),(1052,1117019161626460249),(1053,8486340029205837258813),(1054,1117024659184681049),(1055,157236270161951),(1056,10552654622728702066785),(1058,4722789856971900313617),(1059,12550815771),(1060,3449209),(1061,4464621029226359300143),(1062,837722313356206107),(1064,102816082509963),(1065,36574175471427285135073297),(1067,13872496542763753201752),(1068,8486484160886587252763),(1069,2892063),(1070,102816082534539),(1071,27717009502),(1072,136355684163757),(1073,576527280542302296),(1074,576514084926357584),(1075,576514084926324816),(1076,8855473062466563088465),(1077,1080943081916342302),(1079,3481959),(1080,38689869460746878073749542),(1081,123615100291544634567647238),(1082,4464634545523806421080),(1083,1094495670428688586),(1085,38690090848697360352673840),(1086,1026937277300465809),(1087,3547423),(1088,11142297321521979711530),(1089,1117025760575856811),(1090,133603213631658),(1092,8855419025868775497821),(1093,70375052861490),(1094,3468199578132176691214),(1095,8855139778499468304443),(1096,12987016787982040104977),(1097,8412683683694915035271),(1098,1288079525166702606),(1099,134156123463818),(1100,226507516026928),(1101,7637848342013284106256),(1102,1094477525801844870),(1103,1089998668676251814),(1105,102266796662930),(1106,16375980203),(1107,136905506832562),(1108,106115422847129),(1109,963850593868234838),(1110,3514721),(1111,29319919527920163474604080),(1112,3449143),(1113,3506304),(1114,12550840490),(1115,120959232483488),(1116,120410416455834),(1117,3481903),(1118,15828396406213748457560),(1119,229),(1120,12885426222),(1121,21542395954),(1122,1080977169931051089),(1123,19260694566),(1124,1876188),(1125,3449175),(1127,576512435457318943),(1128,391843407506694170),(1130,4722789853673566847002),(1131,38689426680315922522431502),(1132,3547439),(1133,106114617548960),(1134,125359158419656),(1135,1117010367546597430),(1136,3514655),(1138,1589797059895279630),(1139,986407080079573139),(1140,824241204979908742),(1141,136905506963634),(1143,136905507012824),(1144,16644055070),(1145,16644964481),(1146,16644571265),(1147,396364600662286350),(1148,134156727500975),(1149,8929260079443331440723),(1150,13208413754460270542886),(1152,9150566928848098377817),(1154,1053905541636317214),(1155,16711983320),(1156,1053905541636317280),(1157,539796868861546425680430096398),(1158,981870487116439579),(1159,16309330130),(1160,3468204084480583131150),(1161,1035930179346415643),(1162,70375052664846),(1164,117269494144196338226946082),(1165,136351657074840),(1166,97866870423610),(1167,1441222253865197585),(1168,3449203),(1169,1089973926375932050),(1170,8486484158686758821927),(1172,16376537265),(1173,12550840474),(1174,9150454355355659141272),(1175,1974499),(1176,13872528070710057959509),(1177,1693419988130209817),(1178,136905506562221),(1179,11142315338119445266446),(1180,9150639005139001606187),(1181,136905506529451),(1182,8486321992267675230262),(1184,134156526633132),(1185,112736502093620529255030818),(1186,9003092074696912765099),(1187,16108044469),(1188,995413179554291858),(1189,1802357),(1190,7969961829223346929810),(1191,6494042137350181625991),(1192,1026941125658230984),(1193,986406529451647123),(1194,1117027414004408500),(1195,14765433011),(1196,13651581469692323971154),(1198,129757674610888),(1199,958557),(1200,990912328639144083),(1201,3383424),(1202,8412701696994047139994),(1203,8590467132),(1204,3416427),(1205,1099011913835569335),(1207,1089992070465740946),(1208,13355960682153647882282),(1209,15503900758),(1210,8590467120),(1212,1441222253865295925),(1213,95667175825457),(1214,972895731106341011),(1215,1103514961828012178),(1216,972895730905194646),(1217,1094495120404332698),(1218,118211594215559),(1219,8412710711340798935190),(1220,936862535503896711),(1221,124806113878154),(1222,134704738697353),(1223,968389382498336903),(1224,111225640025577860217970735),(1225,136352328163480),(1226,1053945129088696492),(1228,8634112159971199967296),(1229,53332488683585),(1230,1094477526070509718),(1232,133603213631642),(1234,1094498968963555482),(1235,136905573990569),(1236,118211594494102),(1237,6715398548333900587023),(1238,995398333932773533),(1240,599232500034174211926862971030),(1241,120410617782426),(1242,157236001497114),(1243,1094498968359362743),(1244,38689869460746878073782314),(1245,576514084926357592),(1246,8634067138824709456076),(1247,423368604898287630),(1248,120960976576539),(1249,7505387856700126030729720984199195),(1250,9187568539678377894089),(1251,70375052664858),(1253,120409073991837),(1255,118761685926023),(1256,8486475169637500305608),(1258,13208413754460270772294),(1259,1121529913046130869),(1260,1745107),(1261,136905506963666),(1262,136905507045596),(1263,94904624852840169098043423),(1264,977351494393905244),(1265,995414823251222622),(1266,16712098028),(1267,133605831155925),(1268,16376365165),(1269,986403780672577675),(1270,75264044968212307621019794),(1271,995365892903387224),(1272,1040450275608510671),(1274,1094492920239800467),(1275,1040449725516660871),(1276,120960977551507),(1277,1974302),(1278,4464503924087350042638),(1279,133603213615274),(1280,106114483224721),(1281,120960977551387),(1282,157240565358623),(1284,12550619187),(1285,12953321521),(1286,11879686237),(1287,16309256405),(1288,125359158263965),(1289,1094498968963309715),(1290,14362214486),(1291,8929206035155875651785),(1292,8929206035155875692742),(1293,1121526614914212056),(1294,133605831139541),(1295,990862294886629464),(1296,133605830860978),(1297,5387070839947635965978),(1299,120409074057373),(1300,1094504467058352298),(1301,20805214263),(1302,133605830910133),(1303,914333540640178315),(1304,7084234324780115484736),(1305,129205166907531),(1306,51509613228672071488605752456156299292),(1307,15772385453),(1309,1089988771796639931),(1310,8633918497494803005611),(1311,157236001497102),(1312,599233709292125307270466224332),(1313,8929061901822569136274),(1314,1026941125658214554),(1315,1121521666105204940),(1316,15532703509397612847192),(1317,70126220951342823417389230),(1318,16711909557),(1319,15772385485),(1320,1089973926376145066),(1321,4722888963654916227154),(1322,842273746773524627),(1324,601707171482019217629267410998),(1325,893021),(1326,12550750355),(1327,1026919682631098536),(1328,8892393620597372199057),(1329,1010193227901060127682560852034),(1330,130306826453197),(1331,9187573048775831920855),(1332,1099008064873668765),(1334,16376537261),(1335,819738705199775883),(1337,869297543158374545),(1338,1121528264047395029),(1339,1094493471136735379),(1340,136353804386393),(1341,175928370536508),(1342,7933036814230610911367),(1343,684613670324084766),(1344,134704335896755),(1345,963883580156289113),(1346,8597218685024632193230),(1347,9150449805020680085568),(1348,824241750708305944),(1349,14765727957),(1351,15772377293),(1352,3579091724402713559069),(1353,1080994218401956011),(1354,13208386729564038815782),(1356,1116991675178483832),(1357,12618554848791562551384),(1360,981870491076804751),(1361,16175038637),(1363,124806650757288),(1364,8412557571359201657000),(1365,1099011914909573335),(1366,1094495120471548039),(1369,8154424767462272884882),(1370,9150675063626861543601),(1371,1080943078694838302),(1372,614091408353126401925044396204),(1373,170432020308023),(1374,136904432869548),(1376,1094495120404078731),(1379,102816082665619),(1381,113261778665640),(1382,1035941176207073319),(1383,981870484633411611),(1384,131955220815969),(1385,1914089222441812010),(1386,117570471193471488694116358),(1387,8966135553199758000274),(1388,963832448436281361),(1390,3539072),(1391,11879317569),(1392,14362730582),(1393,1693419988130340967),(1394,170431214968879),(1396,1085492868750573725),(1398,238051180077103),(1399,4908937401194774354797805257343023),(1400,123314123386407213708361757),(1401,1012665177679282903948303024157),(1403,13825482817),(1404,40213568967672790863403695985217888287),(1405,119857237680263),(1406,8412557571358731862170),(1407,6863008500583537827867),(1408,316941062027693322324131659791),(1409,576512432504299537),(1410,544997683627565103),(1411,62870046285209169762017416),(1412,15839486109),(1413,1080962878159519856),(1414,4722911471757179977815),(1415,1396218700231008294),(1416,156546505898354161178027518096747805097990),(1417,7084252339178893434944),(1419,1026919682966642856),(1420,108203104088588605979025455),(1421,94908277380241950417240111),(1422,1053948423730757738),(1423,4722911482202741784663),(1424,931005871798895159291025457210),(1425,136353267327073),(1426,134156526633141),(1427,8855491099955487432747),(1428,842273747646120104),(1429,133606770819253),(1430,1117005967486885977),(1432,1026923531458674856),(1433,106114483200145),(1435,238050575900686),(1437,6862837345655286128655),(1440,75264598415575460902961320),(1444,5801383221124669970696993820581919),(1446,86446239720610825192726559),(1447,1117012018358452376),(1448,1022435325195247754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x621e9c4e10f99 0xea412983d3049a 0x19d200cc21300a2 0xfdc43189310a3a) (w 0x93458543db8342 0x219c32f832307b6 0x207c3fc885f1376 0x1cd43db88211026)) (q (w 0x14426d82530032 0xf4c29d87c48033 0x163a1edc05109c2 0x2314096888906f2) (w 0x1fe44dd8867081e 0x12400c84e107b6 0x14410984db089a 0x6412682c68033))) (q (q (w 0x55c47e401980a2 0x17dc23540498582 0xefc1ae82c10a0e 0x95459642138776) (w 0x14427087bf09c2 0x2c2a980198032 0x6600c84d50602 0x2c028c4dd0f7d)) (q (w 0x16f2126c0190602 0x137c12642c784a6 0x63c52f40198032 0x84e2228212849b) (w 0x31c28983a30699 0xd361be8a770442 0x26721d1c0c711cd 0x31c2df43db82d6)))) (q (q (q (w 0x5ac52a4487843a 0x314474416b817a 0x84e06282128a7b 0x155612580b11485) (w 0x1e52248c4150921 0x12443cc85b50622 0x102a248c7970f4e 0xcfa2c7c05b13de)) (q (w 0x102c1db88dd06a6 0x165603e8311081a 0x11dc3cc45a18f2a 0x16b607e81050d9e) (w 0x1e8435583d90a75 0x1b3c1b687988b7b 0x17fe07e81050bef 0x4a403089ef0239))) (q (q (w 0x2684248811d8d9e 0x31405e87170b5a 0x1e4c1b6811c8923 0xa2a08ec7150f3a) (w 0x1c5c08e87990b1e 0x1e8423e82190d12 0x12441ed816b0f4e 0x1bbc23e82190d12)) (q (w 0x17fa08ec7a10602 0x163e38a879d0f26 0x1c5c08180fb0bed 0xf6c3d3811d0b1e) (w 0x1e4c10c86890922 0x1e8423e87150f3a 0x2bf208ec3010dde 0x964248c28b0322))))) (q (q (q (q (w 0xf6c3d3858f0b5b 0x1e5c0b580c50e2e 0xc04377811d0792 0x47600c85bd0f3e) (w 0x1bfa0b5c3110f89 0x163e4258693108a 0x26422cbc597024d 0x18fc28c840f13d2)) (q (w 0x16f642f88751376 0x47608e861b0601 0x1a74359836d0d81 0x1adc35086ad0d3e) (w 0x1f9c1b688148bef 0x1ecc3ff86ff0db6 0x764225436d8e5a 0x226403a85968897))) (q (q (w 0x165e1ec81d90cf6 0x17fe16588b9057d 0xa240cc81911571 0xa220ccc3db0516) (w 0x87409f4619843a 0x118210ec28b0512 0x271c37a4461818a 0x194657c86f48c3b)) (q (w 0x207c4b483f312e1 0x87c33886fd138e 0xa2c14488190302 0x1fac23b86df1466) (w 0x102c20786fc8cd3 0x1c0c334828b00b6 0x204c00c87a5107a 0xc443e44669823a)))) (q (q (q (w 0x1c0c1f885b50d3b 0x1e9406285811342 0x19a40cc80090032 0x16020ccc21d023a) (w 0xf6c23b883d018a 0x1c0c36f87eb048a 0x91618080fd020a 0x40c07d83db15dd)) (q (w 0x6641228615014e 0x16aa08ec11d0602 0x6664dd8795081e 0x16843cc42458f32) (w 0xf6410c8689119e 0x1dec35586ef08fa 0x1f9a10cc79f0f42 0xfc63c486ff119e))) (q (q (w 0x1f9448088cf0d3d 0x11de1f8884b07b2 0x1a7c2cb85951659 0x1f122cbc3d90d72) (w 0x163c42588010b2a 0x33410c84770b2e 0x2408e83010032 0x1bbc46782448433)) (q (w 0xfc2122c3c90ef6 0x183a23bc3c90b7a 0x1034205835d081e 0x1f141e485bc8b1f) (w 0x91423b858f0622 0x864062862b0792 0x86608e83010032 0x1dec37788cf0f31)))))) (q (q (q (q (q (w 0x47418080190896 0xdcc2ff8794848b 0xf2431583bb077e 0x112e3cf81990786) (w 0xeec1df83791361 0x16f41e183c90c56 0x20ec45744778602 0x102a2c7c40f084a)) (q (w 0x7642c7816b82d6 0xdcc2ff87c48b1f 0x18ac1dd8595877e 0x20042c783c30792) (w 0x864122844b08ee 0x86608e83010032 0x18ac35580c511cd 0x14ec1e183c907b2))) (q (q (w 0x1dec37788cf0f32 0x643d080190e2e 0xc0430d8219023a 0x13bc24d84bc8433) (w 0x11f41fe83f90872 0xbda122c3d5079e 0x1194122879906f2 0xefc1dd82c106ba)) (q (w 0xf6431586ab018a 0x188c29d83c30792 0x19dc339863f0c0a 0x11f43ce879310be) (w 0x10e607280090f42 0xf0c1e483bb0c55 0x29c057853b0897 0x186c3d084390e2e)))) (q (q (q (w 0x47418080190432 0x29c23085c28433 0x11de1d6862a8873 0x126e3c688cf0fd5) (w 0x49414a8b011521 0x102c212862f0dbe 0x2384381849b0d3a 0x643d283010cee)) (q (w 0x126e10c811d0f1a 0x163e07289c70e05 0x1c0a24dc2190936 0x165e3c687eb119e) (w 0x136440c8b271371 0xbfc1bf881f0f92 0x26ec207840b0812 0x11841bd844a8b43))) (q (q (w 0x16841e4883d0b02 0x163c30a80190b2e 0x204c08e83010936 0x233c3bd411d8432) (w 0xefc0248a428433 0x18ac35580c50096 0x6641e183c907b2 0x19cc31182190f32)) (q (w 0x243cf87a10dde 0x86629d83f08333 0x126e0628b490d3d 0x1a7c3f2883f1201) (w 0x250c1c9458f818a 0x14dc14f82a30466 0x55c2288a4309fa 0x11f441688fd13aa))))) (q (q (q (q (w 0xefc16083f10b2f 0xf241ec862b0b1e 0x2400c82190786 0x238442f865f0bae) (w 0x86633986230cee 0x26ec207853b02d5 0x1b0422289c282d7 0xc541ae83790d7a)) (q (w 0x271c205840905fe 0x126c34f87e5084a 0x25a433b88e1018a 0x165a18ac6710c9a) (w 0x2418a83bf0582 0x188c42f865f0bae 0x18ac1ec83c30ce6 0x112a2d0c0190792))) (q (q (w 0x200441c80c50b2a 0xf0c1e4862b0b42 0x640cc821902d6 0x165a0b5c11d10a2) (w 0x19cc2eb865f0c46 0x271c544419990be 0x267430887e88433 0x55c228824509b6)) (q (w 0xd7416088fd13aa 0x86457083bb077e 0x14ec1e183c907b2 0x18fc30286231056) (w 0x11f442f86770ce6 0x165627087c4848b 0x9160728105048a 0x6622cbc9c70ddd)))) (q (q (q (w 0x18ac10c83bf0582 0x14ec1e183c907b2 0x6412285970b2a 0x5ac0728009023a) (w 0xefc024855482d7 0x1260638a770896 0x1240ccc53d0b85 0xf0c1e483d90c56)) (q (w 0x165433986230a76 0x47400c821d0093 0x354138424582d6 0x52e0cc81490296) (w 0xf241ec843911d1 0x1e620ccc5f50a76 0xeec30e44399626 0x14ec1e183c90a7b))) (q (q (w 0x165658687d68aab 0x10542ca89e10775 0x3ec2aa87e70db6 0x2bc05380e50206) (w 0x124122816b0332 0x12600c811d02d6 0x19d20b5c4250811 0x29ec4bc83f70526)) (q (w 0x23a0ccc85f0bae 0x13843e442458076 0x1d72024c049023a 0x643d488210c36) (w 0x12602483d30092 0xfe208ec4250dc5 0x19dc30289bb0bf2 0xe9e1d3811e87a7))))))) (q (q (q (q (q (q (w 0x1221fbc719123d 0xe6416d455593f6 0x14ba16dc385056a 0x134c36843a7874e) (w 0xf244dd852f882a 0x268442883010ca2 0x60425b84a28b2b 0x494145854f07e6)) (q (w 0x10cc39c881b06be 0x19c44b4860111c2 0x103c33988490a6a 0x165e33b88ad0876) (w 0x18042cb84331029 0x6042c445978cee 0x1114145854f0b13 0x165c3eb87dd0fb2))) (q (q (w 0x19dc456843b081e 0x1d422cbc67112d2 0x1244145814f0b12 0x1f642d0c4450b13) (w 0xf243eb87d50fba 0xc0433889690b2e 0x24a2cbc9a110ba 0x133c2cb45ab8252)) (q (w 0x16562aa80490b2a 0x165e02484d30f79 0x84c37045958b2a 0xf0c1ec80ed0bee) (w 0x248429789bb138e 0x19cc1b683fb0c46 0x12426788510602 0x1622109c5950aaa)))) (q (q (q (w 0x19c44b484451192 0x53c1d3854c86db 0x1a540a7c49100c2 0x1a621d3c40f100a) (w 0x1a4a1fdc80b029e 0xfec1b68801029e 0x26ec2078b03074e 0x22fc2d0414f8602)) (q (w 0x1a542d586bc86db 0x1d4427b84f906da 0xa240268053042e 0xf6433889690516) (w 0xe6c08f404d9606 0x3141dd8385073e 0x1a64360805380c2 0x14c349436d8012))) (q (q (w 0x2c0c1b6804d1072 0xc040a783c307b2 0x16542aa80090092 0x1354024404d8426) (w 0x124267804d00a7 0x52a026c5971342 0xd9c223414f890e 0x136026821c8427)) (q (w 0x1e843d388710f45 0x134c21987ca86db 0xd7e1af8894874f 0xf2433b8601074d) (w 0xfee02480190c56 0x1b9437881990dd9 0x19dc470879505d6 0x26ec209841109a6))))) (q (q (q (q (w 0x12400c83f10333 0xf642c782f685d7 0x19dc47083fb05d6 0x222175c04d0012) (w 0x133c02442db85b6 0xbae02982ea87f7 0x104e2d3857b1635 0x104c398835f0e01)) (q (w 0x2b5c26982010efa 0x14d4470844d0012 0xf2433b86731092 0x1f121afc3010c56) (w 0xd7e1af841389a6 0x62446a83f30b6d 0x641af43f3881e 0x111e32e854c86bf))) (q (q (w 0x66600c81990091 0x6621f9c3f30f8d 0x134c3be4199809a 0xf4c07b86f28923) (w 0x80424884d307e6 0xd7c1ec858f0b7e 0x19dc470804905d6 0x134180867112d2)) (q (w 0xbac0cc83f085d7 0xfec02484d5009a 0x1a0426980888333 0xe9c31542eb818e) (w 0x6402486770c02 0xd7c175814a86bf 0xbae00c80490332 0x163c1df89b10895)))) (q (q (q (w 0xf0c1e483d90c56 0x6433b88e105d6 0x1a0428b404d809a 0x1134269871d0442) (w 0xfec0cc804d0092 0x146458f404d80a6 0xf244dd840f0a9a 0x1342cb40538c56)) (q (w 0x16c00485b4809b 0xa220ccc21d0516 0x16c145421d8282 0x102c373821d05d7) (w 0x1344dd840f0812 0x111412c86bc843b 0x22fc1008aa90a0e 0x19cc490828910c2))) (q (q (w 0x20042d6883886bf 0x10341ae87cb06be 0xbac26984cf07b2 0x6410e8199029e) (w 0x12426a8049009a 0x26ec2078a1e829f 0x31418a88388333 0xe8c00c814b05ee)) (q (w 0x109424d421d8786 0x18ac1ec84090896 0x87431542eb8792 0x640cc83c907b2) (w 0x12426a804d029e 0x19dc3008476829f 0x10241ae801906f2 0x10241bc862b0792)))))) (q (q (q (q (q (w 0x87600c804d029e 0xf24315837905d5 0x103c33b89bb11c2 0x1340a789a1043a) (w 0x163c315404d8032 0x53e1e483d90896 0x87610c84d305b5 0x187216dc14b1155)) (q (w 0x12402680e5043a 0x8760cc83d90792 0x87405380af0a79 0xf241e1804d01ca) (w 0x41451140a78332 0x13407280a70206 0xbae26a85be843b 0xe8c26a821905ed))) (q (q (w 0xf0c1e483d90c56 0x13407280190332 0x29e053821d0092 0x52c10cc0571109) (w 0x26dc39b80af0702 0x29c0268019043e 0x64029421d889a 0x53c22382ea80a7)) (q (w 0x163c1e98049081e 0x14c1ec85a710fe 0x642cb804d01ca 0x145a0a7c199043a) (w 0x1aaa0ccc0ad015e 0xf643f285d11522 0x13ec06281cd1376 0x151c4c382f105da)))) (q (q (q (w 0x101c207842111ba 0x243c0a0805901fe 0xde405b8aab136e 0x664024801900a6) (w 0x134053844d029e 0xdac588404d87f6 0x29e26987cc80a7 0x263a0a7c02b077d)) (q (w 0x8760028121070a 0x886110837d0a2d 0xbae00481050b69 0xc5615c8329105d) (w 0x27d2051c0c70145 0xd7e224814316a2 0xbaa1b5c37b12c1 0x6bc036437b8622))) (q (q (w 0x20921d1c08f012a 0x15dc288428f851e 0xe9428a43a7934e 0x202415f43d38736) (w 0x29605280ba87e3 0xfe21f9c0410619 0x180c1fcc04101ee 0x57c2d943fb907e)) (q (w 0x243c2f844478082 0xfe61fc86f28897 0x15f223bc37d0449 0x11bc287449b920e) (w 0x98423b44f78a8a 0x11de12b850f0a22 0x26ea27cc4f70771 0xfec37945158082))))) (q (q (q (q (w 0xb44449452f8f7a 0x214054851685a3 0xda4379453d8776 0x19dc47080410da2) (w 0x231c09145558082 0xc3437945778082 0xc3602088f504e6 0xffa1b7c2b306dd)) (q (w 0x148c27cc4f90736 0x28741ff457d861a 0x148c2be8589889a 0xdf4333457d861a) (w 0x16942268a850a22 0x9cc2be8a110916 0xc342918545120e 0x157c2b187a48afb))) (q (q (w 0x2a141ae852e8b1f 0x1514207857d09ae 0xef2186c30d0a46 0x2c8c3df44f789ee) (w 0x15f626885888a5f 0x15f42aac8f30aa9 0x112e225844c8afb 0x162615a82b30a1e)) (q (w 0x19dc30283f90f79 0x165629783f98082 0x28442c4835d081e 0x15f62be854b08ba) (w 0x162624a817f09f5 0x165e0da855b1531 0xee44e884710a79 0x16561ae85948b43)))) (q (q (q (w 0xdbc139840f0b42 0xd741fd800c8b43 0x16244e888f103e6 0x14a42a3840f12ba) (w 0x117c12984d10032 0x1042d0830d0afa 0x14f2006c55506de 0x156438142538896)) (q (w 0x156c3fb444b8e0e 0x9cc18081891272 0x23cc1fc45478082 0x103c2ca825287f3) (w 0x34214852704e6 0x7cc27d400d8afa 0x34297801884a7 0x1f12006c041061a))) (q (q (w 0x188c3e687c913aa 0xb0422180410ce6 0x23cc13983b90a7a 0x149e00684d7099e) (w 0x133c293835d07f1 0x23ca1fcc00d081e 0xfe400c8527899e 0x36020830d001a)) (q (w 0xee21fcc12d03d9 0x122c23782bf0736 0x1c244f2844d0662 0x269c23b8261154e) (w 0x3429189070a8a 0x1e52006c273061a 0x223c3d2430d9336 0x11de28a87be88df)))))))) (q (q (q (q (q (q (q (w 0x278a129c4c904a5 0x1efc006852f0082 0x10ee020843a8a7b 0x14f429183a107fd) (w 0x14f41f08161001a 0x53c1ed400d801a 0x57c342414f933a 0x25f44a6453d8d26)) (q (w 0x15f642e86a48aab 0xc363df8b2d0619 0x16560b380c91339 0x268402b80fb027d) (w 0x4fc1434057910a 0x21742be889d01f6 0x15f62ca805681f7 0xa9a2d0c12b04dd))) (q (q (w 0xe844e845ab8222 0xe944b545ad8736 0x57c3ba45b38736 0x269c13645b59026) (w 0x9b61cd83a50a4a 0x19ca292c00d0ef9 0x1044e345b78082 0x1bcc2e1c0ed0b7b)) (q (w 0x23d42e8c7bd0da2 0xbd417c85d88be3 0x1f1423e8765159a 0x1f2217cc7cd0f92) (w 0x1043e68b0509a2 0x176602084df0602 0x175c2e48a35053d 0x217c2d381d3039e)))) (q (q (q (w 0x1c6c3e68acd092e 0x135418080410f82 0x17c447a810b001a 0x3ea006c0410bb2) (w 0xbe4186874905a2 0x10a4207800d11ea 0x17c429288bf1422 0x363ca87650bb2)) (q (w 0xa240ca8afb027d 0x3ee1be850b050e 0x88c32580e3054d 0x3ec4e8851707d6) (w 0x113c2d68a2d07fe 0x149400688bf09be 0x3ee48d894081c7 0x16240fc81f31661))) (q (q (w 0x28b4215832d0662 0x22fc22685ad09c6 0x134447985d085f3 0x149400680e305f2) (w 0x129c51440e386de 0x142c08442f98966 0x22a41f5430d86fa 0x12d40c9830d13a2)) (q (w 0x10ac1ff8331064e 0x135c17c8a1d06de 0x38e006852501c6 0x1efc2978b2d08ed) (w 0x6a42cc42f9881e 0x4ac16882a71152 0x38c2148a1105f2 0x36292800d117e))))) (q (q (q (q (w 0x14941ff83a104d9 0xffa071c00d0a46 0xdbc00685230b5a 0xbe65538b4084db) (w 0x38c1f284f904d9 0x32a071c00d0a46 0x126c1cd84f715f6 0xa2c52e836f07fe)) (q (w 0x269c130826909ce 0x152c45f8331148e 0x148c29280e3022a 0x3f408b40e3801a) (w 0xb4406f80e10282 0x23ac1d382230b4a 0x12344a0844d0366 0x22fc52385450916))) (q (q (w 0x22d455340df8a46 0x37c31284c5095a 0x28442918429091e 0x16ac14540df917e) (w 0x98405984e700c6 0x123c2a2848d01be 0x279445f8a11148e 0x3429180e30852)) (q (w 0x1a8c442400d8a4a 0x2ce49782211342 0xb6c06fc2191341 0x14941d4859501c7) (w 0x184c0714117801a 0x87c1d4811709c6 0x2ce00685250166 0x8841af84710111)))) (q (q (q (w 0x241a6837d017a 0x2ce00680b3000a 0xafc0ce82d11325 0x221445f80df0c26) (w 0x16cc059842900ae 0x2ce0068525043e 0x53c06480df0295 0xf6a05ec34d07d6)) (q (w 0x3141278259000e 0x10ac15d84db017a 0x1b242d9836f09ae 0x2f600685250166) (w 0x92437f84590e05 0xf0c04686270502 0x53c0fe801d0046 0x3240c08749133a))) (q (q (w 0x221407281110226 0x136c2be89a100ae 0x149436484cf017a 0x8e020800d0166) (w 0xef202bc55b0f05 0x954226847507d6 0xc34063822114aa 0x87c1ff836f0212)) (q (w 0x26b4163408d8b66 0x149410f8023011a 0x135c02a408d801a 0x87c1438197099e) (w 0x340118525011a 0x165406f81428047 0x148c4b5837d0c42 0x11343648abc80ab)))))) (q (q (q (q (q (w 0x8c292862100aa 0x104330400d801a 0x15602081228047 0x10fa046c041024d) (w 0x10409240b38082 0x38e0208890817b 0xeba084c0410879 0x1041d841138082)) (q (w 0x48e02083ac822f 0x2452092c04107f9 0x10448841278082 0x53e02089be8297) (w 0xda210cc041115d 0x10444542218082 0x93e02088628493 0x235212ac0410aad))) (q (q (w 0x10418042598082 0xb1e020866284db 0x21c216dc04110cd 0x10452943018082) (w 0xc9e0208436861b 0x21921a6c04110a5 0x10443a435f8082 0xe86020849686d3)) (q (w 0x19b21a8c04106a1 0x1044dc43ad8082 0xec60208574875f 0x235a1dec041119d) (w 0x1043aa43fd8082 0x10de020884487ff 0x2cda21ec0411521 0x104401443f8082)))) (q (q (q (w 0x11d6020864688b3 0x2a23bc0410a75 0x104446400b8082 0x8ae020822a891f) (w 0x6224bc0411699 0x10402640198082 0xfde02083f6809b 0x1221b6c04106d9)) (q (w 0x1041d540498082 0x129e020887a8757 0x207a020c041143d 0x52a256c55f022a) (w 0x180408944b582be 0x13de0af8578898b 0x1eec3b283b50de5 0x1bfc1da877089f3))) (q (q (w 0x20fc1ad45258fae 0x12d43eb435b80aa 0x294225ac6f50ece 0x22fc126453b84c2) (w 0x936133853b04c2 0x4622abc0750119 0x137c136457580c2 0x13ca2c4c7330afb)) (q (w 0x183431f8109064a 0x3243ac43258686 0x124e2d284928687 0x2ca2cac0eb0179) (w 0x5540464599915a 0x3322d2c07502ab 0x17822d3c0030012 0x2b7204fc38b013e))))) (q (q (q (q (w 0x1f458345ab90fe 0x16ce0c482588b5b 0x208a2e8c1db1061 0x1e6a256c55b095a) (w 0x10cc3cc45d99462 0x40c055866e8bc3 0xcfc26c81688be3 0x496301812482d3)) (q (w 0x163c3fc85610f35 0x22d4528458f89a6 0x17e626c844c8bef 0x163e2c78af70f29) (w 0xbae0ce805b05d5 0x1512236c46d0899 0x286c27d4603950a 0x66e175819a8c0b))) (q (q (w 0x49a175c0750179 0xd041af460f8b1e 0x8ac1ad87808c23 0x9445368aca8457) (w 0x13543a4435b84b6 0x61c29f86048c37 0x1f0c1fb868b03ea 0x13543a484c90a9e)) (q (w 0x944565835b0a56 0x134c2c7879504b6 0x1d94106824886b7 0xfde2c784d306b6) (w 0xc0400b80450add 0x2b3422384a5037e 0x135452887490302 0x14b4281820f040a)))) (q (q (q (w 0x1c6c3d587c10a32 0x25a42db89210f8a 0x163c12a88bb0a42 0x13441ad87950eca) (w 0x134c3e583f70efa 0x119c566861a87ef 0x1f141fb854508f6 0x13441ad85b70c46)) (q (w 0x9aa1fbc58f09a6 0xd6c29183a714da 0x11141fb426b89a6 0x1264226826b0f96) (w 0x9ae26884d30f8a 0x134c13584cf0f8d 0xd6e321825484d7 0x45a161c2c308c9))) (q (q (w 0x7644ba43a78c02 0x1106220852087ef 0x1032232c58f0759 0x24d4528452b861e) (w 0x1f7c130859f162e 0x5e402387d50ab2 0x15be2c788b28a8b 0x298a302c63304a9)) (q (w 0xb9c1e8807901ce 0xae415a830285cf 0x2c411443d1883a 0x18761a581088c37) (w 0x1d2c310c56107ed 0x22a40978a008c4b 0x16f4072892a8c4f 0x28040fb85450b3e))))))) (q (q (q (q (q (q (w 0x11c3128797054e 0x1b4c2af85c28a8b 0x1e5c2a2812d0fa2 0x25cc25a45458c4a) (w 0x1d2c34681db0a3e 0x167e44185f6896b 0x5d22a2c5450969 0x156423e81db15b2)) (q (w 0x189c3ef868d0a3e 0x23cc21d417584d2 0x27942078a790fa2 0x22e426c8a930a9e) (w 0x171c07288ad0516 0x5d412085770f76 0x1d9c4b987d702be 0x18943cb874b09ca))) (q (q (w 0x5d62a287cf008e 0x246c3dd84d90335 0x5d42fb85450f9e 0xb9c28a419b808e) (w 0x157c09385bd06be 0x2ccc20786d30fa2 0x9842738a5f0a9e 0x1ac425a819b04ce)) (q (w 0x1f543d6871f0fa6 0x1e5c0ba85f70e96 0x22a20cdc0470c4a 0x66c134825f0b3e) (w 0x11c312879702ea 0x6c44f285f6808f 0x11c37a41758352 0x19e2023ca1515c2)))) (q (q (q (w 0xd5c45a892b0982 0x144c3ab89488337 0x14a40d4c2890a9a 0x172456e42e78436) (w 0x66455944b5847a 0xe02260c2890a2e 0x2be1cd8401015e 0x54428fc4cf1329)) (q (w 0x3ac2de45458436 0xc7618e83048b3f 0xf1e1e283c70bd5 0x170e1538179162d) (w 0x119614e829508c9 0x1c822f5c4c51165 0x204a1a2c3450692 0x251c23f4625888a))) (q (q (w 0x31c06486148c8f 0x192e2c78520818f 0x1bba302c6050949 0x1e32328c58f12ea) (w 0x2182330c7eb01ee 0x83412c466389fa 0x6fe0ec81be8ccf 0x21fc0e0808d156d)) (q (w 0x5c4019466991b2 0x45c1c483708067 0x6241d841178226 0x19ba0b8c78f1036) (w 0xdc600481030dce 0xa9c0bc82390ad5 0x3a621280e88713 0x2a82230c0c108c1))))) (q (q (q (q (w 0x1d40a540ad815a 0x1c0c2af86f88ad7 0x19c648487f48cdb 0x48a339c5bd0de5) (w 0x16dc46585150f0e 0x2440d5819c8ceb 0x1e9c2f087968cef 0x1fb430f87e88bc3)) (q (w 0xe1230fc50506ce 0x23143df4679873a 0x1a762de86f88d03 0x8a350c3cb0a29) (w 0x16ac44a40238ab6 0x1a44413856a8d47 0x24e42a380568ad7 0x151e08a852e80af))) (q (q (w 0x21fc17a80550e05 0x95c00c46a98bba 0x209c0a586f88033 0x148c031414b8ff2) (w 0x6412b88f28d5b 0x2a12bc4d30033 0x9b412b87bf0a8e 0x2e00c84d50032)) (q (w 0x268426084010019 0x1cdc4db84c90a9e 0x147c49784d3043e 0x267200cc21f09aa) (w 0x2a9a015c02b0052 0x4fa12bc8b50d92 0xf6a28fc88505de 0x26840cc844f08e6)))) (q (q (q (w 0x87c00282ef0496 0x1134259825687b7 0x87c125817708e6 0x26dc057854e84af) (w 0x153c2148afa8967 0xde42a082711126 0x139c27184b30686 0x59c00388850d92)) (q (w 0x92c0bb89a10056 0x144411c845f136e 0x37c09e402b843e 0xf6c00c800b0056) (w 0x6610f82570496 0x92c00c81c71109 0x13843394019843e 0x2684072800b0b1e))) (q (q (w 0x1cdc260854e827b 0x5344ca898b0956 0x59e44280df043e 0x264c138898b1441) (w 0x265426c8aca838f 0x59c0e382511276 0x147c06080c9027a 0x87c00c80df110a)) (q (w 0x10843a240198016 0x4f60a88a5081bf 0xcfa0b3c3c910ad 0x40c30c41c7860e) (w 0x95e1e4843a8207 0xf6e15a83731489 0x24c04880350265 0x117622e84e688bf)))))) (q (q (q (q (q (w 0x163a259c2f504d9 0x45413544ad895a 0x139e26a854484d7 0x121a288c5470b1d) (w 0x140514487800a 0x147e2af861c8147 0x1321e8c2bd07a1 0xcc418a404d8ab6)) (q (w 0xb4615982d0862b 0x17c2192c55f0649 0xaf41ed45458012 0xf6e45f895c857b) (w 0x129a0cdc1510335 0x15842c444a78ab2 0x27e156809e8a8f 0x1302029c2ad00a5))) (q (q (w 0x158c1d542ad87a6 0x1062ae80408757 0xa8614e858f0541 0xb42026c5310099) (w 0x156423b42b7856e 0xdb62c7836c85a3 0x1a1e9c58f0869 0x159a12fc26504be)) (q (w 0x10d60af826588fa 0x852260c3c90045 0x8fc14b8043002a 0xa7c51f89b50482) (w 0x8562ee887f0b92 0x7922acc45308cd 0x2cc20f2c58b0b72 0x187c47d455d917e)))) (q (q (q (w 0x236a2b0c4410c9a 0x51437945638256 0x1626540854c828b 0xdf61be82230a2d) (w 0x1fe43fe88370a6d 0x174c383458b91e6 0xd3433f45b98dfe 0x1bfc383869f0e06)) (q (w 0x57c25a434d8df2 0x1c0c0f1867e896b 0x102c2f1840c83c7 0x171c16084c48ba7) (w 0x178e53c8122898b 0x17c6315800b008d 0x18761e183c9155a 0x269a039cacf00e5))) (q (q (w 0xa543ca461f8a46 0x6241ff462b8da2 0x166c4588aba8d63 0x1ade57f87688d67) (w 0x1fac40c82131025 0x1632109c7db103e 0xc405c82c90bbe 0x35c06c838f045e)) (q (w 0x27f42cd80a10b22 0x362018c3cd011a 0xc42cd80130b22 0xc61e6814f011a) (w 0xa24145821b0b85 0xdd41ef83ba8143 0x86e2138a0e8173 0x8be3c584450f11))))) (q (q (q (q (w 0x1f2a164c93d0ee5 0x1004215438f89c2 0xf362a6850f0736 0x1c1c1efc3c905b5) (w 0x234446f82da884f 0xda2213c047084e 0x16363ba877911be 0x1c1c38183c908ed)) (q (w 0x109c434858d11a2 0x1be2213c8f3008e 0x109c23bc76b11a2 0x804451828b01ca) (w 0x6244404427808e 0x164626c87948b1b 0x1e6a012c3790049 0x21a41af45df950e))) (q (q (w 0x2c12e85d88d73 0x19d22ecc00b0bbe 0x1bbc4da85e101ca 0x22cc30088e10f2e) (w 0x17643cd800b0b1e 0x1e6a2ecc00b0f2e 0x14cc3d445df8016 0xd7c18c861d081e)) (q (w 0x244275832b0166 0xec417f81cd0946 0x2040ab801d1312 0x1e8c0c484d30f4a) (w 0x258c30688c10ef6 0x163c26c82550c66 0x1ea428c8166803b 0x1aaa059c9dd0a92)))) (q (q (q (w 0xf2c3d4816784ba 0x2c2c7843b04ae 0x128c25b80b3081e 0x2ce00587a305fe) (w 0x39407589650d9d 0x8041e985b30f32 0xcfc16680290496 0x1e843cf86ef0166)) (q (w 0x62426987a509ba 0x1834460877b0f46 0x95431989630cbe 0x2c2c7801909b2) (w 0x2c00c8081003a 0x1e641e986ee803b 0x8042d980e500be 0xd4c19c887d0e6e))) (q (q (w 0x23043d1844d003a 0x1e7c2c784d909ba 0x177c00580190ef6 0x2c38b87970bb2) (w 0x1e942e886ee803b 0x22ec0c4868909a6 0x2ce005858f04aa 0x1bba125c35b09e9)) (q (w 0x1bbc03a800b0c1e 0x2c00e826d0d12 0x2d4182401d89c2 0x2d622a8321034e) (w 0x25d20d3c075087d 0x25ec00e800b0b1e 0x2542166c01d09c2 0xc1646e801912de))))))))) (q (q (q (q (q (q (q (q (w 0x20843fc858106a1 0xb6c19d87f48657 0x12ca19dc9630cbe 0x30401a802d02ca) (w 0x1464195833b14f2 0x17741a080810a9a 0x2c2c784dd15ba 0xd541a788dd0606)) (q (w 0xcdc182403586a6 0x232201ac353006a 0xd43f9835f081e 0xd61a0800b0b1e) (w 0x1aa2182c4ed0ced 0x1384145826d01ca 0x73422f806d0356 0x7401a808112ea))) (q (q (w 0x163c56e80df0006 0xd600c80050016 0xd44e58a931611 0x134c00c80df09b2) (w 0xd60028003059a 0x2c2c7828112e9 0x6ae270826c81bf 0x1c0a140c5610a41)) (q (w 0x22f2166c69700ea 0x1a42195c8b305b6 0x1a3c33f867b08b2 0x136410943378d1a) (w 0x2b742ee820105ea 0x2c2c785210c9a 0x74269826d043e 0xd601a8003000a)))) (q (q (q (w 0x7643ed89b50e05 0x3942b7897511c2 0x74005858f0512 0xd42698003000a) (w 0xd627084dd04da 0x26d2109c1a715b9 0x25e448c870315aa 0x1edc40387350f1a)) (q (w 0x25d447085dd03b2 0x2c2c7856f15ba 0x1400e826d0022 0x138401a85f10006) (w 0x142c1403589a6 0xca44ee85ba843f 0x37a19dc363060e 0x71c1f8435189a6))) (q (q (w 0x25d416d81d90682 0x48410e83c307c2 0x163c1a180c905aa 0xd4404084d30016) (w 0xd042cc4081806a 0xc6417a8a7d0bb6 0x71e00182bb1012 0x21f453e83630a65)) (q (w 0xf841bc84d9038e 0x3244c781210786 0x163c04080350686 0x2061a884d30016) (w 0x1443e833b14f9 0xf840648121131e 0x2043f98343148e 0x2b72090c4e104da))))) (q (q (q (q (w 0x1be40d3800b0b1e 0x9b404081210d22 0x10e2040c03509c2 0xc1c194800714d2) (w 0x29f4128825b0a82 0xb6c28a80b30682 0x1384136858f0ef6 0x291c1f083c30f36)) (q (w 0x1400e879f0686 0x2c26c87a30006 0x29f434440078102 0xb6c18383410696) (w 0x1134003802b043a 0x1e94270858f09b2 0x32426e879b09a6 0x1e7c1a18a470786))) (q (q (w 0x14040801d0016 0x3244c740078006 0x163c2ad8b1c8057 0xde414580848103) (w 0x1540388ad4810b 0x12d440a4071811a 0x1f2c3fd84ad09ba 0x1d6c100800b0eee)) (q (w 0x4860af88148167 0x147a0d3c4ad0ff5 0x16f20e3c1db11ca 0x1fec25682bb908e) (w 0xef2059c0b30e0a 0x2cc3c78705034e 0xe242a642f58fda 0xcee26c87ca8633)))) (q (q (q (w 0x12b426e812102e1 0x2c3bb81db0ff6 0x5c6269881e8243 0x2cc3ad833b0242) (w 0x2ccc18c41218f96 0x3ac3708425025a 0x1a6438281a70b7a 0xbd4059878f0242)) (q (w 0x1e9c2c783f68167 0x1f2c0b8875b0166 0x10620780408167 0x922059c38f0165) (w 0x163c2de896704ee 0x163c4b34121853a 0x2c3ca4171853a 0x9de17f89c2834f))) (q (q (w 0x5ac212835d0816 0x8241b2850685eb 0x18dc31c85650bca 0x5cc27484bf0862) (w 0xb8c0228017034a 0x236454a81c50762 0x193412a886f15ba 0x111430283210a42)) (q (w 0x3ee00580fa8413 0x2ca171c6590e15 0x45435f40b7816e 0xc662ad855f0d86) (w 0x83433389c10881 0xa1c10084f88677 0x726270806f0392 0xb426682b305b1)))))) (q (q (q (q (q (w 0x66415681490a9e 0x526516855d050a 0x171c3008a790225 0x2c0238765047e) (w 0x80444e802d0582 0x2c06781490512 0x5dc4a085231152 0x654516855d02fa)) (q (w 0x15740bb81c90396 0x28b426a84e109b6 0x52600584df089e 0x72629980af13b5) (w 0xab6057850b0a99 0xab42878519084d 0xa1c0e4891b0c4e 0x5240c78ac70516))) (q (q (w 0x2c26f84d5089e 0x27fc29489448293 0x7bc0f581e70aba 0x135432341498292) (w 0x2c12685f7032e 0x63c09e41c98292 0x52600581490392 0x1efc5418ad10a29)) (q (w 0x15ac37c41c9881e 0x7ae136855f0bde 0xb343ba85b50af1 0x1baa0f5c26d03d6) (w 0x1bc485852509ee 0x21f41b7803d060a 0x2cc14081eb025a 0x2c1368181008e)))) (q (q (q (w 0x1dd42af876a83d7 0x2484164850283df 0x362140c5b70492 0x140c33883190796) (w 0x171c2e085930c9a 0xbc14081ef047e 0x237419c833d05fa 0x22fc26e81eb081a)) (q (w 0x80451d80470166 0x72400581490512 0x14640c9819105ae 0x153c1d288bf0b86) (w 0x9a445285410a7e 0x140a881ad0ea2 0x534005813d1246 0x7bc468866c805f))) (q (q (w 0x1efc56886728323 0x64e01780e505ae 0x16f434f86a10df1 0x55c44f85b48393) (w 0x1c0c1eb85770582 0x2c18c855f0796 0x15dc26e85ee83d7 0x7240f781eb0df2)) (q (w 0x64c136800b008e 0x52416b802f01ca 0x229429f854f081e 0x5440d6875104d2) (w 0x246a017c00b027a 0x64e00588a50a46 0x2c15381751259 0x2344383417582a2))))) (q (q (q (q (w 0x72623b84c10ef2 0xa1c2a582010a32 0x9a40d880e5081e 0xa9c05088b70b86) (w 0xbc0a888bf008e 0x26ac05e41b18016 0x1994468887f03d7 0xc9c29c8aa310d6)) (q (w 0x7242ad83c9081e 0x24bc47941c988ee 0x130437c85170b7a 0x6b42a7840f015e) (w 0x7241008289050e 0x4bc0a4802f008e 0x72600582690362 0x1a4437c80750769))) (q (q (w 0x153c20784c10ed6 0xa2c14481ad0402 0x9b402381c901ca 0x2c0d8812f0292) (w 0x7ae46881ea8393 0x2adc33f82c70e05 0xf2430b887f03d6 0xa2c072847704ae)) (q (w 0x12dc20788f30402 0x153453681a9114a 0x11c0e485190a96 0x524005826d005e) (w 0x6a613481b1025e 0x19242e884d11041 0x22ec14382410302 0x166c2ce82011162)))) (q (q (q (w 0x1a6c03a808d029e 0x9a40d487790e0e 0x4bc0a4800b04da 0x9243b541a98362) (w 0x184404841b18a2a 0xdbc57d80ad007a 0x27940d9840f054a 0x14cc0c881110262)) (q (w 0x5340a8826f022a 0x8040ba828b01ca 0xbc0d48193050e 0x13e20c8c00b008e) (w 0x11cc01c802d00de 0x237426e814308e2 0x297445f8191020a 0x11340888131019e))) (q (q (w 0xab44ed85230e12 0x5340a8826f0a66 0xa1c10081750516 0x2c01781a90326) (w 0xa1c072820108ee 0xbc0d481930516 0x1572016c00b008e 0xb4017c26104ce)) (q (w 0x1fac2af87e08073 0x112c21a86fe8287 0x1a7c37587030e0e 0x6044588b0e82eb) (w 0x57c046848f0b36 0x22d425589408323 0x24b40cd823906ae 0xe401681490016))))))) (q (q (q (q (q (q (w 0x1abc56682648353 0x1f243b287c50f9a 0x255c20781b08367 0x5d447982bb0402) (w 0x2c023826d0016 0x7260a4803914f2 0x9b40ba88f3024d 0x2c02380390292)) (q (w 0x9b426c81b283d7 0x11c01c88f30292 0x2c0d842658016 0xb740fb80368363) (w 0xcbc532833f066e 0x133415983290666 0x19740d8840f0a9e 0x1d40d982651282))) (q (q (w 0x23cc53c81eb00de 0x5d401681c90aba 0x11c01c814904da 0x5d415d82010016) (w 0xe40a4826d11e6 0x220201bc00b008e 0x15a40c0857f0066 0x39402180750516)) (q (w 0x4c37c85770322 0x44c091809b05ca 0x164c30080d701b2 0x9042e285c71176) (w 0x1c9c3d8876b0d6a 0x29e413685ef0fea 0x52400580470072 0xce26980368027)))) (q (q (q (w 0x39c4568af10875 0x120c12085770b8e 0x4b42b380790da2 0x1eac38d87c10322) (w 0x1a2c29787c50f9a 0x9b401986f3159a 0x11c01c8a790352 0x4e00981490016)) (q (w 0x27ea04dc19113f5 0x23da04dc09b00ea 0x1bfc40b80750062 0x21c098810b0136) (w 0x6a401b826d0026 0x2c023803914f2 0x4e01b811b0292 0x2c00980330ec9))) (q (q (w 0x11fc11b89408027 0x13740094031932a 0x11e2019c00b0eca 0x804284823f098a) (w 0x135c4ca89410c8e 0xde0bb817f09a2 0x157417384d70061 0x4c0198a79006e)) (q (w 0x11c0a4802d0072 0xdc2ae819b0016 0xb40a4804714f2 0xcc009800b0072) (w 0x1a4403a814a8027 0x22a400940318bde 0x3ac59d4013805a 0x49c2d185bd024e))))) (q (q (q (q (w 0x2c9c2af810e805b 0xce1368057022a 0x157c34d81150d2d 0xcc2d286910ab6) (w 0x157c040403784da 0xcc2c740398fee 0x4542c74033836e 0x22d40bc855c80af)) (q (w 0x2062c78835054e 0x16a415386ad14a1 0x2c019808111e6 0x23ba040c1810b1e) (w 0x44452383cd08da 0x148c4f285330662 0xa2c2d488bf14a2 0x163c00588f30026))) (q (q (w 0xcc04081810137 0x20626985108067 0x8dc49440338066 0x7e40f981150b2e) (w 0x2427640d78b1e 0x18c2d48a5112fe 0x366356858f0016 0x1ab406c85a9044d)) (q (w 0x6dc2c7800b11e6 0x134c00640d781ae 0x1cbc31a40d9904a 0x2c44ed84430942) (w 0x12dc22e809b1146 0xe411a820113ca 0x23cc133800b03de 0x15041dd40b18b1e)))) (q (q (q (w 0x14ec2ae82ef114a 0x89c114861b0026 0x20447982670162 0x8d415380330016) (w 0x2ca058c0d70b1e 0x168441a40d78a2e 0x4540058151029a 0x43e27e875081cf)) (q (w 0x163c040826711e5 0x20642e886948223 0x68410181e48227 0x4e44038b0b0f1a) (w 0x157c02885ee8237 0x123c0aa81590236 0x4c4043866d029e 0x2040f78033053a))) (q (q (w 0x444153858f0016 0x20447982690b52 0x51c47540518b1e 0x10bc31a820d0166) (w 0x19b40a780370cd2 0xcc0db8051025a 0x7bc01c82a70162 0x163c04088f30016)) (q (w 0x273c17780ca806f 0x153c2a087290776 0x26540d688a50326 0xdc00982870512) (w 0x163c00588f304d2 0xde04080b1036e 0x1e0a028ca3d050d 0x1b5a043c78d0abe)))))) (q (q (q (q (q (w 0x5ac088c6df0abe 0x19b44ef80eb0286 0xa0c28280e506ba 0x1ab40598087041a) (w 0x2c01c88f303de 0x172c04080630a32 0x7340e085af0c9a 0x2c401b80510066)) (q (w 0x35a019c58f036e 0xde1ae844309fe 0x6d2028c08111e5 0xb3208dcb0b0abe) (w 0x19b403a86910abe 0x7c40fb811a828f 0x3ac48e41498b1e 0x4b4088857701ca))) (q (q (w 0x163c00581ef054e 0x2c43df84dd0bde 0x51c0a4866d0016 0x163c02885a90066) (w 0x211c2bb40338102 0x23ac05986290f1a 0x137422685b51026 0x157c40387b70f92)) (q (w 0x14c4058866d0066 0x14400581ef0072 0x20fa019c58f0102 0x229c05940398d66) (w 0x15c56887be8103 0xcc293803309b2 0x99c2d4811a8067 0x454019826d03ce)))) (q (q (q (w 0x21a02bc58f00a2 0x9b427e8039049a 0x2c08a81ef0066 0x28ac45340398b1e) (w 0xfec2cd835d1162 0x103c04d8087107e 0x2cc2918533114a 0x2c08d81ef0072)) (q (w 0x144130811504ce 0xe62c78057054e 0x8fc291820111f1 0x166c35988b10166) (w 0xcc13680870442 0x2c028811503de 0x63c04d40578b1e 0x194a04dc03304da))) (q (q (w 0x1704326850506ba 0x1464265820d1576 0x14cc2a6854f0166 0x21c02b8111084a) (w 0x16a408d88db0136 0x2c01c81ef0286 0x454019826d04ce 0x454336858f00a2)) (q (w 0x9b426d858f00a2 0xe62d580338066 0x1724028c03315b9 0x1bbc0f1865080af) (w 0x1e9423783ac810f 0x92a04dc0330f1a 0x257c28a40b18066 0x44601983d9049e))))) (q (q (q (q (w 0x2ca08dca7f0e0d 0x144c059414386f2 0x52644e80b2828f 0xa8a0a5c4fd0891) (w 0x13f4114414f8066 0x56627e838482ab 0x2ca0bac0330875 0xcc29c41778a46)) (q (w 0x646019853682ff 0x2ca0c9c3750165 0x13f41c1419b86ee 0x6b627e83868353) (w 0x2ca0d8c37f0165 0xcc27941b38a16 0x70601984ee836b 0x4220e4c03309e1))) (q (q (w 0x88c05941098066 0x796019829e83c7 0x2ca093c033024d 0x13f44aa41e79306) (w 0x7be019851483d7 0x9220f8c9a50165 0x13f450c41f78066 0x80e50e80b283f3)) (q (w 0x93a111c03312c5 0xcc2db42278066 0x8d601985208453 0x952124c0331165) (w 0xcc12c424b8066 0x93e01985bc849b 0x290212ac8250165 0x299c059425989fa)))) (q (q (q (w 0x99627e882e84c3 0x2ca133c4fd142d 0x1ba4059426f93ce 0xa0e27e89c48503) (w 0xbda077c0ef0165 0xcc16d429d89fa 0xa8e52c80b2853f 0xc32152c0330601)) (q (w 0x23ac05942ad8066 0xb1e47c80b28577 0x2ca166caad0165 0xcc1af42d99556) (w 0xb764f280b285b7 0x2ca172c4fd1569 0xa6c05942e79582 0xbb617680b28537))) (q (q (w 0x2ca025c04b0165 0x14cc05942ef85e2 0xbde4eb80b285e3 0xeba180c0330725) (w 0xcc1d8430d8066 0xc9e01983bc8633 0xff2197c0330a69 0xcc1ff43338066)) (q (w 0x77e01981de866f 0x116219ec033086d 0xcc59043518066 0xd6e59580b286ab) (w 0xdb216bc4fd05ad 0xcc024435f89fa 0xd9650980b28093 0x87218ac4fd0629)))))))) (q (q (q (q (q (q (q (w 0x13f41bd421d89fa 0x6660cc80b286db 0x111a006c00d0165 0x21dc05943758066) (w 0xa3e14780b286ef 0x2ca1bcc03307e5 0x13f418b437b8d4a 0xdfe0198974862f)) (q (w 0x2ca1c1c9db0165 0x13f44bf438591de 0xe26019866a870f 0x2ca1c7c0330c09) (w 0xcc2cf439389ce 0xebe27e8744875b 0x19d212bc03304ad 0xcc34e43b18066))) (q (q (w 0xef601985ea876b 0x85200cc0190165 0xcc22042158066 0xf3627e86788797) (w 0x174a09ec4fd0279 0xbe405943d389fa 0x28605080b285f3 0x16e21ebc0330b65)) (q (w 0xcc35143d98066 0xfce30f80b287e3 0x2ca1fbc61d0165 0xcc56f437d86fa) (w 0x86e10d80b287f7 0x1ac2109c0330425 0xcc35c43fd8066 0x87e27e821e87ff)))) (q (q (q (w 0x186a05cc0b90165 0x60c059442789fa 0xcc27e832a8307 0x21604280b28657) (w 0xf7a012c0250165 0xcc10443df8066 0xcee019833a8413 0xb2217c4fd0c8d)) (q (w 0x364059402d8066 0x2ce237878c8067 0x1bbc3bd89df0f45 0x50c33740d98f32) (w 0x92c2228ad2886b 0x1be443581b4886f 0x24142a144398e06 0xf2a21dc6ff0e02))) (q (q (w 0x15ec103827d0466 0x11f454a427d80a2 0x1e2458c875e887f 0xd1c2b844418f16) (w 0x1e8c58c87608887 0x8341eb44478f42 0xf0c0f7876a8893 0x13843b2444b881e)) (q (w 0x153c265899488b3 0x2a3c526836b02aa 0x7ba1b5c76f148e 0xf0c1b58769082a) (w 0x1b2c3b584590896 0x117e1e181ee88bb 0x7aa236c4dd0ec9 0x112c22e854d0472))))) (q (q (q (q (w 0x11be263877488bb 0x1b2c3af829502e1 0xacc5a7447188ba 0x127c0c6831c8567) (w 0x18cc3b882c9086e 0x1db439085f30496 0x11b40c6c4990ec6 0xb7e16f83c3053e)) (q (w 0x1dcc18ec4d90ec9 0x2a2c15f42df85be 0x153c25b82b305be 0x103c20a8419082e) (w 0x1d7c1e1876f03de 0x1b2c3b580d508ba 0xb241ae870a81ab 0x195c26e8407151e))) (q (q (w 0xd1c3b282b1060e 0x105c08a87690eea 0xa7c490840f082a 0x1d8c3b6822903de) (w 0x1dac23887610786 0x291c18d85310d96 0x63206ac76f01aa 0x1dcc14f846d068e)) (q (w 0x1dd42a784b70986 0x105420b8769098e 0x88c306844b02ea 0x35435383e30636) (w 0x1dbc22e875f0ed6 0x1baa06ac6cb0786 0x4c3af86cb075a 0x134c3b2418d81aa)))) (q (q (q (w 0x1d0a16fc7750563 0xad426e82650592 0x1dcc1d7876f0606 0x1de21d6c24b0c66) (w 0x1d9426c83ad0756 0xf0c0c6876105be 0x10543b4840f01aa 0x3563b5845f0d96)) (q (w 0x10cc0c6c8cb0451 0x1da41e1804705bf 0xebe072824e875b 0x89e1e1894b044d) (w 0x49a20bc44b0ef2 0x77c579441980de 0x1ea434d83c70542 0x1ee4406873d0dc6))) (q (q (w 0x88c0f785d70792 0xf1e1e481ee83bf 0x1efa219c86f0495 0x11c26980a7078e) (w 0x53a1e3c40f0476 0x8040e687951186 0x2dc12984fb09a6 0x24bc1e382ef05da)) (q (w 0x153c264815311ba 0x53e26482dd0992 0x5d427d83fb0f35 0x123413583c307d2) (w 0x54c264840f11ba 0x53c16b82230c1a 0xbb61ac8a6084a7 0x198c26482530a9d)))))) (q (q (q (q (q (w 0x1234176414f829e 0x94c5088aa284a7 0x2a6a129c4c902a6 0x291c11481ef1196) (w 0x103c214826b0786 0x13240a982dd1546 0xd6633182ed829e 0xca199c0750665)) (q (w 0xf0c023800d0596 0x1e6c57481ef04ae 0x88c306821b02a6 0x13241ac854f081e) (w 0x154a019c23b029e 0x11ec27d83410212 0x1834019819107f6 0x103c11482231092))) (q (q (w 0x13242a585190a9e 0xce07382ed014e 0x153c1b783db0929 0x7cc08a84c9029a) (w 0x1e6a073c033029e 0x1222084c37f03be 0x15640af815383a6 0xdfc26a826d02be)) (q (w 0x8a431181a109ca 0x14642818139040a 0x8a449084c90a96 0x64626987c68273) (w 0x133c2988139088a 0x4e426987948273 0x1344331841301ce 0x3408480468273)))) (q (q (q (w 0x12540e681f509a6 0xdbc215831b065a 0x152c16e840f074a 0xcc07381390a9e) (w 0x5340d084c9029e 0xbec1dc40338476 0x12a00fc08f003e 0x3bc05b81990152)) (q (w 0x1de4011876a81cf 0xb6428c83c3148e 0x103c4d9844d0ede 0x1d92077c1430812) (w 0x26cc15f80ef0502 0x1dbc226814303e2 0x166c524877481df 0x12a44de805509a6))) (q (q (w 0xbbc23c87710a9e 0xe0c3bc82b307d6 0x95413783c30a32 0x1bac07282d906ee) (w 0x41415180c3004e 0xf043b780e70812 0x21fc02a40278286 0xf0c3b581750c2e)) (q (w 0x41415186eb059a 0x426207876f01ce 0xa423c831d01dd 0x1dbc025829b130a) (w 0xb9c04240298286 0x2dc0f180290e1e 0x422014c76f01ce 0x1d92014c02901ca))))) (q (q (q (q (w 0x9c08282a305aa 0x1dbc07380290812 0x13742fc40278286 0x1baa013c0270eca) (w 0x291c023876b06a2 0xa63b783e70d4e 0x2161b083950559 0x181c2f3836705c5)) (q (w 0xd1c18e82c9010a 0x35408587630eda 0xf0c14f81ef0646 0x14c411489210ed6) (w 0x11b43b78a47008e 0x181c17482c281df 0x133c01482c9010a 0x11b43b880ef0eea))) (q (q (w 0x1d8c3b68a47008e 0xc8c06a810b0ede 0x1dac1e1829f03de 0x89a014c2290c46) (w 0xa43bc81ef081e 0xeb2014c3c30ed6 0x354214854f062a 0x11b416440858052)) (q (w 0xe541c58501151e 0x42c3b1876d0c0e 0xfb401480d50636 0x24841e1876b03de) (w 0xd1c23740ef8452 0x1dac1e1829f01de 0xfbc2c240ef8052 0xe3c1a484111242)))) (q (q (q (w 0xb2414f81ef0452 0x11b43b987630eda 0x293a084c741033e 0x14c418d81090852) (w 0x11b4164838e8213 0xbfc1848773033e 0x10da09cc7410052 0x12dc2618773033e)) (q (w 0x4e426e83350ee2 0x1a1403583410eca 0x1da420b83c30212 0x1d0406a842901de) (w 0xf0c14f876b0052 0xfbc24f406b8ed6 0x7bc11a8969055a 0x12dc28c836b0ed2))) (q (q (w 0x1d9426e82c90ee6 0x2141e1876b0a9a 0x10a4035854f0986 0x116420b802901aa) (w 0x1ae2a081ea8053 0x87a042ca830f7d 0x110c16d40d58192 0x326064821c81df)) (q (w 0xcca052c0a5023d 0xdb40d6410983b6 0x63409141398032 0x53637a87070792) (w 0x1bbc38181d90355 0x53e00584d30ca2 0x63603e887d067d 0x22fc19f89d910f9))))))) (q (q (w 0xcf400741998832 0x1a220cfc00b0e2e 0x138413680df0426 0x53c005819909a6) (w 0x66607b812481bf 0xa2c3478687092e 0xc4402d80590426 0xd74270826d033e)) (q (w 0x66441f405985fe 0x53c05580588333 0x16606f83b30686 0x134c1368621018d) (w 0x2c055871709c2 0x63c3b30686 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,136903090692231),(5,1581239),(6,995415378846400626),(7,657604719695413264),(9,14362878139),(12,12550856818),(14,7896138809285666750528),(15,4361238062473167932601977978077324),(17,544999333096554584),(18,986406525491798130),(19,986406528108871734),(20,119309226369078),(21,968389382498607239),(22,837755302261940255),(23,136902151200940),(24,594280738807008921465844523039),(25,16174653495),(26,117661637206151),(27,97863179329587),(28,287),(32,66526695325761),(35,14362787926),(36,9150666050926625734753),(37,8412701704137785655410),(38,1035928528602734689),(40,432),(41,2332724718724998253256490438705158),(42,19193389082),(43,311),(44,64987548262639410370240656),(46,8744666513181148037259),(47,8412701700842472407194),(49,134156526633137),(52,8117346603139205382289),(53,134704738500723),(56,117578587792402862385127441),(57,981886983817388059),(61,163421989087055435124835434502),(64,136903291977842),(66,117661569843289),(67,131954281414686),(68,8486470663288824971398),(69,616564265231168433073143865382),(70,19193389070),(76,1892382),(77,8855301948774091194416),(79,2028471242300489109506482273075206),(80,8412584595154713919602),(81,8486488680436113793171),(82,544757698139343629662230347916),(83,16644972664),(86,981883135527706767),(87,121510397894811),(88,62129386946608),(89,8855301948774091194429),(90,269898132162440588308129267722),(91,1017933926738837618),(92,968391028141899890),(94,157232243359758),(99,7933050325028218003594),(100,8043748803868984664179),(103,117659959230615),(104,13577312604388663763017),(106,7932937721842857205875),(107,124258908258418),(108,777497074875311477968066723887),(111,950373334386262199),(113,1585329197751664657),(115,68917110632761708053446770),(116,120410080764061),(119,18777373921610477886373856949265899554),(120,111225640025575111036100625),(124,16616688747293212372292601788047179791),(125,9150684070826116391064),(129,120409074098323),(132,4169428061659701960721),(134,8855401009271242760281),(135,136355281010803),(136,8120967193),(137,747788327911271366909235642399),(138,16712081601),(139,103375628089504463476801554),(141,1116976276981882910),(142,1117014218320576540),(144,35738087776287),(145,188022394642514),(146,1292583126337929242),(147,253966),(156,64685316807729705762570379),(157,29922832695026112912244742),(158,842273197487636595),(159,94018043199622),(160,98416089710726),(161,120410953375858),(162,119860593377307),(163,134154512908402),(164,842271545871089778),(165,15705333875),(166,1117010361842286622),(167,13893034014),(169,32702437332454480851705718958408879864043574444066),(170,819754100241612915),(172,981901281160478835),(176,14832697501),(179,1121501872612966424),(180,8154397743114857177230),(181,120410617389210),(184,532540),(186,193520556802136),(187,16712114290),(191,206716307144792),(193,1099002566376079474),(195,1085492868750647441),(197,2170465435547780508135207559380998),(198,68916594069877302636978315),(200,16175153258),(201,118211795902578),(204,409872651033993247),(205,120410819158130),(206,1053937981860438154),(211,13825925184),(212,963886882650996851),(213,1695790),(216,120410684416114),(217,134704335839346),(218,1657386792527724592),(223,11142342363015744405542),(224,1657386792527921232),(225,16644923512),(227,34155733486820580630077454),(228,1657386792527921200),(241,102816350888050),(242,21475369020),(243,986406529451376754),(246,106114617442449),(247,6510313560),(251,450610),(252,8043753311868605218931),(253,8892357563211104788625),(254,1080969475564880044),(255,121510732496924),(257,124259244089458),(260,156548001685547136136507382776407676731426),(265,3154370577),(266,8782565635006702199873616325369885),(268,3579082729848245289008),(269,14295474290),(272,157234122448925),(273,413),(274,837769598330101906),(276,420),(277,1288149352678916127),(279,8634112156672665083962),(282,416),(290,62871558931738411075223692),(292,428),(293,424),(294,32438948806682),(295,253978),(297,1121528809977520273),(298,986407080079966322),(299,1585333595798208599),(300,579422437386274564424498511987),(303,1026926829456531591),(304,9187505489833484804210),(306,8117553798412569755763),(307,8043753311868269699187),(309,16712081624),(310,1425454),(315,7505387883296789250697935456788507),(316,91276150149420264703877134),(318,4243233067197262110767),(319,11584825526706189361181),(320,8080646800015688802418),(321,9187460451637516640371),(327,571997215002210520882378014834),(332,247606446115881701997610811420),(334,569508639874179046496250413171),(335,6510280784),(336,175926223011888),(338,517972787932479526),(342,63779392733266),(344,16174727222),(345,136354006147224),(347,118210990121095),(349,136904365719666),(350,120410953392282),(355,134152365400178),(356,8634112154473641828406),(359,1288082823701585949),(360,66528037625944),(361,1040450275608486038),(363,132504104575091),(364,1099002568590942322),(365,6510313552),(366,16712040562),(367,63228026224727),(370,9150666053125448015987),(371,986406527370879090),(373,1288055334031802385),(376,16711909490),(378,61484137579594074254026127533993844763),(379,1121520564311597170),(380,9187505468389987778674),(384,13873626949019069382708),(385,1121521666306441416),(386,579418808948415062281202778248),(390,517972787932512298),(394,1067473522573025395),(395,579422134970316159343226077299),(396,26391433527334),(398,15772074038),(399,1630361895557636173),(402,1855545175393804336),(403,6107389983),(405,981902374229180496),(407,206716307021912),(411,32989308600346),(413,66499000275189672045895722),(417,972895730905047175),(418,117269494288329120636485649),(422,9150666050924545441822),(424,436899197472727065),(426,113648177709826069249294394),(427,1933493),(429,131957100290162),(431,70730646814484068185931814),(433,1026942225236975816),(434,1017933924591100018),(436,544999334170386520),(438,8080637788417044865139),(440,1053962723153895571),(442,463901001343385614),(443,990912328974811250),(444,119860593377311),(445,842257801975742578),(446,1017931725836279922),(447,532528),(449,136904365981810),(450,136904768684146),(451,1103481976277581939),(452,175926223003677),(454,112443752355270242096021554),(455,58830449360938),(457,132503701987442),(459,1117010367815032890),(464,8120705072),(465,515044717463179285298995609736),(467,235851083300934),(469,544997683829080129),(471,1269791),(472,986372987299758167),(474,786458),(478,5906292806),(485,63779392602162),(486,1103501769634365555),(488,16711901397),(489,8080637785666051260531),(491,481917599077490714),(492,13873068562588793446430),(494,2089335797133173826439968242941962),(495,66526963753040),(497,1026940026482163865),(500,125359158403281),(504,50031738740750),(505,136903694557298),(507,8080281956762583310425),(508,106114617417873),(510,481918149437284378),(511,8855473062466563088476),(513,65889888668765151050661916),(521,16175120486),(524,1171487),(529,1026942225773822109),(531,950359589014364275),(534,1441218405574500369),(535,1117024664688099443),(536,33853944681719847509622818),(537,359),(538,70730241089747271422132338),(539,517973337956999210),(540,13577884581332884258846),(541,896339319089083022074815307806),(542,436884901942657053),(543,108203325485551235583762470),(544,7261682063565781206096727329161263),(545,18777373921608059924054163248659177506),(547,7261682063566002567025611843829807),(548,4243233054552609906714),(550,15705358563),(551,1859759),(556,12215246902),(557,2028404386284037923462673126735878),(560,824242854582894678),(562,35738087718941),(564,1666430276136091730),(566,15503638582),(570,62126769537071),(579,8486470650642897944723),(584,16174759994),(585,8855486620552029077654),(587,10552519497144875737119),(589,9187577558973267247304),(595,544997684231667760),(599,130305953980587),(600,8043483056850581823504),(606,500915750973232424705161973518060919259202),(611,16175030477),(614,1080994218401956012),(646,842273747645841542),(655,1585329197751697425),(661,1058466323049865370),(670,8486322008206566809616),(673,13355929156955920621615),(674,8634062628076712550547),(675,1441278881935401020),(680,1117022464725639347),(681,1974368),(682,7969961829223347151000),(683,157233317142545),(689,869290946961055897),(694,14315123789751604543522),(697,15089887040847405711394),(698,66496823744058005491163275),(701,3547451),(702,1892398),(707,1396179110363324454),(708,120960440549555),(709,13873068568094002020448),(710,91277847448039477437923375),(712,15772155968),(714,1288061931101593614),(723,117657945956491),(724,136905305702581),(726,62871780292669494613074056),(728,120410080518298),(730,8855473083357954695207),(735,8486326530506415587462),(737,1026926829993549984),(740,3547447),(742,950361788171845811),(743,13208332681418425950255),(744,11142342353119804121105),(746,1974318),(751,12281708608),(753,12618689956782866620498),(756,80273610948709),(758,80273610948638),(759,1035927976296177703),(760,1753174),(762,1035908187906162790),(765,3187027),(767,68916852360328629752225946),(768,3514711),(769,75264635318065312367788238),(771,247616118703174372530829410332),(773,1630433370859986986),(777,968374537145409671),(778,1080944184179867760),(780,102816619380883),(784,7583834159),(785,3449191),(786,8855473046524315656291),(789,927847086824071227),(790,113262181187611),(791,1080966175620202523),(792,702614322387607579),(798,1053922586415644778),(800,911186135677808726171221499951),(801,3481969),(802,1639371844329496620),(804,9150620988537844391975),(805,3408064),(806,3416435),(807,102265051635847),(816,8855419042361449373723),(823,8634062630277010899082),(824,1053968764360220768),(832,131955220938833),(833,14765629643),(859,8043618185727237677083),(883,14161502355),(891,936862535235256395),(901,112443752355270242096283730),(903,819735405792378934),(905,837749804301860922),(907,864771402066083904),(910,113259496685702),(912,14315123807345938333762),(914,981864992377716826),(934,16712040629),(937,864790096045736000),(1043,783705507583754289),(1046,196819561537571),(1049,995415378779332754),(1054,1117024659184681049),(1056,10552654622728702066785),(1060,3449209),(1062,837722313356206107),(1067,13872496542763753201752),(1068,8486484160886587252763),(1069,2892063),(1077,1080943081916342302),(1079,3481959),(1081,123615100291544634567647238),(1086,1026937277300465809),(1087,3547423),(1088,11142297321521979711530),(1099,134156123463818),(1101,7637848342013284106256),(1108,106115422847129),(1112,3449143),(1115,120959232483488),(1116,120410416455834),(1117,3481903),(1119,229),(1120,12885426222),(1125,3449175),(1132,3547439),(1134,125359158419656),(1136,3514655),(1152,9150566928848098377817),(1154,1053905541636317214),(1158,981870487116439579),(1161,1035930179346415643),(1164,117269494144196338226946082),(1165,136351657074840),(1168,3449203),(1170,8486484158686758821927),(1173,12550840474),(1174,9150454355355659141272),(1177,1693419988130209817),(1179,11142315338119445266446),(1180,9150639005139001606187),(1184,134156526633132),(1190,7969961829223346929810),(1191,6494042137350181625991),(1192,1026941125658230984),(1193,986406529451647123),(1196,13651581469692323971154),(1204,3416427),(1216,972895730905194646),(1222,134704738697353),(1224,111225640025577860217970735),(1225,136352328163480),(1226,1053945129088696492),(1228,8634112159971199967296),(1236,118211594494102),(1237,6715398548333900587023),(1241,120410617782426),(1242,157236001497114),(1246,8634067138824709456076),(1249,7505387856700126030729720984199195),(1253,120409073991837),(1258,13208413754460270772294),(1263,94904624852840169098043423),(1269,986403780672577675),(1270,75264044968212307621019794),(1272,1040450275608510671),(1275,1040449725516660871),(1276,120960977551507),(1277,1974302),(1281,120960977551387),(1282,157240565358623),(1284,12550619187),(1285,12953321521),(1286,11879686237),(1299,120409074057373),(1303,914333540640178315),(1307,15772385453),(1311,157236001497102),(1314,1026941125658214554),(1315,1121521666105204940),(1317,70126220951342823417389230),(1325,893021),(1326,12550750355),(1327,1026919682631098536),(1335,819738705199775883),(1337,869297543158374545),(1338,1121528264047395029),(1342,7933036814230610911367),(1344,134704335896755),(1354,13208386729564038815782),(1361,16175038637),(1371,1080943078694838302),(1373,170432020308023),(1381,113261778665640),(1382,1035941176207073319),(1386,117570471193471488694116358),(1393,1693419988130340967),(1394,170431214968879),(1396,1085492868750573725),(1398,238051180077103),(1412,15839486109),(1413,1080962878159519856),(1420,108203104088588605979025455),(1426,134156526633141),(1427,8855491099955487432747),(1428,842273747646120104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec13383cd0935 0x67e26e844d09a6 0x2440be835704e1 0x67c4c984cd03fa) (w 0x2c27084d30672 0xc4c188830b00fa 0x18843bd404f809e 0x2ac027417d8f1a)) (q (w 0x16412380c50766 0x178a027c0df018e 0x1c2f882291196 0x188430a4059819a) (w 0x9b402c80ab0182 0x741ae84e109a6 0x125a00ec04f0156 0x166270826d0072))) (q (q (w 0x4a403083af0231 0x1cc12740c180b2 0xe041cf81390182 0x13c00e85a71066) (w 0x632060c0ab029e 0xb413640c5917e 0xb618880c509c2 0x66c01680ff0b61)) (q (w 0x13c0558139029e 0xb600e80c10622 0xe6c063ca03049d 0xc440a7802d0352) (w 0x13c055801d0182 0xb61d38248803b 0x17c4160804f86ba 0x15d200ec01d076e)))) (q (q (q (w 0x5440aa40c18252 0x3361458289033a 0x37e38085570d29 0x90432483c90bdd) (w 0x14430085c90246 0xe641ce849b0492 0x22fc1ae887d06a6 0x22fc12f81fc8233)) (q (w 0x4e60478095035e 0x46402f83af0dd5 0x134c26e833906a6 0x4e445f84e104da) (w 0x8400d80cf008e 0x134c27080ab01a6 0x6cc2a6405f803a 0x33c070805e81a7))) (q (q (w 0x14f4120405f803a 0x1724067c9ab00ea 0x9b4070c051024e 0x4e626e811989c2) (w 0x10e4178849d0115 0x18fc20783c308f6 0xc6416d829f0162 0xd2c55b8223029a)) (q (w 0x57c38186f90cfe 0x4e437587010dfe 0x1374269826d00be 0x741ae84d909c2) (w 0xe74419854c80bf 0x17e055805f0702 0x1bc010808d0bd9 0x424007414d8156))))) (q (q (q (q (w 0x17b438786150bea 0x31c20782da801f 0x22a063c26d0062 0x11140af808b88f6) (w 0x1c0c55b86ff0162 0x37c06386eb069a 0x21f4136800f0186 0x53419f84e10682)) (q (w 0xd7426e824911c2 0x50c1d9801d0156 0xedc1b984d309b2 0x1c1a007c8bf00be) (w 0x2c4222815f0116 0x21ac55b86ff01e2 0x1c0433f86f90e06 0x2bb4028408b8dd6))) (q (q (w 0x18fc070808a8163 0x138413684dd0446 0xd74269800f018a 0xdcc1db83b3003a) (w 0x3e26c805f0286 0x10c118809d0001 0x93c15685071386 0x1dcc1648011024e)) (q (w 0x248438687630e1e 0x611a89690452 0x1122045c01d0271 0x17d438984451386) (w 0x2aec220409d8c7a 0x27400d82fd08f6 0x25a427080cd04da 0x42e486231242)))) (q (q (q (w 0x21f40288229046a 0xecc055835d0116 0xafc20282ff076e 0xc4426e8373060e) (w 0x50c00e84d9001e 0x1bb2000c8bf00be 0x129410681810516 0x241449089690a0e)) (q (w 0x1c0437f8229046a 0x101426e80010dd6 0xd740a1800f05fe 0x626c805f003a) (w 0x1384007cae504d9 0x1bac37f80510b92 0x1d7a045c4dd003a 0x8aa04ec7690332))) (q (q (w 0x1532060c4970182 0x7e41cd80ab079a 0x17c00083b3076e 0x1384067826c818f) (w 0x16c0698a2e819b 0x64c0458139018a 0x7402f83b7018e 0x4a4122836280b7)) (q (w 0x21f403e80c500c2 0x64c09c8061917e 0xc2c0628138819f 0x402d80cf0856) (w 0xedc06381930116 0x7400180cb00be 0x18402c405b8156 0x1860c9824f00e6)))))) (q (q (q (q (q (w 0x125c06d80dd0b59 0x1cc270826d0182 0x92412788e101ca 0x64c43e80588183) (w 0x16c03080c1117e 0xedc063808b0002 0x7400180cb00be 0x7408c40598156)) (q (w 0x27202dc4dd0116 0x17240728ae50516 0x1861ae8051049e 0xa2c072812500a9) (w 0x1843f381990f12 0x138418282ff04da 0xd7400d802114fa 0x22c26c8001003a))) (q (q (w 0x16c43e805909ba 0x22fc02f80c70326 0x3941bd87128037 0x6c392824f064e) (w 0x16404580010156 0x18843774001818e 0x75c232401b8e06 0x1fe40ed858c8043)) (q (w 0x1fdc34887f50f06 0x14416d88d90ed6 0x16e0af858680b3 0x17e0fb820d0dd9) (w 0xafa02bc0570481 0x22fc1f14061917e 0x27645f88dc8117 0xc0a055c8bf148d)))) (q (q (q (w 0x22fc13040c1917e 0x32e45f83e8818f 0x2542067c8bf0845 0x22fc52240d3917e) (w 0x37645f89ec81b7 0x297a025c8bf0095 0x22fc2ff40df917e 0x3c645f81fa81c3)) (q (w 0x61a084c8bf051d 0x22fc2e14119917e 0x4e645f887c824b 0x2ba20a6c8bf05f1) (w 0x22fc050414f917e 0x39e45f80e68143 0x1efa0c3ca090a0d 0x4169418d89c2))) (q (q (w 0xaa42e7419393e2 0x1eaa0ccc433055e 0x6643d9819f89ba 0x6663d584e10e8e) (w 0x9fa0d0c00d05e1 0xdfc3c941a9852a 0x6660cc87630016 0x136c0c0838f0f69)) (q (w 0x7340dd87470396 0x1bc23581570332 0xaa411481270c46 0x1ecc37882af0556) (w 0x96c06f4157833e 0x2c3b240df84a2 0x12644cc838e8333 0x6b60f4894e833f))))) (q (q (q (q (w 0x41e20589f9020d 0x3ba0ebc09f0245 0xa6420a80ef82ae 0x10c20efc1dd03c2) (w 0x6960d281d903a6 0x15a0f4c6210f91 0x7ae3ba80578b6a 0x16520f8c31b00c1)) (q (w 0x26c19b88e10372 0x1b7c3c687030492 0x93c381409b8166 0x8a0f9c0e50167) (w 0x103c41087f9107a 0x2a40a385190102 0x7cc204804b017e 0x4341d840238362))) (q (q (w 0x20601187db03e6 0x1c60ab80710689 0x98c0bc81af1615 0x4a401d8095011e) (w 0x18bc06780710d2e 0x23841a083c500de 0xb6c0f78127049e 0x103c40387350492)) (q (w 0x18ba038c7030f1a 0x1c404040bf82d6 0x6c40f984090ff2 0x5aa038c0230fb6) (w 0x95a040c1b103e6 0x20436f822110b6 0x7cc204840f0ff2 0x1c0c410878d0362)))) (q (q (q (w 0xdec03880230fb6 0x8e0f98009000a 0x7cc0b5862f0165 0x1c0a038c1f30c32) (w 0x20612488e1011a 0x22ec49b80f90631 0x202046c1570496 0x1c0c046837f0376)) (q (w 0x1cd404b800b0f4a 0x206413e8b27100e 0x13843c6826d06ba 0x141a040c0230dce) (w 0x1dd410684dd0c4a 0x206411a864d0102 0x8c373878d06ba 0x1c6038808189b2))) (q (q (w 0x1c43ba80bf0891 0x14ac40c802304da 0x13843c681f30102 0x1374186881280e3) (w 0x14ac40c828b0302 0x1c420682ff0046 0x8e3e481f30102 0x9b2038c4451031)) (q (w 0x55c0c540818426 0x25e0ab84bc811b 0x1c82059c1570c0d 0x55c43940bf82ae) (w 0x3e60ab83dc819f 0x2b52086c15708b5 0x55c03d414782ae 0x5e60ab821480f7))))))) (q (q (q (q (q (q (w 0x8220c5c1570885 0x15c136415782ae 0x6426e84e10eea 0x8e403540578f92) (w 0x6be005892c80d7 0x16fa0f9c00b1235 0x6400184dd0b12 0x7d62708401003a)) (q (w 0x1b3c01cc0390b29 0x19f20fcc6ef0ef6 0x84c34341fb8426 0x1b1201cc1fb0072) (w 0xe433f86ed0042 0xa82010c26d03f2 0xc442d8403984f2 0x1bc041802083f3))) (q (q (w 0x152a010c0190016 0x16fc540894100ba 0xc26c84dd09c2 0xc44206801d0032) (w 0x1f4010401d89a6 0x1e0a00ec1f9003a 0xe0c02487f707ae 0x113413680d70402)) (q (w 0x136426984dd09c2 0x740fa80e50006 0x18c43c1401d8032 0xa72010c6f9076a) (w 0x24001840d0002 0x1be202ec01d0622 0x2ac02486910102 0x138426980c5077e)))) (q (q (q (w 0xaf400080e109ba 0xdb408289eb1172 0x7600e83110006 0x17600e84dd00b9) (w 0x1bb436281d90879 0x238401080550dde 0x3fc26982490136 0x2c136805d01ca)) (q (w 0x1a1200ec4e1003a 0x863ba876b0a3e 0x1641a080e1067d 0xf4c1cd84e104da) (w 0x103426e84d90012 0xc44269840b081e 0x44c4824059803a 0x9b433883ff088a))) (q (q (w 0x1641458181030e 0x14411488d91242 0xd7426984d909c2 0x103426e840b081e) (w 0xc437c40598622 0x33451f403184da 0x23842e482db10d6 0x11c018824900a2)) (q (w 0x134c27080590286 0x7426e840b081e 0x102a02cc311081a 0xf4a02ec311013a) (w 0x17415a80c50596 0x17602c83110012 0x1034160804f008d 0x10340cd80c503ce))))) (q (q (q (q (w 0x74188805900ba 0x1bfc0af81c6809f 0x106437587030cfe 0x9b426984dd0062) (w 0x13c03e806f09c2 0xc44205840f003a 0x45a027c3af0063 0x15b408685fb058a)) (q (w 0x68c30081d5008e 0xc64073822d0416 0x112412683fd0492 0x1bb4381818902be) (w 0x1bec37287010dfe 0x13c22683ed0dd6 0x7401f84d909a6 0x41407284e104da))) (q (q (w 0x102200ec4dd0062 0x10cc54a40318286 0xb84191809e807f 0x166317809a809f) (w 0x1761c283f30925 0x11a203ec157086d 0x3dc3bd408187ea 0x5ec01e40838f32)) (q (w 0x18201ec08f0126 0x72c136408f9352 0x26e00083b88127 0x3e200fc01f0079) (w 0x175c18c80390086 0xf602888d90446 0xec204fc4e10f8d 0x2b9440840c581ca)))) (q (q (q (w 0x2c02885c90ee6 0x1f1c26e809f04da 0x5400b82a4813f 0x3360c7826c802b) (w 0xbc41c2848b0139 0xde100803681af 0x75a020c04103dd 0xb8400b80430646)) (q (w 0x93c09381ef0c02 0xcac3f08249077a 0x3fe16f87230fc6 0xa7c3e0871b009d) (w 0x49c021801703de 0x9243008123049e 0x1f8200bc3bd0f7e 0x8c30a4043909a))) (q (q (w 0x1c1c1d58702809f 0xf2442041138dde 0x4d40e2417b8be2 0xf241684187826e) (w 0x66e52d81b4831f 0x20320e2c2570f99 0x12c434841c7865e 0xf240c985f08397)) (q (w 0xeac3c141938786 0x136c13641d78f22 0x137c0f4826c83cf 0x13740fac79509a2) (w 0x103c072803083f3 0x93a0fdc1ef049e 0x6fc39a40c5818a 0xf240624135826a)))))) (q (q (q (q (q (w 0x61c0a38918837f 0xff201cc0bd0072 0x35402641878c56 0x1f1c316818683fb) (w 0x133c3be85d5030f 0x11144ac84368413 0x24843e387c50312 0x9b44de835d0452)) (q (w 0x1df4104842509aa 0x8261bc84c7099e 0x102a105c4d303f2 0x47607280eb023a) (w 0x1b5a10ac35d04ed 0x87607280eb05ea 0xd541e7851d03bd 0x75e0eb83a103ca))) (q (q (w 0x25a10fc4d90ef9 0xf3c1ea80ef0316 0xe840f283ab0522 0x1f1423e882d0f82) (w 0x82c0e184990f92 0x188c111863f0bae 0x13640fc821f0452 0x3fa04bc4d90f7e)) (q (w 0x12406485f102f6 0x7e4105824911c2 0x75c3c040ef86f2 0x1e1438887910f1a) (w 0x3fe111865f0bae 0x3fc0bdc3270ed1 0x2aec10581f901de 0x82c11488b101fe)))) (q (q (q (w 0x84407c40ef83f2 0x277c03b84bb0522 0x1efc0d5899108ea 0x1fd43fc83f1087e) (w 0x1fdc3c187f10ffa 0x88c31f80ef0fc2 0x1442bd82290c46 0x3be0fc820b012e)) (q (w 0x215c085851b0165 0xc8c1a387c5038e 0x7141ef83c90c9e 0x9b40fe85f1062e) (w 0x143e687c90c42 0x197c30680490006 0x82c0fc80970446 0x1d92059c0ef07da))) (q (q (w 0x22c4059877d1576 0x6941bf40b38452 0xc84203835d04fa 0x10941c784a105fe) (w 0x206402c8b27088a 0x192c4b487351026 0x1384136817d0c42 0x1dc05a405983f2)) (q (w 0x2d60ad838f0522 0x82c04b80590165 0x2d423a405981de 0x88c31f89910312) (w 0x10fc05e87bf0356 0x1ff43fa87f9043a 0x19c43fb87830e4e 0x25a407783ed00b2))))) (q (q (q (q (w 0x192c47086231242 0x82c04b82490452 0x19141c7405983f2 0x196c1c682750942) (w 0xa4414985730c76 0xfa04bc2291242 0xdfc04b817302de 0x20a01fc44502e2)) (q (w 0x164204bc0e50816 0x150c46040b380b2 0x5ac10a8096816b 0x20c07586cf084a) (w 0x8a4490877b01ca 0x2302041c64b12d2 0x114108820701f2 0x1e843ce819f049a))) (q (q (w 0x1140c481aa808b 0x1dec05a84bb0f2a 0x11f4233864b12d2 0x8a431187a10f4a) (w 0x26643d18083017a 0x82c059824911c2 0x1160fc80590f52 0x7941aa823303bd)) (q (w 0x198416883cf0742 0x1e4438887850922 0x197c2eb87810f12 0x1663c181f90446) (w 0x7c204bc4d30289 0x118405f80b9056e 0xf3c1ea89010be2 0x25c3f582d10792)))) (q (q (q (w 0x1340018011028e 0x48435b87e30e46 0x10c07b87ef0fce 0xe02281f900b2) (w 0x95415e80e10ef9 0x1e4416883c3072e 0x7e43c484910f1a 0xa4c01e4011808a)) (q (w 0x11d40ec803d8522 0x1384406826d1272 0x208407987cd061e 0x10e40b811d014e) (w 0xc41ae81230be1 0xfdc0ba840f0812 0x88c30680e5009a 0x1132026c2490c02))) (q (q (w 0xec202cc0e7099e 0x16404bc5f10792 0x7e42a980e5009a 0x3940088043008a) (w 0x1b42026c1f90006 0x103c0f783c30502 0x50c018816b01b6 0x4402180eb012e)) (q (w 0x7e4022800301ca 0x7640c4803c8087 0x1fdc270826d08ea 0x1fd43f887bf061e) (w 0x7fc20580f30ff2 0x10c0fc80e501d6 0x13400180e50022 0x15cc32d83008007)))))))) (q (q (q (q (q (q (q (w 0xe001824e8023 0x50c0158141016d 0x9b201ec365003a 0x2604030404380fe) (w 0xc2c8404d8116 0x1dec193879880b3 0x39a04bc00300ff 0x6fc2f8403d807a)) (q (w 0x25c3d48795007a 0x1640fc844d008a 0xe001879b0006 0xf625c83230381) (w 0x11607a80f301f1 0x2b2a02cc3e11495 0x3042d4854f0996 0x16204bc25b013a))) (q (q (w 0x52c26f80970916 0x96c565405989ae 0x14b418a8259146e 0x10941e8854d0a9e) (w 0x88c2eb85470c56 0xc26887c900b2 0x35a02cc77d06f2 0x18ac10c4097818e)) (q (w 0x764178840f084a 0x35c26f83c304da 0x1df402c84d10f92 0x29202cc3790006) (w 0x5ac15e842500ce 0x93c56580e50c5a 0xc12d825104ba 0x19e05180d50e3a)))) (q (q (q (w 0x19c051c62104d9 0x19e10487c906f2 0x19541ae83c50e15 0x18b40a3816b002e) (w 0x248438d877d01ca 0x111400a824f0452 0x1f1429884db0f8e 0x16403385f1024e)) (q (w 0x4ea00ac00306f2 0x120428083cb0422 0x1464068864100a6 0x10942a7854d096e) (w 0xc9414882930c56 0x76423a807900ee 0x17c400a826d024e 0x248410487c900ce))) (q (q (w 0x1c6c11182290c7e 0xde43e287c10efa 0x31c301401580b2 0x53200bc14302ee) (w 0x61c17b825304b6 0x9b43be84cf089a 0x84c345800309aa 0x16400a84d504da)) (q (w 0x1b4421282f080a7 0x5dc16382010352 0x1f243be80030146 0x54028857b00a6) (w 0x1df200ac7bf06f2 0x14e00a87650242 0x1df402cc20d03ed 0xf0c20f810880cf))))) (q (q (q (q (w 0x50c0fd80311366 0x39431681bf0be2 0x19c3e687bf049e 0x9a4042403186f2) (w 0x1efc04b85f1018a 0x1d941bc803100ce 0xcfa018c4dd0016 0x1bc09c83a305e6)) (q (w 0x165420e809d0842 0x1a1458486cb020e 0x12942e884b705fe 0x1dc41648775086e) (w 0x236412488e10312 0xc411a896900a2 0x1332033c01d0016 0x1094584869300d2))) (q (q (w 0x57c45c86db0ba2 0x90c07280eb0b6a 0x624033820d0892 0x14446c82291162) (w 0x1b2a033c00b0062 0x10dc25b8b09059e 0x23840c487710ed6 0x27c00580310492)) (q (w 0x1744096869280d3 0x3ac2da815f0db6 0x1a410684490486 0x22c404f818900ce) (w 0x2c02888d90452 0x2b3412140678062 0x19c0cc820d00d3 0x2c01882291162)))) (q (q (q (w 0x1de005817a80cf 0x8344ef89250485 0x22c42bd806700ee 0xc4005822900a2) (w 0x6c41124067813e 0x63c3bc83830576 0x1dc43b5877506b6 0x19c00580e70be2)) (q (w 0x216018844d04da 0x1094584860b0815 0x7540e8810c8147 0x57c121862f014b) (w 0x28c36d86d90b1a 0x88407280f500f2 0x62404289b5147e 0x19c07385f1013e))) (q (q (w 0x22c412488e104da 0x25a402888d90452 0xc4005844d046a 0x29203bc07700cf) (w 0xdd43f1824300f2 0x3d4330858d02be 0x22c40c4885901ee 0x93c02888d90452)) (q (w 0x9b404f803100ee 0x2c22c806780ce 0xaec2b1891a80ef 0x146454084cd0796) (w 0xd74205854d0652 0x5ac2128b0904f6 0x2c48980858146 0xc411a8969089a)))))) (q (q (q (q (q (w 0x118c01e40a781ca 0x147c08b841b063e 0x33c03d85fd0c12 0x1804111863f0c1a) (w 0x3ac11a89690492 0xf607b80f301ea 0x90c23580370059 0x188c4588163058a)) (q (w 0x28c363402d8452 0xf1401e4037826e 0x17c451f83b1005a 0x2384005805901ce) (w 0x39407580370492 0x18ba016c23512d2 0x2c053802d010a 0x8d44b481b7089a))) (q (q (w 0xbc2016c0e50062 0x100c3f7831f088a 0x146425b80d115c6 0x103c1c8854d0a9e) (w 0xfe4347851f01c6 0xb442c866100e6 0x18fc30680eb01ee 0x8d44b482230cbe)) (q (w 0x27c03b824f0062 0xc32016c067031a 0x136c016403785fe 0x9ec0528880807b) (w 0x1a43e287c10f92 0x3d4093807909b2 0x14446c82291162 0x9b4016800b049e)))) (q (q (q (w 0xc7201ec031007a 0xb601e802d0016 0x2b34120403d89aa 0xc411488b10016) (w 0x2c158826d09a6 0x1df2016c02d007a 0x23201ec02d09c2 0x90c03c820f040a)) (q (w 0x16611488b1024e 0x1a6240806780fa 0x1d7c3c4803d001d 0xc400582291162) (w 0x26c026400f805a 0xb603082cb0116 0x1632018c1ed04d9 0x1bb426e86ff1416))) (q (q (w 0x27c02888d9001e 0x2ada018c4d90062 0x1bb437f858d13f6 0x23640d584dd001e) (w 0xc426c809f00a2 0x2adc0cd82da8063 0x88c31f886b0e06 0x1360ab85ce807b)) (q (w 0x1bfc21d844502be 0x8d44b482290c46 0x1ce0c486e50df6 0x6ac00784d30079) (w 0x2c00786ea807b 0x3c37940318062 0x150a018c03100ef 0x3c37c404d809a))))) (q (q (q (q (w 0x6ac26e807280f3 0x136400786ed013e 0x136403b407380ee 0x4bc01e86f280f7) (w 0x1c0c01882d10236 0xc600786ff0e0e 0xc401ec4dd00ed 0xaec2e683828063)) (q (w 0x1dc01e844c80ef 0xc403d800b06b6 0x1bcc269807900e6 0x65c1364031801e) (w 0x1ce0b2826c807b 0x9b203cc1b70339 0x6dc271407b832a 0x22e0db8826810b))) (q (q (w 0x9b2046c44f04d9 0x6dc243409b8c26 0x28e0db8994813f 0x1baa052c1ad04d9) (w 0x3e007800b0062 0x7840ee82910021 0x88c1d081710cbe 0xbc400b800c8023)) (q (w 0x2ac53a80608063 0x3c3ca40618506 0x115c2288502814f 0x1f2431080a68167) (w 0x29e26781e709b2 0x1c1c37c83c90225 0x2e608986f8816b 0x17a05fc1d90391)))) (q (q (q (w 0x93a02fc00f0006 0x20e3d189990106 0x1bcc02980a7001e 0x2062060c1ab001e) (w 0x204a01fc813007e 0x3c0be407180e2 0x150a063c0c1018b 0x2664223858d09d2)) (q (w 0x8ec3d087a50f46 0x16c3108812819f 0x236400780c7019e 0x8a431180510b92) (w 0x304053823512d2 0xcea060c57d00b7 0x1b3c212854d0a32 0x62422480eb01b2))) (q (q (w 0x1dec3d186ef041a 0x304028857b001e 0x137402d40c1814e 0x14e007805280b7) (w 0x16e060805b0de6 0x1bb2060c1370269 0x1da063c00f0006 0x16c053823b0b52)) (q (w 0x314063808d00ef 0x1bec23e8010811b 0x1bbc37f87070dca 0x3c001805b011a) (w 0x4400187028023 0xc3774011801e 0x64c379405b801e 0xc37c80b90e0e))))))) (q (q (q (q (q (q (w 0x1e52008c011001e 0x113400784dd00a6 0x14e0088077014e 0x4403b84dd0899) (w 0x4602986f3014e 0x1bc04a40538baa 0x46c01d83750252 0x1040a781190dfe)) (q (w 0x73402f821b09a2 0xe241bf867f0d8a 0x624383805b085a 0x1c0411185d70dda) (w 0x3c001801100a6 0x3c00186f9014e 0x74c10282988077 0x5c41bf823d0346))) (q (q (w 0x2202020c0510b92 0x54a02dc185039e 0x5c41bf8041052e 0x14c400884e5045e) (w 0x188c0af87850e22 0x14446c805b0452 0x3c3bd87890076 0x60a020c0a70f16)) (q (w 0x1134020805b82ee 0x134401d80a70476 0x132020c01100a6 0x1e844cc818902be) (w 0x25a431187150f46 0x248410680b3046a 0xe44fd404d8452 0xdfc0ae82910376)))) (q (q (q (w 0x88c2eb858702e2 0x1442e4887f11b2 0x8a4490820d0166 0x1040088053009a) (w 0x113402d800f014e 0x134401d80a70476 0x402e40118022 0x3c001801a8073)) (q (w 0x1d82001c4d30356 0x6ac3ba800f0c42 0x1bba01dc4d30022 0x10626c800f0106) (w 0x6aa026c0c50355 0x201c01f40538c42 0x25a446c80c100a6 0x14c4007864b00a2))) (q (q (w 0x1340d584d90006 0xa4c022403f8082 0x62412783190522 0x17d42f481d908ea) (w 0x13c31e87170e26 0x1c007801d06ca 0x10622681ab0006 0x1e32022c00f00fd)) (q (w 0x932026c1ab0c42 0x8043108b270cc2 0x114026844d0576 0xec00180410356) (w 0x3c00d803f09b2 0xbc2001c4dd0356 0x134c001403b9066 0xc00887648007))))) (q (q (q (q (w 0x3c00187948023 0xfc00a86f2807f 0xe001800f0022 0xa007c03b0705) (w 0x334217401184e6 0xe1c4a040158006 0x5409e828714ba 0x12bc2a840158006)) (q (w 0x3a4513842502d6 0x5201fc0030202 0xbc001401583ce 0xc00a80cd005f) (w 0xc09e802e8083 0x1161458002805f 0xbe00a8041005d 0x8c409803707a5))) (q (q (w 0xde10b80028047 0xa01ec03d0005 0x41400140418292 0x13e1428002809b) (w 0xa029c0fd0005 0xa34001405b850e 0x1de144800280bf 0xa03fc0cd0005)) (q (w 0x78c001407b80f6 0x23645480028107 0xa04ac9cb0005 0x2ca400140a79256) (w 0x27e04f80028167 0xa05cc5450005 0xdc400140a38146 0x3161c980028183)))) (q (q (q (w 0x5e200cc0190005 0x40c00140118022 0x2860508002818f 0xa066c37d0005) (w 0x29cc00140138026 0x3462868002819f 0xa06ac9530005 0x79c3e3400380ae)) (q (w 0xebc03b40578356 0x3563a680d502aa 0xb6c3ca84eb06fd 0xbfc06a8265081e) (w 0x111421b838f096e 0x15c01787c50302 0x1bcc0d5801507a2 0x2814011402f8356))) (q (q (w 0x12dc17f80d5008e 0x1c0c0388437071e 0x604028887f1026 0x8c01787be8047) (w 0x15c0d5801503ce 0x1bcc1d78044802b 0x11a00ac0150356 0x1b5c28c801105b2)) (q (w 0x463b5879b0b16 0x8e05b804f0869 0x197c00881bf0f99 0x11c1118051016a) (w 0x8c01f80130023 0x113400a807b0356 0x5dc4a0402383ce 0x540f3807f0046)))))) (q (q (q (q (q (w 0x1f1457187cc8047 0x1464111802f8cbe 0x113400182d9002e 0xbc40578044802f) (w 0x5c00980110706 0x6ac00a81e7089a 0x34a008c023012a 0x26a4047809d0d06)) (q (w 0x141c22287c4802b 0x19bc04d835d0402 0x124002807b062e 0x1bca00bc2291242) (w 0x5c0728023849e 0x6ac3df80190f8e 0x24a00bc01103ce 0x2f4043404785ca))) (q (q (w 0x14443f806f0086 0x11407280470087 0x124039805b006e 0x6ac00c87bf0016) (w 0x5e0f38011002e 0x4400b807f01bd 0x24a023c05b006f 0x1a0402182db141a)) (q (w 0x1340688073014a 0x6ac005804501ca 0x96c02380b3006e 0x6ac3df8011002e) (w 0x146401740118baa 0x88c01e807b112e 0x5e02281ab0f92 0x8e07281ab0045)))) (q (q (q (w 0x2041c74017802e 0x24843e3844500ee 0x1143e281810452 0x21fc02a81e70f7a) (w 0xea017c1ab00a2 0xaec1c180830342 0x6ac0f3844d005e 0x4400b81ab0de6)) (q (w 0x47a008c5d50046 0x15f4008401782c2 0x8e076824e8023 0x22426c806b112d) (w 0x2a400280090776 0x1dc0098155084e 0x7a43ca4005808a 0xde100805e805f))) (q (q (w 0xd7a01dc0050b21 0xec3d1844700d2 0x1d8438a879d02be 0x21bc00286ef0f42) (w 0x4431080110496 0x1e2002c01103d6 0xb5c0aa84cf0012 0x12004c04500ee)) (q (w 0x19c152403b899e 0x1e8c223815f090a 0x1ea43b087150f3a 0x92c43786ef0f42) (w 0xe840dd8126807b 0x1c6a021c0110c92 0x11e229807d09a6 0x13e09381b906fd))))) (q (q (q (q (w 0x8a445880430481 0x10dc25b810e8087 0x10e02182b080af 0x15c11e8181006d) (w 0x1bfc375870102be 0x8a4458803d0086 0x4400280090076 0x1f40b68058806f)) (q (w 0x57c01985cf0ea6 0x1c543ce87a31332 0x21bc37787a10ec2 0x11c152403b8496) (w 0x13c0af81911632 0xf6209824b10de 0x27ec01e802904d5 0x2401b84cf0076))) (q (q (w 0x2c92002c0050022 0x260a880a3046e 0xb041a086f7071d 0x10fc4ea84a7037a) (w 0xa6037824b10de 0x33a002c0a70009 0x1f41524037825e 0x4dc09a87148077)) (q (w 0xebc05886fe807b 0x1baa021c011000a 0x140728043049e 0x8040728076800b) (w 0x21fc2e4823f00aa 0x264002404380a2 0x11b400240438086 0xfc04a40058086)))) (q (q (q (w 0x44005802e807f 0x10e268802f800a 0xba023c1a70009 0x6ec01d402f899e) (w 0x49c01dc37f0372 0x1f143e0871b0f8e 0x11c0218011005e 0x10e26c802f8de6)) (q (w 0x2c00e80c70e2d 0x4cc0298016808f 0x2ec0ac8065003e 0xa0c15c834f0e2e) (w 0x4412e8061013e 0x137426980070016 0x59a00bc02f000a 0x1e6c00b879706a2))) (q (q (w 0x1a2403784d30b52 0x11c3cc812700ea 0x4401780070086 0x201a003c0050016) (w 0x5e2298455017e 0x1884409803b1031 0xf40038127002e 0x2c00884d309ba)) (q (w 0x18fc02888d90086 0x1e002802f0446 0x177a00bc4dd005d 0x764014401f8092) (w 0x1fdc3fe8671024e 0x7a014c7f50ff2 0xa40028007002e 0x5c26c80110092))))))))) (q (q (q (q (q (w 0x7e002802f000e 0x1ea43d082d10f49 0x101403b40298016 0x4e42838a7d0402) (w 0x84c310869700e2 0xd741cc83c30052 0xd401583430192 0x8a449084d9003e)) (q (w 0x140178011002e 0x1e01784d3000e 0x44003800b0035 0x1601784d3000a) (w 0x1404b40078032 0x10d405c8a6e802f 0x2c43e2401b8096 0x7d4008801f8eca))) (q (q (w 0x2c43d04007800e 0x1400c80110ec2 0x7e400180110c42 0x1e00384d3000a) (w 0xc1c19f80cb06ed 0x10405582d5004a 0x50c06680b7129a 0x6600e80050032)) (q (w 0x440138ae50f89 0x135c00980510b92 0x7600380050016 0xf0c3e288570f99) (w 0x146402d81b30aaa 0x342a7854d0956 0xc4111865f003a 0x2c26784d70006)))) (q (q (q (w 0x7600380050026 0x1417880170019 0x1abc49987be802f 0x1464111865f0f9a) (w 0x4c268801701f6 0x24200bc01d000e 0xacc4c6806d004a 0xcc07880410232)) (q (w 0x2dc0268131129a 0xfc0a1802705b2 0x80c066800b0036 0x31408a81af0026) (w 0x1de200dc005000e 0x15541e181f702fe 0x146405182010366 0x88c2a68aa30cbe))) (q (q (w 0x113408a801b001a 0x2c0088017010a 0x7400380050026 0x17200dc4dd002f) (w 0xe0c198800101ba 0x134c17882dd0032 0x4c26c844d019a 0x1fd2000c005000e)) (q (w 0x6635d88170222 0x640288aed0021 0x6600d80170002 0x1c00881f30145) (w 0x1dc41b48778803b 0x6cc4a683c30032 0x407d8519003a 0x134c001844d019a))))) (q (q (q (q (w 0x2c002801309b2 0x600d8017000e 0x3c1f280390341 0x1415d83830106) (w 0x10402d400f8002 0x11200bc005027e 0x4c002804d05ce 0x30c4fb4019800e)) (q (w 0x3040a18019002e 0x4c00284d70002 0x22dc0464017800e 0xb6a00dc0070002) (w 0x6d404581db0396 0x6c095824b0c86 0x5c006854f096e 0x4426886810006))) (q (q (w 0x4c0028001006e 0x30c020400d800e 0x50c00c80b7002a 0x4c00282030002) (w 0x3400f4015800e 0x36003800b0022 0xf6457282eb1135 0x146401080ad02d2)) (q (w 0x16c2078429065a 0x49400d806301ca 0xea401b82a70142 0xb400180110012) (w 0x212400080130406 0x14443f82291162 0x134c00782230c1a 0x137422680150016)))) (q (q (w 0x1c002800d09b2 0xb4265808c8013 0x137422680130406 0x1c002800d09b2) (w 0x8c33e400b8002 0xbaa007c67f0d1e 0x3c28f86f9121a 0x4ac005854f081e)) (q (w 0x401b80110012 0x1834028887f0006 0x113400a84d30446 0x1400684d909ba) (w 0xe 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4142,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1235,Z2309,Z3722⟩,⟨Z333,(R (R Z1471 u31 31) u61 61),Z2654,Z3899⟩,⟨Z654,Z1860,(R (R Z2933 u59 59) u61 61),(R Z3976 u79 79)⟩,⟨Z1023,(R Z2112 u97 97),Z3353,Z4055⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1277,(R u126 Z2363 126),Z3786⟩,⟨(R u1 Z426 1),(R (R Z1630 u16 16) u31 31),(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R (R (R Z745 u11 11) u16 16) u31 31),(R u34 Z1911 34),(R Z2991 u62 62),Z3996⟩,⟨Z1076,(R u98 Z2154 98),Z3467,Z4073⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z1366 u11 11) u28 28) u31 31) u59 59),(R Z2461 u16 16),Z3827⟩,⟨Z546,Z1746,(R u126 Z2781 126),Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,(R u92 Z3113 92),Z4017⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3574,(R Z4106 u39 39)⟩⟩,⟨⟨Z275,(R u92 Z1433 92),Z2594,Z3860⟩,⟨(R u92 Z597 92),(R u34 Z1800 34),(R u127 (R u119 Z2852 119) 127),Z3958⟩,⟨Z936,Z2067,(R u63 Z3273 63),Z4035⟩,⟨Z1200,Z2257,Z3632,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1245,(R (R Z2325 u111 111) u125 125),Z3749⟩,⟨(R Z377 u16 16),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2673,Z3903⟩,⟨(R Z666 u79 79),Z1881,Z2947,Z3981⟩,⟨Z1038,(R u34 Z2119 34),Z3399,Z4059⟩⟩,⟨⟨(R u65 Z129 65),Z1285,(R u126 Z2375 126),Z3799⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R u119 Z2729 119),Z3924⟩,⟨Z814,(R u98 Z1937 98),(R u126 Z2998 126),(R Z4000 u112 112)⟩,⟨(R u82 Z1103 82),Z2170,Z3495,Z4077⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1375 92),Z2512,Z3832⟩,⟨Z558,(R Z1769 u39 39),(R u126 Z2794 126),Z3943⟩,⟨(R u82 Z901 82),Z2029,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4022 u39 39)⟩,⟨(R u119 Z1171 119),Z2229,Z3579,(R Z4110 u39 39)⟩⟩,⟨⟨Z287,(R u92 Z1439 92),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z620,(R u34 Z1811 34),Z2872,(R Z3963 u79 79)⟩,⟨Z964,Z2077,Z3319,Z4040⟩,⟨Z1211,Z2269,Z3639,Z4128⟩⟩⟩,⟨⟨⟨⟨Z88,Z4153,Z88,Z88⟩,Z1254,Z2330,Z3761⟩,⟨Z402,Z1501,Z2695,(R Z3909 u112 112)⟩,⟨Z701,Z1893,(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨Z1057,(R u34 Z2128 34),Z3434,Z4063⟩⟩,⟨⟨Z159,(R u18 Z1297 18),(R u63 Z2392 63),Z3805⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),(R u119 Z2738 119),Z3929⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1948 98),Z3071,Z4007⟩,⟨(R u82 Z1115 82),(R (R Z2196 u11 11) u59 59),Z3539,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1424 92),(R u34 (R u18 Z2551 18) 34),Z3840⟩,⟨(R Z563 u79 79),Z1781,(R u127 (R u119 Z2837 119) 127),(R Z3949 u39 39)⟩,⟨(R u82 Z910 82),Z2043,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4026⟩,⟨Z1186,Z2236,Z3601,(R Z4115 u112 112)⟩⟩,⟨⟨Z305,(R u92 Z1446 92),(R u119 Z2632 119),Z3882⟩,⟨Z628,(R u98 Z1828 98),(R Z2881 u55 55),(R Z3967 u79 79)⟩,⟨(R u18 Z982 18),Z2089,Z3327,Z4044⟩,⟨Z1222,Z2283,Z3651,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1265,Z2344,Z3765⟩,⟨(R u1 Z411 1),(R Z1525 u62 62),Z2700,Z3915⟩,⟨Z719,(R Z1903 u97 97),Z2965,Z3991⟩,⟨Z1069,(R u98 Z2145 98),Z3462,Z4069⟩⟩,⟨⟨Z174,(R u92 (R u82 Z1329 82) 92),Z2446,Z3813⟩,⟨(R Z484 u2 2),(R u98 Z1739 98),Z2756,Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R u119 Z1987 119),(R (R Z3094 u28 28) u59 59),Z4011⟩,⟨Z1132,(R (R Z2217 u111 111) u123 123),Z3547,Z4099⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1428 92),(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨(R (R (R Z590 u11 11) u16 16) u28 28),(R Z1793 u97 97),(R u127 (R u119 Z2846 119) 127),Z3953⟩,⟨Z922,Z2056,(R u63 Z3269 63),Z4030⟩,⟨Z1191,Z2242,Z3616,Z4119⟩⟩,⟨⟨Z317,Z1455,(R Z2644 u123 123),Z3886⟩,⟨Z638,(R u98 Z1839 98),(R u119 Z2889 119),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2102,Z3337,Z4048⟩,⟨Z1226,(R Z2299 u61 61),Z3691,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1236,Z2311,Z3735⟩,⟨Z342,(R (R Z1473 u31 31) u61 61),Z2655,Z3900⟩,⟨Z663,Z1872,(R (R Z2934 u59 59) u61 61),(R Z3977 u79 79)⟩,⟨Z1025,(R Z2114 u97 97),Z3385,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4165,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1280,Z2364,Z3787⟩,⟨(R Z429 u11 11),(R (R (R Z1631 u16 16) u28 28) u31 31),(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨(R (R (R Z747 u11 11) u16 16) u31 31),(R u34 Z1916 34),(R u126 Z2992 126),Z3997⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3488,Z4074⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1367 u11 11) u31 31) u59 59),Z2488,Z3829⟩,⟨Z547,Z1754,(R u126 Z2787 126),Z3938⟩,⟨(R u82 (R u65 Z866 65) 82),Z2025,(R u92 Z3117 92),Z4018⟩,⟨(R (R Z1154 u31 31) u55 55),Z2223,Z3575,(R Z4107 u39 39)⟩⟩,⟨⟨Z276,(R u92 Z1436 92),Z2597,Z3861⟩,⟨(R u92 Z610 92),(R u34 Z1802 34),(R u119 Z2855 119),Z3959⟩,⟨Z937,Z2070,(R u63 Z3274 63),Z4036⟩,⟨Z1202,Z2258,Z3633,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1247,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨(R Z378 u16 16),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2681,(R Z3906 u39 39)⟩,⟨Z671,Z1882,Z2948,Z3982⟩,⟨Z1039,(R u34 Z2122 34),Z3408,Z4060⟩⟩,⟨⟨(R u65 Z130 65),Z1286,(R Z2377 u112 112),Z3800⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),(R u119 Z2730 119),Z3925⟩,⟨Z815,(R u98 Z1938 98),(R u126 Z3003 126),Z4003⟩,⟨(R u82 Z1108 82),Z2172,Z3496,(R Z4079 u39 39)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1393 u95 95) u123 123),Z2525,Z3833⟩,⟨(R Z559 u79 79),Z1777,(R u126 Z2799 126),Z3944⟩,⟨(R u82 Z903 82),Z2031,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4023⟩,⟨(R Z1176 u95 95),Z2230,Z3591,(R Z4111 u39 39)⟩⟩,⟨⟨Z288,(R u92 Z1440 92),(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z621,(R u34 Z1812 34),Z2875,(R Z3964 u79 79)⟩,⟨Z966,Z2080,Z3321,(R Z4041 u112 112)⟩,⟨Z1213,(R Z2275 u112 112),Z3641,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4154,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1256,Z2331,Z3762⟩,⟨Z403,Z1502,Z2696,Z3912⟩,⟨Z706,Z1894,(R (R Z2961 u123 123) u125 125),Z3986⟩,⟨Z1058,(R u34 Z2131 34),Z3437,Z4065⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1306 18),(R u63 Z2394 63),Z3806⟩,⟨Z459,(R u98 Z1735 98),(R u119 Z2739 119),Z3930⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1950 98),Z3085,Z4008⟩,⟨(R u82 Z1121 82),Z2200,Z3540,Z4091⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1425 92),(R u34 (R u18 Z2557 18) 34),Z3841⟩,⟨(R Z564 u79 79),Z1789,(R u127 (R u119 Z2840 119) 127),Z3950⟩,⟨(R u82 Z912 82),Z2044,(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4027⟩,⟨Z1187,Z2239,Z3602,Z4116⟩⟩,⟨⟨Z306,Z1447,(R u119 Z2633 119),Z3883⟩,⟨Z630,(R u98 Z1829 98),(R Z2883 u55 55),(R (R Z3969 u39 39) u79 79)⟩,⟨(R u18 Z983 18),Z2091,Z3328,Z4045⟩,⟨Z1223,Z2285,Z3661,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4159,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1268,(R Z2354 u62 62),Z3773⟩,⟨(R u1 Z415 1),(R Z1526 u62 62),Z2706,Z3916⟩,⟨(R Z720 u94 94),Z1905,Z2968,(R Z3993 u39 39)⟩,⟨Z1071,(R u98 Z2148 98),Z3463,(R Z4070 u112 112)⟩⟩,⟨⟨Z185,Z1341,(R Z2458 u16 16),Z3817⟩,⟨(R Z509 u66 66),(R u98 Z1740 98),Z2757,Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R u119 Z1990 119),(R (R Z3096 u28 28) u59 59),Z4012⟩,⟨Z1135,(R (R Z2219 u111 111) u123 123),Z3559,(R Z4103 u39 39)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1429 92),(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨Z592,(R Z1795 u97 97),(R u127 (R u119 Z2847 119) 127),Z3955⟩,⟨Z924,(R Z2059 u112 112),(R u63 Z3270 63),Z4031⟩,⟨Z1192,Z2243,Z3618,Z4120⟩⟩,⟨⟨(R Z323 u39 39),Z1464,Z2647,Z3895⟩,⟨Z650,(R u98 Z1840 98),(R Z2911 u128 128),(R Z3973 u79 79)⟩,⟨(R u82 Z1008 82),Z2103,Z3339,Z4050⟩,⟨Z1227,(R Z2300 u61 61),Z3697,(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1239,Z2320,Z3739⟩,⟨(R Z347 u79 79),Z1490,Z2656,Z3901⟩,⟨Z664,(R Z1874 u39 39),(R (R Z2935 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨Z1027,(R Z2115 u97 97),Z3390,Z4057⟩⟩,⟨⟨(R u65 Z127 65),Z1282,(R u126 Z2365 126),Z3789⟩,⟨(R u65 Z441 65),(R u92 Z1649 92),(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1922 34),Z2995,Z3998⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3491,Z4075⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1369 92),Z2499,Z3830⟩,⟨Z548,Z1766,(R u126 Z2788 126),(R Z3940 u79 79)⟩,⟨(R u18 Z891 18),Z2026,(R (R Z3118 u123 123) u128 128),Z4019⟩,⟨(R (R Z1155 u31 31) u55 55),Z2224,Z3577,(R Z4108 u39 39)⟩⟩,⟨⟨Z277,(R u92 Z1437 92),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨Z618,(R u34 Z1803 34),Z2859,(R Z3961 u79 79)⟩,⟨Z960,Z2074,Z3317,(R Z4038 u39 39)⟩,⟨Z1208,Z2259,Z3635,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1248,(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z400,(R (R Z1498 u94 94) u125 125),Z2690,Z3907⟩,⟨Z678,Z1887,Z2958,Z3983⟩,⟨Z1043,(R u34 Z2125 34),Z3412,Z4061⟩⟩,⟨⟨Z139,(R u18 Z1293 18),(R u63 Z2385 63),Z3801⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),Z2733,Z3926⟩,⟨Z817,(R u98 Z1942 98),(R u126 Z3004 126),Z4005⟩,⟨(R u82 Z1109 82),(R (R Z2193 u11 11) u59 59),Z3536,Z4081⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1421 92),(R Z2537 u97 97),Z3835⟩,⟨(R Z560 u79 79),Z1779,Z2802,Z3945⟩,⟨(R u82 Z906 82),(R Z2034 u39 39),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4024⟩,⟨Z1182,Z2233,Z3594,(R Z4112 u39 39)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1441 92),(R u119 Z2621 119),Z3880⟩,⟨Z622,(R u98 Z1826 98),Z2878,(R Z3965 u79 79)⟩,⟨Z970,Z2083,Z3323,Z4042⟩,⟨Z1216,Z2276,Z3642,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4155,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1260,Z2333,Z3763⟩,⟨Z404,Z1503,Z2697,Z3913⟩,⟨Z712,Z1898,(R Z2962 u123 123),Z3987⟩,⟨Z1063,(R u34 Z2134 34),Z3452,(R Z4067 u39 39)⟩⟩,⟨⟨Z172,(R u92 (R u82 Z1316 82) 92),(R u63 Z2398 63),Z3809⟩,⟨Z466,(R u98 Z1736 98),(R Z2751 u125 125),(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R Z3092 u59 59),Z4009⟩,⟨(R Z1126 u94 94),Z2205,Z3542,Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1426 92),(R u34 (R u18 Z2560 18) 34),Z3842⟩,⟨Z565,Z1790,(R u127 (R u119 Z2841 119) 127),Z3951⟩,⟨(R u82 (R Z916 u66 66) 82),Z2047,(R u63 Z3235 63),Z4028⟩,⟨Z1189,Z2240,Z3613,Z4117⟩⟩,⟨⟨Z308,Z1452,Z2636,Z3884⟩,⟨Z632,(R u98 Z1836 98),(R Z2884 u55 55),(R Z3970 u79 79)⟩,⟨(R u18 Z986 18),Z2093,Z3333,Z4046⟩,⟨Z1224,Z2294,Z3663,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1273,(R u126 Z2361 126),Z3774⟩,⟨(R u1 Z423 1),Z1606,Z2707,Z3918⟩,⟨(R Z721 u94 94),(R u34 Z1906 34),Z2969,(R Z3994 u39 39)⟩,⟨Z1072,(R u98 Z2151 98),Z3464,Z4071⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2459 u16 16),Z3823⟩,⟨Z541,(R u98 Z1742 98),(R Z2778 u62 62),Z3935⟩,⟨(R u82 (R u65 Z859 65) 82),(R u119 Z1996 119),(R Z3097 u28 28),Z4013⟩,⟨Z1141,(R Z2220 u123 123),Z3560,(R Z4104 u39 39)⟩⟩,⟨⟨Z244,(R u92 Z1430 92),(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z593,(R Z1796 u97 97),(R u127 (R u119 Z2849 119) 127),Z3956⟩,⟨Z934,Z2064,(R u63 Z3271 63),Z4032⟩,⟨Z1197,Z2252,Z3619,Z4121⟩⟩,⟨⟨Z330,(R (R Z1469 u31 31) u61 61),Z2652,Z3896⟩,⟨Z652,Z1850,Z2912,(R Z3974 u79 79)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2106,Z3341,(R Z4053 u39 39)⟩,⟨Z1230,(R Z2302 u61 61),Z3706,(R Z4139 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1242,(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z353,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2665,Z3902⟩,⟨(R Z665 u79 79),Z1880,(R (R Z2938 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z1037,(R Z2116 u97 97),Z3397,Z4058⟩⟩,⟨⟨(R u65 Z128 65),Z1283,(R u126 Z2374 126),Z3792⟩,⟨(R u65 Z443 65),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u119 Z2727 119),Z3923⟩,⟨(R (R (R Z749 u11 11) u16 16) u31 31),(R u98 Z1936 98),(R u126 Z2997 126),(R Z3999 u112 112)⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),Z3493,Z4076⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1370 92),Z2511,Z3831⟩,⟨Z554,(R Z1768 u39 39),(R u126 Z2793 126),Z3941⟩,⟨(R u18 (R Z900 u2 2) 18),Z2028,(R u126 Z3220 126),Z4020⟩,⟨(R u119 Z1168 119),Z2228,Z3578,(R Z4109 u39 39)⟩⟩,⟨⟨Z281,(R u92 Z1438 92),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z619,(R u34 Z1810 34),Z2871,(R Z3962 u79 79)⟩,⟨Z963,Z2076,Z3318,Z4039⟩,⟨Z1210,Z2265,Z3637,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4150,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1251,Z2329,Z3760⟩,⟨Z401,(R (R Z1499 u95 95) u125 125),Z2693,Z3908⟩,⟨(R Z693 u16 16),Z1892,(R (R Z2959 u123 123) u125 125),Z3984⟩,⟨Z1051,(R u34 Z2126 34),Z3415,Z4062⟩⟩,⟨⟨Z141,(R u18 Z1296 18),(R u63 Z2388 63),Z3803⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),Z2736,(R Z3928 u39 39)⟩,⟨Z820,(R u98 Z1943 98),Z3015,Z4006⟩,⟨(R u82 Z1114 82),(R (R Z2195 u11 11) u59 59),Z3538,Z4083⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1423 92),(R Z2539 u97 97),Z3837⟩,⟨(R Z561 u79 79),Z1780,(R u127 (R u119 Z2834 119) 127),Z3946⟩,⟨(R u82 Z907 82),Z2041,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z4025 u112 112)⟩,⟨Z1184,Z2235,Z3596,Z4114⟩⟩,⟨⟨Z300,(R u92 Z1444 92),Z2623,Z3881⟩,⟨Z624,(R u98 Z1827 98),(R Z2880 u55 55),(R Z3966 u79 79)⟩,⟨(R u18 Z971 18),Z2086,Z3325,Z4043⟩,⟨Z1217,Z2281,Z3644,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1262,Z2342,Z3764⟩,⟨Z406,Z1512,Z2699,Z3914⟩,⟨(R Z718 u94 94),(R Z1901 u97 97),(R (R Z2964 u123 123) u125 125),Z3988⟩,⟨Z1064,(R u34 Z2135 34),Z3460,Z4068⟩⟩,⟨⟨Z173,(R u82 Z1323 82),(R u63 Z2401 63),Z3810⟩,⟨Z478,(R u98 Z1737 98),Z2753,Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,(R (R Z3093 u28 28) u59 59),Z4010⟩,⟨Z1129,Z2211,Z3543,Z4095⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1427 92),(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨(R (R (R Z588 u11 11) u16 16) u28 28),Z1792,(R u127 (R u119 Z2843 119) 127),(R Z3952 u112 112)⟩,⟨Z917,Z2053,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4029⟩,⟨Z1190,Z2241,Z3614,Z4118⟩⟩,⟨⟨Z314,Z1453,(R u119 Z2639 119),Z3885⟩,⟨Z634,(R u98 Z1837 98),(R u119 Z2888 119),(R Z3971 u79 79)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2096,Z3335,Z4047⟩,⟨Z1225,(R Z2297 u61 61),Z3665,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4162,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1274,Z2362,Z3784⟩,⟨(R u1 Z424 1),(R (R (R Z1629 u16 16) u28 28) u31 31),(R (R Z2721 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R Z722 u94 94),(R u34 Z1910 34),(R Z2990 u62 62),Z3995⟩,⟨Z1075,(R u98 Z2152 98),Z3465,Z4072⟩⟩,⟨⟨Z194,(R (R (R (R Z1364 u11 11) u28 28) u31 31) u59 59),(R Z2460 u16 16),Z3826⟩,⟨Z542,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2779 u62 62),Z3936⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2006 u111 111),(R u92 Z3112 92),Z4014⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3572,(R (R Z4105 u39 39) u112 112)⟩⟩,⟨⟨Z247,(R u92 Z1432 92),(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨(R u92 Z594 92),Z1799,(R u127 (R u119 Z2850 119) 127),Z3957⟩,⟨Z935,Z2065,(R u63 Z3272 63),Z4034⟩,⟨Z1199,Z2253,Z3620,Z4122⟩⟩,⟨⟨Z332,(R (R Z1470 u31 31) u61 61),Z2653,(R Z3897 u79 79)⟩,⟨Z653,Z1852,Z2932,(R Z3975 u79 79)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2109,Z3352,Z4054⟩,⟨Z1233,Z2307,Z3719,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
