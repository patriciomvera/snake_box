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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 105563317338136) (lf 548871) (lf 548871)) (lf 102815948431499) (lf 1053962173263995018) (lf 16175145137)) (node (node (lf 25840603766799) (lf 1335397) (lf 25840603766799) (lf 25840603766799)) (lf 8855301943827497320616) (lf 7852466261) (lf 3162371)) (node (node (lf 119309428072601) (lf 133053792796736) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023605) (lf 120410617757850) (lf 3391803)) (node (lf 1466531) (lf 106115221553312) (lf 62129454243881) (lf 3457387))) (node (node (node (lf 581639) (lf 100066027552796) (lf 581639) (lf 581639)) (lf 11611234445) (lf 15906480269) (lf 1099011914909499570)) (node (node (lf 97316511015053) (lf 13825851438) (lf 97316511015053) (lf 97316511015053)) (lf 102816619602099) (lf 5839151175) (lf 3326217)) (node (node (lf 50029859659795) (lf 15436726374) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297241) (lf 6510338139) (lf 3227973)) (node (lf 56628003282983) (lf 125358554317000) (lf 59930565173291) (lf 3424627))) (node (node (node (lf 900812294115631238) (lf 11677319198) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702695) (lf 114912858316945) (lf 66528306077785)) (node (node (lf 10403094675) (lf 119858981978166) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 66526426865689) (lf 3473695)) (node (node (lf 981886983818403978) (lf 126458467762266) (lf 981886983818403978) (lf 981886983818403978)) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3293523)) (node (lf 8486285992611741450374) (lf 1646665) (lf 13429720636300764741676) (lf 3383707))) (node (node (node (lf 11476787339) (lf 11677319203) (lf 11476787339) (lf 11476787339)) (lf 62126769446929) (lf 120410953392339) (lf 136904768684216)) (node (node (lf 3691241497) (lf 15369453626) (lf 3691241497) (lf 3691241497)) (lf 101717107957927) (lf 1117012018962432152) (lf 3408175)) (node (node (lf 2080595983) (lf 16107044965) (lf 2080595983) (lf 2080595983)) (lf 35738221977629) (lf 1612345848116297798) (lf 3539297)) (node (lf 11879653513) (lf 14564270217) (lf 1892559) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 119856968712216) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 7315497035) (lf 64329148555315)) (node (node (lf 9961448974183116652550) (lf 15704342563) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1466419) (lf 16443416787) (lf 3260675)) (node (node (lf 972878684850651272) (lf 14630469699) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524279021593) (lf 53332555816989) (lf 3178813)) (node (lf 10773348927599370633250) (lf 811075) (lf 108807456308923179341512744) (lf 3309933))) (node (node (node (lf 11208351879) (lf 13825703964) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 14027448519) (lf 66528306159669)) (node (node (lf 7674566190327676371080) (lf 11677769774) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213615283) (lf 14497276114) (lf 3244303)) (node (node (lf 50031738707987) (lf 16644685944) (lf 50031738707987) (lf 50031738707987)) (lf 106115288604825) (lf 6376087583) (lf 3162439)) (node (lf 56628003266567) (lf 12027664485213765386246) (lf 1630362445917470762) (lf 3277173))) (node (node (node (lf 5033271307) (lf 548894) (lf 5033271307) (lf 5033271307)) (lf 35737416622125) (lf 132505178579089) (lf 13872528070710125199448)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 12416622771) (lf 66526426767385) (lf 3195173)) (node (node (lf 10478164980977407000588) (lf 136354072559706) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1414162721943142426) (lf 1089997568963535010) (lf 3211609)) (node (lf 2751782921) (lf 5973352521) (lf 15906726061) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 12482723875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 133605361377491) (lf 1999068)) (node (node (lf 5838725139) (lf 133053390143546) (lf 5838725139) (lf 5838725139)) (lf 101167352135846) (lf 51133398212635) (lf 3178801)) (node (node (lf 106113677893777) (lf 16643981413) (lf 106113677893777) (lf 106113677893777)) (lf 1581121) (lf 15638257891) (lf 3359079)) (node (lf 1400875) (lf 58829979623499) (lf 1974385) (lf 126453501706256)))) (node (node (node (node (lf 89070240874630) (lf 126454038577176) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 7315628109) (lf 1666395641519685682)) (node (node (lf 113809185431687) (lf 16241279011) (lf 113809185431687) (lf 113809185431687)) (lf 63225475784723) (lf 14564368533) (lf 3350935)) (node (node (lf 17044376608787) (lf 16107044931) (lf 17044376608787) (lf 17044376608787)) (lf 106115288719541) (lf 14832853205) (lf 3375425)) (node (lf 1482921) (lf 696393) (lf 136904835915945) (lf 3408241))) (node (node (node (lf 9740205152083657170950) (lf 10469810204) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189316623) (lf 936862535504150670) (lf 136905641320661)) (node (node (lf 7674638256168252833928) (lf 131953073193006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213598867) (lf 1777753) (lf 3522833)) (node (node (lf 102814874558603) (lf 15369683030) (lf 102814874558603) (lf 102814874558603)) (lf 7084382990303170461848) (lf 12986944728738600517712) (lf 3195211)) (node (lf 100617059377319) (lf 127008023060679) (lf 15906726059) (lf 3375481))) (node (node (node (lf 2885902347) (lf 786462) (lf 2885902347) (lf 2885902347)) (lf 62125695688745) (lf 63227757764691) (lf 136905641238745)) (node (node (lf 99516339626131) (lf 136351656640566) (lf 99516339626131) (lf 99516339626131)) (lf 16443187381) (lf 136903762043081) (lf 3326245)) (node (node (lf 121506572230797) (lf 15704342624) (lf 121506572230797) (lf 121506572230797)) (lf 12550750362) (lf 893029) (lf 3244381)) (node (lf 3825541129) (lf 7047028745) (lf 8855504637150434525356) (lf 9663922192))) (node (node (node (lf 112709673787531) (lf 1335363) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607919) (lf 981902380739747986) (lf 1056863)) (node (node (lf 5838921759) (lf 117660629778496) (lf 5838921759) (lf 5838921759)) (lf 35737953558581) (lf 12765570287405265141786) (lf 3309875)) (node (node (lf 105563922071696) (lf 133056342933606) (lf 105563922071696) (lf 105563922071696)) (lf 1441222253865304112) (lf 15504007367) (lf 3539303)) (node (lf 32438747488267) (lf 120410416455883) (lf 62129454063665) (lf 136349106503696)))) (node (node (node (node (lf 122887) (lf 136349643374616) (lf 122887) (lf 122887)) (lf 7315267629) (lf 14832771277) (lf 133605898215603)) (node (node (lf 10035389090457605750796) (lf 100067235512366) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225878437907) (lf 1761367) (lf 3547567)) (node (node (lf 32437539397651) (lf 14631419994) (lf 32437539397651) (lf 32437539397651)) (lf 106115288719513) (lf 14832853149) (lf 3522881)) (node (lf 1876149) (lf 1876169) (lf 8855486620552901755048) (lf 3506545))) (node (node (node (lf 110511187370119) (lf 133051376877596) (lf 110511187370119) (lf 110511187370119)) (lf 1360113478899384334) (lf 62128917192777) (lf 16712114389)) (node (node (lf 679955) (lf 105565330604086) (lf 679955) (lf 679955)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3293463)) (node (node (lf 120409073868939) (lf 133055269191766) (lf 120409073868939) (lf 120409073868939)) (lf 1531963) (lf 12987084341976316444752) (lf 3178833)) (node (lf 100617059360903) (lf 127007486173319) (lf 1062978719843958954) (lf 3187075))) (node (node (node (lf 10403029131) (lf 15704342558) (lf 10403029131) (lf 10403029131)) (lf 35737416605713) (lf 63227757748243) (lf 136905574121688)) (node (node (lf 954862087519248530) (lf 117660227125306) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655859) (lf 136903761928345) (lf 3162411)) (node (node (lf 990879889489084564) (lf 15435874405) (lf 990879889489084564) (lf 990879889489084564)) (lf 35738222026797) (lf 1941733) (lf 3440993)) (node (lf 12416524455) (lf 13490512009) (lf 1974447) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 14362632278) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751733905) (lf 5973385299) (lf 8658034753)) (node (node (lf 1253401) (lf 15369502784) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 120410684874907) (lf 3522871)) (node (node (lf 417827) (lf 136355146301546) (lf 417827) (lf 417827)) (lf 12953518256) (lf 1044962122311188646) (lf 3342697)) (node (lf 90067113590792198824411146) (lf 129207314800843) (lf 13577380161131920359472) (lf 10939990040))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201096216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 25840603750411) (lf 1876131) (lf 25840603750411) (lf 25840603750411)) (lf 8855234388183685070992) (lf 7852499029) (lf 3187075)) (node (node (lf 828750302635262088) (lf 136352327729216) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737953443865) (lf 1810525) (lf 3473723)) (node (lf 1859747) (lf 581699) (lf 66527500755017) (lf 3506539))) (node (node (node (lf 4765048839) (lf 102265050841116) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 8707854109071898132620) (lf 133605831098546)) (node (node (lf 114908697059469) (lf 117659421818926) (lf 114908697059469) (lf 114908697059469)) (lf 100617462112403) (lf 12617996333166656897094) (lf 3244301)) (node (node (lf 32437673615371) (lf 15705161834) (lf 32437673615371) (lf 32437673615371)) (lf 106115288703129) (lf 6510338135) (lf 3260741)) (node (lf 56628540153895) (lf 1630279) (lf 59930564976683) (lf 3473779))) (node (node (node (lf 900812294652502150) (lf 12214255646) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745452199) (lf 132505178595529) (lf 66528306077753)) (node (node (lf 12013707411) (lf 12214599734) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 66526963769417) (lf 3490079)) (node (node (lf 981886983751221386) (lf 128657491050586) (lf 981886983751221386) (lf 981886983751221386)) (lf 1414163272303001642) (lf 106994141370980030466244642) (lf 3342675)) (node (lf 1384489) (lf 5436416071) (lf 13429734148748914294828) (lf 3408255))) (node (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (lf 91882494582086001678942224) (lf 133605092925651) (lf 16443613405)) (node (node (lf 5838725145) (lf 126456320278586) (lf 5838725145) (lf 5838725145)) (lf 101167352135846) (lf 1117012018828214424) (lf 3457327)) (node (node (lf 1288081172555055118) (lf 16108003440) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 35738221912093) (lf 1612345848116297766) (lf 3162467)) (node (lf 15637815465) (lf 15638012041) (lf 1892527) (lf 119856431841296)))) (node (node (node (node (lf 1204363) (lf 10201333784) (lf 1204363) (lf 1204363)) (lf 8633913991695816810658) (lf 5167996941) (lf 63228563054643)) (node (node (lf 96216999387275) (lf 15704809578) (lf 96216999387275) (lf 96216999387275)) (lf 32439284441139) (lf 14295916693) (lf 3285391)) (node (node (lf 972878685320454280) (lf 786499) (lf 972878685320454280) (lf 972878685320454280)) (lf 94298575369917379513745432) (lf 53332555767837) (lf 3277117)) (node (lf 1384611) (lf 598083) (lf 108807751456828358694338600) (lf 3342701))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 13893198023) (lf 13724904574675183108148)) (node (node (lf 7674638247921714299016) (lf 15369355310) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619585683) (lf 118761685926086) (lf 3293455)) (node (node (lf 50031738707979) (lf 119861129461846) (lf 50031738707979) (lf 50031738707979)) (lf 136902151184553) (lf 6376054815) (lf 3211591)) (node (lf 56628540137479) (lf 12027736542807803314182) (lf 1630362445917274154) (lf 3309941))) (node (node (node (lf 1812062219) (lf 1687582) (lf 1812062219) (lf 1812062219)) (lf 26941189365777) (lf 132505178546321) (lf 13872528070710125199416)) (node (node (lf 14161436819) (lf 128655075131446) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 103972048106303450790821912) (lf 3227941)) (node (node (lf 121506840682651) (lf 827488) (lf 121506840682651) (lf 121506840682651)) (lf 102816351084699) (lf 1089999767986790562) (lf 3359067)) (node (lf 7046766631) (lf 7047094345) (lf 16175177933) (lf 3539327))) (node (node (node (lf 1155085) (lf 12483584058) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 120410953375891) (lf 1933532)) (node (node (lf 5838921747) (lf 136351925076026) (lf 5838921747) (lf 5838921747)) (lf 12349530278) (lf 12765570287955625001034) (lf 3211569)) (node (node (lf 106113677861009) (lf 16644874360) (lf 106113677861009) (lf 106113677861009)) (lf 35738222010417) (lf 128108608643271) (lf 3408231)) (node (lf 32438747504683) (lf 58829979607051) (lf 62129722695761) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 14832738507) (lf 1666395090623021106)) (node (node (lf 113811198697611) (lf 16241680498) (lf 113811198697611) (lf 113811198697611)) (lf 32439284424723) (lf 16443482325) (lf 3449251)) (node (node (lf 17044376608779) (lf 16241279043) (lf 17044376608779) (lf 17044376608779)) (lf 101717107974297) (lf 121510733455517) (lf 3440961)) (node (lf 1876137) (lf 11953940565911115726914) (lf 136905372803273) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 25841409253391) (lf 1712209) (lf 136905641320629)) (node (node (lf 1204243) (lf 133052584837166) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 53332287348821) (lf 3162391)) (node (node (lf 120407060603019) (lf 126458199326806) (lf 120407060603019) (lf 120407060603019)) (lf 9150449853405433594024) (lf 12987084341976450695256) (lf 3244363)) (node (lf 96218610196615) (lf 118210990497927) (lf 130307900334283) (lf 3424633))) (node (node (node (lf 5033385995) (lf 827422) (lf 5033385995) (lf 5033385995)) (lf 35737416622097) (lf 63228026200147) (lf 136905641238713)) (node (node (lf 99516339658901) (lf 105565599039546) (lf 99516339658901) (lf 99516339658901)) (lf 16443154581) (lf 119311441666201) (lf 3162407)) (node (node (lf 121506572181645) (lf 16107044960) (lf 121506572181645) (lf 121506572181645)) (lf 102816283967642) (lf 958565) (lf 3342685)) (node (lf 7046897705) (lf 14027399367) (lf 1974507) (lf 9663963152))) (node (node (node (lf 95118293049483) (lf 1687587) (lf 95118293049483) (lf 95118293049483)) (lf 106114751766673) (lf 1089988771796639890) (lf 25636634718)) (node (node (lf 5838921735) (lf 119859653066816) (lf 5838921735) (lf 5838921735)) (lf 66524279136309) (lf 121510733439179) (lf 3408183)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (lf 1441222253865271344) (lf 15504007335) (lf 3178857)) (node (lf 58827831894059) (lf 129206509478091) (lf 13577380161132188991568) (lf 85772107743256)))) (node (node (node (node (lf 2617368583) (lf 10469228572) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 15906513101) (lf 134156727894226)) (node (node (lf 10035389090457605750792) (lf 102266258800686) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 92484965266054652776169490) (lf 48934106587207) (lf 3383707)) (node (node (lf 32437539397643) (lf 1687648) (lf 32437539397643) (lf 32437539397643)) (lf 136902151184567) (lf 14832803997) (lf 3547567)) (node (lf 1026919682631073954) (lf 1745101) (lf 9150634525732254580904) (lf 3539313))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 1360112928808026126) (lf 53331750363153) (lf 16712114357)) (node (node (lf 3422773267) (lf 12214362166) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 66526426882073) (lf 3391773)) (node (node (lf 837755303000948874) (lf 136353804124246) (lf 837755303000948874) (lf 837755303000948874)) (lf 33539064487979) (lf 1859683) (lf 3342673)) (node (lf 127005875364007) (lf 127008023044231) (lf 1941613) (lf 3219847))) (node (node (node (lf 11476770955) (lf 16107044894) (lf 11476770955) (lf 11476770955)) (lf 62126769446957) (lf 63228026183699) (lf 136905574121656)) (node (node (lf 2080579603) (lf 119859250413626) (lf 2080579603) (lf 2080579603)) (lf 3825655847) (lf 1117012018962530504) (lf 3244331)) (node (node (lf 990879889489084556) (lf 15436914790) (lf 990879889489084556) (lf 990879889489084556)) (lf 35738222026781) (lf 2007269) (lf 3473761)) (node (lf 11342766217) (lf 14564335817) (lf 1925351) (lf 105562780467216))) (node (node (node (lf 918828892453707914) (lf 14630469667) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607913) (lf 6241820755) (lf 8657969249)) (node (node (lf 5972893705) (lf 126456722931776) (lf 5972893705) (lf 5972893705)) (lf 66524279136297) (lf 120960977617098) (lf 3211577)) (node (node (lf 811043) (lf 133057014022256) (lf 811043) (lf 811043)) (lf 12953518240) (lf 1908841) (lf 3359083)) (node (lf 90068884478223274941366282) (lf 120410416439435) (lf 16175177961) (lf 95667712540696))))) (node (node (node (node (node (lf 1138823) (lf 13825671192) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 5436448843) (lf 1990771)) (node (node (lf 25840603750407) (lf 15435874339) (lf 25840603750407) (lf 25840603750407)) (lf 8855301943827497320592) (lf 14564368595) (lf 3195139)) (node (node (lf 972865490711117960) (lf 1687619) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524816023593) (lf 53332555817045) (lf 3506491)) (node (lf 434217) (lf 614467) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 114912858300615) (lf 2007157)) (node (node (lf 114910844559503) (lf 119858445107246) (lf 114910844559503) (lf 114910844559503)) (lf 133602945179827) (lf 119311441748167) (lf 3326221)) (node (node (lf 50029859659787) (lf 16107815024) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184565) (lf 6510338079) (lf 3293509)) (node (lf 30239724199943) (lf 56630687899719) (lf 58830516477995) (lf 3539315))) (node (node (node (lf 1138699) (lf 12482723870) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 114912858284177) (lf 66528305946681)) (node (node (lf 14161191059) (lf 12214640694) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 53332287234073) (lf 3522847)) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (lf 1414163272303001626) (lf 133606435250403) (lf 3424599)) (node (lf 3288670247) (lf 5973286983) (lf 16175177963) (lf 3441023))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 91882494649641645356941328) (lf 118211795902611) (lf 16376496348)) (node (node (lf 5838921753) (lf 128655343566906) (lf 5838921753) (lf 5838921753)) (lf 101167352135846) (lf 1794139) (lf 3506479)) (node (node (lf 88521223381137) (lf 16241279077) (lf 88521223381137) (lf 88521223381137)) (lf 11658617006051033448476) (lf 1612345848116068390) (lf 3309923)) (node (lf 15637881001) (lf 8560262142083443769480) (lf 1695919) (lf 9664462864)))) (node (node (node (node (lf 1335435) (lf 10201374744) (lf 1335435) (lf 1335435)) (lf 8633859947400709554314) (lf 6241787981) (lf 1666395641519816786)) (node (node (lf 113809185431691) (lf 16107044899) (lf 113809185431691) (lf 113809185431691)) (lf 63225610018867) (lf 14832836821) (lf 3293443)) (node (node (lf 7969822190145161560200) (lf 15435874371) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94300641405253634983526424) (lf 53332555702301) (lf 3309885)) (node (lf 1417379) (lf 630851) (lf 108807751488355205353373736) (lf 3285391))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 13893197967) (lf 13724918087123332661300)) (node (node (lf 7674638256168252850316) (lf 126455514972206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213631667) (lf 14497276102) (lf 3326223)) (node (node (lf 102814874558611) (lf 14362083414) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 53332555800657) (lf 3342663)) (node (lf 88859811084653856798556166) (lf 118211393167559) (lf 1630361895557480490) (lf 3342709))) (node (node (node (lf 2885804043) (lf 14362001438) (lf 2885804043) (lf 2885804043)) (lf 62125695688749) (lf 941365585509941392) (lf 13872528070710125068344)) (node (node (lf 46732801187861) (lf 131953610063926) (lf 46732801187861) (lf 46732801187861)) (lf 16443154611) (lf 136903762043093) (lf 3260709)) (node (node (lf 86322065875085) (lf 1876064) (lf 86322065875085) (lf 86322065875085)) (lf 12550815914) (lf 827491) (lf 3391835)) (node (lf 3825606697) (lf 7047159881) (lf 16175177901) (lf 83572547584016))) (node (node (node (lf 9887797121271134789642) (lf 12885426211) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 97318524493969) (lf 133605092909203) (lf 16376496348)) (node (node (lf 3691241479) (lf 12885450816) (lf 3691241479) (lf 3691241479)) (lf 12282380454) (lf 12765570287955625000986) (lf 3162419)) (node (node (lf 88521156264080) (lf 128658296356966) (lf 88521156264080) (lf 88521156264080)) (lf 11806492703664571351088) (lf 15638257831) (lf 3424615)) (node (lf 58827026571307) (lf 12175256454401242972170) (lf 62129722695729) (lf 131951059927056)))) (node (node (node (node (lf 73735) (lf 131951596797976) (lf 73735) (lf 73735)) (lf 7315234859) (lf 15906480331) (lf 134706483716275)) (node (node (lf 927837190347636870) (lf 16643981347) (lf 927837190347636870) (lf 927837190347636870)) (lf 63225878470707) (lf 16443416725) (lf 3482023)) (node (node (lf 32437673631771) (lf 16643981379) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297269) (lf 14832853197) (lf 3473729)) (node (lf 1482925) (lf 1679561) (lf 136905372803241) (lf 3457393))) (node (node (node (lf 110510650499207) (lf 128653330300956) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417126) (lf 62128917192781) (lf 16443662549)) (node (node (lf 221203) (lf 136351119769646) (lf 221203) (lf 221203)) (lf 8929061901273753084066) (lf 53332287348809) (lf 3211543)) (node (node (lf 120409073885339) (lf 128657222615126) (lf 120409073885339) (lf 120409073885339)) (lf 9150418326558640242840) (lf 12987084341976450695248) (lf 3293515)) (node (lf 100616656707719) (lf 127008023109831) (lf 130307900334251) (lf 3449251))) (node (node (node (lf 5033517067) (lf 1875998) (lf 5033517067) (lf 5033517067)) (lf 62126769446959) (lf 63227623530515) (lf 136905641107641)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 136903762043033) (lf 3211559)) (node (node (lf 720662262378037388) (lf 16241279072) (lf 720662262378037388) (lf 720662262378037388)) (lf 102816283967642) (lf 1876195) (lf 3318163)) (node (lf 7046766601) (lf 14564270279) (lf 1974503) (lf 95667175669776))) (node (node (node (lf 95118293082253) (lf 1687715) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 1089990970819895442) (lf 8658034801)) (node (node (lf 10256777031044749737990) (lf 12885688384) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 35737953558569) (lf 121510733439131) (lf 3424567)) (node (node (lf 319523) (lf 131957099724906) (lf 319523) (lf 319523)) (lf 106115288670369) (lf 127008828350631) (lf 3211625)) (node (lf 58827026554891) (lf 129207314784459) (lf 13577380161132188991536) (lf 10200793112)))) (node (node (node (node (lf 4764852231) (lf 10469269532) (lf 4764852231) (lf 4764852231)) (lf 7315234829) (lf 15906611405) (lf 134156727894194)) (node (node (lf 10035389090457605734408) (lf 105564793733166) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 92487031301390908245950482) (lf 5973401683) (lf 3211529)) (node (node (lf 50031738724379) (lf 1687653) (lf 50031738724379) (lf 50031738724379)) (lf 101717107875993) (lf 14832738461) (lf 3178821)) (node (lf 1368103) (lf 1876173) (lf 1925227) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 286750) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510375) (lf 62128917192721) (lf 9150688575524852891828)) (node (node (lf 5570256915) (lf 13825916982) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 66526963769429) (lf 3359007)) (node (node (lf 981870491076804746) (lf 14630518874) (lf 981870491076804746) (lf 981870491076804746)) (lf 33539064487963) (lf 63229100089443) (lf 3162451)) (node (lf 127005875298439) (lf 1035941177416278150) (lf 62129722712141) (lf 3416479))) (node (node (node (lf 13624254603) (lf 16241279006) (lf 13624254603) (lf 13624254603)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 136905573990584)) (node (node (lf 3691192339) (lf 12483035194) (lf 3691192339) (lf 3691192339)) (lf 3691405351) (lf 977398781112287384) (lf 3309867)) (node (node (lf 990878240020267148) (lf 15704342629) (lf 990878240020267148) (lf 990878240020267148)) (lf 33539064504349) (lf 1892455) (lf 3490145)) (node (lf 15637749927) (lf 15638077641) (lf 1925327) (lf 9664225296))) (node (node (node (lf 1171471) (lf 786467) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 7852433491) (lf 8657969217)) (node (node (lf 101715094446217) (lf 128655746220096) (lf 101715094446217) (lf 101715094446217)) (lf 66524279136281) (lf 120960977617050) (lf 3277113)) (node (node (lf 1368227) (lf 136355548954736) (lf 1368227) (lf 1368227)) (lf 12953452704) (lf 66528037642343) (lf 3391851)) (node (lf 90068884532266470469812234) (lf 981897982156300426) (lf 16175177937) (lf 100065759117336))))) (node (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 6241755211) (lf 64329148555347)) (node (node (lf 9961376916589078724614) (lf 15436374118) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 8855301943827497287824) (lf 14832804051) (lf 3227907)) (node (node (lf 972878685320454292) (lf 14362001475) (lf 972878685320454292) (lf 972878685320454292)) (lf 66524816023577) (lf 53332555817037) (lf 3522875)) (node (lf 827433) (lf 680003) (lf 66528037642281) (lf 3244397))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 14027448523) (lf 66528306159701)) (node (node (lf 6493974569610265067656) (lf 11677728814) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816485367955) (lf 118761685926086) (lf 3162383)) (node (node (lf 50031738740763) (lf 16242032754) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 6376087639) (lf 3342661)) (node (lf 56628540203047) (lf 56630687883271) (lf 1630362445917470794) (lf 3178869))) (node (node (node (lf 1812045835) (lf 12885426206) (lf 1812045835) (lf 1812045835)) (lf 1450033) (lf 132505178595473) (lf 66527500640313)) (node (node (lf 12013756563) (lf 15369420854) (lf 12013756563) (lf 12013756563)) (lf 7852236853) (lf 66526963769369) (lf 3178789)) (node (node (lf 51129237069837) (lf 133055537627226) (lf 51129237069837) (lf 51129237069837)) (lf 1414163272302936090) (lf 1053968771944571042) (lf 3490135)) (node (lf 3825541159) (lf 7047028807) (lf 15906726093) (lf 3473791))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 133605361361107) (lf 1999084)) (node (node (lf 3691241491) (lf 131953878499386) (lf 3691241491) (lf 3691241491)) (lf 12349530290) (lf 51133398278219) (lf 3522863)) (node (node (lf 106113677893785) (lf 16242221170) (lf 106113677893785) (lf 106113677893785)) (lf 11658630518499183001628) (lf 1612345298024710182) (lf 3342691)) (node (lf 15637749897) (lf 1663051) (lf 1080992568866095278) (lf 15369109520)))) (node (node (node (node (lf 1335443) (lf 15369175064) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 7315529805) (lf 1666395641519816754)) (node (node (lf 96216999387271) (lf 16107462768) (lf 96216999387271) (lf 96216999387271)) (lf 63225878454323) (lf 16443449557) (lf 3326211)) (node (node (lf 1269787) (lf 15704342595) (lf 1269787) (lf 1269787)) (lf 94300641436780481642561560) (lf 12839352759550854397980) (lf 3350935)) (node (lf 1417385) (lf 630857) (lf 136904835915977) (lf 3375473))) (node (node (node (lf 891803995215036551) (lf 10469769244) (lf 891803995215036551) (lf 891803995215036551)) (lf 26941189349391) (lf 13893165199) (lf 16712114419)) (node (node (lf 7674638256168252850312) (lf 128654538260526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602945163411) (lf 14430126278) (lf 3490065)) (node (node (lf 120407060603027) (lf 14362124374) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 106390194929471084095537232) (lf 3162443)) (node (lf 88859811120682653817520134) (lf 113812943986823) (lf 15906726115) (lf 3252619))) (node (node (node (lf 5033287691) (lf 14630469662) (lf 5033287691) (lf 5033287691)) (lf 35737416622121) (lf 1728595) (lf 13872528070709319761976)) (node (node (lf 86321931657363) (lf 133053121708086) (lf 86321931657363) (lf 86321931657363)) (lf 12416622741) (lf 119311441764505) (lf 3309861)) (node (node (lf 121506572230805) (lf 15435874400) (lf 121506572230805) (lf 121506572230805)) (lf 12550815898) (lf 860261) (lf 3490139)) (node (lf 7046832169) (lf 5973286921) (lf 15906480301) (lf 85771570872336))) (node (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783057) (lf 133605361344659) (lf 16376496348)) (node (node (lf 5838725127) (lf 13825998912) (lf 5838725127) (lf 5838725127)) (lf 1515577) (lf 12765570287955624935450) (lf 3277107)) (node (node (lf 105563922071704) (lf 131956831289446) (lf 105563922071704) (lf 105563922071704)) (lf 1441222253865304120) (lf 128108608413863) (lf 3457383)) (node (lf 58827831877675) (lf 12175328511995280900106) (lf 62129722499121) (lf 133050571571216)))) (node (node (node (node (lf 2617319431) (lf 133051108442136) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 13758980237) (lf 134706483585203)) (node (node (lf 1187857) (lf 16644333688) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 9003002018649834406036) (lf 3514795)) (node (node (lf 50029859676187) (lf 14362984534) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719529) (lf 121510733389981) (lf 3506497)) (node (lf 1876141) (lf 1745097) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (lf 1360113478899417102) (lf 53331750395921) (lf 16443662517)) (node (node (lf 417811) (lf 102266795671606) (lf 417811) (lf 417811)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3277079)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405299277976) (lf 12987084341976450662480) (lf 3342667)) (node (lf 127005875314855) (lf 118211393151111) (lf 15772442795) (lf 3539321))) (node (node (node (lf 9597722763) (lf 15435874334) (lf 9597722763) (lf 9597722763)) (lf 62125695688721) (lf 63228026216531) (lf 136904835801273)) (node (node (lf 954862087250813074) (lf 13825949754) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772796967) (lf 136903762026649) (lf 3309863)) (node (node (lf 8117288054694580748428) (lf 16643981408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026805) (lf 1908965) (lf 3375457)) (node (lf 11879653543) (lf 15638012103) (lf 1974479) (lf 100065222246416))) (node (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 1744981) (lf 8658034785)) (node (node (lf 10256777044238889271302) (lf 12885729344) (lf 10256777044238889271302) (lf 10256777044238889271302)) (lf 35737953558553) (lf 121510733373595) (lf 3473719)) (node (node (lf 352291) (lf 133056611369066) (lf 352291) (lf 352291)) (lf 106115221553312) (lf 15503777959) (lf 3309929)) (node (lf 58827831861259) (lf 120410282221707) (lf 13577380161132188794928) (lf 10200834072)))) (node (node (node (node (lf 319495) (lf 95667980976156) (lf 319495) (lf 319495)) (lf 11879686315) (lf 14832738445) (lf 134156727763122)) (node (node (lf 79724190736521) (lf 11677491246) (lf 79724190736521) (lf 79724190736521)) (lf 92487031319405306755432466) (lf 5973401671) (lf 3227913)) (node (node (lf 32437673615379) (lf 1876174) (lf 32437673615379) (lf 32437673615379)) (lf 136901614297257) (lf 995415378645057692) (lf 3195205)) (node (lf 30239724216359) (lf 1876181) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 1335326) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 12396716465226405969936) (lf 2039929)) (node (node (lf 5570453523) (lf 117659958689846) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 53332287332377) (lf 3440927)) (node (node (lf 981886983818403986) (lf 14630559834) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3277139)) (node (lf 8486322024707362447522) (lf 1035945575462789254) (lf 62129722712109) (lf 3359103))) (node (node (node (lf 10403045515) (lf 16643981342) (lf 10403045515) (lf 10403045515)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 1121530463204868280)) (node (node (lf 2080579591) (lf 12483076154) (lf 2080579591) (lf 2080579591)) (lf 1396146674501828646) (lf 1117012018962530456) (lf 3359023)) (node (node (lf 990879889489035404) (lf 15705350250) (lf 990879889489035404) (lf 990879889489035404)) (lf 33539064438813) (lf 57731273482279) (lf 3514795)) (node (lf 12416589993) (lf 15638143177) (lf 1925295) (lf 13825605648))) (node (node (node (lf 17043571204107) (lf 1335392) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607889) (lf 6241853525) (lf 8657838145)) (node (node (lf 119307280490633) (lf 131954281152576) (lf 119307280490633) (lf 119307280490633)) (lf 35737953542169) (lf 120960977551514) (lf 3359035)) (node (node (lf 1400995) (lf 136355683172466) (lf 1400995) (lf 1400995)) (lf 106115221553312) (lf 62129454243913) (lf 3441003)) (node (lf 102816082665643) (lf 1053955576194228362) (lf 16175177905) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229a4c0c469094d 0x17024c1c7e504ae 0x98444e49858aa2 0x9543ed498784ae) (w 0x15824c3c9870faa 0x158a4c4c3830712 0xe824c5c17502f6 0x20411b498d87b6)) (q (w 0x1da63e08768931f 0x1c4435ec7c10d79 0x253c2be89569323 0x265626388109327) (w 0x20524cbc7c10e21 0x26664be8953098e 0xdcc38cc6990e31 0x25cc4ca894e9337))) (q (q (w 0x2676087834e932b 0x1c4c4cfc7b50f65 0x1ecc3da87929343 0x268e09388dc8f27) (w 0xe824d2c3db09c5 0x1f0436f49a789a6 0x1ecc3da87588dbf 0x19344d4c5370f67)) (q (w 0x26b629285369357 0x238a4d7c57d0c91 0x1d5a4d8c941024e 0x1efc33949b38d7a) (w 0x1f043df469b8d36 0x26de3398757136b 0x1f0437f49b98a6e 0x25bc21e87e88dff)))) (q (q (q (w 0x216c21e87d09377 0x1c943aa86ce937b 0x1dba4dfc3930312 0x270e2b389c18d2a) (w 0x19cc4dac9b50f61 0x13ea4e3c9af138b 0xbbc17349c987f2 0x273623484fa9397)) (q (w 0x273e3df87c10f1d 0x274622084450741 0x1e1a4e9c6990d89 0x170436589d58f5e) (w 0x275439049d78312 0x1aba2e0c3930b82 0x27563cc86af8ebe 0xbaa4ecc1a70469))) (q (q (w 0x1b7c3c749db8372 0x277e156834c93bb 0x20da4f0c25506e5 0x19ca4f1c9450a12) (w 0x1a643e549e58f92 0x1b02362c6c50ce6 0x20da4f3c6e30f2e 0x67417649e986b6)) (q (w 0x10f429b49eb8ace 0x27be093816293db 0x27c62908525109d 0x27c449e852910a1) (w 0x27ce0f9823693e3 0x17e24fac841108a 0xdcc29b89f78c8e 0x27e638887570f1e))))) (q (q (q (q (w 0x27ee3f083b50fd1 0x27f60c082b10021 0xa7436387b90dd9 0xbe416f46ed8312) (w 0x2806012804293ff 0x280e1e983db0959 0x281601683b10381 0x58a503c5770959)) (q (w 0xb241594a0993ce 0x283611186669417 0x23d2507c6ff0e21 0x13543304a1182ce) (w 0x2856317861e9427 0x4250bc3230335 0xc740814a1990f2 0x28763af875c9437))) (q (q (w 0x9ec1bf4a1f8e2e 0x1a4e34986f49443 0x1bd63ab87c10e95 0x1c023a5c6970e09) (w 0x1d2c3a74a238f7a 0x21be43780108e97 0x42512c87f0021 0x1a44393486b90d6)) (q (w 0x19ca513c6d10726 0x89c1be47c58f8a 0xca450b4a298cd6 0x14541f884fe942f) (w 0x269e26789a69457 0x1b8a516ca1f06e1 0x1c5411c8a2f8d2a 0x28ce2ad86669463)))) (q (q (q (w 0x2c09f4a358ab2 0x179444e413f8282 0x220c008414191de 0x15442d348838742) (w 0x156c3324a378a9a 0x1ed43a24a398ab2 0x17e434c879a8e8b 0x219e43380109477)) (q (w 0x1b8c51ec7970f8d 0x28fe11c86e38ce6 0xdf2520c6990dcd 0xbe449d4a4384ce) (w 0xbb2522c8f1117e 0x14541d04a478376 0x22fc25b88d09493 0x1a5c3614a4b9186))) (q (q (w 0x293626a865c8d2f 0x230c47a82f912ad 0x1bec3dd86c8949f 0xc841734a518312) (w 0x2956133819a94a7 0x1b3414f868b0ddd 0x24c443c819a853f 0x21e638e83928d17)) (q (w 0x295e0bf81810699 0x285e52b8a35142d 0x1a460c486910da1 0x1972368c3fb09fd) (w 0x148c4284a578c5e 0x9ac52a45238a56 0xde410f834c8a57 0xd3c031834c94ab)))))) (q (q (q (q (q (w 0x8e436f875694b3 0x297623584a894b7 0x297e0be818105d9 0xdc2530c62f0c39) (w 0x1ef43a64a639462 0x299631786588e9b 0x299e33a867b12ad 0x29a647a86771205)) (q (w 0x29a433f867912ad 0x229c295837c94d3 0xdf2295c87f129a 0xfec27d4a6b84ea) (w 0x29be22b894094db 0x265c3df4a7192e2 0x20ca3dfc67306e2 0x15924cbc8e306b6))) (q (q (w 0x29441864a738afa 0x218c008430d92d2 0x294652f801090c7 0x213243ac8750021) (w 0x297e291892d0a4a 0x29d64a7852510ad 0x217453bc53d10b1 0x29ee29e895094f3)) (q (w 0x29f653c852512aa 0x253253fc2cb01b1 0x20fa540c8550a4a 0x24f243fc87f0a4a) (w 0x186a541c82f022e 0x12a2542c5550ab6 0x702232c4cf08ca 0x45441941c182fa)))) (q (q (q (w 0x1f22543c8e310ae 0x25f2361c6c30ebe 0x1f2653389530cee 0x196a533c2a10699) (w 0xb9a544c5570ab6 0x1a543ca4a8b8556 0x228c25b88b4951b 0x1dee3e0877a951f)) (q (w 0x2a460c781950669 0x17d2549c25306e5 0x1ed43d049dd93ba 0x1e763e0879c8f43) (w 0x13f4280841307fd 0x6fe0ec81be8f83 0x250254ac3b7005d 0xd3a54bc8c1034e))) (q (q (w 0x1ee43404a998592 0x62400186c71537 0x2a7e0f681f5153b 0x1932550c6270c99) (w 0x1ef43cf4aa3898e 0x2a963ce87b08f3f 0x169a553c1f30475 0x1a040014aa987ce)) (q (w 0x1ef437046818d06 0x2062380c7010d07 0xd1a555c2f705f2 0x7cc45a4aad941e) (w 0x1a643834aaf91d6 0x1c1e17e8aa28d33 0x1522551c1a70acd 0x23722a4c1830aaa))))) (q (q (q (q (w 0xbe41b94ab186aa 0x10f412b85f89567 0x193a55bc671156b 0x1a5438a4ab98afa) (w 0x246c292884a8d2b 0x2aee4f883f90e2b 0x1e5255ec6250cc9 0x2afe1b986958d2a)) (q (w 0x202a560c6250cd1 0x211a561c7f50a4a 0x14944214ac585f2 0x14445244ac79186) (w 0x8da564c4fb1493 0x19c4453898313ba 0x4dc235850093bb 0x21fe43f80109597))) (q (q (w 0x19a2566c48f0c79 0x16ec55e4acf859a 0x13d41a84ad18c1a 0x229c292884095a7) (w 0x2b5e04087e495ab 0x13f256cc5031581 0xeb45244adb826e 0x149442c4add89f6)) (q (w 0x1e5c3c04adf92a2 0x2b8614a83448f03 0x1bcc571c7bd0ef9 0x16ec312866695cb) (w 0x2ba6244847295cf 0x16b2575c31706f1 0x16ec3354aed8a7a 0x2bc634c834295df)))) (q (q (q (w 0x1df2579ca8d156d 0x1a0e2d682370d06 0x1cf23bec4930cd5 0x2bd638e873d8f72) (w 0x19a2397c7b90e5d 0x91c2fb4af78c72 0x22c412987ec95f3 0x2bf6115825515f7)) (q (w 0x2ae257dc98715f5 0xa241734ab98ce2 0x2c0617e890295ff 0x1402581c3ad0959) (w 0x1ed43b64b0588d2 0x1ed601684ae8edb 0x12a4583c48d0741 0x10c2584c4191406))) (q (q (w 0x22e2585c029005a 0x2c3617782fd05d6 0xbb2587c3b7095d 0x63c19b4b118512) (w 0x2c560f988d29627 0xa1258bc4870741 0xd52142c287031e 0x14f447e42878512)) (q (w 0x2b442d3435591f6 0xcc616483309633 0x196432e81e50b31 0x1b9e51d86e69637) (w 0x28ee17381d90381 0x2c7e0638b1d85da 0x1c723fcc7f90021 0x1c761c980031536))))))) (q (q (q (q (q (q (w 0x2a6e2f185df0a8d 0x2c8614582931539 0xcd20c5c18b0021 0x2c8e1be837b03be) (w 0xbb2592c53b0c39 0x17443324b27855a 0x1992594c3a1091e 0x121427d4b2b891e)) (q (w 0x1f7c12988a0965b 0x1962597cafb0bae 0x15542a34b318b2e 0x28b651685328a8f) (w 0xd3a3ccc75f0f31 0x11a42544b33855a 0x2cde4d384ac966b 0x197259cc4930c35))) (q (q (w 0x12a259dc65903ca 0x1f5a59ec4af07aa 0x62259fc8990102 0x104c27e429f853e) (w 0xab43114b418a02 0x19cc4da864c9687 0x2d164db8532936b 0xffa5a3c74d0f85)) (q (w 0x2d2627e84fb00ca 0x2d2e16686170c79 0x2d362d683410c25 0x2d3e01383d90085) (w 0xd325a8c16706f5 0x26a43274b53859a 0x12ba4d4c57d098e 0x1bd42994b55876a)))) (q (q (q (w 0x1b0c0b146f589da 0x1c3c39b46c38ce6 0x2d5e00183ef0d1e 0x18723aec7990eb9) (w 0x10e42f94799855a 0x12045134b598afe 0x12c44dc4a278312 0x2d760eb81c096b7)) (q (w 0x19a23e1c7c30ce5 0x140c3344b5f891a 0xe4a5b1cb4516c3 0x28f43b747278e4e) (w 0x22c42be85610ce6 0x1d1e3af87468edf 0xd2451ec6990f95 0x1c6c37c4b658ce6))) (q (q (w 0x2d9e13d83788df3 0x2d924d9c9b302c5 0x1d6c29b4b69824e 0x19ca3cac7950f2e) (w 0x15f42b04797939e 0x2dae18b82e4939f 0x2db631982a50c39 0x186a390c7210725)) (q (w 0x18bc3324b6f8c5e 0x2dce093834896e3 0x2d125bac3a30955 0x2de62818b778962) (w 0x13ba5bdc1dd0b31 0x18bc3334b7d824e 0x1c96392839296ff 0x2af25c0c3f509f5))))) (q (q (q (q (w 0x17744504b838a06 0x170610c85c0970b 0x15842b381cb0b19 0x2bd657a83928397) (w 0x1d3a5c3c4d70cb9 0x4e4280474f8ebe 0x28f651e86728ebf 0x22b25c4c9c71161)) (q (w 0x2e24456476f8ede 0x125e06a84969713 0x2d1251eca3d0689 0x26dc29a4b8b8a06) (w 0x13b25c7c503171b 0xde25a3c673168e 0xbdc1b94b9183ca 0x2e5618d865c9727))) (q (q (w 0x29fa500c1db1401 0x60c2a34a7f8186 0xae60c082b88a8f 0x152a31ec55b0c79) (w 0x60415b454b8306 0x82e0bf820a856f 0xad2106c17f0419 0x60415942b58302)) (q (w 0x17462ac85d08567 0x166a2ccc5570b31 0x604505459b8aae 0x2bee1b48afa9417) (w 0x2b320dfc17d037d 0x60c54d4acd8ab6 0x2d2e2ad8b4a9537 0x28120fdc17703f5)))) (q (q (q (w 0x19d44d74a0582fa 0x16262a78588935f 0x26b2315c5530c55 0xe141f749ad8cfe) (w 0xfb61c283ec87df 0x162a0fec17703f9 0x153c2c6458b8a9e 0x18b62a9862c8b1b)) (q (w 0xa6a14ec1790539 0x15442e1429b82f2 0x11761c3845c8b87 0x7e222fc38708bd) (w 0x5d40d741f982ee 0x6b60ba81ac835f 0xea21d5c3830755 0x5ec2a043a98706))) (q (q (w 0x14fe0bd853e8a83 0x1c1a2a1c17b0a85 0xda459747078cee 0x27b633d89ec965f) (w 0x1bb25cbc52513dd 0x225418646ed82f2 0x2c361838b0c861b 0x2a7a5abc38516ad)) (q (w 0x19fc5164a9f82ee 0x1bd629086f4945b 0x27e24d4c6771351 0x1a3400149f98cf2) (w 0x1a3e34780028d1b 0xa342c6850005 0x1a2400146878d0e 0x1a2636381888007)))))) (q (q (q (q (q (w 0x622363c6c90311 0x1b340c446c98d96 0x62636781888d97 0xe4a366c71f0725) (w 0x1f2c33943938e46 0x19ce3e386728d9f 0x1ac235dc7bd0d75 0x1ee43b146b18e36)) (q (w 0x1c7e3dc87288e37 0x1aca353c7b90d4d 0x1ee436946b38f72 0x1b663dc86d88da7) (w 0x1a12391c7bb0e61 0x1eec36346858f76 0x1b363dd86cc8d8f 0x1a1a34fc7af0d3d))) (q (q (w 0x1ebc36446878f5e 0x1c863d787208d93 0x1b2a001c78d0005 0x1e341c946cb8f1a) (w 0x1aae3aa86aa8727 0x1cd235cc7550d71 0x1d543a047298eaa 0x1a363aa868c8e63)) (q (w 0x1a82392c7550e49 0x1c3c35246a18e1e 0x1ab638786ac8d4b 0x42347c70f0d1d) (w 0x60c008417d82fa 0x5ce0b980108307 0x420bfc17f0021 0x63400841818302)))) (q (q (q (w 0x1c3e4388010831b 0x4239ac8810021 0x221c0084741907e 0x1d8e44980108eab) (w 0x423c6c88f0021 0x222c00847af912e 0x26004819a8023 0x66a006c00d0335)) (q (w 0xe242a0400f801e 0x14fe1c4853e8337 0x66a2a0c3890a85 0x153429f419b8a9a) (w 0x15062a685408a7f 0x2a6a2a1c5550a95 0x12245a5454b8aaa 0x3400481808f73))) (q (q (w 0x1ef61ad836e8f77 0x1f1e2c18585137d 0x2c723e5c0630419 0x18c09e483f800e) (w 0x2206064834e90e3 0x17da443c69b0e21 0x121c59c488b8f2e 0x18742448622911f)) (q (w 0x225e06584709127 0x2a6e0cd868f0ecd 0xdca59cc1cf0d21 0x26843274b4b910e) (w 0x2443149a186e6 0x2c925ccc00d001e 0xa244e54b258512 0x2e7617783789737))))) (q (q (q (q (w 0x2e7e087844f09f9 0x12ba5d0c46d095d 0x221c1b74ba38776 0x2be62dd8af8974b) (w 0x18325d3c4890cd1 0x1c943bb4ba98c4a 0x1b1c3ba85889757 0x2ebe22784a8975b)) (q (w 0x1a561b986950bf1 0xd3a41fc0cb107d 0xc645a84bb18512 0x2ed6123837c9767) (w 0x57c0ad80c101ad 0x2ee601584ae976f 0x172c5ddc5030cd5 0x169c10a85c2977b))) (q (q (w 0x172c3354bbf8b5a 0x2e664558b989783 0x117a5e1c6350cd1 0x74c2c44af595ea) (w 0x146c28e83a0978b 0x207c5e4c66b178f 0x125a40fc8ab022e 0x1e2a24bc63508c6)) (q (w 0x12345954bcb8d22 0x2f365a288a69657 0x113c2534bcf8962 0x2f4e1b9889c97a3) (w 0x2f5632782c50c55 0x18d631a84630c35 0x26d25eacbd50c91 0x9fc1c04bd79582)))) (q (q (q (w 0x2f6631b861c8703 0xc140c44bdb854a 0x19245e2864c97bb 0x2f7e16c829a978b) (w 0x1d4639087510a1d 0x183c30680bf08b9 0x2f8e2e2866a97c3 0x17cc2fc84110b81)) (q (w 0x12b25f2c57d0b83 0x2fa62b08be78746 0x101e20884070b4d 0x2d425f5c6910ef1) (w 0x29fc0844bed942e 0x19a430b834e97df 0x2fce2dd866497e3 0x28b25fac135069d))) (q (q (w 0x18543334bf786b6 0x2fe61dd84ac8c2b 0x2fee31b82a90c39 0x8245fec13106a1) (w 0x13fc064847297ff 0x300e2f6864a9803 0x1f2a602c0cb1101 0xd42603c34f043e)) (q (w 0xec42564c098406 0x303622786109817 0x13fa607c3e709fd 0x11cc00580c907fe) (w 0x1a443d643ff9692 0x145c28983a09823 0x30561d984ac9827 0xde260bc2990c21)))))))) (q (q (q (q (q (q (q (w 0x172c3324c198636 0x113c1f38b189837 0xae258cc4fd09fe 0x307617682eb0592) (w 0x307e44e832d0ff5 0x30861d884d10959 0x308e26884cd0741 0x309626c84d70741)) (q (w 0x309e24684191319 0x19aa600cc0109f5 0xcbc5cc4c298b92 0x15ec32c86610c76) (w 0x12e425a87fb0b82 0x22a429a853708fe 0xcb433045c1913e 0x30b607d809a9857))) (q (q (w 0x15be256856f05d5 0x4bc27e4c2f8cc2 0x30ce57785f29863 0x30d631d83150cb5) (w 0x19aa61bc63b0cd1 0x31c15b4c398b8e 0x2aa61dc34d06a2 0x176c2a44c3d80fa)) (q (w 0x1f143d0860c8a93 0x310615582ec987f 0x1982621c7570a69 0x311e2c88c45863e) (w 0x13b2624c03b0215 0x16ec5dd474b8e96 0x30a2626c5a71897 0x11bc3114c4f8a06)))) (q (q (q (w 0x314e13b860298a3 0x13ea62ac5bb0ccd 0x2dc262bc41d082a 0x11a46118c570a2a) (w 0x316e20c83a098b3 0x199a62ec075014d 0x17143334c5f8b9a 0xe842e58b7098c3)) (q (w 0x1872631c4671492 0x1a3244bc61b112e 0xab41734c65816a 0x31a6093884098cf) (w 0x3002635c1e30b31 0x14f42b04c6d87e2 0x1b1c3754c6f8746 0x18e458d426384c6))) (q (q (w 0x6ac44c46eb872e 0x22741f5831b0d1e 0x17c42f583730b4e 0x114c22d87270a6a) (w 0x1894330860d05de 0x2c6c2bd857f0806 0xeb42b085670742 0x14f437584ad0746)) (q (w 0x175c45788ad1162 0x1e8457185dd0bc2 0x1f0c38887570eda 0x22a4455869b0f8a) (w 0x22cc4508861113e 0x218a0d5c8a7179e 0x1582431c091011a 0x1964340857b074e))))) (q (q (q (q (w 0x183430986250176 0xb0431643a78a7a 0x21e244ec60d0c26 0x22bc45683e9074e) (w 0x13b402985dd0bc2 0x1d3c3b687a109d6 0x27943e284b50966 0x218444f88a9168a)) (q (w 0xe9e45984571142 0xfa6177832d17a5 0x228a5e9c5c90ccd 0x229c5e781ab074e) (w 0xe9e57b83a08357 0x228257bc39b18d9 0x12045a24c718bc2 0x113c395860d0d9a))) (q (q (w 0xe8c01184a70752 0x227c45485610ac6 0x1f143d0876d1146 0x113c56e84a698e7) (w 0x169c31283e70c1a 0x31cc2bd85eb0cb2 0x175c45884350872 0x1d5c3d08ae30a6a)) (q (w 0x14f434d87c50f86 0x22ac45185dd115e 0x2b7645988a51142 0x2d12331c6630cb1) (w 0x15ec2b0849f893e 0x22cc3e2876d0a7a 0x12e41b98c1e98e7 0x1c4429a8b450be2)))) (q (q (q (w 0x1584177869b0eae 0x19843e2876d093e 0x14f42eb88b118e6 0x22b456e85dd115e) (w 0x6ac63888b31142 0x17da0d5cbcf114e 0x304c27f449f8eba 0x128c01083aa95bb)) (q (w 0x2f3e21284fa8757 0x1dba3d9c7b30a65 0x22cc456853d17ce 0x22845a285d70962) (w 0x8442d44c1f916a 0x71c0c485bf0bea 0x18a432785630e4a 0x15f421c84350c4e))) (q (q (w 0x227c45488b11712 0x1ec43c7853d10c2 0x2b8c3e2876d0d36 0x175c430c8ad0f86) (w 0x228460f8a8f0a5e 0x22bc45a869b0eae 0x1b34395452f9166 0x2e14638852e983f)) (q (w 0x147a0d5c1ab114e 0x97c348452f872e 0x68c2b14c7384b6 0x5a41bd4c758b0a) (w 0x31e618d837a98ef 0x31ee31784f30cd1 0x285a63ec0c709f9 0x31fe1bd837d04e6)))))) (q (q (q (q (q (w 0x186a640c46d0951 0x13ac4524c838c62 0x218c21883e718f6 0x310c3a7843d0faa) (w 0x22c4450869b13ca 0x186c30e80cb089e 0x2c6c2a383d707ba 0x18bc32c8b8518e2)) (q (w 0x6ac45388ab116a 0x2fc2621cbcd0962 0x210444d881f083a 0x10c41d683a118d2) (w 0x13ac431810f07ce 0x12a4227846d09da 0x2e34219843d0faa 0x2e142a386351156))) (q (q (w 0x2a3c4f2874f1162 0x31c445084b10c7e 0x18fc5478b35114a 0x229c5e684b11886) (w 0xe6c26d41ab8356 0x175c0d544eb872a 0x104c58b41ab9142 0x207e4e2864e8fab)) (q (w 0x184a14dc6ef0535 0x1c943d546ef8512 0x218e2378c309083 0x19aa44dc48508e9) (w 0x3245aa49c5882a 0x22742738c4c962f 0x2b8c456853d10c2 0x1c943d587c30f3e)))) (q (q (q (w 0x227c45488b10872 0x6ac45385070a0a 0x2d542ee88ae96ab 0x229c34d87570a6e) (w 0x17145dd4b559142 0x31c42eb8b54979b 0x2d5645088a51166 0x19643128baf0c19)) (q (w 0x1dbc2b088b50af6 0x1f0c3cf853d0962 0x1dbe45687c50eda 0x158c2be8bd11139) (w 0x1c7c3d583a90046 0xe8c1e288790e4a 0x227c45488b10ede 0x229c0d585050a0e))) (q (q (w 0x1e7c29e84b11146 0x22b43e2876d0f86 0x1dbe25884ac878b 0x190430684e7177d) (w 0x1c943bb87890396 0x1dbc1d18561079a 0x1e7c3b683c50bd2 0x14f43e187c515c6)) (q (w 0x2e1445785e1115a 0x227c45488a316aa 0x22cc28285071142 0x72e45381ab114a) (w 0xf1643c871f0755 0x30ca3b7c6250c21 0x17023bbc69b0f1e 0x22c434d87570f1e))))) (q (q (q (q (w 0x229c2ce8c4f179a 0x1e7c44e45c18356 0x1704457853d0f86 0x1c943d58c71115a) (w 0x14b425b8a8f096a 0x126422b8b550962 0x229428385050396 0x6ac453889f1152)) (q (w 0x2bbc2d341cb9166 0x113c27d85c187ce 0x2272452c53d0a06 0x18342418b559082) (w 0x101c4308439114a 0x1d5c571879f0a6e 0x22c429e869b0f86 0x22a42ee85d7115e))) (q (q (w 0x72c0d588a7113e 0x22cc63888ad1142 0x229620d83a090c3 0x15ec2f683e90cc1) (w 0x22742d3849b0ac2 0x1fec60087ab07ce 0x12d425c86eb0e4a 0x22ac4518a8f096e)) (q (w 0x22c4258889f1152 0xfa645688b30a7a 0x12a42278ac10c19 0x1e7c3b6840707d2) (w 0x1f0c3e2871115c6 0x175c457853d0d36 0x2184258847f0bba 0x22cc0e58c71115a)))) (q (q (q (w 0x6ac28188a71142 0x18bc5c488b48397 0x15f43bb43e98c4a 0x22b429685031162) (w 0x6aa3bbc1ab114e 0x1ddc45a41ab96c2 0x72e0e5862f07d2 0x6aa1f4c39b0ba1)) (q (w 0x22842f085d70396 0x193c2f883728357 0x28744cf87110a6e 0x72e4f287c50d36) (w 0x27b43aec75d0bf1 0x18bc3344777887a 0x218622b84a28ff7 0x129a454c9fd069d))) (q (q (w 0xb92455c469075a 0x18ec32e48ad8512 0x2a3e247865a915f 0x19aa5c2c63b0ccd) (w 0x18dc3344b89984e 0x2f3634c8346977f 0x6ac33d85d71161 0x11ca0d5c8a71142)) (q (w 0x89c33348a78196 0x2fc6123837897a3 0x127e21e849f13d9 0x17e2618c11d09d9) (w 0x293c3254c338af6 0x31361db84ac9887 0x313e34486d903f9 0x2342634c20506a1))))))) (q (q (q (q (q (q (w 0xb0c0c44c71860e 0x1bb263dc21b060a 0x48c34740bb8176 0x93c3444c85823e) (w 0x103c2e14c878492 0x2fde2848bf69913 0x322e1ab82ff06dd 0x3236124824f0311)) (q (w 0x231c007800d10cd 0x32461828690991f 0x323a649c13506a1 0x121430d4c8f8012) (w 0x325e1d08c95891e 0x2d5a64cc48508e1 0x32427d4c9b809e 0xaa41a64c9d89fe))) (q (q (w 0x137c1cb84e0993f 0x13864208bd489bf 0xdfa420c8c7191d 0xdea647c2790652) (w 0x9cc1be4ca18646 0x3296158834e9947 0x2792653c12d02b1 0x7845a74ca98cfe)) (q (w 0x329a5a7c0a9015a 0x15f44d040d181a2 0x3040af49a184aa 0x2344334cab82b6) (w 0x27f46284cad8122 0x18cc30e486790ce 0x31c1a64caf8552 0x14a40b14cb186a2)))) (q (q (q (w 0x175c42d4cb3822e 0x1dfc4cf8ab9196b 0x14f433585bb0b4e 0x2b7c27b83e70962) (w 0x308c42f82fd1576 0x1c541f889a71586 0x14945408a5f13e2 0x31c587887e996f)) (q (w 0x151c65b885d0c46 0x13e41fd8abb0aba 0x149452f89f10e2a 0x32e62f08856996f) (w 0x32de2928715196e 0x12b265dcb11158d 0x2a0452f83b71712 0x2af43064b898e2a))) (q (q (w 0x106c5c44abd8f4a 0x2af435880989713 0x1ae21e842300d6 0x32ea55ec2ed158d) (w 0x1e7411c8613034e 0x32ee3cd878f1482 0x17dc2dd8a4900d5 0x1f4421e82571976)) (q (w 0x10c4585807d0122 0x2a0433883951712 0x217422783b710a2 0x179456a85d710b6) (w 0x2c3c23485dd14fa 0x178453a8a5f13e2 0x32ec55b406b8e2a 0x1f404887d104ae))))) (q (q (q (q (w 0x26942be84311616 0x1ac61189a710be 0x216c53a8ad514fa 0x175c2f085e50bba) (w 0xedc25688511502 0x11a442e8461089e 0x297c4f88715161e 0x12bc5848bce80d7)) (q (w 0x2a041d084610e2a 0x110422289f114be 0x2a045644b098e2a 0xeb42574b8993e2) (w 0x1c5452f8b89179f 0x19a43d08ba89713 0x16ec0f985a90efe 0x4e421188451977))) (q (q (w 0x28ac65ec44f09ea 0x2b5456f8a7d00e2 0xeb42f285dd0742 0x29d4540808d0862) (w 0x118458487150bc2 0x27c45c4846910ba 0x2442184cbf94be 0x11ac5c44cc1876e)) (q (w 0x21fa5c4ca5f13e2 0x297c6608b89197e 0x13f25c4cb090e2a 0x175c38a4cbf9492) (w 0x33160ce82389987 0x2f3e52f8bcf0e29 0x2c66571879f1631 0x15f41f28c2310bd)))) (q (q (q (w 0x67454a4cc78af6 0x2c643b58cc70ac6 0xd42f08a7514fa 0x13cc43f885d0122) (w 0x2f3c23584f908d2 0x2c2452f8a81075a 0x1c544f883fb07e2 0x216c5c48abb15be)) (q (w 0x12bc52f40359986 0x1ec44e58ab89613 0x29f42be85610ed2 0x12c42ae85470c6a) (w 0x27c452f84610952 0x1da41da88568ed3 0x133465b885f158e 0xedc43f80c70952))) (q (q (w 0x118427e8b090746 0x2a0401a83a11492 0xfc455d885114be 0x1c544f88b8907f6) (w 0x158a01accc310b6 0x1dfe3bf8ab98eda 0x197a5c4c5bb0b51 0x29046624bcf8c4a)) (q (w 0x33262ee8714998b 0x289a665c2cd056d 0x16f42df82c103aa 0x184c04d8539156e) (w 0x28743c785a90c1a 0x1b7c571879f0d5e 0x19c44fa86e10dca 0x10f44298849107a)))))) (q (q (q (q (q (w 0x27d642281f304ae 0xb04513c6c90e65 0x6842de85bf07da 0x16a42d6860d0c26) (w 0x29043bd879d046a 0x10c23bdc79b0f1e 0x27d403e8ccd9406 0x308c25649f58782)) (q (w 0x33462be885f199f 0x1e740f482870c25 0x334455b878f0ef6 0x95c42e8853107a) (w 0x16ec3bd85f6850f 0x145414389f48ef7 0x139428184f51492 0xa1e234885d089e))) (q (q (w 0x21140f9877b0cd5 0x11414384ff0272 0x214c41e84e50ce2 0x10f4234885d089e) (w 0x1ac43f428784ae 0x179442d8ad5050e 0x214438a8a810bae 0x11ac56f80350fa2)) (q (w 0x297c4f8846914fa 0x106c335406b9992 0x13fc02c8cbd050f 0x11a453e885d15be) (w 0x11ac1db887f1992 0x1ac1d683a11492 0x27c452f84610e2a 0x179456a406b9502)))) (q (q (q (w 0x1ae38a806b0837 0x17da3bdc5e50e29 0x10f412b89f595de 0x2c643c88cb50ce2) (w 0x13e4279877b15aa 0x11a442e8a7d00d6 0x1f44428871514be 0x332456f89f1006a)) (q (w 0x13f465b84a880d7 0x1dee4f88a5f09f6 0xe84063876910bd 0xedc1d6887f074e) (w 0xfc45848ac70746 0x29b427d84fd0ef6 0x214438a8a5f1502 0x216c0358cc913e2))) (q (q (w 0x331c579875a8ed3 0x12c461383e10a72 0x292428a83ad094e 0x216c21e87690a06) (w 0x297c54086711986 0x1f4442889f10e2a 0x1c5420d806b006a 0x13f201ac7151972)) (q (w 0x10ac564406b891a 0x297c54084af075a 0x21fa20dc71513e2 0x2a94306442b811a) (w 0x113c4ab8ac1135e 0x12c401a852512aa 0x106c23485dd14fa 0x178453a8a5f13e2))))) (q (q (q (q (w 0x36c34345398e2a 0x16a40fa83ed0e66 0x21f448584e50b4e 0x179456a80350a4a) (w 0x11a42ee8a7d15be 0x29d452f89f10836 0x1e8c3c087150bc2 0x19a4312860d15de)) (q (w 0x177453e8955089e 0x29d44f8841b08d2 0x100c00987150bc2 0xd42928a811846) (w 0x297c29c84d51586 0x6740d38abc8a73 0x179456a85e114ea 0xa1c1d047698e2a))) (q (q (w 0x21fc02f843107b6 0x11ac38a8a810a72 0x13e452f84a508c2 0x8da143c9f10836) (w 0x2aec27f45399482 0x1b9c11c477b93e2 0x1e462f087148dcf 0x27c438a842d09fd)) (q (w 0x6743bf442d850e 0x264c577802f0b4e 0xe84611887f07c2 0x13fc1f383f107f6) (w 0x1e4453a8a7d085a 0x2a04143877b15be 0x11ac01a85250e2a 0x12944f8846108d2)))) (q (q (q (w 0x254a143c41b14be 0xd429282871986 0x297c5818714850f 0x108c65d88dc885b) (w 0xedc43f80590272 0x2554235844f095a 0x29f421683a115aa 0x29d42ee8adf08d2)) (q (w 0x1c542f284ff0bc2 0x297c20d8461050e 0xd42928a8113e2 0x10b421484ac885b) (w 0x10b61438a5f0e2a 0x10b41f88b030741 0x118438a8a81050e 0xa1e52f89f10836))) (q (q (w 0x10b60f9835111b9 0x149438a85e515aa 0x106c14384f5006a 0x264a252c1e913e2) (w 0x106c27a8a2b199e 0x2a044f88a49075a 0x254c52f8715050e 0x2ac23bdc0350a4a)) (q (w 0x184c0f481f30512 0x29043cf823b0eff 0x113c2b187710ed6 0x2b7c14384f512aa) (w 0xd42928cc914fa 0x297c4f8841b08d2 0xa243b4477194ea 0x113c3b5879f0c26))))))))) (q (q (q (q (q (q (q (q (w 0x11a46648a7d12aa 0x29d452f89f10836 0x10b23b4c0350a4a 0x332456f84f503d2) (w 0x149414389f10836 0x244215442d806a 0x27c420d846b0e2a 0x3340a4442b94be)) (q (w 0x1a4435d80530092 0x16fc37083ed0d9a 0x277411b86830812 0x1c8c216842b1306) (w 0x15841d4872b0e5a 0x1dc40d081a90ed2 0x1f44a98ad50ef6 0x20bc21885d70bca))) (q (q (w 0x292428c83c1075a 0x242c27285231502 0x2b7c281887d1296 0xd42928cc914fa) (w 0x1c542f08a7508d2 0x27c420d828709e6 0x129411b404994be 0x189430687a51482)) (q (w 0x19c42fc89930cb2 0x309c2198955089e 0x110c4a9898307ba 0x11143f28ad50102) (w 0x11a42ee8a7d15be 0x10641d085e114ea 0x106c23082870092 0xd42928a8113e2)))) (q (q (q (w 0x8da066c71514be 0x1e3c520879d0efe 0x2b7c53e80cd0f36 0x2042f085dd14ea) (w 0x25542278ad51306 0x110c4a984f508d2 0x10641d084450fca 0x297c20d8461050e)) (q (w 0x1c540248a8113e2 0x1c542f280350a4a 0x12603583a0806b 0x12bc25483d5197d) (w 0x336556837080d7 0x316a0a4c89b0959 0xa1e28084ff090e 0x188c30d82cd0565))) (q (q (w 0x12a41ea83bc8837 0x10b6235842b895e 0x188a252c4690c45 0x13ce234861b059a) (w 0x188a291c2131539 0x19c623484f30566 0xbaa024cb410091 0x7cc11a46838376)) (q (w 0x1c0638083468d77 0x12b238ac1f312a1 0x1c8e1db8b0f090a 0x20ba38ac71511b9) (w 0xae417347698a32 0x30740e0819103b2 0x1dc64d789568ed7 0x1dee0d481a11539))))) (q (q (q (q (w 0x19a4333841d0a3d 0x1e4612b87d88eff 0x25aa3cec2950c21 0x1b6434447a39512) (w 0xe0c60f83a88db3 0x21fe3cf86108f4b 0xb7a4eeca410469 0x9545c949f1852a)) (q (w 0xe242a68a9c94bf 0x29f613a837894eb 0x2a061ef83d70959 0x1a2552cacf0571) (w 0x2f9a034c2230452 0xec40244aad8962 0x12a2024c4af0952 0x146427f4ab189c6))) (q (q (w 0x11cc24384fe956f 0x2bbc2d5475f8ebe 0x199c11385d09577 0x6744564abd86f2) (w 0x290434c82350686 0x2b0e2438472915b 0x32fa563c1a7129d 0x2b561cb8511174e)) (q (w 0xefa56fc19d1621 0x1b540d74af387ae 0xf541df4b098d0a 0x2c6629e89469623) (w 0x1e625a0c53d0c1d 0x171c33347998c5e 0x16c456986689727 0x225c32d8a0b0cce)))) (q (q (q (w 0x2e4c1d08c2307be 0x18bc30e861b0196 0x15645bf4ad3992a 0x2f4c3dd4ad395a6) (w 0x2cec32c82c90aae 0x186c0658ad30cba 0x1f7a569c62f0c3a 0x230a5c9c84b0102)) (q (w 0x4544144ac7958e 0x20da5d3c8d71096 0x2f9e473885b022a 0x17d460fc25511dd) (w 0x2bc657886ce996b 0x7e60fc868d0db9 0x259c00680090ec5 0x9ac13387ba996f))) (q (q (w 0x34004886a9977 0x21540064cbd91c2 0x331e42a80089987 0x330e6638cc30e81) (w 0x11d265ec00f1979 0x330a663c4f5090e 0x18f2661c855001e 0x19ac664c6670926)) (q (w 0x34007886e999f 0x1932668c8f90012 0xee401747b38f66 0x334e064861e8773) (w 0x33262e48cc91851 0x18f266ac48708e1 0x17642e8477d8efa 0x19a4333820d083a)))))) (q (q (q (q (q (w 0x17641064cd7941a 0x124c33582230ba2 0xd3266cccd70736 0x10f44924cdb8592) (w 0x337e2a5861c99bb 0x33864a484c71011 0x26a2671ca810b35 0x142441149a9887a)) (q (w 0x173c3334ce591ba 0x33a63b3819a99cf 0xbb2675c46d0855 0xcac0044ced8372) (w 0x11d45584cef864a 0xd42558c3950736 0x17fc3334cf18402 0x33d6030835099e7))) (q (q (w 0x33de2e985d50a8d 0xd4267cc53d1191 0x10742e84cfb843e 0x19a4333820719fb) (w 0x334e6698ca499ff 0x33f63338cfd0cd1 0x13d466a4d0185a2 0x341604782449a07)) (q (w 0x2dea62dc49318b5 0x341e32d865d07be 0x5e1e780170061 0x1c44684c0350d35) (w 0x17d2686c3731a17 0x344612a8d0f8afa 0xaf615e80b717bd 0x19aa5efc71f0d11)))) (q (q (q (w 0x212a62dc66718b6 0x19409d44438886 0x21542218c5a9a27 0x17542cd44438b9a) (w 0x19fc5a2459b8c06 0x212a68bc0351a2b 0xcac1bc4d198bae 0x347622583a09a37)) (q (w 0x13f268fc2471335 0x308c64c4d21826a 0x34960f985a89a47 0x217a693c7ad0c55) (w 0x34a625884b70cc2 0x1662695cbc70cdd 0x2d2a696c5d70bc2 0x19ca697c67f05ee))) (q (q (w 0x19824e1c53d1386 0x12ec4054d318636 0x12e44ab44bb896e 0x201a699c4bb1032) (w 0x1fd269ac92d098e 0xc5c1bf4d37898e 0x32c15c4d3984d6 0x24ea69dc2cd0c2e)) (q (w 0xb92699cd331a6a 0x12e44aa4d3d859a 0x99c1bc4d3f902e 0x350e2e8866e9a83) (w 0x426a2c4b71205 0x257c677800d001e 0x1982677c32b064a 0xd3a6a3c4a707ae))))) (q (q (q (q (w 0x137432c4d49854e 0xe642ad839f0aae 0x3536196837a9a97 0x19a24fac50313e9) (w 0x34c0864d4f891e 0x1c9c041868e9aa3 0x30941938d509aa7 0x331e0648cc69aab)) (q (w 0x32825bdc55716f5 0x5ac6474ca182ce 0x12ee25d8d34991f 0x353200bc1c9002d) (w 0x14a45be41c982ce 0x1eee00787ba96fb 0x27ba24bc4cf092d 0x149465449ef8a52))) (q (q (w 0x29d60bd8a749953 0x344269ac1951991 0x19fc1b74d118cea 0x351e2688d469a9b) (w 0x1baa57ac38715e9 0x5dc0fc46eb873e 0x2b561cf8ad483f3 0x34aa683ca891a0d)) (q (w 0x19d44e34d2b832e 0x35560cc8d54938f 0x32d224fc67b093d 0x5d43bd4cb58cf6) (w 0x1f1e2a787c68ef7 0x125a5acc67b16b1 0x149c43044978a36 0x21862688b028a4f)))) (q (q (q (w 0x30e2669c2b119a5 0x14845fb4d578a2a 0x297e33e8a5e97ef 0x2f924d0c67d1341) (w 0xd6c3df4be58cea 0x356e11185d09ab3 0x357634386a90111 0x10026afca9106f1)) (q (w 0x32f26b0c06509ee 0x6e460e48e191c2 0x358e137837c997b 0x158a6b2c21b137d) (w 0x28742994d678a7a 0x35ae18883789ad3 0x7026b6c7670a81 0x12b26b7c2b9000e))) (q (q (w 0x18bc32d43bd877a 0x35ce3178d069ae3 0x35d617581bb1a0d 0xc2a6bbc6070ac1) (w 0x162a185c6c70df6 0x89c5dd458b97d6 0x25c42be897e8df7 0x3400787ae9af3)) (q (w 0x12a26bdc96b0012 0xf8c02144898912 0x35fe0a5816c9afb 0x299c3e5c7cb069d) (w 0x9ec5754d81832a 0x36163128c5e9b07 0x18326c3c5cd0cd5 0x1df462f4d8988ae))))))) (q (q (q (q (q (q (w 0xb841a6477d8b9a 0x275404d4d8b848a 0x34007818293ab 0x1eea2aac5550012) (w 0x3c0be4d8d8542 0x299c11e83789b1f 0x299e365870a847b 0x3646195826b06f1)) (q (w 0x32c41a880650279 0x36562be864a9b27 0x1a3a6cbc4690c35 0x4d427f4d9981be) (w 0x367613c8cc29b37 0x36322a4c5490b71 0xb9a6cfc27304f2 0x368e0da8da19b1a))) (q (q (w 0x16a26d2cc730e4d 0x6546804da798aa 0x1ee466386689a03 0x12bc1ea8b069b53) (w 0x277c69a4b078952 0x13d42384dab8406 0x333c1f4863c9b5b 0x315c2e843e999fa)) (q (w 0x13de27b8d929b5f 0x19826c9c02905d5 0x10c21eec3dd07b6 0xaac1a64db1875e) (w 0xfa41138cce9b67 0x1f426dbc3791b6b 0xf9c2804db984ae 0xbac0db8d8c9b77)))) (q (q (q (w 0xa841f44dbd85ce 0x37060eb83789b7f 0x370e18a831f0aa9 0x88c2f185b10419) (w 0x18c0338b049b8b 0x3400787f89b8f 0x37264078009101e 0x3c00680090021)) (q (w 0x7fc6584dcb92be 0x3c004817e9b9b 0x3400488749b9f 0x22f26e8c91f001e) (w 0x20b26e9c921034e 0x58c4f78dd5822a 0x196c31d8dd09baf 0xde413a86010bae))) (q (q (w 0x49c6ea460196ce 0x349457282de9bab 0x17645cc4ae5834e 0xcac19285cd1733) (w 0x14f45724dd98c02 0xd344704ae5852a 0x37642ea875515ca 0x372c530876302fe)) (q (w 0x343dd800f0012 0x17142e688410aaa 0xc9417785590b76 0x3766300832b0636) (w 0x1634204847d1755 0x184c30783c7039e 0x8d42b185670b5a 0x28bc29e81f315ca))))) (q (q (q (q (w 0x1e7c37b87811382 0x69c14a82df0de6 0x1bcc2e98cee8de7 0x298465b834d11c2) (w 0x5fc39a870f0eaa 0xbbc31f85e90302 0xcac2aa831b1082 0x22379c601064a)) (q (w 0xcac19286f31466 0x32379cdd90c02 0xcac6ec86f31466 0x3a379c601064a) (w 0xc946ec86f31466 0x2e642ea86010656 0x1bce300832b064a 0xd437bc5d90355))) (q (q (w 0x201c07088be8e1f 0x3c407187fc9083 0x110c50188419082 0xc6c28f8169089a) (w 0x175c5358639065a 0x199c32986030832 0x376437982750c02 0x5b42258a488887)) (q (w 0x180c5358197065a 0x376430086670ca6 0x110c28c86f304ea 0x22dc0f988ca8887) (w 0x3764221866a889b 0x1bce33b8b8c8887 0x3400780091449 0x56402c8078944b)))) (q (q (q (w 0x19dc4dc407982be 0x474093881a9467 0x8dc4f389ee823b 0x28964a68a2493cf) (w 0x3400780090ea9 0x3c65b4ae592b6 0x16ec1f385aa9733 0x279e04089e69757)) (q (w 0x25ca4eec9dd0d9d 0x279a65bc8d1034e 0x11a403549e783e6 0x8d4026852280d7) (w 0x26142fa4cef8472 0x95455f8d109bb3 0x158c3128b24957f 0x1a4c3b6864b13fe))) (q (q (w 0x80c4ef4b25933e 0x377612a83709bb7 0x154c0e382c50311 0x377e01a89e4858b) (w 0x19a23cec4570f39 0x3786495882b0a32 0x155e2ad85570cb1 0x261e57e898711fd)) (q (w 0xa0257ec1df0501 0x378e05680a903c2 0x277a5a5c2f91695 0xcbc6e84de58402) (w 0xab430f4de7864e 0x2c4e0ca8b129bd3 0x49c6f5c08102c5 0x37be040884c9bdb)))))) (q (q (q (q (q (w 0x1eb26f8c3071a99 0x1340fe4df398e6 0xbaa6fac2350472 0x9544514df7837a) (w 0x37ee3b2819a9bf3 0x8d411b801b035d 0x6b600f81ac9bfb 0x17d421a82151309)) (q (w 0xd5c6484dff8bf2 0x9541b889e106b2 0xbec17986909923 0x380e0968a189c03) (w 0x37f2702c06f02a9 0x26ba703c6890da6 0x1b4c5a28dfd0906 0x1c9c3448a41097a))) (q (q (w 0x7cc64883590d9e 0x2784182830106e2 0x37f6093845c9923 0x382629a810f1365) (w 0x1a02705c7810b51 0x4544154e0d8246 0x2f365e686ce9c1f 0x1a2a292c5251749)) (q (w 0xb6451e4e1180ea 0x188c44984709c27 0x24ec6998a329c2b 0x1a0270bc92d006a) (w 0x2bd42764e1981da 0x369621a8da49c37 0x26d26acc67f1ab1 0x73c3254e1d9a66)))) (q (q (q (w 0x38862848c309c3f 0x1a22711c47d0c59 0xd43e146d38da6 0x389e1a28a231c4b) (w 0x1b3a606c6251819 0x342c1b74e29806a 0x38ae1238d0c9a17 0x2d9270ec0351c39)) (q (w 0xa5451e4e2d8256 0x38c62f289169c5f 0x3862719c6751b29 0x384c643811f0246) (w 0x1492709c5250f7e 0x1502709ce1305e2 0x8411d856703e6 0x1c6c35980f50032))) (q (q (w 0x27c41458293190e 0x163271ac1a705be 0x38de2b18567078e 0x38e614980b51479) (w 0x38ee17d819f05bd 0x383271ec1610475 0x39c70c4e0d823e 0x6940cf8b209c33)) (q (w 0xdea71fc1eb03e2 0x7cc5784e41864a 0x1a3c6b68c7495e3 0x14fa6b6c2931642) (w 0x384a721c6890e36 0x38d41b64e138cfe 0x290437c876d1be2 0x19fc36787c50e32))))) (q (q (q (q (w 0x241c49d8a451c26 0x24b401a8877125e 0x2bc2709c8bf11e2 0x2b4c53089350512) (w 0x15ec2b1853b1c8b 0x1db40d3862f0cb6 0x24da723c8bf0f8a 0x8e412a8e498ba6)) (q (w 0x7ac0c4868d0032 0x2bc41a1893503e2 0xbc47238939052a 0x29046a682ef05ea) (w 0x1b3c71c8a230e32 0x21dc49789070f86 0x69c496867f006a 0x228c46c8e13117e))) (q (q (w 0x21326a6c8f11c62 0x384e496867f0a4a 0x384a725c22d06d9 0x24da726c8f1148a) (w 0x8d412a8e4f8baa 0x151449a81f31ca3 0x24cc3678a411c8a 0x394e2ed89349c8b)) (q (w 0x384c16b8e5595e2 0x19fc4998e45117e 0x38c44518035125a 0x388c3094e1391b2) (w 0x1eb429f8e238c1e 0x1a24348871b1c8b 0x396617a82f11caf 0x7ac72c8e4b05bd)))) (q (q (q (w 0x1e7c38c86f90686 0x2bc43e186cf1446 0x24bc7098939052a 0x228c45f88d910ee) (w 0x24b433f80351c62 0x15145694e138c7e 0x35347098e4c9c97 0x120c3154d4d91e2)) (q (w 0x38d426387071a2a 0x2c8434880830f5a 0x8ec11a8019049e 0x1db44ff89f10676) (w 0x1f1452086f9133e 0xd6433f81a70d9e 0xcec7284d1586ae 0x9544f94e1393fe))) (q (q (w 0x16a4204804f0b86 0x2c842ed89350b5a 0x1a443c589070676 0xd5c43b8359125e) (w 0x2d940298c649c6b 0x176c49a81f30b5a 0x1a2438d819b1c6a 0x384c0d2819f0312)) (q (w 0x1b3c5718a410df2 0xd6433f86050f86 0x291468a893306ae 0x24b44788d4d1276) (w 0x22fc71888a3006a 0x241c497887711b2 0x1a340f88e2c98cb 0x184c31380b908ba)))))))) (q (q (q (q (q (q (q (w 0x1cc43e1879f0c1e 0x297c64485aa9c27 0x1a3407c80531c2e 0x2d9470680b501ea) (w 0x1e2c709853f03e6 0x1a2434886b90e36 0x27c471d81a50312 0x1b3c57187190df2)) (q (w 0x319449c82950f86 0x21dc49789071a2a 0xd471888a3117e 0xd5c1ac892d0cfe) (w 0x24ec47888d91a9a 0x34bc4034c65948a 0x24dc32c8255184a 0x151c2b185c50af6))) (q (q (w 0x147428c88970a76 0x18bc5bf87fb0a36 0x157449680351262 0x120c37a45c5834e) (w 0x18943168de10902 0x6434680b90c22 0x8e43d681f1067e 0xdac0c48691046a)) (q (w 0x24e414a89f105ea 0x290437c876d0b8a 0x1f0c36787c50f3e 0x21dc4978907034e) (w 0xd64496867f006a 0x18fc1ad882b06ae 0x34946b487828b8b 0x14ec2a284b1126a)))) (q (q (q (w 0x14642c788970cb2 0x16ec281851b178e 0x24c43178b7f0ff6 0x24cc496867f006a) (w 0xdac35d8e588a8b 0x1aee14a835905be 0x24ac2d5851915dd 0x37823c1c12b00a6)) (q (w 0x1a3409480bd0ede 0x14fc0f98b650f06 0x1a4438d87ad1c46 0x6940cf81890d12) (w 0x1e7c52086f90d76 0xa543e186cf15c6 0x241c2e285451272 0x19fc01a8877125e))) (q (q (w 0x20ac1ab8359125a 0x3534632863f06b6 0x228c45f88d911e2 0x58442640bd9c62) (w 0x20ac08a884c8a8b 0x1aee2a2823a8b8b 0x31960d3876f868e 0x159468ac57d1c91)) (q (w 0x34542b14d4d8042 0x35346b64d158a82 0x24d463281f103d6 0x69c43b892f120e) (w 0x1dbe0f9876e98cb 0x7ac1798d4d1539 0xd0c71d82df03e2 0x69c43b892f120e))))) (q (q (q (q (w 0x353414a8c649a9b 0x1be43b6876f126a 0x1f1471c8a231482 0x31960d387c30d9e) (w 0x288c520876f1ca5 0x319449986cf0f86 0x2fc411c476f8cee 0x35a617785451a9b)) (q (w 0x66c69285bf1c9d 0x1e0c3468b210eca 0x176c1a389350b8a 0x24bc48382931c7e) (w 0x694499860510ee 0x24cc3b78e55033e 0x1f0c5718a2318ca 0x35a44f845c58cee))) (q (q (w 0x14fc314860e8edf 0x21326b4c7650312 0x6946b4868d023e 0x38ec0f881eb0ede) (w 0xa545708af10686 0x290437c85c51272 0x1f0c3678a230f3e 0x21dc497890718ca)) (q (w 0x38c445188bf11b2 0x24ec33b80bd006a 0x20c42645c5925a 0x319400c8b2098cb) (w 0x35b643b892f120e 0x2dfc53085c90a8d 0xcac16f868b0512 0x157472382ef064a)))) (q (q (q (w 0x22fc36786f9034e 0x24e43b78ae09bc3 0x288c52086f91bc2 0x22fc0d387c30d9e) (w 0x1dbe22189370cf6 0x14ec69285bb16fd 0xe6c44783a69bc3 0x29243344e17872e)) (q (w 0x225c5058d710b1e 0x378430d8e170196 0xa241a187030f02 0x24d40f9862f1262) (w 0x38c445188d91c96 0x378457187c29c5b 0x392c49a8e2d14c2 0x24cc22189370cf6))) (q (q (w 0xd449680bd0ede 0x171446c8e311146 0x24e414a8e549c5b 0x23643b789331c5a) (w 0x38c44518035117e 0x171422189370cf6 0x1a322e2c92d017a 0x8d23b7c0850106)) (q (w 0x18aa716c21703d6 0x192c32787ab097a 0x35b463281cf0d1a 0x8d41238b9d0032) (w 0xa2c149833b0476 0x19dc3028877120e 0x38b44cf892d1276 0x167468a4c65834e)))))) (q (q (q (q (q (w 0x1aec5b24d158c0a 0x345449a81f30d77 0x319416f8e010ece 0x290437c876d1c5a) (w 0x24ec33b86cf0f8a 0x24b401a8877125e 0xcac3454c65834e 0x158c2bd8d71064a)) (q (w 0x345656985c90a76 0x6546b6c0cb0565 0x38062e88a610c36 0x1f143b68d150a8e) (w 0x1fec49b841d0cf6 0x3194221862f16fe 0x2f4496803511b2 0x22fc0d3855d0b8a))) (q (q (w 0x1aea632ce311146 0x213235dc6cf1482 0x1a2435d81f11c32 0x27c468ace3b05e6) (w 0x1b3c52086f91c5a 0x24bc483893b0cee 0xea271ac29510ee 0x37fc21c87850e3e)) (q (w 0x38e633d85650bf2 0x33bc37e80dd061d 0x6471c85810d96 0x2fc416181a70472) (w 0x27c417786bb03e6 0x1be43b6878f1c5a 0x1b3c3e2869b1482 0x18fc22189370cf6)))) (q (q (q (w 0x319449c82951c6a 0x21dc4978907034e 0x38c445188bf11b2 0x2f41b4892d006a) (w 0x189470f40dd8b8a 0x16ec02786671642 0x3d2187cd250b5a 0x189435c876f0e0e)) (q (w 0x14ec0cd861d0eca 0x642ed8935061e 0x8ec11a8247173a 0x241c14482930676) (w 0x1f0c5718877125e 0x290471687c5133e 0x24e449d86770d9e 0x171406e89331c6a))) (q (q (w 0x228c01a892d017a 0xc3e46c88bf1c62 0x38b41878d1505bd 0x22fc43b892f120e) (w 0x29042e28e311146 0x24ec33b86cf0df2 0xc3e46c8035125a 0x16ac692804f1535)) (q (w 0x14ee10b821b13e6 0x170c4f986251805 0x16ec204804f0cce 0x1e2c0cd8d250b5a) (w 0x2c8434486910e36 0xb5c2ed89350a76 0x241c14582930676 0x6944998877125e))))) (q (q (q (q (w 0x170a0cdc605033e 0x18943c5864b0bda 0x102402986670d1e 0xa4e69285ad0b76) (w 0x46e08d87831055 0x14ec3478ce90525 0x241c2a280b513e6 0x20aa149c11b10ee)) (q (w 0xd9a29dc35f16a2 0x1b2c340870b0232 0xbcc403853b0d12 0xa4c08cc2ef05fa) (w 0x2d942ed89350236 0xda443b892f120e 0x29043e18ae31266 0x18143e2899f0d9e))) (q (q (w 0xa4c0f98e528527 0x1f0c57189330336 0x1f144cf86cf1482 0x1c1a0cdc19f034a) (w 0x1d9c07a8691058e 0x384c346853f0246 0x8dc10b8d690d72 0x24bc4838545016a)) (q (w 0x29043e1879f10ee 0x2d943e2899f0d9e 0xa4e2ce8677052a 0x1c1c25e8dfd01e9) (w 0x1a2416389b50c22 0x1a0410b87430d6e 0x2d44f9868f0006 0x21dc49789070a8a)))) (q (q (q (w 0x1b3c52087c30f3e 0xa5433b87c5133e 0xa4c49a811b0232 0x21dc497890716ca) (w 0x19dc3e18ae306d2 0x1a4207ac939052a 0x14fc30887670c52 0x1e7c6b48e130172)) (q (w 0x7ac6b4868d0f86 0xa5407a81f303e2 0x6940cf819b1272 0x19dc3e1879f061e) (w 0x21dc49789071276 0x38c445188bf11b2 0x171405e892d006a 0x378449a40f581ba))) (q (q (w 0xa5449c8e4b14c2 0x380208cc8bf0512 0x1fec49a841d1bc2 0x2364725862f16fe) (w 0x2f42218e311146 0x46e06e893301ea 0x21a0cdc7671c89 0x10f43c280191c32)) (q (w 0x74c11c85f91bfe 0x66c3568691039a 0xb0c35d81f303e2 0x24bc4838e2d05be) (w 0x29043e1879f10ee 0x1a6c3c786cf0df2 0x5ac1bb419b8cf6 0x1f844268841065a))))))) (q (q (q (q (q (q (w 0x151411b824704ae 0x2904221893716ca 0x1f0c57181190d9e 0x2e434742939266) (w 0x183c308853f0ece 0x7c40f58e57058e 0x6940cf829303e6 0x46408d89390336)) (q (w 0x241c3e18ae30f3e 0x22fc46c8877125e 0x18fc49985c5006a 0x19ec71888a301ba) (w 0x2f407a8443126e 0x210442640bd925a 0x1a442408d2681bb 0x1b343a484ca81eb))) (q (q (w 0x46e2248d1c8233 0x1a2a0cdc1f30685 0x184a13ec27d04ee 0x1a6c4fc42938a7a) (w 0xd0e2e48b7e861f 0x295c6b883df18d5 0x1fec1ef8bc68893 0x19aa265ca571ae2)) (q (w 0xf7c32e453b971e 0x151661a863b0b32 0x17160ca863b19f9 0x18aa356c88713c1) (w 0x18ae325864f0902 0x170a35ccdef0fc1 0x111c48b46bb9796 0x10d421c8c908d9b)))) (q (q (q (w 0x10242e146fd93f2 0x1c2e06981588e0f 0x1bf238dc2550f7d 0x19fc34d87110f62) (w 0xf9c21846fd84aa 0xa643d68e228e93 0x13c3bd86910ecb 0x16b44f98235038e)) (q (w 0x2b8c3cf8a2f06e6 0x1a6c3e186730e22 0x24bc48389390a7a 0x225a3c1c1f310ee) (w 0x18bc70b87fb0a32 0xd6c1ab882b0f06 0x24cc2a387bf06b2 0x24dc12a863f1262))) (q (q (w 0x1e5c2fc4783926a 0x2b8c2d64a9b8afa 0x245a5c7c53d0f86 0x38c44514bcb8bba) (w 0x300e2eb891697e3 0x241c37e8c65926e 0x2f416a8877125e 0x236449d892d006a)) (q (w 0x1bf65e5893517e2 0x1a44635c7791c6d 0x236460187829923 0x300e2f089168f07) (w 0x1bf471888a30f06 0x24b433f80351796 0x1dbc64646fd91e2 0x2f2e1578c508f07))))) (q (q (q (q (w 0xbaa628c1b105d5 0x345611d8ce9833a 0x1c060f9870113e5 0xc4418b8ca30d15) (w 0x1bf41bd80bd0dfa 0x349e01281089a3b 0x2ff26f0c2531565 0x12dc4944bfd840a)) (q (w 0x37f63468c8c9bdf 0x37fe17a825d06e5 0x422533ca6706c9 0x165c3304e018076) (w 0xf8c0204e138742 0x337666e87de87c7 0xd3a67dccfb06f1 0x12e44004e178296))) (q (q (w 0x12341ef84dc9c3f 0xe82716c65d0cb6 0x31c43fe4e3580ee 0x2c044004c719556) (w 0x3943fa4aab9556 0x373a580c4991082 0xc9c32e4dcf801a 0x18bc3bf4e398c76)) (q (w 0x39165c5866a9c7f 0x391e3a7849d09d9 0x39265e38bc10741 0x354a51fc1a7147d) (w 0x116c23c8405010a 0x274c27684ef1966 0x1b3c5a2874d0792 0x45c28487c3171a)))) (q (q (q (w 0x39361778a929aa7 0x354a727cac10c21 0x20d44ae890f1112 0x391c4f24e5192ee) (w 0x10d438e4e47968a 0x395652487fa9ca7 0x2e623e5c7cb0699 0xbe45d24b9992ce)) (q (w 0x396e0be82e49cb3 0x306060849501b1 0x4f272ec49514fd 0x45c4a24e5f80be) (w 0x24fc3a84e61906e 0x143428587269cc7 0x399e1b086909ccb 0x39664218e5910bd))) (q (q (w 0xbaa693cd270381 0x6543be4cc5998a 0x39a60938e468efb 0x1b3a735c67f1235) (w 0x7cc5b24cc5998a 0x39be5d386c29cdb 0xbaa361c1150d85 0x2e9c0b14e71836e)) (q (w 0x154c2a786489ce7 0x33143888e4c9ceb 0x1a7c3514cc58d36 0x1a8e17782ea8d3f) (w 0xcfc11b4e4d833a 0x8e472683729cef 0xdc411783469cf3 0x13b273dc7170e0a)))))) (q (q (q (q (q (w 0x3c44604e7d8a5a 0x4847294e7f9256 0x12cc25a8e47171a 0x110403b80a89ca7) (w 0x10142774e81984a 0x141c3e18b8d0e9a 0x24ac6a9882a9d07 0x24e4483892f10ee)) (q (w 0x2440de83b89d0b 0x4c470143b98066 0x3a1e03a80a89c07 0x4f2744c07502b5) (w 0xd3a745c005000e 0x33c6534e8d9b1a 0x3a3e16687ba994f 0x19aa748c127116d))) (q (q (w 0x1dc0ab4e938ba2 0x3a5e06a81569d2b 0x21d24f3c25313cd 0x396a74cc133025e) (w 0x76c1754e5b8302 0x3a7628a8bc09d37 0x26fa74fc22f1799 0x3a3c3344ea18a0e)) (q (w 0x33160408cc49d1f 0x37f2751caaf12f1 0x3a9612a89611222 0x3a9e53382bf13fd) (w 0x299a624c31d1891 0x1ad407b4ea9858e 0x1b8e371823a8d6b 0xc4e18982a505cd)))) (q (q (q (w 0x3aae33c82551695 0x1dba662c2531989 0x1bc0544ead81d2 0x1c6e33e871a9d5f) (w 0x1972758c03b0205 0x1a32193c3270c66 0x309c0ab4633809a 0x30ce3c78c329d67)) (q (w 0x3ad645e82f91251 0x1e3275bc5190cd5 0x3ae60068009001e 0x2d1275dc5050e4d) (w 0x32c5054ebd896e 0x29a75fc61b0c3a 0x4ac3464ec1844e 0xf761ee8c5a8257))) (q (q (w 0x42a30ac6150699 0x4a40954e9b9d36 0x4ae3758e128253 0x1c72709ce531689) (w 0x3a0c3934e5388a2 0x20c04281610d1e 0x2da60f98b689d87 0x3b1614482ad11a6)) (q (w 0x1eac393858317a9 0x2d14756868f0a0a 0x12dc042808301d2 0x2d12756c69b0f62) (w 0x3ab625b8ead0a0e 0x20925b9c1f316e5 0xfac2784ec78a12 0x147c3354ec9824a))))) (q (q (q (q (w 0x3b3610f8dce9d97 0x5ac5c98e731095 0xdec36789d302ce 0x3b3e0d38d669ce7) (w 0x28d41f4827b0f75 0x3b4e5b9884a9da3 0x3b564ba844312f1 0xde2574cae90cd1)) (q (w 0x12dc4da4ed7942e 0x21646f687ea9db3 0x37b43ef4edb91ca 0x36544754edd9096) (w 0x24a276fc8e311ce 0x65467e4ee18cee 0x36e66dc885a9dc7 0x29044e9823902c6))) (q (q (w 0x3b9e65989189dcb 0x3ba647381f312e9 0xb9a775c31906f5 0x6541414bef97de) (w 0x5ac1c04eed8322 0x1e463c888e68703 0x206a775c16b1dd5 0x24642848ce51bae)) (q (w 0x33964f28b8d0d2e 0x3b9e6eb8ee71045 0x2362777c67b1249 0x28d46c64e0f9c1e) (w 0x2e4c66e8ce49de3 0x37041754ce58f92 0x3b6e76d89429de7 0x3bd60ca863719f9)))) (q (q (q (w 0x4f277bc32916cd 0x5b277cc34f14b2 0x3bee1bd837904fe 0x24a275cc9631d71) (w 0xd3277ec805098e 0x3c063dd8eff9b9e 0x2c22781c1691945 0x17e411c858702ea)) (q (w 0x49c4754b0984ae 0x131c4754f059292 0x3c260a5866a9e0f 0x14ca785cce90471) (w 0x1ac46164f0d9dfa 0x3c3e18a88ae985b 0x28d477fcd8d1dfd 0x3c1e78387fe9e23))) (q (q (w 0x37ae3f08deb1099 0x2482510c3171441 0x24a43ef89251352 0x1e8c3dd4f13900a) (w 0x3c5e13983769e2b 0x34b278cc7bb14c1 0x3c6e6b88a5707be 0x295c64a859709b9)) (q (w 0x3adc0b645979ae2 0xdec1bc8273044e 0x267c24184e09e3b 0x15f44e38439081a) (w 0x13865198b450f8a 0x3bea78fcd9f05cd 0x36045f1837b0296 0xd341a78dcf0622)))))))))) (q (q (q (q (w 0x28d4221877d1b1a 0x3bee18b82e697c7 0x5b428c8daf0cd5 0xde467e82791a76) (w 0x229a6d7c18f06f6 0x1464690834f15aa 0xb421548a7826a 0x12ba56ac2eb095e)) (q (w 0x3472790c2eb0aee 0x8940ae4f2382d2 0x9cc1bc4f2586f2 0x3c96792816c9e4f) (w 0x1d8403e89d31dcd 0x12c41f085330156 0x15e654085789dcf 0x572794cd3b0cb5))) (q (q (w 0x95c3f14f2b80e6 0x5840938237128a 0x7cc52086990692 0x110464b84ac9e5b) (w 0x138a214c429088a 0x3b7448c4c978736 0x3c9c3dd4edd91ae 0x12a450284e3073e)) (q (w 0xb9c15c80cb095e 0xbb40658048940b 0x307417680c7183a 0x3074016876a8093) (w 0xa846c04f27907e 0x1d845208d4c9b03 0x35365c98cdd0a6e 0x316a1dac3b50959)))) (q (q (w 0x173413a86031406 0x24ec6bd8ce31e5f 0x1eea798c44312d6 0x3cce1738a7d146a) (w 0x110c3458d851c39 0x1eec0048b1c9b0b 0x33dc5ed8f2f1c3b 0x28d42ea844319c6)) (w 0x3cc479982ef1b0a 0x33dc5ed85d50456 0xce39b06 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(11,1188999232510689289),(26,95),(36,599232802892908502025948815526),(52,8744666513181148037259),(53,1094500068475199642),(60,66498447125093785481150608),(93,282280554095039643588122443803),(94,117660227911766),(96,1103480875222524053),(102,38688024574646132289126426),(104,8117409665079062012051),(110,117659959230550),(122,289712427268387664956875931682),(140,2434136767347830231678982132613144),(141,1085492868750647441),(142,85768014356507),(148,122407096840672632358789126),(149,616566683599825468032627966121),(159,119859250954395),(160,12885426222),(164,8929206034605851328658),(185,80273610948643),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(205,11585037196439035723823),(213,11677712430),(214,1324114368627277863),(215,10847144912192706764806),(223,1035929631336022183),(224,1035923583082487942),(228,136902150955161),(229,316949224232501754411876884536),(252,163425616307353245215308726278),(253,10994736874783114616842),(254,10994736881380184383498),(261,1053944579064430763),(262,1053937981860438154),(286,58337570707452373950128295),(305,2271877479334687806636249575604240),(318,8892294512816187121750),(322,1080969475564880016),(323,8412701700842472407194),(329,13651108587333000773682),(333,14757656497436332810258),(334,11289920813158069854226),(335,2312442300355490579888528234397714),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,1089973376486105234),(350,168229171830835),(354,14905496164052754554914),(389,2028399433919380983149711151349784),(390,614054529363309102598229131288),(391,316949224232501754411340013616),(393,133602945179801),(403,1121529912375025817),(408,7084382990303103352984),(417,136905507037357),(426,8634112159971199967296),(448,1085473625417654417),(457,14794739153262386675778),(467,1121521666306441416),(468,1468220762355195910),(469,846849518089057878094811643976),(474,127008090284239),(476,8523328107792261324935),(478,8486475169637231820934),(482,465523227633263795387406823731204733861954),(494,1121526064889864376),(497,1049431081818857606),(500,9150675063626861543596),(502,1486237360156401674),(503,1486246156249423882),(511,599233709292125307270466224332),(515,1630361895557636173),(525,8966135548799832473746),(532,73450656274818061232103569),(533,1035946125889749126),(534,8486488680436113498246),(545,16712081601),(548,9187573055373639614641),(550,8633913996085943459883),(558,12470404365078758055954),(559,12470512451469814947858),(562,118211795427475),(580,134704671678677),(587,1094492921246490777),(591,34156139337734042256015377),(594,1094498968963571890),(605,117657945710681),(613,1121529913180356765),(623,136354006220952),(624,21270102386405180730532719012604477506),(629,136354006221005),(633,1094498968963571893),(635,8154375214119725007003),(657,16616688737389691836617105506075492358),(658,4722803367771655045151),(659,12618090910408166268998),(661,869293694867210286),(663,995415378108162204),(668,1950085030084952078),(669,1062919887313944656),(671,194620672491619),(672,194621209395299),(673,16242262243),(674,75264487744095128357609640),(675,15705358563),(676,1090000867967975594),(677,1859759),(682,124806650757288),(683,16711983320),(695,8597223188624259350711),(700,8523413693780589068454),(708,13282160193960348811304),(709,2434149150677748454006948261855266),(710,13282196226605859799080),(715,75264598406561664846864536),(716,1080992019110232232),(717,74962293209714411527602344),(736,1630424025011150946),(737,1639371844329504812),(738,136905305702581),(744,1080994218401956012),(768,136905372475576),(778,1094504467058352298),(789,931043344366741608341088698420),(790,1675405039931916340),(793,122406174399872410482499590),(794,133605831139541),(798,1117027414004367540),(817,1121526614914212056),(824,73450582456316567458594962),(825,28455207006),(832,14351864145614343323654),(833,127005942538415),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,963869287847886934),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,38689795660247138023440432),(843,3514655),(844,3547451),(845,27717009502),(847,2203913),(848,3350793),(849,12282282041),(850,3350797),(851,3186959),(853,3318031),(854,4722875441308947120175),(855,3514641),(856,3547409),(857,3186967),(858,14462634693044667039750),(860,963849490866233359),(861,277331515718200797126260490274),(862,3383583),(865,4722789853672291672078),(866,19261292638),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,1085485171967402070),(871,28992077918),(872,990912328437547147),(873,10884029392041627942946),(876,11031603344631304355874),(879,3383599),(881,4722789847075960176654),(883,316946806048744545341571121166),(885,1121528264047395029),(886,282280554095039643588122443794),(887,1666430276136091730),(889,544988887534764112),(890,38689205310399632647012378),(891,16174006318),(892,3547447),(893,11879686237),(894,117660630597718),(895,3383611),(896,32340979549718945017839630),(899,1639371844329496620),(901,8117382631936224346265),(903,1974318),(906,1053944573828915243),(908,3547457),(909,508958439301939247),(910,2028448957264014187361744988487686),(911,3187015),(912,14647165200672710262850),(913,118211795869831),(914,14942313105852063088706),(915,15052993570294320398402),(916,3318091),(919,3187019),(920,3318099),(922,80273610948709),(926,3187027),(928,80273610948638),(930,3449175),(931,3514711),(932,936862535235256395),(933,11621872155385632800794),(934,3416411),(935,3514715),(936,247616118703174372530829410332),(938,1035908187906162790),(942,13023977838920633810992),(943,599229175598864247485581377675),(945,1089951383434608754),(946,1010270902122921203043815292947),(948,121510732496924),(949,73148498426729119146459270),(950,3449191),(951,122406174417886809864421391),(952,113648177151315388454928472),(955,316946806048821131826755403793),(957,2089335797133173826439968242941962),(958,136355684163757),(959,134155050057884),(960,3481963),(961,16616688747293212372292601788047179791),(966,1080944184179867760),(968,8855274904080005603375),(969,3088753),(970,13614273640482575417424),(971,24764219486),(972,1121529913046163639),(974,111829918476942290041921591),(975,3416435),(976,3449203),(977,15369437304),(978,30226318708690562383929350),(983,1116972981198831736),(985,316949224343182218854402818104),(986,118211594215559),(988,136355885244595),(989,1026919683100868776),(990,11806492703664504242205),(991,576512433712496688),(992,8634062630277010899082),(993,27918336094),(994,28186771550),(995,2454431560583041301546289728946210),(996,16644964481),(997,1053945129088696492),(1002,1026942225236975816),(1020,684627416971264024),(1021,16712098012),(1039,4722911475605470642232),(1055,1035943925054292115),(1056,117659959230495),(1072,136903627759817),(1073,1094495670428213395),(1075,601707171482019217629267410998),(1077,837749804301860922),(1079,864771402066083904),(1080,981878737481195666),(1082,113259496685702),(1084,14315123807345938333762),(1087,1878064824006098994),(1088,116011027546259),(1089,7822338331537795268742),(1091,21542994014),(1093,4722875449007474868272),(1095,133605831188693),(1097,133605831123122),(1099,9003105606939157643476),(1101,1089990971155439762),(1102,112443752355270242096283730),(1106,1067478470241165512),(1107,1089991520709730461),(1108,1094477524124123270),(1109,8966104026902922125513),(1110,1072111691360620170398830813226),(1111,136903694680245),(1136,837768498281513018),(1216,1094495120471548102),(1217,783705507583754289),(1218,1639370194860736556),(1219,8855301942176215605295),(1220,196819561537603),(1221,196819561537571),(1222,1026940026280878284),(1223,11142049619144025038865),(1224,2629919),(1225,1117019159009239136),(1226,1117019161626460249),(1227,8486340029205837258813),(1228,1117024659184681049),(1229,1950129011758137392),(1230,12550815771),(1231,3449209),(1232,36574175471422335386845231),(1233,837722313356206107),(1234,1117012018828288152),(1235,1026940026482163865),(1236,299615645461932319828600889361),(1237,316949224343182218854134317112),(1238,12986944725439260139551),(1239,13872496542763753201752),(1240,8486484160886587252763),(1241,1589822347588878350),(1242,4722911482202540408888),(1243,23690477662),(1244,576514084926324816),(1245,8855473062466563088465),(1246,1080943081916342302),(1247,2028448957264014187371642338213922),(1248,3481959),(1249,38689869460746878073749542),(1250,14765629643),(1251,4464634545523806421080),(1252,1058466873409683663),(1253,12282380345),(1254,1094495670428688586),(1255,13208413754460270772294),(1256,1026937277300465809),(1257,3547423),(1258,13614057440757258764296),(1259,269902968788123804504984715298),(1260,11142297321521979711530),(1261,101167352111239),(1262,4722789847626051567654),(1263,133603213631658),(1264,11806492730053185962031),(1265,8855419025868775497821),(1266,28723642462),(1267,32342123274879160088256529),(1268,8855139778499468304443),(1269,13208693013371295645766),(1270,12987016787982040104977),(1271,1288079525166702606),(1272,11437499272096421175334),(1273,11142315338119512449038),(1274,13577380161131182161968),(1275,911162559004888571988586995760),(1276,1020099166546597750554042572848),(1277,7637848342013284106256),(1278,1094477525801844870),(1279,11437526296992653131814),(1280,109962371203209),(1281,14430118089),(1282,22655974061472924387946433931614921742936249139345),(1283,127008090284199),(1284,1364642366220353550),(1285,837771247731761298),(1286,16375980203),(1287,2629947),(1288,725165861937872960),(1289,1121523864993988761),(1290,136905506832562),(1291,869297544836251801),(1292,963850593868234838),(1293,6752269527285920596104),(1294,3514721),(1295,2892097),(1296,1085473625350676640),(1297,3416379),(1298,98967590600800),(1299,12212194965348715659298),(1300,120959232483488),(1301,120410416455834),(1302,29319919527920163474604080),(1303,3481903),(1304,1445681871819423758),(1305,544988887534731344),(1306,229),(1307,199018786103370),(1308,1876188),(1309,8486326530506415726726),(1310,4722789854223926706202),(1311,38689426680315922522431502),(1312,3547439),(1313,106114617548960),(1314,9150548936445525671993),(1315,127005875388591),(1316,125359158419656),(1317,1117010367546597430),(1318,1121530462063755417),(1319,1116998272918749241),(1320,100615112966278),(1321,136901480038553),(1322,869297544769192109),(1323,136905506881720),(1324,12550815883),(1325,1589797059895279630),(1326,120411020517523),(1327,11806425149669825175577),(1328,136905506963634),(1329,38688024574640084908032014),(1330,136905507012824),(1331,247606446115881701997610811420),(1332,16644571265),(1333,132504104575136),(1334,990912328639307915),(1335,8486484121853924925523),(1336,8929260079443331440723),(1337,13208413754460270542886),(1338,29922832695026112912244742),(1339,1053905541636317214),(1340,1089999759597133854),(1341,1053905541636317280),(1342,132504104665261),(1343,116560246309013),(1344,15638126793),(1345,981870487116439579),(1346,16309330130),(1347,1035930179346415643),(1348,16711983288),(1349,102816686727315),(1350,3481969),(1351,1121523865128444088),(1352,1116994424628682904),(1353,11806492703664302841873),(1354,7933032288086968565895),(1355,8486484158686758821927),(1356,102816753819802),(1357,38690090848697360352673840),(1358,2028404384168011861222355525255174),(1359,2170465435547780508135207559380998),(1360,113643749955256794804297784),(1361,13208332681418425950255),(1362,1089992068586430610),(1363,11142315338119445266446),(1364,1630414672786972770),(1365,1116998270905163831),(1366,14429134919),(1367,9150422825756194070571),(1368,74962330022141614280081554),(1369,11806492734451232464944),(1370,111225898279992692725637137),(1371,120410080518298),(1372,1896072624640639014),(1373,1630424018568429610),(1374,9003092100537382346936),(1375,316949224232551298954036707375),(1376,1802357),(1377,1089992620221554834),(1378,864757652734271518),(1379,1035927976296177703),(1380,1026941125658230984),(1381,986406529451647123),(1382,1117027414004408500),(1383,14765433011),(1384,13651581469692323971154),(1385,1121529913650462902),(1386,8486470663288825249975),(1387,648571126053855247),(1388,958557),(1389,990912328639144083),(1390,8412701696994047139994),(1391,12281339943),(1392,11585073225236054728730),(1393,3416427),(1394,1035926881885814886),(1395,958573),(1396,1089992070465740946),(1397,106115154444457),(1398,13355960682153647882282),(1399,1802349),(1400,38689574254271261716135983),(1401,1049465171377447046),(1402,282280555275775397087943393298),(1403,8929215044004330725581),(1404,13577871088677286715472),(1405,1080959577744744497),(1406,8855301948225745174700),(1407,12349530163),(1408,100065759387703),(1409,118761685901513),(1410,1094495120404332698),(1411,1026942225505468620),(1412,2256059431077121500592624726825006475894964675693590429702),(1413,936862535503896711),(1414,864782396040880153),(1415,118211594543239),(1416,1035947225669755014),(1417,1116998273120706712),(1418,7084387452663326171179),(1419,1040449725315375251),(1420,8929205975224974860378),(1421,75264635363109006095352008),(1422,1035928531555958918),(1423,8486326528306117238918),(1424,16616688732438838669006218255830958086),(1425,9150454355355659141272),(1426,69955552220664109067963232467118645286),(1427,133603213631654),(1428,594281949430136196598580445356),(1429,15839469781),(1430,990912329109119178),(1431,95667175825457),(1432,1121530462131003561),(1433,133603213631642),(1434,133605361385687),(1435,1026938926232289433),(1436,123616539322239865447612450),(1437,136905573990569),(1438,14430126281),(1439,6715398548333900587023),(1440,13651113095330943262770),(1441,1094498968359362743),(1442,576514084926357592),(1443,4722789871818260496410),(1444,8634067138824709456076),(1445,4722911470105966075952),(1446,7505387856700126030729720984199195),(1447,62871485144761566481203340),(1448,106115221397657),(1449,134702725243050),(1450,61479228978961233119319965065135325250),(1451,32039338462675541940060166),(1452,13577312604388663763017),(1453,977351494393905232),(1454,1035925232752582790),(1455,16376340693),(1456,1998941),(1457,1098948684332908632),(1458,4722789853673566847002),(1459,132504104665257),(1460,316944992291129787567034458143),(1461,869295345343209638),(1462,1121529913046130869),(1463,136905506963666),(1464,136905507045596),(1465,94904624852840169098043423),(1466,118761685925959),(1467,977351494393905244),(1468,995414823251222622),(1469,1080992019110232231),(1470,12765561280205473407007),(1471,16712098028),(1472,1058466873409683661),(1473,15838650461),(1474,16712040629),(1475,1121530461929537689),(1476,1630433364417462314),(1477,995365892903387224),(1478,576514084926357584),(1479,38689869460746878073782314),(1480,128106058088617),(1481,113259361722383),(1482,1121530462130938039),(1483,10551974509357457203214),(1484,1089970077414260850),(1485,12281389107),(1486,12953452601),(1487,120960976576539),(1488,133605092802707),(1489,127008023134343),(1490,576512433712496696),(1491,113262181187611),(1492,1666466560019808338),(1493,1630433370859986986),(1494,2271889873848535090615370251567138),(1495,14497275987),(1496,12550619187),(1497,106115154288793),(1498,12953321521),(1499,66498742309027761852973196),(1500,118211594018951),(1501,1933405),(1502,16174915677),(1503,16309256373),(1504,16175038669),(1505,16309256405),(1506,7627077366491404415415201427030088),(1507,125359158263965),(1508,129757674537117),(1509,1094498968963309715),(1510,4722789854223926640666),(1511,1121523865061097589),(1512,16376012973),(1513,16376488109),(1514,931043344366741608341088960596),(1515,8117143919711268569144),(1516,133605830860978),(1517,133605830877365),(1518,1000292125438272184708288053282),(1519,12064621012759039246370),(1520,916177787583101432530488442964),(1521,599235823916041320658149638296),(1522,500915750973232424705161973518060919259202),(1523,1080966175620202523),(1524,13208841652500031135842),(1525,13318999609771288756258),(1526,869297543963713689),(1527,65289816507440175504367752),(1528,14362001454),(1529,16376365165),(1530,120409074057373),(1531,29319808829428677921341469),(1532,127008090284167),(1533,133605830910133),(1534,102816082534539),(1535,129205166907531),(1536,8929215044004330766538),(1537,15503900758),(1538,14161502355),(1539,8633918497494803005611),(1540,129205167038618),(1541,127008090284233),(1542,1666466566462398514),(1543,120960977158219),(1544,13761721467540317995042),(1545,1026942225773822109),(1546,118761685852295),(1547,13651113095329265180691),(1548,136902151168176),(1549,134156593627341),(1550,1089973376687325330),(1551,927847083938291759),(1552,136904701567177),(1553,1121521666105204940),(1554,1121521666105114777),(1555,125359158403281),(1556,15772385453),(1557,1121523865061171353),(1558,130869503854043088608698382),(1559,9187518998982965002423),(1560,104575551798932480008347677),(1561,15201166525826175991856),(1562,136904768413877),(1563,16711909557),(1564,15772385485),(1565,1089973926376145066),(1566,7674638247921580048399),(1567,4722888963654916227154),(1568,102816619479187),(1569,7626800087267668160892827654226016),(1570,1121523865061089449),(1571,1121523315305275561),(1572,7969817691493806317713),(1573,893021),(1574,118761685901447),(1575,2150183023526277184971203076702218),(1576,101167352111273),(1577,8892393620597372199057),(1578,1998957),(1579,130306826453197),(1580,9187573048775831920855),(1581,129757674610888),(1582,53199119357155448965939336),(1583,16376537261),(1584,16376537323),(1585,75264598474123358187970760),(1586,14362214486),(1587,133603213639863),(1588,102816082509963),(1589,1010267275345448851108805279782),(1590,73148129640483477639520461),(1591,13208765036330985783399),(1592,1116992773347090489),(1593,123616834470152191827386402),(1594,13208413748962376736809),(1595,106115221397649),(1596,136902151168160),(1597,1000292125770471208420668547106),(1598,990912328639078547),(1599,869297543158374545),(1600,133605160050835),(1601,1121529913046376658),(1602,123615100291544634567647238),(1603,117269494144196338226946082),(1604,1639371844329545772),(1605,11806492703664504217625),(1606,122105197422654854925770786),(1607,106114214731921),(1608,487304290122605574901487157182466651111458),(1609,120409073991837),(1610,133605831155925),(1611,1117012018358452376),(1612,981904030141407378),(1613,32039338462675541940101126),(1614,120960977551507),(1615,133603213615274),(1616,106115020071065),(1617,106114483224721),(1618,133603213394067),(1619,8117409653533988561043),(1620,235301998436383),(1621,990879889489027212),(1622,7637771781922016583734),(1623,1121529913046163637),(1624,12550750355),(1625,1288079523287638030),(1626,911186135677808726171221499951),(1627,9150620988537844391975),(1628,13892370462),(1629,68915892971992665942253714),(1630,8929061901823173083271),(1631,1026941125658214554),(1632,7933036814230610911367),(1633,98967590600734),(1634,55313079037226256643121169),(1635,133055739748507),(1636,1117025764266901677),(1637,1103514961828012178),(1638,7933032307882137796750),(1639,136355684122804),(1640,864790096045736000),(1641,134156727574675),(1642,995415378779332754),(1643,134156123463818),(1644,128657156038794),(1645,102816753819818),(1646,1080977169931051089),(1647,134156727500975),(1648,9150566928848098377817),(1649,601711703994594049763920494639),(1650,41210936187441392131947155600685383727),(1651,16376242349),(1652,12349530151),(1653,8966153565948462915718),(1654,100617260753031),(1655,3367548648892260790728930442054176270729756678),(1656,102815948292235),(1657,16376537265),(1658,102814673133707),(1659,1974499),(1660,8486321992267675230262),(1661,869297544769151130),(1662,134156526633132),(1663,9003092074696912765099),(1664,131957100322997),(1665,995413179554291858),(1666,6494042137350181625991),(1667,9187577558973266985127),(1668,3383424),(1669,70373106745400),(1670,70373106712624),(1671,111225898316026438285582384),(1672,111225640025577860217970735),(1673,914332989407846546),(1674,11142662183460473749518),(1675,53332488683585),(1676,1974302),(1677,136902151110825),(1678,963872585577275478),(1679,1950155954020950072),(1680,990912328639144093),(1681,75264044968212307621019794),(1682,13355929156955920621615),(1683,569517706854719654259493904532),(1684,8560117965864955469854),(1685,1099008064873668765),(1686,128106997809320),(1687,3579091724402445123609),(1688,1121523865061171383),(1689,136353804386393),(1690,136355684114605),(1691,684613670324084766),(1692,869295345141883040),(1693,134704335896755),(1694,1103483076057931942),(1695,1089954680358510679),(1696,106115221545133),(1697,9003092100538456178860),(1698,9150449805020680085568),(1699,1121514518809747640),(1700,102816485163155),(1701,136904567341208),(1702,326705303779953045473848617439648819830822),(1703,14765727957),(1704,65288783476248604570755208),(1705,174243681544441050604823563028229368569885),(1706,75263159357832243644145800),(1707,15772377293),(1708,3579091724402713559069),(1709,1080994218401956011),(1710,163421989087055435124835434502),(1711,9150454355355390812312),(1712,1053963822531436699),(1713,106114617442449),(1714,18112759891526742782501747786997104674),(1715,13208386729564038815782),(1716,549957784193497929607120731413282958934050),(1717,106115154485424),(1718,950361788171845811),(1719,599232499111751435999570624679),(1720,136905507012792),(1721,9187573055373639614631),(1722,9187577558970179969199),(1723,108203177911593697836425286),(1724,9150675058121249792105),(1725,1116991675178483832),(1726,1049431082355728518),(1727,995384038738034832),(1728,1053945129424298158),(1729,132504104657065),(1731,16175038637),(1732,13651113095330339184727),(1733,56524108186546687029100686),(1734,8412557571359201657000),(1735,68915413320611904489603206),(1736,136902151102633),(1737,101167351849095),(1738,113643749955257346237980728),(1739,1099011914909573335),(1740,123615100178952994213216266),(1741,990912328102273181),(1742,7121253957703136583710),(1743,68915893003520062491336849),(1744,8412557571909225906344),(1745,68915671629080378624761991),(1746,153824247165813226898073070772647151149090),(1747,1630437212708159530),(1748,1117025762656280731),(1749,1117021912755003565),(1750,8154424767462272884882),(1751,4868357727010596364600090075406488),(1752,7674777890850203615367),(1753,102816619511955),(1754,9150675063626861543601),(1755,74962330121231250637652148),(1756,1080943078694838302),(1757,120410617364555),(1758,8523422685585540047020),(1759,614091408353126401925044396204),(1760,106115221495975),(1761,1121521114201645228),(1762,130307631440010),(1763,1094495120404078731),(1764,810742502202212376),(1765,1053941280395296874),(1766,102816082665619),(1767,1026919682631098536),(1768,113261778665640),(1769,1035941176207073319),(1770,981870484633411611),(1771,86446239585475346231975950),(1772,7464827993182210142120247191535660),(1773,1094503914618151085),(1774,11806492730053185994799),(1775,3506304),(1776,96718788480624496352813073),(1777,4868293345967603203088656224075916),(1778,1094477526070567051),(1779,1121509569329463449),(1780,1099011913835569335),(1781,86446091957479562839187482),(1782,86441664500191848225300497),(1783,1117005963795832919),(1784,11806461196059701379097),(1785,112736502093620529255030818),(1786,747805852612901954708832616486),(1787,127005942538375),(1788,7895990152011029422129),(1789,222109000056931),(1790,16616688747293212372292601787174699014),(1791,11806492703664235683857),(1792,7969822195092963885201),(1793,7896048723000072126550),(1794,5903665253400882323595),(1795,411078048925814595148352666896638757109794),(1796,383800101383787292599848787982),(1797,1914089222441812010),(1798,117570471193471488694116358),(1799,7896044218846057586715),(1800,64684172933940255078326358),(1801,11693273226880005890435564136879427202517162868742),(1802,8966135553199758000274),(1803,995398333932773533),(1804,14351864157160289329162),(1805,3858184104722370473047683692431122950143557650),(1806,69521647167396488634794152),(1807,7084234324780115484736),(1808,104575662488404121520398365),(1809,112443752355270242096021554),(1810,3408000),(1811,576493741612089370),(1812,3539072),(1813,97315369525304),(1814,9187577548526832779416),(1815,38689869402176441069002778),(1816,14362730582),(1817,13872496542763753201720),(1818,8412670170694258139277),(1819,891425031574052344718489354278),(1820,136903694655641),(1821,11437526291494759424041),(1822,11142045112795350163483),(1823,1121529912509497500),(1824,136902151151776),(1825,262474119626695491017844785186),(1826,1062919887313944664),(1827,38689205319407381858934810),(1828,1085492868750573725),(1829,1121529913650503862),(1830,12281389095),(1831,1666452816124330034),(1832,40213893342616941440632325605832384543),(1833,156546505898354161178027518096747805097990),(1834,1121529913180643528),(1835,503637843795665278203456558679590902759458),(1836,74960116007462272821067806),(1837,828762946549137542),(1838,134702188167317),(1839,981870491076804751),(1840,8855419025868774957083),(1841,539769967974524117407022727196),(1842,123314123386407213708361757),(1843,1012665177679282903948303024157),(1844,316941969976585272188394233887),(1845,13825482817),(1846,38689574254270711356317722),(1847,62266542601580739373031438),(1848,127005942538409),(1849,510089633719390620988738355247),(1850,1693423836756484184),(1851,91276150149420264703877134),(1852,792372905794109107905478647822),(1853,1059715361652860161445872222223),(1854,856683827105006567344938033178),(1855,981902378725490719),(1856,41376846295523683989673003941455052936),(1857,4722803383716654194714),(1858,40213568967672790863403695985217888287),(1859,62870525914072482363588744),(1860,8117346603139205382289),(1861,119857237680263),(1862,8412557571358731862170),(1863,1026941673333424296),(1864,6863008500583537827867),(1865,1080992568194990252),(1866,66498483964537087903039633),(1867,66498779112442267255906444),(1868,986401578629161094),(1869,7969822202790619119769),(1870,16175030477),(1871,316941062027693322324131659791),(1872,136129065544313701107162930590431700123682),(1873,9150639005139001606187),(1874,4867939252799351648780355394158598),(1875,3456780219054504776136254621986471979243552796),(1876,289708194589033360018655952924),(1877,4464621024277013389359),(1878,95792025181533057869450124081160874152893710782947343),(1879,62870046285209169762017416),(1880,6789163015433339699345),(1881,564566249851307184059699069068),(1882,1117005969499889721),(1883,15839486109),(1884,1080962878159519856),(1885,1010189298781447905144931418178),(1886,4722911471757179977815),(1887,9003105606937009922230),(1888,71635238106271946609098888),(1889,11693128267952328516968421654941751426121109487631),(1890,330786365831175203159243917802190783504415),(1891,7084252339178893434944),(1892,104576031423285595711201291),(1893,1062969373055615132),(1894,1026919682966642856),(1895,108203104088588605979025455),(1896,614091408131580821607248437420),(1897,94908277380241950417240111),(1898,1053948423730757738),(1899,869297544232272025),(1900,38690090862204860699959352),(1901,708172432675303137889026293807),(1902,86446239810705910840148015),(1903,7626800101776549144912080545464376),(1904,136353267327073),(1905,134156526633141),(1906,1072128614883401853247521243150),(1907,1336498509314787632801420426133100004593775438844691972127),(1908,8855491099955487432747),(1909,106115154256017),(1910,1080963428250927248),(1911,131955220815969),(1912,842273747646120104),(1913,106115221610665),(1914,133606770819253),(1915,132504104542361),(1916,981887535050621074),(1917,106115154460841),(1918,1117005967486885977),(1919,8412557571359268765864),(1920,1026923531458674856),(1921,106114483200145),(1922,9150566947541339070491),(1923,9150422813660022513722),(1924,129753177890971),(1925,11142662183460540899342),(1926,871584748658466996424765325404),(1927,136903694672053),(1928,842273747713228968),(1929,5030631862445306618696730487275576),(1930,6789212565475876470904),(1931,869295894763405457),(1932,75264598415575460902961320),(1933,1121529911771070632),(1934,986394433615667352),(1935,68915893003520612515586193),(1936,1040449725516939447),(1937,7896075760540889260118),(1938,4462608013275502650941164489965712),(1939,73148498539327906729353390),(1940,9187523499831867146419),(1941,8117346601489736564875),(1942,8782877635491800589309228836315167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36160a584f51d15 0x363e00680091b1d 0xae40038b670381 0x3cbe17382eb159e) (w 0x110c3be8a391c39 0x140c7978311062e 0x338c11585d5168a 0x2f8a797c0f901c6)) (q (w 0x338c7978be39b06 0x338e07180f90456 0x338c22185d71df9 0x15b41754ce381f2) (w 0x1a2a798cd711e5f 0xe5455e4f339e3a 0x3c8431a8d3b09c6 0x15dc2b98917095a))) (q (q (w 0x176c79882e705d6 0x49c48c4abd8bc2 0x18d42714f3591ae 0x12a425783d50ae2) (w 0x1d840878ee49e6f 0x5b45c985371e56 0x14244144f2b99ba 0x3cac7818ee71232)) (q (w 0x28a433583750452 0x1d844e98edc8453 0x140c28f85331e06 0x156c1ca800d0452) (w 0x281c30e84e3134a 0x6740de857302fa 0x11a418b85e105da 0x11b4188846301ae)))) (q (q (q (w 0x15e2114c31b1e6e 0x199c20e83a10762 0x34ec67e81970cd2 0x118c11482e10c32) (w 0x2af418d89171e6e 0x38c07c85db0bc2 0x36bc77d422999c6 0xb862a38bdb1e66)) (q (w 0x37421d8cbd119f9 0x2b5469d8bd31b82 0x38c11585e7122e 0xa94175822919c6) (w 0xf54271457985ce 0x18bc30cc4a9095e 0xb846cb84690c6a 0x2da449542e18a8e))) (q (q (w 0x2af62ee88d9126a 0x26941ca84011615 0x141db84ad09c6 0xe841d68430934b) (w 0x234055807100ba 0x37040e0405d8852 0x2af431a8d73134a 0x15e42ee854705c2)) (q (w 0x8ac17382eb0512 0x8a467180e301f2 0xf545248c288853 0x2a1425484af1c3a) (w 0x3c0c765457988d2 0xe541cc8e1d0b92 0xb478984ad09c6 0x179c2bc82ed163a))))) (q (q (q (q (w 0x34ec5e945798456 0x3e423185791ba2 0x8ac2f383170622 0x10a4177831b122e) (w 0x15e60718ce30452 0xf542e48b2b09c5 0x2a1425484af1c3a 0x8ac2f389170af2)) (q (w 0x8a467180e301f2 0x10a418b831b0622 0x2af62be881e8af3 0x2cae49989371276) (w 0x269617689a51639 0x238c47389a90fb1 0x3b6c3b08f2d11d6 0x3c0c28186c50a66))) (q (q (w 0x34ec3bf8cfd0cd2 0x186423489a50512 0x17742a38b2b0c6a 0x10a4177831b0af2) (w 0x38c07c822b0452 0x3cc477e422999c6 0xc6c77e44298bc2 0x3e42f084290af3)) (q (w 0x12c452b8efc8853 0x1743f846c58af2 0x70434b81d71bda 0xedc3828a010f5e) (w 0x12b431a8b73075a 0x25e414482af19c2 0xbac1708d331e0e 0x8ac52b87a305ce)))) (q (q (q (w 0x1b142ee85470962 0xe8469d8ce680bb 0x18d41d68469134a 0x25ac6bd84ad0952) (w 0x17418d83171a66 0x1b142ee854717b6 0x8a425884c70852 0x338c07180f90456)) (q (w 0x8a67978d3080bb 0x245c790856d1e51 0xb8617582e701c6 0x6542e884870cdd) (w 0x34ec15c8ab108ea 0x6546a144298196 0x31c792837a8cdf 0x19bc15c87bb140a))) (q (q (w 0xe6c2478491091a 0x176c2548619073e 0x19be17582e71ce2 0x34ec15c83b11ad5) (w 0xb9c170866f0196 0x245c02e80f90456 0xb860718ce30bb6 0x19be230863d16c5)) (q (w 0x18642bb839f0091 0x2d8a024c66f095e 0x10a41768a07159a 0x2b345af45778bb6) (w 0x1242bb84a90c32 0x245c17083110636 0x17467180e301f2 0x12c411440498bc2)))))) (q (q (q (q (q (w 0x3e42bc80f91dfa 0x2a92024c0490bc2 0xb9c56a883f1716 0x33242f342298456) (w 0xc4418d83171ba2 0x8a611589170452 0x70417380070571 0x197431d82eb03ba)) (q (w 0x3bf418d81dd9a62 0x3e411582290962 0x12402e8ce301c6 0x6a428587a48453) (w 0x3c8c2b185611056 0x10d469287e10bd6 0x10e4571876d087a 0x1f144dc8b450a7a))) (q (q (w 0x24dc46c89350f86 0xb8649789391266 0x2c3c0e081d71831 0xb9c1758d071a76) (w 0x15de11585dd05c2 0xb9c552883f18f9 0xe6c0c78b288af3 0x18640e083ad073e)) (q (w 0x10a458784a9095e 0x140c2bc82e705d6 0x8ac2ee82e1168a 0x2272214c0f90aee) (w 0x102439287ab175e 0x2b8c3cf8d250b5a 0x3a8c4bc87c30a7a 0x26544bf891512d2)))) (q (q (q (w 0x15de2ee8d331e0e 0x12fc26284c703ba 0x8ac07c84290962 0x2b34244863c8853) (w 0xb845a28b610913 0x10a418d83110bba 0x1314263857685c3 0xc6c17084b1097e)) (q (w 0x17402482290852 0x338c07180f90456 0x5f460286188093 0x2dfc5938917037a) (w 0x18c2ed8dc519b2 0x1764ef82ad069e 0x2f6c6e7831718cd 0x28d42f38ddb0b6e))) (q (q (w 0x8ac02e822993be 0x36140bf405d81f2 0x20fc170c66b06fa 0x8345a18223043e) (w 0x1742ee85e10a8e 0xab44ef834f00c6 0x12467180e30456 0x3c74155847480bb)) (q (w 0x245c6de82e71e42 0xc6c60c83b10c72 0x19a2214c5db146a 0x245c244c489160e) (w 0x88c1a683511b52 0x10a41f48ccf0b9e 0x8ac2ed8d81146a 0x15de78483508853))))) (q (q (q (q (w 0xd341a88da90951 0xfa46678d330446 0x367c0ce8d4c8cdf 0x3064362c2e705d6) (w 0xde2382ca350636 0x3bfa362ca350d8a 0x34d43628311062e 0x1c1451a822b0bce)) (q (w 0x52c60446c58852 0x367c6c6816d1852 0x31e469881e305ce 0x1c1651a831b1832) (w 0xb9c17581d71b19 0x3bf24d2ca3506f2 0x1b1425885e70e0a 0x38c07c822b0852))) (q (q (w 0x10a602e804919c6 0x14f43cf8aff0c1d 0x24e449989350f86 0x26a651a8bc68d8b) (w 0x89c0b688611791 0x1b1417389a51b3e 0x306463c83b10c4a 0x17742f08a350636)) (q (w 0x36a42448b2a8d8b 0x88c177834d06a2 0xfa466783790b9e 0x17746c086c51b6a) (w 0x1b1611585e1146a 0x1b3c040843d1859 0x21846cf89370fc2 0x91c0f1859905ce)))) (q (q (q (w 0x28d418d8c191a62 0x17436284b10bc2 0x12407180f919c6 0x17746c0866f0852) (w 0x17421486c50962 0x8ac0718ce30092 0xa94661404981f2 0x124425405d85ce)) (q (w 0x112460c42a58bc2 0x19be18d86010853 0x216453c8aef1a49 0x2b8c42585dd0d8b) (w 0x12c45a287c30a06 0xa9442b866f03ba 0x124422822b0636 0x28062f0884a8cdf))) (q (q (w 0x17653e8b6700b9 0x131c429884909c1 0x215c02e885b0c0a 0x124337885f054a) (w 0x28162e68e4480bb 0x212450284e110b5 0x330c30284c710a6 0x217c02e8311062e)) (q (w 0x12415288570cde 0x21142e986c480bb 0x2fcc68746c590ae 0xc243928189049a) (w 0x207c31286270c52 0x216c2be89c70872 0x2d14281840d0d8a 0x214c41e88491466))))))) (q (q (q (q (q (q (w 0x2b8c34d878f098e 0x215c02e885d0f86 0x124337885f054a 0x1f441138d9c80bb) (w 0x140c21e866b186e 0x216c1bc8b451372 0x1f42126cc6717c6 0x217c2be87771e3e)) (q (w 0xde41238855049a 0x1746338be310b6 0xa9442b822b01f2 0x113c6a3424d8092) (w 0x78c3128c3f1a5a 0x34c432e8a790bce 0x131c426885f0e0a 0x215c12684b10972))) (q (q (w 0x319c42e8be3054a 0x12407c822b06f2 0x324170424d80ba 0x2d0c1a7821f0446) (w 0xa961568de513be 0xa945f18abd10b5 0x36ac50088570a8e 0xc5c42f8cc3098e)) (q (w 0x93417783110636 0x8ac07c804900ba 0x2044d989ec8093 0x239441a87eb022a) (w 0x27b412b8a5a80bb 0x89c141424d8102 0xc267078dea85c3 0x19be411811711b5)))) (q (q (q (w 0x2c22362c0811a29 0x7c405a8705803e 0x95c36281630472 0x157416a8081087a) (w 0x279434b869b0f1e 0x2ad2362c6cf1482 0x32c3b549b38afa 0x12b425482eb005a)) (q (w 0xedc0e04a0585ce 0x29e601681c0940f 0xbac23181db17dd 0x35bc1754aa58952) (w 0x13546174ab585ce 0x48c08f870495df 0x95c21e81630472 0x1c164f286970102))) (q (q (w 0x2c2602485d71009 0x1a6c408878f1365 0x1b1640c88030d8a 0x12c436f8c331a61) (w 0xbac0ce824d0472 0x1f34362843d0102 0x1fd41bc8c77048e 0x2ecc58488150ffe)) (q (w 0x26cc382424d8092 0x1a6c367878f1482 0x372478187cd0d8b 0xc4418d83171032) (w 0x1ffc5848815049a 0xb545d988030fea 0x2bfc5b2424d8092 0x204a594c1f30e0b))))) (q (q (q (q (w 0xd2440281f30bba 0x1b3c34c82e70512 0x1fd412687f3022a 0x2012595c0490ffe) (w 0x2d8e0248b5f8bba 0x58c14e876f0de1 0x2f3434b80b706ba 0x204c0f989e516ca)) (q (w 0x1fdc16a860516c6 0x9343f981151006 0x2d8e02487ff0fea 0x20445b4c77b13b9) (w 0x20140c485e104a2 0x2dc14780830ede 0x7cc34b8b6502c6 0x205c664881313ca))) (q (q (w 0xc5c6e4820f16c6 0x205459583110636 0x1ffc3f981151612 0x20343fb88030fea) (w 0xbaa584c24d0092 0x225a595c3191ae6 0x15a426b84d51caa 0x295c3178b2b0b1e)) (q (w 0x1b0a44bc3191ae2 0x175c475883b1726 0x24a2361c4430702 0x3a8c3824b2b8bba) (w 0x23ac41d81151656 0x8ac3d186c3112e 0x1c165848319049a 0xe042eb8b931cdd)))) (q (q (q (w 0xe065848319049a 0x7cc11d816116c9 0xbac4918289033a 0x235c3678a4105ce) (w 0x2c2418c85db0bc2 0x2c2418c8e7296c7 0xcc0e04bc98bba 0x5ac1bf810304f2)) (q (w 0x118c2348a7f19ca 0x8ac17382eb15aa 0x209c2704bd18632 0x209e5438be7022a) (w 0x174604c16b06f5 0x209c5b28ee903e6 0x209e34d87b11cea 0x93425b82e70512))) (q (q (w 0x1c143028b090632 0x30ce5e48b630702 0x30cc49a8e0f1651 0x2f245848319049a) (w 0x30ce12b87769653 0x238c46c84b709c1 0x2ca446f88d511ce 0x2d8c1c087050c0a)) (q (w 0x2a9450384ac9653 0x18144134a0785d6 0x239c27088e2904f 0x12c441388df11aa) (w 0x2ca41738289140e 0x8ac5b18bc90bce 0x18145848319049a 0x1b0a1c0c3810e0a)))))) (q (q (q (q (q (w 0x5ac68e46c38632 0x209e72889428e0b 0x1b0c5b18bc90bcd 0x2ca6115824d1612) (w 0x7cc0b08aff0691 0x354c46d4c799bae 0x237c46a882311d2 0x1a5c4138c7910d2)) (q (w 0x208e367869913ca 0x25e402e84b103b9 0xd2202ec22b12ea 0x5ac02e81f31c7a) (w 0xbac144819d06f6 0x1b3c34c8a4105ce 0x31b202ec3190d86 0x135426c8c251492))) (q (q (w 0x17447581dd09ae 0xc643d18b291046 0x2c241c08b63049a 0xc2202ecbc90456) (w 0x140c2bc43098e0a 0x1b0e11584b7168a 0xc245028b790af1 0x93411588230d86)) (q (w 0x279434b8b090632 0xe0402e8b631792 0xc260f98aec80bb 0x180444b438187ce) (w 0x17450045798632 0x21345038bd08c03 0xc6411584b1096e 0x346442d84e110be)))) (q (q (q (w 0x934302857910be 0x214c42488551612 0x15e602e860110ae 0x14244278c6d1095) (w 0x13546128b450a06 0xc640ee84b109ae 0x17468c41dd90aa 0x1e3c4d9885e89af)) (q (w 0x215c42d869b03ba 0x1f44300857909ae 0xc6402e881b1812 0x176115824d1612) (w 0x25ec41b8d531289 0x776488888d12c2 0x15da126ca09046d 0x2f8c14182e1043e))) (q (q (w 0xdec0b6837918ce 0x135e2f0880482db 0x2d6c69845778092 0x18063cb89b28af3) (w 0x15dc40885791032 0x78c13d8815087a 0x12411587cd02da 0x38220b6c05d06f2)) (q (w 0x87c33583510a06 0xa0c1708cdd1726 0xde411585d50bc2 0x29f46d0457780ba) (w 0x349c1754579946a 0x39742818b450962 0xb8452a866b0cce 0x8ac2bb85790506))))) (q (q (q (q (w 0x1740b68b5106f2 0x15de0c789a482db 0x36020b6c05d02da 0x9cc13c8dc916be) (w 0xde41bd816d02d6 0x5b602e80490456 0x205408782570499 0xa9467b834f03d2)) (q (w 0x1b0e04082ad13be 0x16ec12b843d1115 0x1b0c5f18ccf102a 0xc446e4831b0456) (w 0x5b418c805d062e 0x135c2a346c38092 0x34cc55e44d7854a 0x20142f08b0f1022))) (q (q (w 0x32c46d481390ff2 0x88c404834d06a2 0x205c66788151aa6 0x3c0c3f984d717c6) (w 0x20646d586c30f9a 0x372440687f71006 0xc4418c831b062e 0x124115816d05de)) (q (w 0x9ec2bc416d80ba 0xb8429d44d786f2 0x15dc3e8885b087a 0xc64775837909ae) (w 0x12402e816d0fea 0xfec72d40498456 0x5b62098d6080bb 0x30226bc1e71af9)))) (q (q (q (w 0x8ac4c340c185a6 0xb160ba82c48a77 0x38822bbc2d51601 0x14a476445798a42) (w 0x1c16221877c8d87 0x343a3cbc67d13c1 0x153c2c547a38cea 0x208e4848e628b17)) (q (w 0x26aa35dc5510d75 0x19f455f48278cee 0x1dde33d877690ab 0x2c82292c67f0a49) (w 0x13dc1a8488b82f2 0x14862908d5289ef 0x8f244bc6791bc1 0x19e45a5423d8622))) (q (q (w 0x14a62948ec4930f 0xe0c4898527120d 0x2ee401581489357 0x1f8c28487ce8293) (w 0x27861118dce9367 0x33f23bbc57d0eed 0x3bb46b54a058c4a 0x17602e84fe940f)) (q (w 0xdea504c21f0419 0x331c5834abf8622 0x36046c18a2495db 0x175c48d4b018efa) (w 0x271c57387a29613 0x1e3c48d85e1129e 0x246a573c9570d36 0x260c5734b218bba)))))))) (q (q (q (q (q (q (q (w 0x2047854ae78456 0x2ca611587e51306 0x4544058a11105d 0x182c2d64b4b81c6) (w 0x2d7e024885096b7 0x23745808d811b6d 0xc64508882f022a 0xda40b180e31016)) (q (w 0x202a508c9e50d2e 0x1f940b58b0181c6 0x24b45088b638102 0x2baa508c0490456) (w 0xd3c4f082231da2 0x2bae6678a3506a2 0x1245908a1116bd 0x1a5c5a581629423))) (q (q (w 0x1245904b4b93ca 0x295418c8b009793 0x277c1a78063041a 0x2d2a5e8c92d055a) (w 0x8ac5e888dd16c6 0x24b45088b5f06d2 0x28460248b210092 0x13f427d82af1a25)) (q (w 0x28bc5944b4b8c46 0x254c18d88510ce6 0x28460248a110886 0x28440b58b0110a1) (w 0x1faa508c049125a 0x2c060f98ee904ae 0xd3465881310301 0x36341a64b2986a2)))) (q (q (q (w 0x333c6da85c913c2 0x28845124b5f946a 0xc5c1bd4b6394d6 0x87c7884bd19422) (w 0x2f8e55f89df06fa 0x289425d827315cd 0x2afc024895712a6 0xdf41bd831917a2)) (q (w 0x12455f8b631422 0x1e4c4d744bb9422 0xaac0c047938f46 0x236425b88dc9423) (w 0xa6e001829a91b3 0x2b9e40a80e310b5 0x24cc40880e310ad 0x2f46573893696c7))) (q (q (w 0x2064636c0e310bd 0x8c3d24c799276 0x330e4e78c7d8ac6 0x332617581d71569) (w 0xfb2396c72d0751 0x6844df4ce389ca 0x7cc4564ce58b7a 0x339e2f28cdc915b)) (q (w 0x3322687c55f13b9 0x4541a24d159dda 0x349e2588bae9a3b 0x6aa698c31718a1) (w 0x36a42444d438976 0x63c2e789e1069a 0x360457583e9199e 0xdd44d24489946a))))) (q (q (q (q (w 0x351e6a184891a6a 0xde46b583171e21 0x350c2448d351a8e 0xdec18b8b5e8913) (w 0x1226244837d157e 0x151c152c2a50419 0x8a41a780630bba 0x122624482ad13be)) (q (w 0x1df478885d31b01 0x18c1524b5f9b06 0xab44ef8547069e 0xa962448b5f0ba6) (w 0x36d41ba823d05c5 0xa9413582671b1a 0x3c4c48d423d946a 0xbbc43a808f0913))) (q (q (w 0x362c2f2805f1b9a 0x333c7888aeb13c2 0xde46b58319062e 0x8f61528a35047a) (w 0x8f41be8abf1b69 0x3c4211ec2a50bbe 0x2f6412181ff16d6 0x177c15689df0a8e)) (q (w 0x8f615285d9047a 0x214414481151cd9 0xb9c41788dd12a2 0x1241ba8d1518ee) (w 0x9cc56b42a58356 0x28944a8885113e6 0x1b3c520824711ba 0xa9455f8cc9062e)))) (q (q (q (w 0xa9611e81ab0092 0x34942b1862919c9 0x14f432584c10992 0x25441078993157a) (w 0x252c485887d1016 0x254c4aa894f12ae 0x1f0c57188dd144a 0xc5c3e2876d133e)) (q (w 0xde46b582ef0632 0xa9411e81ab0092 0x6ac024891a854b 0x2d92152c2a50bba) (w 0xa2434488511c1a 0x1e8c17282c30b7e 0x6740d081a90c96 0x22b44ee899f151a))) (q (q (w 0x7cc36787c50ce6 0x242c43e89511326 0x254c4a789571296 0x91c1d8862511ba) (w 0x8f40d5804906f2 0x24f41448b7285cb 0x192c3128d970c3a 0x1b3c3e28699133e)) (q (w 0x255c4a888511326 0xbbc2a388dd12a6 0x6ac25d804905ca 0x6ac5e482a5047a) (w 0xb9667389b8854b 0x33f21bacc550f45 0x3742120c2411a7a 0x9041bc44bb8bca)))))) (q (q (q (q (q (w 0x350462884bb0483 0x2af45b144c1854a 0xc646998bd118f2 0xa942ef84c105de) (w 0x21443bb87d08983 0x12dc4a944c990be 0x23aa3bbc97d126e 0x9ac1bf48ad91b2)) (q (w 0x290c69c84ba91b3 0x2af41778d408977 0x330a56bc94f144a 0x15f44d7853d0c4e) (w 0x2bae5728b991b96 0x189c442890d137d 0x2af42c38d790c52 0x3504177881f136a))) (q (q (w 0x103421c8aeb041e 0x39d456b8b451372 0x2bae3e2876d133e 0x9025afc5e51251) (w 0x2d7c5758311032a 0x130415284991a62 0xc4631487c68483 0xbbc40f89b51542)) (q (w 0xb92575c20f1a82 0x2bac75c8d6b04de 0x2d144dc87b1081a 0x25bc4bd89530d36) (w 0x904446891112fa 0x90615285df1a62 0x2b5c48284e11241 0x2d7c4cf8e751a62)))) (q (q (q (w 0x151c5ed86050f8a 0xa942ef82410bca 0x278c2348b4a85cb 0x26e42818cdd02d2) (w 0x17941728953168a 0x177c2a3823d0482 0x12ea11ec2a50982 0x8f6152823d157e)) (q (w 0x205c409853d17d1 0x67453942418962 0x12b417582e58746 0x15f412084bb8632) (w 0x1f143b684c70962 0x35043dc8cfc8483 0x265418c82e70952 0x177c11e84b10482))) (q (q (w 0x2fa2120c2a50982 0x255429e87c50eda 0x9044a789511326 0x13042ef823d0962) (w 0x2b7c2b34241854a 0x12b422783a30c26 0x1e7c3b68ad78952 0x25e429e87c30f8a)) (q (w 0x177c120897312fe 0x8f425882a50982 0x1db425d8efc8483 0x246c2f284b10f8a) (w 0x35043dd4adf8bca 0xc640b382e7154a 0x2a96258895b132a 0x2a942f28adf1251))))) (q (q (q (q (w 0x177c2a3824117b6 0x90611e82a50982 0x270c75c8bdb12f5 0xbac1d1819d0362) (w 0x266418c84ad1a82 0x12c42a3896f12ea 0x1f143b684ba9333 0x2b946bd84c71b92)) (q (w 0x2afc5218d390a56 0x8f425889990482 0xa9426085df0456 0x6ac0248b09047b) (w 0x246a11ec23d0bb2 0x8f40d580490bc2 0x36d418b8be28483 0xa9655f837d06f6))) (q (q (w 0x8f611e85e30481 0x373a120c3a3139d 0x14f456b44bb83fe 0x14ae18389a08983) (w 0x2bc055806f02dd 0x76e0ed81c09333 0x2c9a552cc1f0469 0x2c7251dc2ad1476)) (q (w 0x32c60e4abf8556 0x2e2c27f4adf85da 0x2344cc4aeb80ce 0x23bc2198b5d03b6) (w 0x1f6c55e8a33161a 0x131c47d857d1866 0x266643781ab1002 0x2c36412852111e5)))) (q (q (q (w 0x211a5a5c1310272 0x2afc4cc4b6381c6 0x1bc5c5815a9333 0x23b4290882502ca) (w 0xd425b5c86d11ee 0x21bc5b588f315d6 0x23ec2be8c330fb6 0x211c51d8abf1202)) (q (w 0x23b45a54aeb8356 0x2c325a5c86d11ee 0x2d2c4378137025a 0x23b451d890115d6) (w 0x6ac423886d11ee 0x6ac30087da95d7 0x20940b28e048c03 0x23cc23a85210916))) (q (q (w 0x2d2c43688f711da 0xc747004b0d9202 0xd441008e8c96d7 0x31240b28bee9717) (w 0x11845c5831d0076 0x24045a58601161a 0x2afc254886f1476 0x2bac25884b711e2)) (q (w 0x23ec47c81ab108e 0x2482300c23d1332 0x2fcc688499987f6 0x2d143c786250a06) (w 0x1ab2575c69b138e 0x6ac5758811060e 0x148440b46ad8c02 0x200c3fa87f31012))))))) (q (q (q (q (q (q (w 0x25c23f9c80d0fee 0x215c41989410a42 0x2c36442890d12b2 0x121c1a88d5b0cd9) (w 0x2ac43f9847517fe 0xeb451583a09563 0x2ac42308efd1697 0x12b425484c7101e)) (q (w 0x1fca407c4b11a66 0x1ee440781310272 0x1fe451d84a9163a 0x12c42638d33157e) (w 0x36fa356c1ab0d5a 0xd441a782090402 0x8023f9cb330403 0x28441a742019476))) (q (q (w 0x203e155834e8ff3 0x6aa3f9c7f30ff1 0x28ec5868ab195d6 0x18040d581310272) (w 0x4b45864bc98fe6 0x6ac51d8ab10eaa 0x4dc575875497b3 0x18043f98bc917b2)) (q (w 0x1a8c3cb4bc98356 0xfc5f74bd9833a 0xfe5c58a49063a 0xc7474d8b6b02e1) (w 0x2f6e742884c96d7 0x16ec0e086a310a9 0x1ee4245866d16d6 0x2c742548475198e)))) (q (q (q (w 0x4e451d8b0d17b6 0x6ac11e800b0262 0x2fa655f8a5090ab 0x12c425b87f310aa) (w 0x180635686011792 0x1fe2356c3fb1249 0x28ec0ee42018402 0x4c409c81dd90b6)) (q (w 0x4b40ee47f38356 0x8043f9878d026e 0x1b420eec6010356 0x8065a288ef0a06) (w 0x3aea300c9970e35 0x14cc34786d18872 0x1fce26380db0a6e 0x5940378e891bc5))) (q (q (w 0x140c284882510ab 0x2f2629b85330866 0x29cc05b823316c9 0x12f426187a51d86) (w 0x1fcc4008bc9096e 0x1f6c4f7807d010a 0x3a0c3ab86970eda 0x1a6c4f287c50d8a)) (q (w 0x234c42388f3024e 0x23b447b886d11f6 0x39f25e4c0450356 0x279422789f90e9e) (w 0x1fd425481270d36 0x131c7838d3319c2 0x6ac12a8ab10962 0x26b421a87f29563))))) (q (q (q (q (w 0x37c3cb8717143a 0x204442b8941060e 0x22144868959132a 0x37e02281ab1562) (w 0x35923cac7950bf1 0x262c18283010aa2 0x1e5c68884351312 0x1c443c789f90eda)) (q (w 0x95434d87c50e36 0x2bac25e84c30afa 0x248404688549563 0x28cc3f485030866) (w 0x24340d586c5168a 0xf45e38e888d8b 0x1bc42ac0a91bc6 0x10cc4dd808d02ca))) (q (q (w 0x1b144194bf392b6 0x1b160d5825517ee 0x25b43a78e7b0e01 0x2fcc2ee84ed132e) (w 0xc3a380c8e30a5a 0x1c04490430f84aa 0x1bf4254844f061e 0x49c36284b1096e)) (q (w 0x2ac447188571282 0xb545e4825501be 0x37e0ee81ab047a 0x12b42308b4b11dd) (w 0x12c425b86fd0952 0x3c9a362c8f90402 0x1bf425484ad08d2 0x6ac57584b1096e)))) (q (q (q (w 0x14644cb8a2c8e03 0x266427f4aeb8a06 0x2f2612a8aeb1333 0x12b42308b4b1241) (w 0x12dc37e84a917e7 0x1c044ad8bc90962 0x6ac11e80df0d8a 0x3a5c1d040df83ba)) (q (w 0x21542228441178e 0x14da362c06f011a 0x3dc25b8e690da2 0x1fcc34780030d6e) (w 0x1a5c4f780850106 0x1a6c4f28e830eae 0xc2447e46d1824e 0x140c27f83e707f2))) (q (q (w 0x23dc476853309c2 0x1f0c571869b0eae 0x12dc52e86fc8613 0xc2447747018962) (w 0x211c36888f30e02 0x23dc47681ab05aa 0x21bc05988d310da 0x77411e88fb047a)) (q (w 0x2ac40d5430981be 0xb5436888568fe7 0x238c4ac890d110a 0x204242ac9410166) (w 0x1e5c0ac830702ca 0x28cc38889971376 0x13f4062869b0e36 0x2154380825515d6)))))) (q (q (q (q (q (w 0x7743f98755047a 0x37e0d5830901be 0x17742188c6f11f9 0x28cc270843311de) (w 0x1db42be88f711da 0x167c5f243098f8a 0x13c4276852d0be6 0x167e26184bd0afa)) (q (w 0x167c47984690ed5 0x12a41d1844f0ac2 0x12c425b86fd095a 0x1e3c3a7876d0612) (w 0x23b434d89e50f8a 0x2c47d857d11ee 0x1c06087806500be 0x23dc47686d1108d))) (q (q (w 0x23f2368c0b310da 0x23cc4e48c9d0702 0x138428188ef0da2 0x32447b88ed168a) (w 0x1bf21c0c7c315c6 0x1b4625884b70952 0x1c0443780c90702 0x23ec46981ab05aa)) (q (w 0x1c945ee87968703 0xd641ab85050872 0x2d145198e830e22 0x2504380c69b0e36) (w 0x25644868885021e 0x37c1c08ab111c6 0x1fce0ee81ab047a 0x2ac43f981330c01)))) (q (q (q (w 0x8f40ee80df0702 0x1d2c4a047f38356 0xa243dc8d970692 0x25b458e876b03e6) (w 0x248422785dd0a8e 0xc3c37e852d0952 0x238c3f984b1096e 0xe0408781ab1562)) (q (w 0x2c11e81dd01be 0x2d740ed80aa861f 0x2434442870083b7 0x6ac55888e312b2) (w 0x250409786008e03 0x1d5406486d10e02 0x37c1c0810f1562 0xc3c0d5823d03ba))) (q (q (w 0xd647528b6881bf 0x2dcc1a382bf016e 0x244444689751dd2 0x49c367869912c2) (w 0x594362430f91ce 0x2142ee830e8703 0x25145cb8601924a 0x11447388ff0356)) (q (w 0x3562362c9e50d2e 0x20dc0b1835b1d3e 0x13fc28c8be70e03 0x1a5c42d86c50d5a) (w 0x8f447f81ab13ca 0x37c4b781dd11ce 0x216c30081628d5b 0x11447f81ab128a))))) (q (q (q (q (w 0x25bc4f28697021e 0x4cc380885a8c03 0x6ac4f286970c02 0x1ab408788e711fe) (w 0x18060ee80df047a 0x19245ea83c31aed 0x3b0c36885831466 0x2df42788505089e)) (q (w 0xc3c3d5859d16ae 0x214041876f1d06 0x251442d8b97024e 0x2584488888d11fe) (w 0x1a6c3d880b311ce 0x1db44f2874f0d2e 0x3ba45c7430f8f8a 0x25ec49285dd12ea))) (q (q (w 0x13fc27e83e708de 0x1b42356cb450a06 0xc3c356877708d6 0x3da187c78d047a) (w 0x158418386070946 0xf0c40f864917aa 0x1adc21f83910b06 0x1a0400187ab0e72)) (q (w 0x20404280830ede 0x1db4206885b02c6 0x2d143d886970e8e 0x1a6c4f287c51466) (w 0x43c0598911111a 0x1e3418780c90da2 0x23fc0d582d50c02 0x37c4b781dd047a)))) (q (q (q (w 0x776353887881bf 0x27b404484390a0a 0x1a6c3ab8a33168a 0x12b42cf8240861f) (w 0x12dc36886fd089e 0x64741830f0962 0x23dc47689ef024e 0x1a5c34d878f11a6)) (q (w 0x1f143b689e50e9e 0x12b41728c1c8483 0x12dc37e806b0b07 0x90447982010962) (w 0x23ec42387c50eda 0x806022800b11f2 0x1a443df821b0f45 0xc04241872718e6))) (q (q (w 0x262c55e89c7060a 0x1db43c7857d1312 0x1a6c3d88e750f8a 0x27bc00c830e8c03) (w 0x243447188571282 0x39d421a84390c02 0x1a6c3d88a33168a 0x18aa187c9e50d2e)) (q (w 0xdbc1b982c71be6 0xbac30282ef0c96 0x273c0ce854d183a 0x181e2be898b14e6) (w 0x2dc63983570689 0x1c9c296868113f2 0x6474184ed10f2 0x215c4a089ef024e))))))))) (q (q (q (q (q (q (q (q (w 0x2214486895911c6 0x12b422783a30c0e 0x12f426186fd0da2 0x8f418784b1096e) (w 0x1ec438880450016 0x27943a786970d36 0x1f143b686cf0d32 0x140c3008998861f)) (q (w 0x28cc5a284350872 0x12b41d186068d4f 0x1a6c3d887110016 0x1bf425887c50eda) (w 0x1b42356c23d096e 0x1bf4356895b17e6 0xc3c35384b1096e 0x222100c23d0402))) (q (q (w 0x8020eec43903ba 0x80606f8c690456 0x1c443d8876d0c0d 0x1802187c69b0f8a) (w 0x28cc5a284350872 0x2c9c58c89428c03 0x6742a6859f0bbe 0x113c1d18a73139e)) (q (w 0x12dc71884a9095a 0x1db44c486010962 0x27943e2878f0e9e 0x24822cfc57d0d36) (w 0x5042cf86078bca 0x43c115823d0272 0x1bf423485828b3f 0xc2425884b70da2)))) (q (q (q (w 0x9043e288f30eda 0x11400588fb108e 0x12b41d1830e8483 0x180425884b70dfa) (w 0x8f42cf82410c0e 0x19400580df0456 0x502100c20100be 0xb9456f42418456)) (q (w 0x294464086d1095a 0x180425884b70dfa 0x181c3e2876d0482 0x37c11e87f90483) (w 0x3b1c47942e58402 0x1804187cb450613 0x6435980f68b07 0x21347418cb310f2))) (q (q (w 0x1a5c495892f1056 0x130c25480f793ca 0x12c425b84c7097a 0x1f143b689890b06) (w 0x24ca2c1c2d50afa 0x2ddc254459f9d7a 0x250441985090b3e 0x43c09b812d0b06)) (q (w 0x80452880c90166 0x80412082e5047a 0x13f2100c23d01be 0x10ec04442418a32) (w 0x1a3c34387270d52 0x1a02044c01901d2 0x179449242e5816e 0x37e10080df0b07))))) (q (q (q (q (w 0x8060c480190c65 0x16a471185bf1821 0x8244bf89790a7a 0xb0c14482ad03d2) (w 0x1e7c3cb834f06a2 0x1f0c38d871115c6 0x70c4b488950d36 0x22d44b9896b1716)) (q (w 0x3a82104c7f912fa 0x2e3423f85810afe 0x1d5c21e89ed0bf2 0x33ba2cfc69b0f1e) (w 0x206406d83030ef6 0x27bc04289290702 0x25a448a889510be 0x25f445a825512d6))) (q (q (w 0x240c1ab8359008a 0x167c3f8894911d6 0x25a448a88951292 0x1b3c52089e50d2e) (w 0x20ec38d835706b2 0x1e5c12a88eb1ab2 0x240c4be869b0e22 0x24a21c0c8b5047a)) (q (w 0xe0428c84ff07f6 0x22d412a8d591076 0x23ac11e890312fa 0x8f4481820912e6) (w 0x2abc6ec438181be 0x1e240c482350b02 0x3a0c041876f0ef6 0x225442f812713de)))) (q (q (q (w 0x1e3c0598969122a 0x29044f286970d36 0x1c6c1ab83590d9e 0x240c45a825511d6) (w 0x3a8c5c7459f847a 0x25fc49483f912f2 0x146464e886307ce 0x356441d859f1292)) (q (w 0x8f448188b504aa 0x8241c087af11d6 0x37c481897312fa 0x16041864209847a) (w 0x37c5af8208861b 0xe0605c8af48413 0x1a420eec43d03b9 0x146441d459f86b2))) (q (q (w 0x2d1469384ec8c03 0x1582303c9e50e9e 0xd5c30586910b02 0x2f345b2845f06b2) (w 0x13c026873d09e2 0x77439388790f4a 0x1db44f2874f0872 0x14f464d41dd8f8a)) (q (w 0x25fc2278ad709e2 0x26e42588c810952 0x64303850503ba 0x1d3c3cf876d13de) (w 0x1f0c3e28e830d2e 0x25a448a889513ca 0x1264059823d1206 0x3bc70941dd824e)))))) (q (q (q (q (q (w 0x25a448a88951276 0x20ec4a485090c0e 0x25f4098813910be 0x824022810f01be) (w 0x10e425a89b888bf 0x1c445ec82348c17 0x2dcc38186ff145e 0x3a8c12a8b1d0512)) (q (w 0x25e442f88eb116a 0x8f4481845f1292 0x37c5af80df12fa 0x28f2319c0df1656) (w 0xd6c42f85251736 0x8f448188eb1076 0x117c31981330a4b 0x117e104810f01be))) (q (q (w 0x181c319ce471275 0x4dc41d89490a12 0x117c3d7810f025a 0xa72353c20901be) (w 0x2d9422b86a986ae 0x13c02684f1179a 0x1c9439386f10d1e 0x18cc4f780ef0a0a)) (q (w 0x182c34b874f10be 0x225449d89e51d06 0x2cc0878969122a 0x1eba305c94911d6) (w 0x82406f845f163e 0x18cc11581dc8c67 0xb544a4860b10be 0x8f4481897312fa)))) (q (q (q (w 0x23ac104845f0f5e 0x14920eec0df0d4e 0x1ebc35381dd025e 0x82408780df08be) (w 0x77624a815c81bf 0x37a104c8871525 0x12141de445f9a32 0x18f21dec475072e)) (q (w 0x175c41441dd83ba 0x12dc5a285258a12 0x2ccc63481ab17b6 0x5e40bd86128c17) (w 0xe94393868f0c67 0x115c29380ef01d2 0x7a42dd85aa8d4f 0x58c1a8866b09d2))) (q (q (w 0x1a9c44889771d5a 0x2b8c3d087470d2e 0x1f144cf8e750f86 0x14cc28385050a06) (w 0x1c72356c9e5143a 0x149c07780e90786 0x1d1c356888512e2 0x1f144cf8e751466)) (q (w 0x287429985070a0a 0x7a45c446ad93ca 0x14f41a8866b0d67 0x1ab44998939126a) (w 0x1d1c29989ab0a06 0x1f0c57189e5143a 0x6443598cce8d5b 0x14f4359cb8b06a2))))) (q (q (q (q (w 0x24c449c89350d6f 0x2b8c35684b71266 0x2ff402281ab0f86 0x59405646ad9666) (w 0x182c2e986ac8d8b 0x2462305c45f01be 0x1bfe06f86ad8bae 0x130441c460b8c16)) (q (w 0x2d1430384b1022e 0x39443b687a10a4a 0x31a40d587c5161a 0x182c22f80df0ba6) (w 0x240435b88fc8983 0x1aca292c8f911f6 0x1f0c571853d1472 0x6440ee86688d67))) (q (q (w 0x1fac0eecb8b00de 0x1fba380c50312be 0x1fa2381c96703ba 0x1c0c359895b03ba) (w 0x140c2928cc50e02 0x6ac3e18ae3168a 0x28d435b41dd847a 0x1fac36288128d67)) (q (w 0x333c2fe85ff0d66 0xd3c02d80610542 0x131c3e18ae306a2 0x121c0ae405b998a) (w 0x1bc25484750916 0x1ace00587ef0bfb 0x1acc02d85fd0fd1 0x7742588525198a)))) (q (q (q (w 0x8f40d587c315c6 0x182c22f800b01be 0x176406f405b8982 0x37c2e9805b03bb) (w 0xa4a02dc6ff1666 0x16c3fc429388ae 0x24044e188fc80b7 0x1a9c425445f91f6)) (q (w 0x149675689ee8983 0x17f602d800b0ed5 0x37a1dec3bd0855 0x7742fe460b8ba6) (w 0x1ace59789f28bfb 0x1ade47e8529108d 0x1b1636786991da5 0x2224487852510b1))) (q (q (w 0x175c14488d70d8a 0x151c302800b1c2a 0x1f144cf8e750d2e 0x6ac37e84b713ca) (w 0x1b162eb89208a4b 0x13a455d45258a4a 0x13a628181f316ca 0x19a2292c23d0a49)) (q (w 0x2c7421587018f72 0x2d1428180df0bae 0x13a627489228e07 0x212a39ec5d711ad) (w 0x175c2748607024e 0x149458e82890e7a 0x1f0c57180df0bfa 0x37c2ec805b0356))))))) (q (q (q (q (q (q (w 0x175c21544e98c16 0x1b0c4254525907e 0x249c22b89230982 0x1f143d0874f0bae) (w 0x141c28287b11cea 0x1bf434d87570a66 0x37c4f287471356 0xf12260c23d00b6)) (q (w 0x25c453885270786 0x1d1c37e89ab0982 0x1ec473a853713ca 0x1d5c29985070a0a) (w 0xf1602d823d0d36 0x13a41e2852514a1 0x3c9c36843c581be 0x12c425b86fd095a))) (q (q (w 0x16e02d823d078a 0x21d4157883f0c45 0x16c06f85470bae 0x16e0ee860b09d2) (w 0x1924692836b1a1d 0x19ac31285bb1db2 0x1a6c3d884b70cd2 0x7760f987c315c6)) (q (w 0xc0418282490175 0x2e943df8af1068e 0x174c4a181f303ba 0x1b3c5a286990a06) (w 0x12dc30288db127e 0x23cc16a86fd0dee 0x16c37f40bb9282 0xf160c0834e80b7)))) (q (q (q (w 0xf14260c06706a1 0x140c27e84ff180a 0x204a1e2c05b168a 0x3634309853d16d6) (w 0x1df451a828914fe 0x1f143d084b1069e 0x256c01f899489d3 0x121c28c892709d2)) (q (w 0x8f428084ff089e 0x175c2e984c70962 0x16c1e28be90982 0xfe06f85d901be) (w 0x1daa1e2c0cb05cd 0x2d1428184fd107e 0x1daa260c03f00b6 0x12dc37e84b114ba))) (q (q (w 0x16c01f823d0982 0xb9a01fc0df0bb2 0x2f5c17784fd0e02 0x13f423486fd096e) (w 0x8f402d803f1666 0x1bf423486d08983 0x13042818b45096e 0x8f402d803f1666)) (q (w 0x20cc353881a807f 0x14244d588391056 0xfb42d6405b8a0a 0x2243438a9f0e66) (w 0x58c28580ef01d2 0x213c416892b0a7a 0x21ec4a089471286 0x1d1c34b805b1212))))) (q (q (q (q (w 0x2b8c3e287a113ca 0x2d144dc840d0f86 0x2262eb83bc80b7 0x2f5c182830100b6) (w 0x2d143d885031cea 0x114098830f0d36 0x37c11e8a51021e 0x16e06f85d3007e)) (q (w 0x2d1428189cb17ad 0x16e01f805b018e 0x14243a780b909d9 0x241c41589e501ee) (w 0x4c404480f79256 0xfc08782d514a2 0x12f426384b701be 0x3da044c05b0986))) (q (q (w 0x224064812d0952 0x12c401f810f05aa 0x130c25e84c7096e 0x4e4528405b80b6) (w 0x16e01f805b026e 0x16c06f85d90ed5 0x2262ec8b1c80b7 0x22207bcd1f0ec1)) (q (w 0xfc06f805b018e 0x7cc0ee8bcc80b7 0x44435886f0eaa 0xc3e03189de83bb) (w 0xfc5a180c914a2 0x3b6a260c54700b6 0x76c5c988d70d66 0xbbc0d585d705d6)))) (q (q (q (w 0x16402f86b717ae 0x43c2a381dd1c2a 0x10cc36789d31482 0x2ec5a285031372) (w 0x2ee37e84b70356 0x188431289cb1db1 0x151c05d80c70192 0x37c11e85d90dfa)) (q (w 0x2ee260805b007e 0x1c0404441db8e06 0x37c28186d10113 0xfc08780bb0c0e) (w 0x76c260823d0dfe 0x16a05dc0df0bb2 0x22427d41db9476 0x2d1428181dd00ca))) (q (q (w 0xfc05d84b7021e 0x6ac37e823d01be 0x188a044c23d03b6 0x2c1a0edc0c70192) (w 0x19427d81dd8a2a 0x11a42528a850302 0x151c05d81db0112 0x37c2ec803f00b6)) (q (w 0x1164729403f8c16 0x2262eb892880b7 0x12b205dc03f01be 0x11d458744c1805a) (w 0x522274c0070e46 0x35c0ae4149800e 0xabc23686228a4b 0x2c09c875e8bfb)))))) (q (q (q (q (q (w 0xfde1fb84fa8c0f 0x182e1cd84151801 0x18863cb82551461 0x150e2a18ba10305) (w 0x2d22353c46b15b5 0xfec30343f787ee 0x3762bb80dc8d67 0x27fa2bbc2751b9d)) (q (w 0x1ade466896f034e 0x2a4057822500f5 0x1ade35b88b08def 0x197459d83310c39) (w 0x1bfe4b183a08663 0x362380c0c501ad 0x366082810b059e 0x13b2167caab1171))) (q (q (w 0x377a276c035024e 0x2dc3764703943a 0xd40d386e28e97 0x1d7e2ca8c448dc7) (w 0xaca3d7c4ed1095 0x155c58d47f388da 0x187419287f28ff3 0x1fce5ca865d0c36)) (q (w 0x2362416c0351689 0xecc59b483f8652 0x11e448e83808767 0x14d42998e830792) (w 0x1d3450e891b0f5e 0xd408e87c313ca 0x126453486050a06 0x12f41c087ae823b)))) (q (q (q (w 0x1f0c5a28e830e9a 0x212c5e381270782 0x246c48e891f1252 0x29a430285030932) (w 0x47648c8035023a 0x1a221c0c3950a5d 0x9541b6452f8602 0x21560ce802e86db)) (q (w 0x38fa443ca81178d 0x19fc47f48b1890e 0x221c45848b58cf6 0x18bc32c85570952) (w 0x3b8448d411d823a 0x1d3c3d78918910f 0x1ebe443803513ca 0x22c62cd8b910c05))) (q (q (w 0x236651286771af5 0x140c254844f0f5d 0x3a8c33b89508f5f 0xd419c81ab03e6) (w 0x256e2e987c89213 0x26dc01a87c91e19 0x5a46b1495f8f92 0xe8424384a692d7)) (q (w 0x151c20e858f0ad6 0xc942aa8bd316fe 0x155c32c8b3b0fe6 0x4743d7862f14ae) (w 0x345c477411d8672 0x1ebe4f488fe8aaf 0xdca3f9c82d1235 0xd45bc498998e2))))) (q (q (q (q (w 0x265648d811d110e 0x1dfa4ccc0350a65 0x4744ca862f091a 0x4744ca84d11352) (w 0x2c9c2608a3a823b 0x20a4659884a8983 0x1fa40d387d6932b 0xaa40ff87ba9357)) (q (w 0x22a65fe88a8936f 0x155e48d8efd0aad 0x26de1a889b7069d 0x8324e5c44f16e9) (w 0x2c9a4f2c06f00ea 0x4b40bf49e9837a 0x28c64ef8b3300c6 0x27f4096817f0699))) (q (q (w 0x28c2454cbfd1152 0x59c19a4a3d93d2 0x2a4e102817e950b 0x12a2555c2f91649) (w 0x37a2558c487091a 0x233255dc4870926 0x1bca56bc96f034e 0x47446b4adb806a)) (q (w 0x1f1601a87c495bf 0x12f43a680e71c35 0x2d143e18e830792 0x212c08b80350de6) (w 0x247448c89291052 0x181424c86f39236 0x1d3645e850314d2 0x1bce24c86f31179)))) (q (q (q (w 0x374c3cb8aab0e25 0x2494490857d117a 0x2492389c9291d6a 0x24a475587c38baa) (w 0xd42f181ab006a 0x3a9c1b74aeb917a 0x93c12487110df2 0x374c4c3869b0d9e)) (q (w 0x247443989291d6a 0x4742ec81ab006a 0x2bac3a68a69028a 0xecc454411d806a) (w 0x29a438985571142 0x2f1c28e8503023a 0x2bac3a68adf146a 0x122208ec8ef117a))) (q (q (w 0x3a2c0bf4489806a 0x185c1a6834f040a 0x4041be455788da 0x138c1588cbb06f2) (w 0x1dfc2ab84a90c46 0x28d42a58ab117f6 0x357a080cadf023a 0x257a2abccfd0762)) (q (w 0x9d4780469b806a 0x106420e88b104f6 0x2ac42f38bfb0a3e 0x1bca367ca350a8e) (w 0x1b3c2ea87c90c0a 0x2b7c08e85030202 0x16bc30a41018702 0xd45a345af8b6e)))))))) (q (q (q (q (q (q (w 0x11b430b8ef88c2b 0x20bc65988508d9f 0x1a5c50e8533127a 0x9e45c982370dca) (w 0x138c50b8379048e 0x373c36784a90962 0x104c2dc81e90406 0x1f2428f877f083a)) (q (w 0x16bc5fd86350702 0x4042ef85d30356 0x47456f8a350a06 0x3bf43f94101806a) (w 0x14ce281891b110e 0xdf450b821f1651 0x14cc0b38b510766 0x28d4080851d178e))) (q (q (w 0x15da080cadf023a 0x77c224411d84f6 0x18bc558877e8893 0x155478c45338202) (w 0x308c54086588aef 0x2f1c28e862f146a 0x4060808533146a 0x17f4599887113bd)) (q (w 0xc3c599453399ee 0x27a42d7ca51061f 0x16ba2dcc10115be 0xab42dc85e719da) (w 0x14ce0808adf0a66 0x17f42a185710855 0x14cc003800b08da 0xecc58945338202)))) (q (q (q (w 0x33b463383a1041a 0x28c44ef8a35061e 0xab455d85330a3a 0x1302299c10115be) (w 0x2451d454389c6 0x150c18982e7063a 0x176c28f839d0bbe 0x376c55d82ad0702)) (q (w 0xc4e0808adf0a66 0x93442b84c910b5 0x12c40538b930a76 0x130457e80250052) (w 0x319c0f488a1164e 0x277c087814b02a2 0x177c51e8b331462 0x2b7c6ed85d30626))) (q (q (w 0xa601a81010a66 0x12aa189c67711b9 0xc642a3857509c6 0x1b3c54585fd1882) (w 0xab43bf83811df2 0x28845f143199576 0xa418c8e17054a 0xa960808adf055a)) (q (w 0x81c2e985db0451 0x2b7c15282ad069a 0x60a014c1010052 0x11b43cc89e9061e) (w 0xb9a114c62f1bd2 0x8a42a38ddb1b86 0xa456f8799055a 0xd43d940298202))))) (q (q (q (q (w 0x8a601a84a28203 0x58a152c0350a6d 0xd44f64163806a 0xc7601a84ee8633) (w 0x14c2251c0350a69 0xd427844c1806a 0x13be01a89f889c7 0x26d2278c0351459)) (q (w 0xd43394531806a 0x14d601a8b648a67 0x127a0d5c0350355 0xd41d5449f806a) (w 0x14de01a89b88757 0x270a2a1c0351861 0xd461f4571806a 0x16be01a88268aeb))) (q (q (w 0x2e322dcc0351a5d 0xd44e345fd806a 0x1b3e01a89868ce7 0x2bc2379c0351465) (w 0xd43df4713806a 0x1e6601a8b8e8e9b 0x39623d9c03513b9 0xd473447bf806a)) (q (w 0x209e01a8a3e8fe7 0x2f32438c0351d05 0xd46ac48a9806a 0x257e01a8ee49163) (w 0x1c6a4c3c0351d55 0xd4717471b806a 0x138601a84e0936b 0x9324dcc0351db5)))) (q (q (q (w 0xd4024424d806a 0x270e01a8abc8093 0x8f240fc035103d 0xd4264423d806a) (w 0x1e5601a87948993 0x82201fc035007d 0xd422f4209806a 0x37e01a80de88bf)) (q (w 0x2a6a0e5c0350395 0xd45eb49c7806a 0xd601a80ba93bb 0x2ee33d844312f5) (w 0x37642080dd1085 0x212a4f4c02d05d5 0x27b648b88bd01e2 0x27e642b80f11191))) (q (q (w 0xc9461d4a219266 0x28d425d4a2d86f2 0xde468d8a2d064a 0x12fc26287268977) (w 0x28ce2f181aa9463 0x34f432e4a3d9bba 0xa8c1734a3f862a 0x2ac03a816e8547)) (q (w 0x128c20885f694a3 0x29a621a87570f1e 0x166254dc43d0135 0x4540b14a819502) (w 0x2aee06d868e9563 0x8d255eca1d0549 0x71c2914adf838e 0x8dc05a8051003e)))))) (q (w 0x274c52081630472 0x294405745238586 0x2bae0f9898494a3 0x381a2c5c1d30b15) (w 0x148c1b84af195be 0x39e2291c71906e6 0x57ec7191482 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(11,1188999232510689289),(20,1094496220117393614),(26,9150620989088540393569),(31,74961887142613322904313953),(36,869295341987176495),(45,19109680895795185690677187267669344262),(46,544759813611972031365770264710),(52,8744666513181148037259),(53,1094500068475199642),(60,66498447125093785481150608),(68,16644972664),(93,9187568525928710422625),(94,117660227911766),(96,134700644655253),(102,38688024574646132289126426),(104,8117409665079062012051),(108,65289816399338940839116936),(110,14362787992),(111,74962256289190918019350625),(122,289712427268387664956875931682),(123,1589867983831310392),(128,38690090862204860565749816),(140,2434136767347830231678982132613144),(141,1085492868750647441),(142,8892357570357997478059),(148,122407096840672632358789126),(149,616566683599825468032627966121),(159,119859250954395),(160,12885426222),(164,1089990971020664967),(177,157232243359758),(182,128657693171867),(185,80273610948643),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(205,11585037196439035723823),(213,1425454),(214,1324114368627277863),(215,10847144912192706764806),(223,1035929631336022183),(224,1035923583082487942),(228,136902150955161),(229,38690090848694061415014456),(237,133605830647955),(238,1026942225773945042),(252,163425616307353245215308726278),(253,10994736874783114616842),(254,10994736881380184383498),(256,2028404384168011874736454016057359),(260,576496490189807633),(261,1053944579064430763),(262,1053937981860438154),(276,1540279456911474758),(286,136352395354240),(288,120410617389210),(294,1771099123350428139534),(305,2271877479334687806636249575604240),(318,8892294512816187121750),(322,1080969475564880016),(323,8412701700842472407194),(329,111829881547431942942285874),(333,1338782651207984607975840436797446),(334,11289920813158069854226),(335,2312442300355490579888528234397714),(337,101167352160403),(338,1585337444088873040),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,1089973376486105234),(350,168229171830835),(354,1819518574713471015),(359,9150449851754151936057),(368,8855504605810728960144),(370,14351864154961265901574),(388,8043645193034236928064),(389,2028399433919380983149711151349784),(390,41208502038291017242015732735114838040),(391,133603213631627),(392,20106946762928426961919654196513439778),(393,102263239417914),(396,1585329197751664657),(398,1558296054712582170),(403,1121529912375025817),(408,616567893005251421378190950552),(417,136905507037357),(426,8634112159971199967296),(438,96718788444595699669467183),(442,13577902583087346016304),(448,121510666248348),(457,14794739153262386675778),(467,1121521666306441416),(468,1468220762355195910),(469,103375185313602399407587400),(472,134156526633137),(473,8412683683695116361863),(474,127008090284239),(476,8523328107792261324935),(478,73148498570861901555843206),(482,116010826260627),(494,1121526064889864376),(497,1049431081818857606),(500,9150675063626861543596),(502,1486237360156401674),(503,1486246156249423882),(507,8634067138824709456011),(511,599233709292125307270466224332),(515,1630361895557636173),(525,8966135548799832473746),(532,75264598469620856327176375),(533,1035946125889749126),(534,8486488680436113498246),(545,16712081601),(548,9187573055373639557289),(550,8633913996085943459883),(558,12470404365078758055954),(559,599233709660938544266187636774),(562,118211795427475),(580,74962256289203563611160632),(587,1094492921246490777),(591,4169450602750334599185),(593,1585337444088905808),(594,1094498968963571890),(605,75264561364439886183399599),(608,1585320401323098192),(612,74958713987363625830318110),(613,1121529913180356765),(619,128103306305670),(623,136354006220952),(624,2596448045215476163395107301294146),(625,1558295504352788506),(628,1089990971021189255),(629,136354006221005),(630,12765561280206010277919),(631,124523824041332732282282032),(632,3579082729848245289008),(633,1094498968963571893),(635,995407130629849244),(656,21269980657280401574366061467044929565),(657,71947061667895796566125446952206458894),(658,544757696995541912651406917772),(659,12618090910408166268998),(660,40379195047750879291899890658758221855),(661,36574175471422335386771481),(663,960678044181140015910979174434),(664,576527280542253112),(665,3473536),(666,576493191252230170),(667,70375254458448),(668,1950085030084952078),(669,1080969473349263407),(671,194620672491619),(672,194621209395299),(673,12765561280206010277917),(674,75264487744095128357609640),(675,15705358563),(676,1090000867967975594),(677,1859759),(682,124806650757288),(683,74962403908207545475842200),(695,8597223188624259350711),(696,4722884455657577693222),(698,576524531696156754),(699,9187573048773214306472),(700,12765583798204147130397),(705,16107561072),(708,13282160193960348811304),(709,297137347494716231541116469282),(710,13282196226605859799080),(715,75264598406561664846864536),(716,1080992019110232232),(717,74962293209714411527602344),(719,1012665177679282912195445588002),(727,4464634536726706651192),(732,436884901674221593),(736,1630424025011150946),(737,1639371844329504812),(738,136905305702581),(744,1080994218401956012),(766,70375254491216),(768,1117014218320576540),(771,8929210537655118815371),(773,8929291605748087439565),(778,576511335945879578),(780,1117010919316668568),(784,4169256925423617753102),(789,931043344366741608341088698420),(790,1675405039931916340),(793,203417369329699),(794,133605831139541),(798,1117027414004367540),(817,1121526614914212056),(823,8043618171433854951451),(824,73450582456316567458594962),(825,544999334170386520),(832,14351864145614343323654),(833,127005942538415),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,963869287847886934),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,38689795660247138023440432),(843,3514655),(844,3547451),(845,9150666037730405523548),(847,2203913),(848,3350793),(849,12282282041),(850,3350797),(851,990912328974688403),(852,757653760826863226768471777298),(853,3318031),(854,16175022170),(855,3514641),(856,3547409),(857,8929210537655454359691),(858,14462634693044667039750),(859,6288141257870824840332470433357874),(860,963849490866233359),(861,33853944681719847509622818),(862,3383583),(865,12765628834200420605963),(866,16175120486),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,1085485171967402070),(871,66524816007216),(872,7748497304349169164377),(873,10884029392041627942946),(876,11031603344631304355874),(879,3383599),(881,4722830383870988599310),(883,316946806048744545341571121166),(885,1121528264047395029),(886,282280554095039643588122443794),(887,1666430276136091730),(889,66526963761232),(890,38689205310399632647012378),(891,515044717463179285298995609736),(892,3547447),(893,11879686237),(894,117660630597718),(895,1080980472493310064),(896,954879131560116373),(897,2891904),(898,133057081778349),(899,1639371844329496620),(901,8117382631936224346265),(903,1974318),(905,4722848401019082522671),(906,1053944573828915243),(908,3547457),(909,62126769537071),(910,2028448957264014187361744988487686),(911,3187015),(912,14647165200672710262850),(913,118211795869831),(914,14942313105852063088706),(915,15052993570294320398402),(916,3318091),(918,1837515931799576582),(919,3187019),(920,3318099),(922,80273610948709),(926,16174759994),(928,80273610948638),(930,3449175),(931,3514711),(932,936862535235256395),(933,34458075451054643992690728),(934,70373106745392),(935,3514715),(936,247616118703174372530829410332),(938,1035908187906162790),(942,13023977838920633810992),(943,1121528812863414441),(945,1089951383434608754),(946,1010270902122921203043815292947),(948,121510732496924),(949,73148498426729119146459270),(950,3449191),(951,122406174417886809864421391),(952,113648177151315388454928472),(955,1117024663345430617),(957,2089335797133173826439968242941962),(958,136355684163757),(959,134155050057884),(960,3481963),(961,16616688747293212372292601788047179791),(966,1080944184179867760),(968,8855274904080005603375),(969,36574286196933771584536624),(970,38689795660256485415977008),(971,1441214007528063023),(972,4722884455657577725994),(974,111829918476942290041921591),(975,3416435),(976,3449203),(977,13577348635934797389872),(978,30226318708690562383929350),(983,8855301932278463569979),(985,576487143736950822),(986,118211594215559),(988,136355885244595),(989,1026919683100868776),(990,11806492703664504242205),(991,9150404786065225777182),(992,8634062630277010899082),(993,15503835248),(994,3440768),(995,2454431560583041301546289728946210),(996,16644964481),(997,1053945129088696492),(1002,1026942225236975816),(1017,38689205310399632579715103),(1020,9187577558973267247304),(1021,16712098012),(1031,102816619380883),(1039,576527279736946744),(1041,65889888668765151050661916),(1043,4722830383871055749134),(1046,70375254491224),(1055,869290946692645017),(1056,117659959230495),(1066,891790800672841767),(1072,136903627759817),(1073,1094495670428213395),(1075,601707171482019217629267410998),(1077,837749804301860922),(1079,864771402066083904),(1080,576514084724908058),(1082,113259496685702),(1084,14315123807345938333762),(1087,1878064824006098994),(1088,116011027546259),(1089,7822338331537795268742),(1091,16644685953),(1093,2028404386284037923462673126735878),(1095,133605831188693),(1097,133605831123122),(1099,11806461178466844139537),(1101,1089990971155439762),(1102,112443752355270242096283730),(1106,1067478470241165512),(1107,1089991520709730461),(1108,576493741612023834),(1109,8966104026902922125513),(1110,1117010367815032890),(1111,136903694680245),(1112,436884901942657053),(1114,131954281291873),(1132,1116991675178483841),(1136,837768498281513018),(1156,9150638998538911440939),(1197,16644923521),(1199,130875075058983176161673230),(1205,106114617417873),(1216,1094495120471548102),(1217,783705507583754289),(1218,1639370194860736556),(1219,544997681681326127),(1220,96723215973969597569703984),(1221,196819561537571),(1222,1026940026280878284),(1223,11142049619144025038865),(1224,2629919),(1225,1117019159009239136),(1226,1288142753595351054),(1227,8486340029205837258813),(1228,1585337444088905816),(1229,1950129011758137392),(1230,12550815771),(1231,3449209),(1232,36574175471422335386845231),(1233,837722313356206107),(1234,869297544769233068),(1235,1026940026482163865),(1236,14832697501),(1237,8486322008206566809616),(1238,12986944725439260139551),(1239,13872496542763753201752),(1240,8486484160886587252763),(1241,8043483056850581823504),(1242,4722884429816101527578),(1243,8966144543353965183130),(1244,86446830160559465074343983),(1245,8855473062466563088465),(1246,1080943081916342302),(1247,2028448957264014187371642338213922),(1248,3481959),(1249,4722911480553876947000),(1250,14765629643),(1251,4722911480553876881456),(1252,1058466873409683663),(1253,118761684885575),(1254,1094495670428688586),(1255,13208413754460270772294),(1256,1026937277300465809),(1257,3547423),(1258,13614057440757258764296),(1259,269902968788123804504984715298),(1260,11142297321521979711530),(1261,101167352111239),(1262,990862294886580280),(1263,133603213631658),(1264,1067478468093370536),(1265,8855419025868775497821),(1266,8633859946850014077069),(1267,32342123274879160088256529),(1268,109413756493959),(1269,13208693013371295645766),(1270,14362984630),(1271,1288079525166702606),(1272,11437499272096421175334),(1273,11142315338119512449038),(1274,13577380161131182161968),(1275,911162559004888571988586995760),(1276,126456051843159),(1277,7637848342013284106256),(1278,1094477525801844870),(1279,11437526296992653131814),(1280,1892382),(1281,14430118089),(1282,131957100216437),(1283,8855306450726129352848),(1284,1053939631262097546),(1285,837771247731761298),(1286,16375980203),(1287,2629947),(1288,842273747645841542),(1289,1121523864993988761),(1290,136905506832562),(1291,869297544836251801),(1292,963850593868234838),(1293,6752269527285920596104),(1294,3514721),(1295,2892097),(1296,126458199982182),(1297,3416379),(1298,98967590600800),(1299,12212194965348715659298),(1300,120959232483488),(1301,120410416455834),(1302,75264561364439886183399594),(1303,3481903),(1304,123314123386405014953541657),(1305,1892398),(1306,229),(1307,199018786103370),(1308,1876188),(1309,8966153550553756844166),(1310,11806956609064363630652),(1311,1121515066753458342),(1312,3547439),(1313,106114617548960),(1314,9150548936445525671993),(1315,127005875388591),(1316,125359158419656),(1317,1117010367546597430),(1318,1121530462063755417),(1319,1116998272918749241),(1320,515041091276092816812334497928),(1321,136901480038553),(1322,869297544769192109),(1323,136905506881720),(1324,12550815883),(1325,1589797059895279630),(1326,120411020517523),(1327,11806425149669825175577),(1328,136905506963634),(1329,38688024574640084908032014),(1330,136905507012824),(1331,247606446115881701997610811420),(1332,15200693639617891115056),(1333,132504104575136),(1334,990912328639307915),(1335,8486484121853924925523),(1336,8929260079443331440723),(1337,13208413754460270542886),(1338,29922832695026112912244742),(1339,1053905541636317214),(1340,1035937327380496551),(1341,1053905541636317280),(1342,132504104665261),(1343,116560246309013),(1344,1080992019110355112),(1345,981870487116439579),(1346,614076596982460083579682824349),(1347,1035930179346415643),(1348,16711983288),(1349,102816686727315),(1350,3481969),(1351,1121523865128444088),(1352,1116994424628682904),(1353,842269349062525062),(1354,7933032288086968565895),(1355,8486484158686758821927),(1356,102816753819802),(1357,82211125134830995513655304),(1358,2028404384168011861222355525255174),(1359,2170465435547780508135207559380998),(1360,113643749955256794804297784),(1361,13208332681418425950255),(1362,91281500304216125042147366),(1363,11142315338119445266446),(1364,1630414672786972770),(1365,8539496120686536751460355525763110),(1366,14429134919),(1367,9150422825756194070571),(1368,1288061931101593614),(1369,11806492734451232464944),(1370,599232499111769452597506064552),(1371,120410080518298),(1372,1896072624640639014),(1373,123615100178952994213150726),(1374,1932114615396401232),(1375,8486344547653704114310),(1376,1802357),(1377,1089992620221554834),(1378,864757652734271518),(1379,1035927976296177703),(1380,1026941125658230984),(1381,986406529451647123),(1382,1117027414004408500),(1383,14765433011),(1384,13651581469692323971154),(1385,1121529913650462902),(1386,8486470663288825249975),(1387,8855473083357954695207),(1388,958557),(1389,66526963794000),(1390,8412701696994047139994),(1391,11142090152090762821673),(1392,11585073225236054728730),(1393,3416427),(1394,1035926881885814886),(1395,131951596798039),(1396,1089992070465740946),(1397,110016271317445334008168491),(1398,8929251073900928401563),(1399,9187518998431128805529),(1400,411078048925822023393198867443441444667426),(1401,1049465171377447046),(1402,282280555275775397087943393298),(1403,8929215044004330725581),(1404,13577871088677286715472),(1405,1080959577744744497),(1406,130872972058111075510771726),(1407,12349530163),(1408,594281947880267333963476230187),(1409,118761685901513),(1410,1094495120404332698),(1411,1026942225505468620),(1412,1974368),(1413,936862535503896711),(1415,118211594543239),(1416,1035947225669755014),(1418,7084387452663326171179),(1419,1040449725315375251),(1422,1035928531555958918),(1424,1925216),(1425,9150454355355659141272),(1427,133603213631654),(1429,16644923512),(1430,990912329109119178),(1431,95667175825457),(1432,1121530462131003561),(1433,133603213631642),(1434,133605361385687),(1435,1026938926232289433),(1436,123616539322239865447612450),(1437,136905573990569),(1438,14430126281),(1439,6715398548333900587023),(1440,13651113095330943262770),(1441,1094498968359362743),(1444,8634067138824709456076),(1445,68916852360328629752225946),(1446,7505387856700126030729720984199195),(1447,62871485144761566481203340),(1448,106115221397657),(1449,134702725243050),(1450,61479228978961233119319965065135325250),(1452,13577312604388663763017),(1453,109412029908191688335450154),(1455,16644431992),(1456,1998941),(1457,105558955261977),(1459,132504104665257),(1462,1121529913046130869),(1463,136905506963666),(1464,136905507045596),(1465,94904624852840169098043423),(1469,1080992019110232231),(1470,12765561280205473407007),(1471,16712098028),(1472,1058466873409683661),(1473,15838650461),(1474,16712040629),(1475,1121530461929537689),(1477,8412557571358463312011),(1481,113259361722383),(1484,1089970077414260850),(1486,12953452601),(1487,120960976576539),(1489,127008023134343),(1491,113262181187611),(1492,1666466560019808338),(1493,1630433370859986986),(1494,2271889873848535090615370251567138),(1495,14497275987),(1496,12550619187),(1497,106115154288793),(1498,12953321521),(1499,66498742309027761852973196),(1500,118211594018951),(1501,1933405),(1502,16174915677),(1503,16309256373),(1504,16175038669),(1505,16309256405),(1506,7627077366491404415415201427030088),(1507,125359158263965),(1509,1094498968963309715),(1511,1121523865061097589),(1512,131955757875312),(1513,16376488109),(1519,12064621012759039246370),(1520,916177787583101432530488442964),(1522,500915750973232424705161973518060919259202),(1523,1080966175620202523),(1525,13318999609771288756258),(1526,869297543963713689),(1527,65289816507440175504367752),(1528,14362001454),(1530,120409074057373),(1531,29319808829428677921341469),(1532,127008090284167),(1533,133605830910133),(1536,8929215044004330766538),(1537,15503900758),(1538,14161502355),(1539,8633918497494803005611),(1540,106115221364881),(1541,127008090284233),(1542,1666466566462398514),(1543,120960977158219),(1545,1026942225773822109),(1546,118761685852295),(1547,13651113095329265180691),(1548,136902151168176),(1549,134156593627341),(1550,1089973376687325330),(1551,927847083938291759),(1552,136904701567177),(1553,1121521666105204940),(1554,1121521666105114777),(1555,125359158403281),(1556,15772385453),(1557,1121523865061171353),(1558,130869503854043088608698382),(1559,9187518998982965002423),(1562,136904768413877),(1563,16711909557),(1564,15772385485),(1565,1089973926376145066),(1566,7674638247921580048399),(1569,7626800087267668160892827654226016),(1571,1121523315305275561),(1572,7969817691493806317713),(1573,893021),(1574,118761685901447),(1575,2150183023526277184971203076702218),(1576,101167352111273),(1577,8892393620597372199057),(1579,130306826453197),(1580,9187573048775831920855),(1581,129757674610888),(1582,53199119357155448965939336),(1583,16376537261),(1584,16376537323),(1585,75264598474123358187970760),(1586,14362214486),(1587,133603213639863),(1589,1010267275345448851108805279782),(1590,136347495620633),(1592,1116992773347090489),(1593,123616834470152191827386402),(1594,13208413748962376736809),(1597,1000292125770471208420668547106),(1598,59485062437019639940397353019881619527),(1599,869297543158374545),(1601,1121529913046376658),(1602,123615100291544634567647238),(1603,117269494144196338226946082),(1604,1639371844329545772),(1605,11806492703664504217625),(1606,122105197422654854925770786),(1607,106114214731921),(1608,487304290122605574901487157182466651111458),(1609,120409073991837),(1610,133605831155925),(1611,1117012018358452376),(1612,981904030141407378),(1613,32039338462675541940101126),(1614,120960977551507),(1615,133603213615274),(1616,106115020071065),(1617,106114483224721),(1618,133603213394067),(1619,8117409653533988561043),(1620,235301998436383),(1621,990879889489027212),(1622,7637771781922016583734),(1623,1121529913046163637),(1624,12550750355),(1626,911186135677808726171221499951),(1627,9150620988537844391975),(1628,13892370462),(1629,68915892971992665942253714),(1630,8929061901823173083271),(1631,1026941125658214554),(1632,7933036814230610911367),(1635,133055739748507),(1637,1103514961828012178),(1638,7933032307882137796750),(1639,136355684122804),(1640,864790096045736000),(1641,134156727574675),(1642,995415378779332754),(1643,134156123463818),(1644,128657156038794),(1645,102816753819818),(1646,1080977169931051089),(1647,134156727500975),(1648,9150566928848098377817),(1649,1486308278656393226),(1652,12349530151),(1653,8966153565948462915718),(1654,100617260753031),(1655,3367548648892260790728930442054176270729756678),(1656,102815948292235),(1657,16376537265),(1658,102814673133707),(1659,1974499),(1660,8486321992267675230262),(1661,869297544769151130),(1662,134156526633132),(1663,9003092074696912765099),(1664,131957100322997),(1665,995413179554291858),(1666,6494042137350181625991),(1667,9187577558973266985127),(1668,3383424),(1669,70373106745400),(1670,70373106712624),(1672,111225640025577860217970735),(1673,914332989407846546),(1675,53332488683585),(1676,1974302),(1677,136902151110825),(1678,11584825526706189361181),(1680,990912328639144093),(1681,75264044968212307621019794),(1682,13355929156955920621615),(1683,14429134931),(1684,8560117965864955469854),(1685,1099008064873668765),(1686,128106997809320),(1689,136353804386393),(1691,684613670324084766),(1693,134704335896755),(1695,1089954680358510679),(1696,106115221545133),(1698,9150449805020680085568),(1700,102816485163155),(1701,136904567341208),(1703,14765727957),(1704,65288783476248604570755208),(1706,75263159357832243644145800),(1707,15772377293),(1709,1080994218401956011),(1710,163421989087055435124835434502),(1711,9150454355355390812312),(1713,106114617442449),(1715,13208386729564038815782),(1716,549957784193497929607120731413282958934050),(1718,950361788171845811),(1720,136905507012792),(1722,9187577558970179969199),(1727,995384038738034832),(1731,16175038637),(1732,13651113095330339184727),(1735,1026919682631073959),(1736,136902151102633),(1737,101167351849095),(1738,113643749955257346237980728),(1739,1099011914909573335),(1740,123615100178952994213216266),(1741,990912328102273181),(1745,68915671629080378624761991),(1746,153824247165813226898073070772647151149090),(1747,1630437212708159530),(1748,1117025762656280731),(1750,8154424767462272884882),(1752,7674777890850203615367),(1753,102816619511955),(1754,9150675063626861543601),(1756,1080943078694838302),(1757,120410617364555),(1763,1094495120404078731),(1765,1053941280395296874),(1766,102816082665619),(1767,1026919682631098536),(1768,113261778665640),(1769,1035941176207073319),(1770,981870484633411611),(1773,1094503914618151085),(1774,11806492730053185994799),(1775,3506304),(1777,4868293345967603203088656224075916),(1779,1121509569329463449),(1783,1117005963795832919),(1784,11806461196059701379097),(1786,747805852612901954708832616486),(1787,127005942538375),(1788,7895990152011029422129),(1789,222109000056931),(1790,16616688747293212372292601787174699014),(1791,11806492703664235683857),(1793,7896048723000072126550),(1795,411078048925814595148352666896638757109794),(1797,1914089222441812010),(1798,117570471193471488694116358),(1800,64684172933940255078326358),(1802,8966135553199758000274),(1804,14351864157160289329162),(1807,7084234324780115484736),(1809,112443752355270242096021554),(1810,3408000),(1811,576493741612089370),(1812,3539072),(1813,97315369525304),(1814,9187577548526832779416),(1816,14362730582),(1817,13872496542763753201720),(1818,8412670170694258139277),(1819,891425031574052344718489354278),(1820,136903694655641),(1821,11437526291494759424041),(1822,11142045112795350163483),(1824,136902151151776),(1825,262474119626695491017844785186),(1828,1085492868750573725),(1829,1121529913650503862),(1830,12281389095),(1831,1666452816124330034),(1835,503637843795665278203456558679590902759458),(1837,828762946549137542),(1838,134702188167317),(1839,981870491076804751),(1840,8855419025868774957083),(1842,123314123386407213708361757),(1843,1012665177679282903948303024157),(1845,13825482817),(1850,1693423836756484184),(1851,91276150149420264703877134),(1855,981902378725490719),(1856,41376846295523683989673003941455052936),(1859,62870525914072482363588744),(1860,8117346603139205382289),(1861,119857237680263),(1863,1026941673333424296),(1864,6863008500583537827867),(1865,1080992568194990252),(1866,66498483964537087903039633),(1868,986401578629161094),(1870,16175030477),(1873,9150639005139001606187),(1876,289708194589033360018655952924),(1879,62870046285209169762017416),(1880,6789163015433339699345),(1881,564566249851307184059699069068),(1882,1117005969499889721),(1883,15839486109),(1884,1080962878159519856),(1887,9003105606937009922230),(1888,71635238106271946609098888),(1894,1026919682966642856),(1895,108203104088588605979025455),(1898,1053948423730757738),(1899,869297544232272025),(1903,7626800101776549144912080545464376),(1905,134156526633141),(1908,8855491099955487432747),(1910,1080963428250927248),(1911,131955220815969),(1912,842273747646120104),(1913,106115221610665),(1914,133606770819253),(1915,132504104542361),(1916,981887535050621074),(1918,1117005967486885977),(1920,1026923531458674856),(1921,106114483200145),(1922,9150566947541339070491),(1927,136903694672053),(1930,6789212565475876470904),(1931,869295894763405457),(1933,1121529911771070632),(1939,73148498539327906729353390),(1946,981897980946931739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19841eb8b7b05d5 0xf5e26a8321095a 0x2c3619483231731 0x38a2589ceb11731) (w 0x2347574b1993a6 0x2c7e0f985349637 0x263a592c67b12a9 0x2ec4bf498f84ae)) (q (w 0x387c47a40bb8cee 0x6e4155817c9653 0x5b2155c2eb05ce 0x149a0b6c4310bba) (w 0x115c2714b458e8e 0x2d5e29e8978968f 0x23d21fec41307f9 0x175c45a89530cfa))) (q (q (w 0x22d666d8c3a8827 0x23ba5aec5dd0a8d 0x170a209c4131cd6 0x19c3034b658f0a) (w 0x8541a34067841a 0x31c416746078436 0x15a62b48546859f 0x180a5b4c5150cd5)) (q (w 0x19c10546638cc6 0x82e5d7861080cf 0x37425b5c08102c5 0x2dd63af8f0f18be) (w 0xb9a5bbc5d91141 0x183c33182890ca6 0x1f7c3d082770236 0x248c29e82090f8a)))) (q (q (q (w 0x1734335891f0ba6 0x18bc49385d91142 0x24845ba86250c72 0x198e3af8f0f1ba2) (w 0x140c48d8a311a2d 0x1a442e689050cd6 0x247417f88730606 0x1d7c7878dd1041e)) (q (w 0x247c31c83a10806 0x198c17786610b26 0x104c2ea88ef16ea 0x1e843e246638bae) (w 0xb9c144875f8c1e 0xc842e989230a7a 0x18944908663100a 0x17545ba862f124e))) (q (q (w 0x245a331c5d70826 0x15841d184a10956 0x1f143b686590af6 0x183c3098625089e) (w 0x1f143d08921052a 0x175c2ea8663117a 0x7a41a644a18826 0x740278dfc8957)) (q (w 0x1b8c2d682350ae2 0x30ec45081e91ba6 0x183c14b828d0bb2 0x241448e86250c76) (w 0x1f143d0892110e6 0x14cc5178e2515c6 0x198c47788bd0826 0x249c25088d70baa))))) (q (q (q (q (w 0x374c5bb44a18bae 0x128432c857b0ac6 0x198c3e2876d1242 0x128620985d70baa) (w 0x18bc1988c5f1bcd 0xcc62eb866314ae 0xcc4493853d0941 0x175c490859d0a8e)) (q (w 0x174c49143318baa 0xcc62eb83310943 0x1a52450c0831c31 0x2a34299469584aa) (w 0x2dd61d28560923f 0x27da5bbceb511dd 0x27de2998d0d151a 0x38925bcc2551a19))) (q (q (w 0x5ec2d6487f90fe 0x104c3a64b7b82ee 0x213435c81629713 0x2e3e1fc8500971b) (w 0x2e4650c8e031a91 0x2e5637e8bb30179 0x377a50dc0371435 0x2e6e34b8b978826)) (q (w 0x136a5d0c32916a1 0xf561ea8bc71a9e 0x4125d2cb8d17e1 0x29c1ea8bb3829a) (w 0x58c03e802f174a 0xdc087884d1262 0x7640ef8b951c06 0xf565d08b9b065e)))) (q (q (q (w 0x24da5cdc091122d 0x309449685cb0632 0x19325e4c4b11262 0x2f265e4893b148a) (w 0x267c3ab8b9b0fc2 0x1f40b186bf0d7a 0x12c4209810f109a 0x19ac33486250216)) (q (w 0xdc1ea8103029e 0x1afe5ca8ba11c06 0x104c3ab87b11791 0x1af45d24bc98962) (w 0x42c08787e11792 0x53c33486250cd6 0x380c01b83d50206 0x22925d2cb951742))) (q (q (w 0x1afc5d280a907b6 0x3540a6814f0cd6 0xdc1ea81030216 0xde5ca8e031262) (w 0x34c0a68ec10d15 0x1954168833287ab 0x173c4c680b08667 0x34c0a6868b044e)) (q (w 0x123c19981031262 0x91c522899a829b 0x26640588c250ec2 0x140c61381510a3a) (w 0xcc498814d0cd2 0x23c4209892d1c06 0x5365ca80370962 0x58c03e83d50209)))))) (q (q (q (q (q (w 0x2ecc0584151821e 0x37e449b46bf8066 0x3541ea811b011e 0x38421eac0331262) (w 0xf54086815f05a2 0x10cc25185030cd2 0x104c01982470d7e 0xbbc08543d591e2)) (q (w 0x1c443ab83d506e6 0x21340a681510d7a 0x2e547018033006e 0x5364788413125a) (w 0x4140a7c14f0cd5 0x199a0a8ce030066 0xbd434443338666 0x53c08143d59c32))) (q (q (w 0xcc01b81510666 0x5360a68b951c06 0x5347818ca10d15 0x5360b28037806e) (w 0x24da051c0a31d65 0x24ec0a7c11b130e 0xcbc0ef80b11146 0x62c085806f0116)) (q (w 0x2e8447888bf1262 0xec08280cf01aa 0xf9471a408b82ca 0x79449d814f0162) (w 0x228c085832f03be 0x354045808f0056 0x59445f8931020a 0xae5d088f10076)))) (q (q (q (w 0x252045c9e506a1 0x175c05880570bb2 0x28c06a811a80af 0x594498805702ca) (w 0xac5cd814d0076 0x24ec52281ca80af 0x24b44988077184a 0x12c45d088f10826)) (q (w 0x15e02b89370056 0x15c0588c2702b5 0x53401d81651262 0x33c0ab40578056) (w 0x266458d85030316 0x228c2918761122e 0x91c13680a1014a 0xac2588b9b00ae))) (q (q (w 0x241c43b892f00fa 0x104c01d892d02ca 0x21340a68ba111e2 0x26842f089328057) (w 0x1dc612893b148a 0xa9421980a9122e 0xec49681651262 0xac5d088f10826)) (q (w 0x245a02bc26d1146 0x1c643cb8a451d02 0x59449880570ec2 0xac5d088f10076) (w 0x291202bc26d1146 0x25647887970cc2 0x5940ef80570215 0x15ec04a40578076))))) (q (q (q (q (w 0x9543cb85f905de 0xba04ac8f10826 0xe840c583d30366 0x24ea050c0d5019e) (w 0x434177832f0396 0x24c404a81ab0142 0x2a343b087190826 0x23c421989ad0eb6)) (q (w 0x3540ac40959742 0x25461383db0742 0x2bc053806f00ee 0x24b40b2893100ae) (w 0xac426814d0076 0x9f436680ae80af 0x6440b28057126e 0x41202bc02b0076))) (q (q (w 0x15c258803b02ca 0x2864e88916812b 0x25604a80d51262 0x25405781df0215) (w 0x59401580570962 0x33c450c402b8076 0x2f403a8155019e 0x2ba01dc165006e)) (q (w 0x12c4613899901ee 0x1bc5c840578a06 0xdc34580d302aa 0xec05e802b02ca) (w 0x1d454c868a8077 0xac0b2803702aa 0x291402b4095817a 0x2546a88b5111e2)))) (q (q (q (w 0x1a2c6aa893b0cee 0x5640aa841f00ea 0xdc015892d1262 0xde01d803302ca) (w 0x1a2c03a80a10151 0x24c401b80d501a6 0xec01981650056 0x85c0e78a66806f)) (q (w 0x267c1b9836f0c9e 0x26643b087590e32 0xbbc49d841311e2 0xaec6aa83230962) (w 0x27c34581050206 0x554281841f00ea 0xce443b892f02b2 0xac4968165028a))) (q (q (w 0x2862015c037017a 0xac0678b9b19ea 0xae05e8037029a 0x14ca01bc56b0cb1) (w 0x3094716403b8f02 0xd841ea405794ae 0x95438d8d0d06c6 0x2566128a5680eb)) (q (w 0x241c43b892f00e9 0x384403802b1056 0x1ae433d88bf11e2 0x1d6451884d0106) (w 0xdec04fc16b01b9 0x228c35c80750143 0x44c70c4075925a 0x241c43b884d02c6))))))) (q (q (q (q (q (q (w 0x20ac1b18689117e 0x1b9440386970056 0x298c17b82f505e2 0x23c412a86210472) (w 0x69c43b892f0826 0x1d405088a3117e 0x7541e880308057 0x1abc21e8a9b0dce)) (q (w 0x19ec12b82390dca 0x28435087268143 0x541e880fb08fe 0x2a6c18c86e70946) (w 0x24b433d843d14d2 0x28743578907125e 0x95c11c86df0dca 0xac45181a70fc2))) (q (q (w 0x24ca00ac8bf00ea 0xe9a00ac0151806 0xae288839b072e 0x128a03ac0cb056d) (w 0x19f45bc40a1887a 0x5417788a30147 0x285c0b58ca2814b 0x5405e80dd0163)) (q (w 0x24ca05ec0a511e2 0x24ec33a8c03104e 0x1ae412b80dd065a 0x228c45f80bd0fc2) (w 0x5605288f1002a 0x87c1138b7f1169 0x2f615f829e814b 0x28200ace310029)))) (q (q (q (w 0x199a069c43d13ea 0x73c5d640f796a6 0x53616b8e368207 0x340a00ac01518c9) (w 0xd3c334861f19a6 0x5461548637029f 0x55616f86f91c51 0xd3c31181db1b59)) (q (w 0x13d4064847082af 0x174c3e541b3890e 0x9b6517853283cb 0x8e411d8b010f21) (w 0x11e4027871c84fb 0x21c42a18b7d0172 0x1a5c0b180190e9e 0x20b41e481151bbe))) (q (q (w 0x10141f6429f8bfa 0x640f78a9c8667 0x1a5c0b18347009a 0xf467128a231bbe) (w 0xf4e25984b50e4d 0xdf41bd81df1d99 0xda41ad8b8887ab 0x96412e852e883f)) (q (w 0x25ba12cc37106de 0x344c27e425d8a7a 0x4c43c6447189f6 0x34041f4412d825a) (w 0x12ce2098e2488f3 0x213a01dc03b0b59 0x234a297c5271cfe 0x211a2a1c8eb05f2))))) (q (q (q (q (w 0xa022b5c4131a1a 0x239a0c5c18d0316 0x1df20c6c945024e 0xa5429a461f8c0a) (w 0x1a2e12a82348c43 0x1eca350c35718e5 0x1afe474897703e6 0x38641a283570d11)) (q (w 0x38a434c888b02c2 0xdba366c3690826 0x7140e682df0676 0x1f02373c3690826) (w 0x1c760058137180a 0x1d6613a827b1731 0x4223bec5191b35 0x17844b847918072))) (q (q (w 0x20ae0638e5e900f 0x1d7a43bcab90f89 0x19ec428475f8a7a 0xa4c48b48a390b6) (w 0x246449389231242 0x22fe4e28400914b 0x1972496ca7b129d 0x8841064931890a)) (q (w 0x2d044a1498d8156 0x266e3088457128e 0x246a4f2cc1f1249 0x4e402e49f599ba) (w 0xc846a5405d800a 0x19dc0804a199512 0x27be58c89ee8203 0x291617382891c4d)))) (q (q (q (w 0xc4e75189090625 0x162a484c443110d 0x350478a458b8796 0xb9c6ba81b1059a) (w 0x8f418d863f05d6 0x29ee31783b094c7 0xde40eb82731e29 0xc6c17382eb0c7e)) (q (w 0x17846834a9b847a 0xb9c1758a9b059a 0x8e254dc23d0636 0x1f944c1808104da) (w 0x6744a988511536 0x12411e831b05d6 0x6ac024891b0356 0xc6c173426d94c6))) (q (q (w 0x16642ed85c494c7 0xc6c61a88af07be 0x306254dc26d0f92 0x2a6c3dd4a9d84e6) (w 0x298c54e831b1512 0xde2531c26d0f92 0x1f2418d8a6304f2 0xc5c7794a6384da)) (q (w 0x2a6e3e4826c862f 0x178450384291569 0x298c49285e50853 0x281e54d831b062e) (w 0x2a762f08f1b1569 0x298c48d831b0851 0x281c33d8a9b062e 0x17146e8442984da)))))) (q (q (q (q (q (w 0x1794503c31b1a82 0x2a6c18b84290bbe 0x122214c5d7062f 0x6ac214891b1212) (w 0x12618b85d9062e 0x19ec11e8d91140d 0x160c2ef85e51236 0x19ac1ee816c862f)) (q (w 0x7041138cfb1b26 0xbac4d281d714f2 0x28d448d83dd8bc2 0x10a60248c190636) (w 0x10a433d83dd1249 0x9b43e4831b1832 0x1260248a35062e 0x175c443426d8886))) (q (q (w 0x126024826d047a 0x2ccc0ab84f50051 0x224c5a185cd0cd6 0x79467b85d7055a) (w 0x2c9a0abc2ad0bb2 0x376c2aa423d805a 0x15cc51d426d99b6 0xbb459981db0a96)) (q (w 0x9b218bc2ad000e 0x7642b985470b6e 0x9b615682ed05ce 0xc6e5a181b30cd5) (w 0x2cdc335851d1d15 0x31342348655066e 0x376c4f085e70636 0x8f40de800913be)))) (q (q (q (w 0x2d0c17681d91666 0xb9c30e82d10ab6 0xc3c0be41d9855a 0xc5c0ab804903b2) (w 0x55e156826d05da 0xbb40ab824313bd 0xa4c4794157855a 0x23f447d88f11202)) (q (w 0x23ec3af890082fb 0x2bda11ec41311fa 0x65461d42438a2a 0xc3e25b89ae84db) (w 0xc5e6ad826d0ba1 0x203a18dc3f10861 0x12dc4cc4337826e 0x10a625b82a487bb))) (q (q (w 0x32fa02ec05d1cb5 0x2bb2230c39708c2 0x308c60a45558a2a 0xc7c175455b8742) (w 0x5ba2dbc1b50ae7 0x187605680ab0066 0x3ba22acc55913c1 0x1e5c0d5475f84aa)) (q (w 0x2ee05d8412910f 0x104a198c4430661 0x1c55f49099212 0x10b6003842c934b) (w 0x2824efc67d1bb9 0xe7c01540a18cf6 0xfe33b803e93c3 0xfda305c41d0c15))))) (q (q (q (q (w 0xe541d943f794da 0x281e33d8a688767 0x316a1cfc39f08c1 0x19ec3ca4461946a) (w 0x40e2a781028f2b 0x28f24e3c675138d 0x12642974a3b8cfa 0x16e1c3805a8a5f)) (q (w 0x2baa0e5c67f0395 0x19f434a467f842a 0x1a5633c8aaa8cfb 0xdc233cc67913b9) (w 0x15ca1b8c3690826 0x18fc01f41b7836e 0xe661cc83b2807f 0x117a1d9c6751385))) (q (q (w 0xc542a2445f8826 0x14a620985288a8b 0x58a290c6770a41 0xc8c00445739142) (w 0xebc1d048a18652 0x27762c885469387 0x210a080c4b70201 0x153c2b14a3d958a)) (q (w 0x32840b383d494c7 0x29565488a5494d3 0x6aa536ca351e01 0x34ec68341b18362) (w 0x2554496887694f3 0x266c5384877929e 0x23024cdc87f0f3e 0x57a538c80901c2)))) (q (q (q (w 0x4fe0a1813f00b2 0x424083816b0081 0x41e0b38a428083 0x212a0a1c2fd0a61) (w 0x34ec33442fd9e6a 0x11b415886229537 0x255c4c98c429557 0x217a4c9c7c912a6)) (q (w 0x150c45b4ab9947a 0x23fc17c897c8a87 0x365442f4abf919a 0x2be41bc4ac590ae) (w 0x142414f4aeb8cd6 0x5560d38154853f 0x2bb642d82610fa1 0x20144948efd0a55))) (q (q (w 0x56257cc921124a 0x1f1c081413f827e 0x31cc18183728207 0x46439287270312) (w 0x13fc56185008233 0x1bf402480148f8f 0x2b0e26a84a88dfb 0x2c0606480c71429)) (q (w 0x2c6e3fa830710bd 0x12c425b8b350df9 0x232c5598978964f 0x37543374ab391fa) (w 0x2cde3178b3a8cdf 0x2cee414835b11dd 0x22a25a0c0f11179 0x3a444604b8983e6)))))))) (q (q (q (q (q (q (q (w 0x2e5659b85769723 0x2e661cb863d0cd1 0x25144ba829312dd 0x17da5cdc93712f6) (w 0x2a41424ba584aa 0x31f42b04225844a 0x2eb60038cea850b 0xd3c1a882a907a9)) (q (w 0x101420785a68553 0x74c0e385629767 0xf3c4ea85f89793 0x51c04c43cf879a) (w 0x10f43578a1d0142 0x118c26784a893ab 0x2f0e28d8bc2899f 0x238a5e6cebf0cb9))) (q (q (w 0x232a5eac8e50a7a 0x38442e4bd799f2 0x2f6e2f2892697b3 0x186c24384f50a3d) (w 0x12dc29b4bdd8cd2 0x14da5f4c85f17c7 0x545f480f11496 0x2344525867297d3)) (q (w 0x12dc2704bf1919a 0x2124429885f10b6 0x2fa44dd8bf101e2 0x21425f4c7c9002a) (w 0x2fa45f8c8c301e2 0x2fa600a82b70c0a 0x16325f9c1f313b1 0x1b740fe4bfd8ef2)))) (q (q (q (w 0x300e2ee88ee97ff 0x23d25dcc4691771 0x112468d4c119a8a 0x18bc0a78c9f0f76) (w 0x15e3178056829f 0xf8a224c9bb0bf9 0xc8417541e783ce 0x17ac554843087c7)) (q (w 0x104c15247bb8866 0x34243ab88f50092 0x27040ce8d670f76 0x104c2998781005a) (w 0x23f447f89010a7a 0x15d23ddc0910092 0x12c424d86590c4a 0x15ec2be89030f76))) (q (q (w 0x23c40ce8d670ae2 0x240447e853d11fe 0x12420985331382 0x19841908b288f77) (w 0x18b2554c4b10092 0x334410786910f5a 0xb0424087f91662 0x126c2ba86130c4a)) (q (w 0x15ec6b385610342 0x23dc31f8a3f1552 0x14f42eb814110da 0x24042f088fb11fa) (w 0x38943cf85331382 0x12c402484130bba 0x23d2240c0491822 0x19a4281849b9332))))) (q (q (q (q (w 0x178447d89af0c4a 0x1ec43ab85d711fe 0x18b602484131a12 0x1244788b631001) (w 0x1204316890307c6 0x17842eb88fb0f76 0x124478886f0bba 0x18b602488f48903)) (q (w 0x2c9c28187fb1205 0x105c15285fd0802 0x91c2d580ab0bde 0x9458587b307ce) (w 0x175c47f8091033a 0x50446988fd03e6 0x14cc3c08d090eae 0xc3a3ddc4130bba))) (q (q (w 0x2dc433289030c4a 0x240c1f18800861f 0x104c4cc83dd0972 0x16ec18785030092) (w 0x12447e83e70b56 0x45456e8824861f 0x14a458f88f3021e 0xc3c6d882ed0512)) (q (w 0x178447d88f9108e 0x23f40f985d711fe 0x1ec43ab814111a6 0x177429987811a12) (w 0x1eec024841302ae 0xbb602481570122 0xa1c4798529108d 0x224c1448b1f021e)))) (q (q (q (w 0xbb4222842713a2 0x17840a088fd0a8e 0x234c47c84130bba 0x1204316804902ae) (w 0xa1e024886f11e2 0xbb622b812709c5 0x7cc187c98f108d 0x28bc2eb814111fe)) (q (w 0x234c3ed84130a66 0x23fa213c04911fa 0x7cc3ed85d7061e 0x1242098533145e) (w 0x109e2ee8426861f 0x211a240c91f0bf1 0x12e63ed810f16d6 0x34243ab849d0935))) (q (q (w 0x13f402485030826 0xd3c1448613089e 0x1e7c5cb86970972 0x23ec29e84131c4a) (w 0x6ac0ab89010bc2 0x23f44788287084e 0xa6a24dc0490bba 0xb0442386c301d2)) (q (w 0x5f447984570aea 0x178447d853d0936 0x2e5c712874f0f3e 0x104c16a81571202) (w 0x21bc009886d11da 0x23c414384270672 0x179402485dd11fa 0x86c51383ec82fb)))))) (q (q (q (q (q (w 0x20ca143c5510812 0x153429e8af106c6 0x5d40e382870b52 0x290411b87b3009e) (w 0xb0c29987811c52 0x1fa4205809c8583 0x2f240e8833307da 0x11643478a9f0e6e)) (q (w 0xa2430786130aa6 0x7a42d281f5069a 0x14cc4e082c102ee 0x34341618e250f3e) (w 0x148a04ec3850e9a 0x21743f781d18102 0x2744b288910583 0xb0204ece29070a))) (q (q (w 0x116437742c19226 0x2f240f48a9f069a 0x14cc4e0853d0f32 0x215a205ce250f3e) (w 0xb0c714840b03a2 0x1e045bd874d1a1a 0x2dac42444278a66 0x102c3f44427884e)) (q (w 0x38a416084270fba 0x1d3468682c3171a 0x28dc299878116f6 0x43c09a8b8d013a) (w 0x276299878109ca 0xe24578840b0581 0xec10786b90aa2 0x7a410682370b56)))) (q (q (q (w 0x34343a682c306a2 0x38a452081ab05aa 0x104c299878116f6 0x2743e383e70092) (w 0x1abc009841305aa 0x6ac2f08b970d2e 0x55c024817d0bca 0x2760be85e5165e)) (q (w 0x21640e8c25303a1 0x243c4ae88890fd6 0x1242098e29013a 0x17740be85e50356) (w 0x55c5748ac8813b 0x1ddc379440b9492 0x253a213c97d12a6 0x34243d885370ee2))) (q (q (w 0xbbc0dc888688b3 0x34cc0198109005e 0x123c24a842708b2 0x10cc04886690c4a) (w 0x104c2f08e290e32 0x29241d389d10092 0x116622284470882 0x111422c84250815)) (q (w 0x17f42818a388817 0x124209840b129a 0x125432f440b8866 0x109601983210212) (w 0xbaa22cca091319 0x11641a8449b9616 0x125456681088973 0x2e6451c86690742))))) (q (q (q (q (w 0x1bdc150816f09ee 0xbac01282e708b2 0xfc40ab80050092 0x125604885e50936) (w 0xe840b784d90211 0x341c01586f71cba 0xbac54482e7004a 0x55c02488a7092a)) (q (w 0x175c1f885e10bba 0x5f420582ef0936 0x14003809d0122 0x58c1b087828057) (w 0x216c49b883701d2 0x1e5c4888961111a 0x17941a881ab021e 0x91c30e807b0442))) (q (q (w 0xac0488d0d1a16 0x90c002817d0816 0x38a438c8ddf0d2e 0x55c00380490826) (w 0x324c6ad8eb68057 0x55c12185dd0056 0x1c002809d0bae 0x25946c4892e8057)) (q (w 0x1ee2a9854d127e 0x124209853b1a19 0xbbc002800702fa 0x8862f281aa813b) (w 0x266c712409d813a 0x116c54f8da68487 0xb0c30786130c4a 0x82438d853d1792)))) (q (q (q (w 0x24cc483892b126a 0x1c0be80130fc2 0x1e044e081ab000a 0x1e7c5cd807b0a66) (w 0x12420985e51c4a 0x8260ab802b0bc2 0x10045d284330935 0x19a4333841d0b76)) (q (w 0x1e3c00280490826 0x102e02484131a12 0x215c427829310b1 0x90c312840a8527) (w 0x5f40d5809d0412 0x1e7c5cd8005000e 0x12420985e51c4a 0x8260ab802b0bc2))) (q (q (w 0x6ac10488910581 0x14003817d15f6 0x38943cf807b1c52 0x55c02484130bca) (w 0x177404e8aff0056 0x1fb4040885a813b 0x2762eb809c8413 0x24cc4b98429129d)) (q (w 0xbbc57d8d0c8487 0x255c4d089528583 0x102e4ab880b060e 0x223410b84830621) (w 0x3434326897b1222 0xc1c327852b1be2 0x34243d88e290e32 0xc4629b882d081a))))))) (q (q (q (q (q (q (w 0x5f41888c6d1275 0x1242098005000e 0x10e43928c7a8623 0x141438d8d110396) (w 0x20643fb8803102a 0x20b420683111012 0x1c0be840b0a6e 0x1ec684878f000a)) (q (w 0x1242098e250f3e 0x72a188cd330056 0x25bc4a78811060e 0x5f4699831112e6) (w 0x55c0d58005000e 0x12444e143118bae 0x286c624802f09d6 0x894140819303ae))) (q (q (w 0x1240488033015e 0x142ee84b88327 0x59474580910066 0x2742eb802b0326) (w 0xb0c18641938622 0x1c6c3cb89c70902 0xb54121842704aa 0x38a438c8b97143a)) (q (w 0x2e920ebc0490826 0x109c0eb871b0436 0x34243c781930866 0x104c18880f90bae) (w 0x14003817d0092 0x64e2f285e10356 0x27442cc8c250849 0x116422384450882)))) (q (q (q (w 0x16dc0488a890bba 0x1415583b90066 0x59474341d78642 0x18e41a889d1027a) (w 0x2a2400485d71a0e 0xbac17382a103ae 0x1c1dc80330642 0x274048802b000a)) (q (w 0x27120ebc1930b6e 0x10c425c840102da 0x175c683863913a2 0x27404880050bba) (w 0xbac012802b13d2 0x9545e840258326 0x5f402484131a1a 0x175c0eb8005000e))) (q (q (w 0x17840d5802505de 0x9450c8192804b 0x74471440258bca 0x2761668a9c8057) (w 0x6d42eb82e71a0e 0x9419083e3037a 0x27432e41938bca 0x6d62f282e7004a)) (q (w 0x6f626e8d2d151d 0x6f41ef809d0cb5 0x179401282e7036a 0x954573409d8326) (w 0x6ac02484131a1a 0x1c0be809d05de 0x179401286fd000a 0x2762db81930bae))))) (q (q (q (q (w 0x226a0c9c0071979 0x1f541f8841516e2 0x6f62098702836b 0x308c3ea841516e1) (w 0x313458784d11512 0x75e04e84330936 0xe8437f843d0fcd 0x126c0eb84e907e2)) (q (w 0x313426887230866 0x104c29b85d7013a 0x27462684b10092 0x8ac02484130582) (w 0xc6c37f41d78bae 0x343429b82550866 0x1c8c27484b109a2 0x1242098c4d076e))) (q (q (w 0x2740eb80910bae 0x1c5c2198abc8123 0x258c20087971982 0x1fea112c005073a) (w 0x8944e88cc10faa 0x12c426884690bba 0x2746268b0f0e46 0x12420982ef0122)) (q (w 0xb9a048c1d70bae 0x178458782eb14f2 0x89604e81d78bae 0x2da2121c0911511) (w 0x13a46d18c230b9e 0x9463382eb189a 0x2460488243044a 0x1c4e881b51981)))) (q (q (q (w 0x308c2688723161e 0x6ac048894d189a 0x104c71441b58bca 0x1f9442881d10092) (w 0x242c0248413036a 0x6ac048887d1296 0xc22048c09d0bca 0xfc420a80091a56)) (q (w 0x330418a831f0caa 0x20b4187843303ae 0x6ac20988d30a6e 0x134425888f50bca) (w 0x5f447c8c4d1846 0x177447e8005000e 0x1f6a04ec0910092 0xfc4219843d1982))) (q (q (w 0x2740ec84e90a6e 0x179420985dd0a8e 0x178447a85d711fe 0x23e46268c230962) (w 0x1c048817d0092 0xebc26d4091800a 0xebc01c83e4813b 0x74612a8794836b)) (q (w 0x2d0c70a80c91665 0x19dc76a41d7855a 0x27dc37941d98826 0x220477c422584aa) (w 0xde01b84a68487 0x16a2160c75d0945 0x201a184c17702f6 0x1244678b25104e)))))) (q (q (q (q (q (w 0x22cc49382570102 0x2e72186c7ef10ba 0x25c2187c2a70eb2 0x2ec18785e102aa) (w 0xc344bd892712aa 0x22cc1448049119e 0xc36534835082ab 0x5ac187cca31619)) (q (w 0xc4478b8b128623 0x38440b431182d6 0xa9c06181550622 0x30e42e8049119e) (w 0x5560248bd9119d 0x1a22188c0bb12a9 0x8ec11b819f0496 0x44c1a88e1903d2))) (q (q (w 0x38a452089d302c6 0x233c4b289131122 0x20441c80bb0092 0x1b92089c85d0fde) (w 0x95c4c7824d13aa 0x59c089424b8102 0x205c4aa837b02d6 0xb2415d88b302aa)) (q (w 0x44e02480c3056e 0x233c0708c09102d 0x2c645b542bb8092 0x22cc05d82bb0fde) (w 0x30c15b82c910ba 0x2554089810f0092 0x30e1d188548177 0x274c4bf86751c51)))) (q (q (q (w 0x2ec38281e48227 0x44e089897b03cb 0x5ac6518b0d06f5 0x22cc5b587ef0577) (w 0x217405d899d0226 0x95c52d80a08227 0x25ec255824a8637 0x1fbc42e895503ca)) (q (w 0x44c0e482bb1072 0x205a05dc0bb1166 0x1a7205dc0bb02aa 0x177449341138d0a) (w 0x92e2eb897a83cb 0xdfa15dc5e1124d 0x25c44ec8247061e 0x38a40f98a410576))) (q (q (w 0x5ac18885dd12ee 0x23a402488cf1166 0x55440b89270176 0x1b8c040885c82ab) (w 0x25c42ee897703e6 0x23a402488cf1166 0x5543f789270176 0x2ee18889270bc2)) (q (w 0xc1c2098b791165 0x6f20aac0bb1202 0xf2c08141bd8176 0x207c16382170906) (w 0x10346858d0d0a62 0x22440de8999054a 0x240418384131226 0x205c0aa84c70176))))) (q (q (q (q (w 0x23a41fd877c8207 0xd8c1ac87631072 0x464493809114ba 0x1c4450388cf1272) (w 0x12c425f8d3f098a 0x20b468485b905fe 0x224412a8b790e36 0x104c45989651226)) (q (w 0x25fc05d8901102e 0x6f62eb892682ab 0x40c0aa82bb92f6 0x1afc72688ce82ab) (w 0x1c6448085b906e6 0x22cc05d84131c52 0x36cc02e430f8672 0x249c3d9809103d2))) (q (q (w 0x95428182eb033a 0x2ec20988b31202 0x23a40f2830e8623 0x16e417788cf0622) (w 0x6f44bd825516f2 0x240440b84131166 0x554081897f0176 0xbdc5bc82ba8207)) (q (w 0x2ec20989011166 0x33a43454155902e 0x1c9c34881bd8426 0x14142838a2f0872) (w 0x14dc177830305fe 0x2de438d882d0a66 0x244c44885d712f6 0x240420988b312ca)))) (q (q (q (w 0x4620f2c9470176 0x28bc3888a07037a 0x14cc68482ef05fe 0x224412a8b790e36) (w 0x104c45989651226 0x131425f80bb1202 0x198c4bd4119898e 0x34fc263897f0232)) (q (w 0x2ec40b81e50962 0x40e0aa88cf0206 0x46612783031a19 0x40e4aa8103124d) (w 0x59409a808b02b5 0x2a40a9810c8117 0x20b44e8803d0962 0x22c28185131826))) (q (q (w 0x1a02045c1650bba 0xbd434485730222 0xf42588bee8223 0x140c5248511105a) (w 0x25545bc82ef0116 0x22cc4b384130206 0x12520a9c0bb1202 0x177419b805d0122)) (q (w 0x8944f0897e80bb 0x54c02e843313a2 0x20e41b18111119e 0x255408189670116) (w 0xb0c1778ddf0d2e 0x20c03e8b790e36 0x38a42918927010a 0x259444882551226))))))))) (q (q (q (q (q (q (q (q (w 0x22cc05d89010826 0x38341728b1e80bb 0x25dc35f81c70d12 0x17447483590bba) (w 0x20c5bc871b0586 0x38a42918927010a 0x259444882551226 0x22cc05d89010826)) (q (w 0x71c16d874a80bb 0x25944bb86bf16e6 0x2ec20988e91166 0x288c47483590bba) (w 0x2de438d82c31c4a 0x24042098255124e 0x138a045c8b30176 0xf5c06f41118172))) (q (q (w 0x233c49c84e90bc2 0x255420980e701d2 0xc720a9c1030176 0x45c11a85f50b46) (w 0xd940e381d30a12 0x25542ee89770312 0x28bc5468ddf0e9e 0x2de438d82c30a66)) (q (w 0x25944488255124e 0x22cc05d89010826 0x22e04583390e1a 0x2bc0da80cf0315) (w 0x20b401e84b1021a 0x1bc23b85050742 0x15ec6f1872700ee 0x2e942fa81650872)))) (q (q (q (w 0x83c1b1821b1072 0x40c4b389651226 0x14cc546871b0bd2 0x255412a8d09140e) (w 0x24044598b7905de 0x251c04580bb0826 0x1dbc04280830d1e 0x1f4493805d02a6)) (q (w 0x244c71485230bd2 0x2404209896504aa 0x1be44888b30176 0x14dc23b83cd10f1) (w 0x1bc21989d10902 0x249c02e81530d02 0x281c2918083010a 0x17a412a8d091c52))) (q (q (w 0x259c4b289131122 0x24044aa84131166 0x484088405d8176 0x92a037cddf0e9e) (w 0xaa02ec92700ba 0x104c4b289131122 0x1743f780bb1202 0x275a02ec85d1166)) (q (w 0x140c33c408b881e 0x40e0f482448177 0x172086cabb1461 0xb1c4df405d97b6) (w 0x192c10b83c9097a 0x1f144cf836f103e 0xfa088cd090e22 0x342a090c1b90376))))) (q (q (q (q (w 0x54e1b484130c86 0x2d320aac04911dd 0x113c27f818b87ce 0x184a0dac2410a32) (w 0x1a04390829108aa 0x170c35d87850f0e 0x7410c81cf0bda 0x8ec3d983c7009e)) (q (w 0x27047148a411ace 0x1024712879f0a66 0x155a0ddc53d0076 0xdac1ba41bd8092) (w 0x14142838878838f 0x92e252805c83cb 0x19ec40c84431029 0x2e7c43f42918cee))) (q (q (w 0x34a15dc2950c42 0x202a069c78f0eae 0x12406e42918522 0xc3e1bc8a1705cb) (w 0xc463fd81b316dd 0xd960d986170cd1 0xd9430d862517d1 0xd341888a910162)) (q (w 0xc3c0ff8dcd06a2 0x178c2ec854b17f6 0x33fa058c3790092 0x99c5368c9f0c6e) (w 0x2c6058827104d6 0x9c613885df19f9 0x29b4138823f16a5 0x176423c426b84d6)))) (q (q (q (w 0xde425d88b5040e 0x9ae058804904d6 0x2c413581ff04d9 0x19ec46140b18092) (w 0xcb4172426b919a 0xde40ca8223199e 0x9c6024826d043e 0x357a187c9bb129d)) (q (w 0x124506821f0c5e 0xdf40528b228623 0x2960ca804906f6 0x19ac3fd82e11abd) (w 0x217a170c18f0092 0x4041bac8d101e2 0x199c312837f97e2 0xbbc19682270a06))) (q (q (w 0x541bd837d1452 0x2cfc0b1439d8092 0x1edc07889d30773 0x16bc3268d87137a) (w 0xdfc33b84b70a06 0x4045f8437f97e2 0x406111866b0a06 0x5ac058837f0029)) (q (w 0x12419682ef073a 0x43c080835086ff 0x124177801506fe 0xdfe07883b88203) (w 0x36e43e8849f10b5 0x12dc3b089d306fe 0xd440878bf107ba 0x28342dd85030f92)))))) (q (q (q (q (q (w 0x1894333866918be 0x1240d580150202 0xcb41ce816b0162 0x12400a832d06ea) (w 0xdfc3e48b188203 0x26f42fe43758092 0x140c3e4837510a2 0xd443358b7f021e)) (q (w 0xde453e821f044e 0x541ce816b0202 0x40613880b10092 0x29f41398d7f05c1) (w 0xd4405280b106f2 0x29613881010622 0x2f4c2a385e113d9 0xcd41b28b6f0c5e))) (q (q (w 0x2941a8818f032a 0x9c40808311069a 0x16d40a740a58092 0x2dfc67e8e4b15a6) (w 0x29451a80490c5e 0x19ec49e41018886 0x1774425414f928a 0x9c6072880a843f)) (q (w 0x216c4288d290991 0x3c446142e190ae 0xd960788b3e8623 0x8e456b80d31355) (w 0x58c36086bd145e 0x124170831106ca 0x1f241bc82470356 0x249406987de85c3)))) (q (q (q (w 0x212c0b186bd1236 0x1f2417085e11726 0x6ac00a8c3b0202 0x3bb408782470092) (w 0xdec0b5828303c6 0xb9450b83790162 0x34a42604101814a 0x14e4281824d0ec2)) (q (w 0x19ac4fa8b931236 0x18c50485b10bba 0xa0c0f1810103d2 0x2c402481ab002a) (w 0xdec0b58379048e 0x43c17280a5142e 0x1f2c1a580f68203 0x9ec2e985ff14da))) (q (q (w 0x29450b83790202 0x34a080c2e50162 0xa0e33d898f0dbe 0x230a170c0f10fad) (w 0xb8407888cd0506 0x32e45c942838092 0x34c36f823713b2 0x1f4442d88510cf6)) (q (w 0x6ac02482831086 0x34e1a881e9048e 0x147c1c0848d0081 0x172c5048067000a) (w 0xb34165866718c2 0x9ec08e8e8f02a2 0x4041a8834f01a6 0x285c1bc837b02d6))))) (q (q (q (q (w 0x2c405282e517da 0x1060248015146a 0x110c774867b0e29 0x762033c1ab0626) (w 0x104a052c9510cf6 0x104a033c22b00ce 0x77c53640b18886 0x29ac1bd837d19b6)) (q (w 0x29ec61d40d38826 0x34c3e485c506fa 0x7a4209804900ce 0x2f742b48a6481a7) (w 0x1fec20e814b1846 0x28d461d862f16fe 0x1f2402083510b8a 0x7a4080c4130092))) (q (q (w 0x2422033c06701a6 0x19e03380d38bae 0x33ca08ec2910825 0x9d422188d9059a) (w 0x28220a5c41304f6 0x171461d8ccb0016 0x29ec20980490762 0x5442e282b482a3)) (q (w 0x104c02487c914f6 0xa20a5c14b0456 0x12a20a8c9810bae 0x32c07280151846) (w 0x10742ac81011416 0xb243fd8b7f146a 0x474195804904d6 0x39620987c9065a)))) (q (q (q (w 0x29b450686550951 0xad403a8041145a 0x34c3e4832b01ca 0xde4164837d0092) (w 0x172072c14b0826 0x2a1453541018c46 0x1240ca818f14fa 0x1c143e5414b8886)) (q (w 0x77e3028cce83b3 0x90e02082430951 0x9ee4ba898f0fd5 0x34c13580e11145) (w 0xcb408e84130092 0x104c1bc80d30f92 0xa46603834c8507 0xad6473867b11b9))) (q (q (w 0x90441b867b105d 0x228c5b98115029e 0xd24308810f089e 0x29ec02e82b5052a) (w 0x12405287c904d6 0x288c06983b10c4a 0x91c11b86e10f3e 0x394141829100ce)) (q (w 0x1f22033c4130456 0x19ec51240a581a6 0x19ec10440e59d72 0x53e45180810fca) (w 0x104c139827901c9 0x476070811c846f 0x124135837d02d6 0x53c11b88a30826))))))) (q (q (q (q (q (q (w 0x34c05285c500ce 0xd74147834480cf 0x53e50a805c81a7 0x4ae5448c230255) (w 0x17740588eef1235 0x19e033895b00ce 0x99c6c885c501c9 0x29422180670356)) (q (w 0x47413540b18826 0xde419684430092 0x228c20980b1014a 0x29620980a50886) (w 0x292058cc23115d 0x19e03381ab0bbe 0x19c71440a59632 0x4765d6805c81cb))) (q (q (w 0x8de4238aed0ad5 0x239c47f87af0e99 0x19c1b6426b80ce 0xa0e033848084f3) (w 0x75e37e81d70029 0xa4647389cf11c5 0x2e1402085c70161 0x2c619281990b8a)) (q (w 0x212c0ccc0e11009 0x12445e8e4102d6 0xad42218eec856b 0x2b6441642b58456) (w 0x50e03384c70286 0x172170cd3710bd 0x181415c42e588d2 0xc46302863c8573)))) (q (q (q (w 0xdca189c9fd00b9 0x181415b432580ce 0xcae3028474856f 0x2662152c0670549) (w 0x18bc02e434580ce 0xdb6033864e86cb 0x192a1b9c0670c91 0x118c02e437580ce)) (q (w 0xee6233805c873b 0x1721e6c60508e5 0x11b402e43df88de 0xf9630b805c87c7) (w 0x17ca200c0670bed 0x19c2fa440b80ce 0x109603384a28827 0x172156c2ad00b9))) (q (q (w 0xac402e44278c62 0xabe157805c8563 0x17e21b7c06706dd 0x2c1402e442980ce) (w 0x111e3028acc888b 0x20b222ac0671541 0x19c37a445980ce 0x119e31a805c88c7)) (q (w 0x14c2234c0671a11 0x19c5e2446d80ce 0x11ce24b805c88df 0x389223ac0670f89) (w 0x19c6ef448180ce 0x12460338532891b 0x17224ac0670a69 0x260402e4497911e))))) (q (q (q (q (w 0xffe30283fe8937 0x300224fcc5900b9 0x318c02e44a38c0a 0x12ae64a805c894b) (w 0x322a25cc8ab00b9 0x218c02e44bb80ce 0x1326338805c8983 0x17226dc6050ed5)) (q (w 0x181460e44e389e6 0x13ce033853689d7 0x17227bccaf00b9 0x1814663451390ce) (w 0x14ae03385708a53 0x15d2298cca500b9 0x298402e453380ce 0x14de66f805c8a6b))) (q (q (w 0x17229ccb3500b9 0x19c2fe453b9b2e 0x15665bf805c8aaf 0x36d21f4c60507d1) (w 0x18146d445698c0a 0x15c66b8805c8ad7 0x17220dc41b00b9 0x19c71345739b8e)) (q (w 0x1ae035805c8aeb 0x15222cccbfb00b9 0x19c38945498c0a 0x1696033874c8b47) (w 0x1722d7c7fb00b9 0x132c02e45b594ae 0x170e5b6805c8997 0x18aa2f9ce1500b9)))) (q (q (q (w 0x19c3cc45f580ce 0x17e603387b28bef 0x1fca2fec0670f7d 0x19c73a461180ce) (w 0x186e03388268c2f 0x22a230ec06710e1 0x19c6ff462380ce 0x18be3028c3a8c57)) (q (w 0x26d2318c0671dbd 0x3bd402e463580ce 0x138603384e08c6f 0x3c9a31ec6051569) (w 0x181438246498c0a 0x165e2cb805c8c97 0x117a326c067103d 0x19c06f445f8c0a))) (q (q (w 0x193e5e5805c81bf 0x522305c6050c15 0x181427441498c0a 0xef630283bc89d3) (w 0x1aca01ac0670069 0x76c02e465d8c0a 0xa6014805c83b7 0x262232fc0670dc5)) (q (w 0x273402e466580ce 0x19d64db805c8ce3 0x1721a1c34300b9 0x19c30a46778d2a) (w 0x148e03385228c2b 0x2bf233dc0671a19 0x2dbc02e469580ce 0x1ace532805c8d3b)))))) (q (q (q (q (q (w 0x1ef235cc6051995 0x25402e46bd80ce 0x18860338620812b 0x9621e8c06707a1) (w 0x19c01d425980ce 0xa7e033829e8077 0xf7235fc60515ed 0x181418b43dd80ce)) (q (w 0x55e0ab805c862f 0x2292360c0671489 0x181411e46e18c0a 0x1b8e302889a847b) (w 0x1bbe033860510ed 0x155237ac06710fd 0x181413645558c0a 0x1bfe641805c84db))) (q (q (w 0x172381c6050f8d 0x15dc02e47059602 0x1c4e5ca805c8aef 0x17238acbbf00b9) (w 0x19c68542a98552 0x1c8e0338b1e8e43 0x27ba3a6c0671589 0x2cdc02e475980ce)) (q (w 0x1d8e593805c8ebb 0xf3a3b5caab00b9 0x19c57543cf80ce 0x1df60338ab28ee3) (w 0x1723c2c0671c55 0x19c08c47959786 0xae033802a8233 0x2e2202bc05700b9)))) (q (q (q (w 0x19c224479980ce 0xb0603382c08893 0x1ea112c0670449 0x18140c9407b8c0a) (w 0x133e267805c8327 0x1d23d9c0671749 0x2f3402e40758c0a 0x1eee5dc805c8f6f)) (q (w 0x332037c06700dd 0x19c08840cd80ce 0x1ef60338be28223 0xaea0ddc0670375) (w 0x181423c406780ce 0x5460a8805c8577 0x1720ecc60503b1 0x75c02e4327864e))) (q (q (w 0x75e3d788e680bb 0x23f223cc56d0cc1 0x23cc42388d316e6 0xc8457783d68adb) (w 0x1e4e3c988cc8c0b 0x382a3d7c2e50f81 0x248c3dfc4910a7a 0x12dc4a447c59242)) (q (w 0x29dc69247c7927a 0x1bd23e4c85710b2 0x1a64147819b058e 0x15e441d47d581ca) (w 0x15f46b347dd92ae 0x10042c584128fc3 0x15160c885448b17 0x23944718ecf116d))))) (q (q (q (q (w 0x1fbe21c8da48fcf 0x34aa3f9c50308b1 0xa5411e47fb8b9e 0x3b3c45c48039172) (w 0x20263d48e22900f 0x201e47d880711f9 0x230a40bc2950e45 0x207e28184b108b2)) (q (w 0x22f2413c4b10fe5 0x173c3e5482d8bca 0x30dc35382b70cd6 0x1a9e4638c231aae) (w 0x1a9c460850908b1 0x230c416881f0962 0x12c422c48399042 0x21562f088bc9093))) (q (q (w 0x1f2c12385d30f25 0x16ec168819506f2 0x19ac3128447059a 0x1e4e46884b10cd2) (w 0x231c4d382cf0cf1 0x217645c88d10962 0x1c6c3c78625038d 0x23344d084690ce6)) (q (w 0x1e4c45c885d1782 0x20e446888551192 0x12c440f882d0356 0x11645de88cc838f) (w 0x20841ad84b10e36 0x71c0d588c3116e 0x20e674e88cc8f27 0x142428588c10fde)))) (q (q (q (w 0x22c422c84f30602 0x219446288d10e42 0x22dc1ad84b11176 0x1764466485d9042) (w 0x22c427982ff0fde 0x22ec43288c50e42 0x22dc285835b0962 0x217426a87fd1042)) (q (w 0x230c2588459038e 0xb3c39047938f26 0xda44638c23134e 0x71c45b882106b6) (w 0xe5464b47938f26 0x169c0fb833290bb 0x1e044648bd70f7e 0x231443c872f0922))) (q (q (w 0x2154199c59d1176 0x1cbe1e084b109e6 0x232c431c5dd1179 0x353c1d0472f8e5e) (w 0x19ac2dd885d0e5e 0x140c284850d0a16 0x22dc25888c708b2 0x208446180f9038e)) (q (w 0x2f5c227889c8a1b 0x1ea42f084fb1aae 0x10e445e839307e2 0x142c22188c1119a) (w 0x13cc3d085030a12 0x22ec462847508b2 0x230c3c988b90962 0x308c201863f1042)))))))) (q (q (q (q (q (q (w 0xcca1c9c8c70a1a 0x232c27988550872 0x233433585bb0b8e 0x142428588c11d3a) (w 0x11a43ab881f068a 0xe4c3fe89a70806 0x231c0e388b71186 0x21020e3c8210962)) (q (w 0x6541888843184a 0x1774334848f1d26 0x231c2f488bd0d7e 0x208428488c10a06) (w 0x28cc5eb4333838e 0xf9c2d585a7089a 0x128a1c9c5bb1196 0x12443c08393165a))) (q (q (w 0x174c33581c70082 0x23042818333119a 0x22f2199c8210a12 0x143646683938bae) (w 0x17842518bd70b81 0x1afc46383a7072e 0x128e24887811196 0x1fbc34883630b49)) (q (w 0x23440e583050602 0x22f473285dd0946 0xccc45c850d0872 0x22ec43288c5054a) (w 0x142c28181c70962 0x71e41085091182 0x71c152c4690ead 0xd3a0e3c8c31092)))) (q (q (q (w 0x56406280d70596 0x348424281c7026a 0x230c25887f3038e 0x2b7420b815a818b) (w 0x231c4d384d30a2e 0x4d606281c7026a 0x34842428ca70799 0x230c25884590a06)) (q (w 0x31609a80c5038e 0x19ac36185c71195 0xf0c28181e50d02 0x72445c89ad08b2) (w 0x22ec43288c5184a 0x230c0e384b1118e 0x12343a784690eae 0x5660278b46826b))) (q (q (w 0x794340812502c6 0x3bc37984590786 0x12343a7869701d2 0x14bc09a88d1024b) (w 0x123407780e90e8e 0x2194462801508ae 0x210c46184b11176 0x3fc05441359182)) (q (w 0x1dc655815f195a 0x233418c88bd0fae 0x116421985031782 0x23442468a1d0de6) (w 0x231c09a89a709aa 0x3fe46181c70962 0x217403b8c37176d 0x1b8c30c415b8736))))) (q (q (q (q (w 0x71c06284df01a2 0x140c334848f088e 0x3440ad8c2281a3 0x540e388c70a06) (w 0x12c422c87fd01c6 0x10845db40d19186 0x133428e866b186e 0x65403c415b9846)) (q (w 0x207c334844705a6 0x231c068815b10ba 0x1ff40718015038e 0x1e642180c501fe) (w 0xdec1778ac108d9 0x234445c80c58962 0x19cc42a88c881a3 0x234432184b1119a))) (q (q (w 0x1c9c2cf837081ff 0x189c28684390fde 0xdb41b98301060a 0x22dc45d8865118a) (w 0x10343d8871111a2 0x1d5c25889ad08b2 0x56e461884308d2 0x1c9c1ac8b390cf5)) (q (w 0x189c31481530c86 0x14cc2e98bd682a7 0x1c9c237847b0aba 0x231436386910eea) (w 0x1ec425888bb10ca 0x1c3a0afc5e908d2 0x57c1ac83710492 0x11b4180830501fe)))) (q (q (q (w 0x10340ad83cb02a6 0x1d5c06889ad08b2 0x231446884690e22 0x230c25888bb10ca) (w 0x207c03c88b71086 0xdc43158e6680f3 0x20ec48187f107a6 0x12dc48a8969112a)) (q (w 0x34623484590e22 0x124207fc4b708b1 0x3fc48d415b9382 0xb5400a85d70112) (w 0xb9458340ff8a06 0x19ac28a819701fe 0x3fe2e685590b9a 0x202c47a82f70f09))) (q (q (w 0x309c61283450c06 0x164c28a83310962 0x65c2e685031492 0x3fc32584690eae) (w 0x7262258c5282bf 0x187c2e6815f0cd5 0x164c0e440ff81fe 0x57c5e38d8682bf)) (q (w 0x9c20afc5cd032e 0x308c612801508b2 0x140c28e83310962 0x7260cb82d51b0e) (w 0x20430d42718c3e 0xa41d681508597 0x11641ee84b1002a 0x1e540cb88f51c92)))))) (q (q (q (q (q (w 0x19ac28184690eae 0xb5407f85cd04e2 0x10cc2128b0882a3 0xdd43c2857b0c06) (w 0x267c3ab815105f2 0x19ac281847508d2 0x2242e686670c4a 0x166a0a5c14b0392)) (q (w 0x63c335838108c2 0x3fc13a84430b9a 0x34447a41518296 0x1f744a441978cf6) (w 0x1de40a68e228393 0xbd436586910f52 0x93c648414d85e2 0x69c53181a704e3))) (q (q (w 0x17a433d85d90356 0x9d623a876d041e 0x9d40a682d714c5 0x18943078179051a) (w 0x173410785e90cce 0x9d623a87a10eda 0x14f4169c5d71245 0x9d62e9863f04ea)) (q (w 0x9d416bc5d711dd 0x1c84469427582a2 0x187c13a86c48667 0x34400a42758baa) (w 0x140c10785d70052 0xb5452782470806 0x10642cd815104ee 0x63c33384930a3e)))) (q (q (q (w 0x52c33580ff0702 0x34613a85cd0ab2 0x175c01481970029 0x166c123827701a2) (w 0xe0428f84030832 0x199c2ac85030926 0x52c0a882750cd6 0x63c10785cd01fe)) (q (w 0x140c3b840d185aa 0x3fe2488557151a 0x210a0a5c1ad05bd 0x54645b88c10eb2) (w 0x3619183290019 0xeca0cbc5dd0051 0xf8425341ad896e 0x1aa13ac0a9169e))) (q (q (w 0x12ba0edc4c903b6 0xb940ee427785ca 0xedc45e41dd918e 0x13f413b81390a26) (w 0xb9446381db03ba 0x22f42f08b5c83bb 0x38c42141dd83ba 0x30943fe8c23002a)) (q (w 0x120c2994277918e 0xf2c5ba437388a2 0x2f5c1b987510703 0x51445d88c51192) (w 0x13cc22c840d038e 0x11d43b688c30962 0xeae22b83aa879b 0x14321f0cbc11199))))) (q (q (q (q (w 0x3140b487d7087a 0x116428184f3038e 0x12c4461827711a2 0x105e092852e818b) (w 0x85c1e581531d51 0x37c4326846d039e 0x269c3fe82cf0cca 0x31445c8417002a)) (q (w 0x1d1438888d11086 0x11a427982770a0e 0x12c4460845908ea 0x231c45d8865118a) (w 0x31646181c7028a 0x115432683cb0ea1 0x51445d88c5059e 0x103423a899f038e))) (q (q (w 0x12c4461845909e6 0x11ec299415391a2 0x17745eb87510906 0x1f5c21d88bd10aa) (w 0x269c03c815302d2 0x51446388bb118a 0x9dc06284e5038e 0x230c22c84f3081a)) (q (w 0x17741e641538962 0x54c00a88bd10aa 0x4d2062c0c509ca 0x71c28e866b0c16) (w 0x3141cd839509ba 0x355c42a8bd6826b 0x1d44241847b0c1a 0x100c0a288bb118a)))) (q (w 0x116427280c5038e 0x11d43d084b11186 0x54c21c883882a7 0x31446184b109e6) (w 0x2a7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412584594056007590027),(7,1026919682631073939),(8,1053922586415644778),(10,14362787926),(11,1188999232510689289),(18,963884132261617799),(20,995415378846400626),(21,30225580753343275612758033),(26,1117019163707097185),(27,75264635322574959376261330),(29,58830449360938),(31,1035928528602734689),(32,14362878139),(36,1581239),(43,75264044981721456765763698),(45,2332724718724998253256490438705158),(46,1017933376915390550),(51,66499000275189672045895722),(52,8744666513181148037259),(53,1026941125993382002),(55,50032745373715),(58,950359589014364275),(60,9150562441745373487158),(61,1666451723256750181),(68,16644972664),(69,269902968788146322503121567778),(72,136903090692231),(74,9187505481584932495474),(78,74961407666921881160179847),(79,963876435344498833),(80,1585329197751697425),(81,62126769504303),(82,287),(88,1121528261564129461),(93,544986688108634168),(94,2312442301262406305528384630046738),(96,134700644655253),(97,639585922937577511),(98,977393281540186166),(102,2398346977998698528794),(104,16174653495),(105,11585073224685896048666),(108,65289816399338940839116936),(110,14362787992),(111,9150666050926625734753),(114,432),(122,289712427268387664956875931682),(123,129754922918058),(127,869295890736357456),(128,124258908258418),(129,792729752825872427),(131,869290946961055897),(134,16617317561419301641822435184342024198),(136,1349336658593059352075972732727893606598508578),(137,9777071615334374522886),(140,35737282355225),(141,1085492868750647441),(142,1035946125620830322),(144,824254950284402785),(146,164715775270654772721044123433514182131743),(148,122407096840672632358789126),(149,75264487744112172197150889),(150,8855279414832968810608),(154,977398779098325046),(159,66498963696978244131782802),(160,12885426222),(161,66526963490841),(164,981902925864427635),(165,767611684168065468537604784168),(166,33801217360022313011377338762068873468206637219874),(167,136903291977842),(168,981886985562406926),(169,986407627620507702),(170,13825925184),(171,12550856818),(172,104576326557677773400432651),(173,359),(175,1121528809977520273),(177,157232243359758),(182,8154397743114857177230),(185,80273610948643),(190,7896138809285666750528),(191,94018043199622),(192,98416089710726),(193,124804368777350),(196,14905419600110310195234),(197,7505387883296789250697935456788507),(198,8855419042361449373723),(201,837770147750010995),(203,1058467423098429554),(204,113259898658847),(205,11585037196439035723823),(213,1425454),(214,4464621029226963460152),(215,10847144912192706764806),(216,100616656707630),(217,121510397894811),(218,61484137579594074254026127533993844763),(219,136904701305001),(221,156548001685547136136507382776407676731426),(222,9150684070826116391064),(223,1035929631336022183),(224,1035923583082487942),(227,977381185167450166),(228,104581233963596472277155899),(229,4464621025927824416824),(232,34155991763778153507987503),(235,8855301948774091194429),(236,72846414577305448212709491),(237,68917110632761708053446770),(238,986406528108871734),(239,136355281010803),(242,117269494288334069109948482),(243,128102769434758),(252,163425616307353245215308726278),(253,10994736874783114616842),(254,10994736881380184383498),(256,2028404384168011874736454016057359),(260,1080943082922696719),(261,13651563510269865779250),(262,1053937981860438154),(271,1925150),(272,1695790),(274,4464621025927287545903),(276,1540279456911474758),(283,1080969473349320734),(286,70730646814484620961644594),(288,120410617389210),(289,8043753299772299427996),(293,1017933926738837618),(294,1771099123350428139534),(300,960738189015586725194300145681),(302,8855473046524315656291),(305,2271877479334687806636249575604240),(309,8855301948774091194416),(310,842273197487636595),(312,32702437332454480851705718958408879864043574444066),(314,4361238062473167932601977978077324),(316,11806425149670160793647),(317,747788327911271366909235642399),(318,747788327911460538984306098190),(321,62129386946608),(322,7261360160768999016161786257309768),(323,269898132162440588308129267722),(328,886437612163849164542370693178),(329,916146359718112981084990226462),(333,1338782651207984607975840436797446),(334,11289920813158069854226),(335,247617327665806401165731291165),(337,101167352160403),(338,353),(340,8412584595154713919602),(341,842274297670393994),(342,102816619585650),(343,100617327632498),(344,102816350888050),(345,837769598330101906),(346,9187406396345615261743),(347,819754100241612915),(348,837768498751094899),(349,9150666053125783519347),(350,168229171830835),(352,4169432588352093814832),(354,1819518574713471015),(357,3800277003555106447377),(359,1116998272919207993),(361,16175153258),(363,16174809152),(368,1116976276981882910),(370,120410953375858),(374,104576326557677776622018591),(382,119860593377307),(388,199018853261347),(389,2028399433919380983149711151349784),(390,8412584595154512593049),(391,1080990364070625361),(392,1117027411990839411),(393,842271545871089778),(395,72544293987523164351414387),(396,1585329197751664657),(397,34155733486820580630077454),(398,1558296054712582170),(402,175926222979120),(403,1121515066619011186),(405,981901281160478835),(408,16712081624),(409,864793387063525432),(411,120409074098323),(417,136904969658482),(418,193520556802136),(426,8634112159971199967296),(434,16712114290),(438,1693419987324829752),(439,175926223011896),(440,175926223011888),(441,517967839459205205),(442,1693419988130267192),(447,86444911500994322106671130),(448,13208332681419567013961),(457,16174727222),(460,118210990121095),(462,118211795902578),(463,120410953392282),(467,1121521666306441416),(468,1468220762355195910),(469,846849518568709254457613541448),(472,134156526633137),(473,544997684231733304),(474,127008090284239),(476,120410819158130),(478,69521278376644494291419251),(482,116010826260627),(487,34155438284886500071055374),(488,145657469730896578290034604044681771958290),(489,123314123386405015691821122),(490,1026926829993549984),(491,9187559539076192723097),(494,1585333595798208599),(495,120410684416114),(496,990904630178086966),(497,118211661160562),(498,134704335839346),(500,9150666053125447975027),(502,1486237360156401674),(503,1486246156249423882),(507,1053963273782313099),(510,995415378242396298),(511,579422437386274564424498511987),(512,1657386792527724592),(515,1630361895557636173),(517,1657386792527921232),(521,1657386792527921200),(525,8338874179505261527154),(527,35738087718941),(530,193520556802128),(531,136905641074802),(532,1657386792259289136),(533,1035946125889749126),(534,1035948325248549011),(546,986406529451376754),(547,1117027412326383731),(548,8855473062466563088476),(550,8633913996085943459883),(556,6510313560),(558,12470404365078758055954),(559,70730646814484068185931814),(561,3579082731499056414746),(562,118211795427475),(563,124259244089458),(564,413),(566,66528238829624),(568,8117553796211801292946),(569,968391028410359922),(570,420),(572,1121523315305283751),(576,416),(580,74962256289203563611160632),(582,428),(584,424),(586,32438948806682),(587,124259646742642),(589,986407080079966322),(591,9187505489833484804210),(592,16174923882),(594,75264524628595319854661746),(597,124259378307186),(601,3408064),(604,8080646800015688802418),(605,1441187618846318617),(608,990912325082046578),(613,1121521663890137202),(615,118211795427442),(619,128103306305670),(621,69520097640890996618215539),(624,299615948062349129859136684098),(625,1017933926738862194),(628,981902930159394931),(629,837770147146121331),(630,12765561280206010277919),(631,124523824041332732282282032),(632,3579082729848245289008),(633,6510280784),(635,1121520564580032626),(646,12214730806),(649,559615093345517799776568885302),(656,20106906160968600185575230289299628061),(657,8782530966338704686193726175043598),(658,544757696995541912651406917772),(659,12618090910408166268998),(660,121510196109427),(661,517972787932479526),(664,102814673166450),(665,63779392733266),(666,136904365719666),(667,134152365400178),(668,120411020517490),(669,1099002568590942322),(671,194620672491619),(672,194621209395299),(673,9150449853955188408377),(674,1121528264047124661),(675,15705358563),(676,1062978718233084019),(677,1859759),(682,8412710713540157333619),(683,6510313552),(684,16712040562),(685,9187505487634125914247),(692,9150666053125448015987),(693,1117008718078369907),(694,777497074875311477968066723887),(695,8597223188624259350711),(696,136904768422002),(697,986406527370879090),(698,32989308665882),(699,9187505468389987778674),(700,12765583798204147130397),(705,16107561072),(708,13282160193960348811304),(709,61146921975065661993044060364001869858),(710,13282196226605859799080),(715,75263971163203469512474738),(716,124257364779122),(719,1012665177679282912195445588002),(721,481918149437308975),(722,4362567728),(727,16711909490),(730,136903694680178),(731,136901479964807),(732,436884901674221593),(737,1121520564311597170),(738,136905305702581),(744,1080994218401956012),(761,8338910223695174844530),(762,113652751966364216383176756),(763,517972787932512298),(764,26391433527334),(766,1116992767508578334),(768,1117014218320576540),(770,1121528263040491673),(771,1414190210337841178),(773,1067473522573025395),(776,3579082731498989117471),(778,50583642456090),(779,206716307021912),(780,1117010919316668568),(781,463901001410535438),(782,53332421484570),(783,136355616497779),(784,517946396431958042),(785,32989308600346),(789,1441187618577784849),(790,12281708608),(791,842273197957398643),(792,931005871798895159290219675704),(793,203417369329699),(794,517946946456313882),(795,131957100290162),(798,569508639911113083534869594227),(804,69521020050158875686846579),(805,132504104575091),(807,1017933924591100018),(814,8080637788417044865139),(815,463901001343385614),(817,1121528812863488183),(823,981886983817388059),(824,990912328974811250),(825,544999334170386520),(826,8412557566960416800882),(827,1042382087290659613793833115686),(828,990858444381102136),(829,4362534960),(830,4169432579004432842799),(831,13429720619805338624043),(832,14351864145614343323654),(833,127005942538415),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,11142342363015744405542),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,15975704562301630013454),(843,3514655),(844,3547451),(845,9150666037730405523548),(846,136904365981810),(847,2203913),(848,1012669107979486760398422941730),(849,12282282041),(850,3350797),(851,41376684041201639277277142077714358326),(852,757653760826863226768471777298),(853,3318031),(854,16175022170),(855,3514641),(856,3547409),(857,136904768684146),(858,14462634693044667039750),(859,6288141257870824840332470433357874),(860,1103481976277581939),(861,33853944681719847509622818),(862,1441187618846343197),(864,828762940777127962),(865,12765628834200420605963),(866,16175120486),(868,14647165183078376472610),(869,14794739135668052885538),(870,1115127105272572548936901141727481802067623942),(871,66524816007216),(872,7748497304349169164377),(873,10884029392041627942946),(876,11031603344631304355874),(879,3383599),(880,916146359718113035518802288690),(881,981904029939548275),(883,792375319292005981896594251817),(885,1121528264047395029),(886,282280554095039643588122443794),(887,8634112117639264075814),(890,63779392602162),(891,515044717463179285298995609736),(892,3547447),(893,11879686237),(894,14362820694),(895,1121520566325100658),(896,954879131560116373),(897,8080637785666051260531),(898,136899600736370),(899,1639371844329496620),(901,8117382631936224346265),(903,1974318),(905,9187505488181733982322),(906,14765432946),(908,3547457),(909,62126769537071),(910,1053962723153895571),(911,3187015),(912,4362567736),(913,481917599077490714),(914,14942313105852063088706),(915,15052993570294320398402),(916,3318091),(918,1837515931799576582),(920,3318099),(922,80273610948709),(926,16174759994),(928,80273610948638),(931,3514711),(932,936862535235256395),(933,34458075451054643992690728),(934,113648177664727395913367582),(935,3514715),(936,247616118703174372530829410332),(938,1035908187906162790),(940,50031738740750),(942,136903694557298),(943,72544183090809514660061227),(945,8080511640343579205721),(946,1010270902122921203043815292947),(948,121510732496924),(949,1017931725836279922),(950,3449191),(951,122406174417886809864421391),(952,13577794536283472535632),(955,1117024663345430617),(957,2089335797133173826439968242941962),(958,96723216208178772049739824),(959,134155050057884),(960,3481963),(961,16616688747293212372292601788047179791),(966,1080944184179867760),(968,7969898764532966391943),(970,14295474290),(971,1441214007528063023),(972,481918149437284378),(974,111829918476942290041921591),(975,3416435),(976,3449203),(977,13577348635934797389872),(978,30226318708690562383929350),(983,70730241089747271422132338),(985,13577312604387119996975),(986,118211594215559),(987,75264635300050911911919730),(988,136355885244595),(989,986406525491798130),(990,66526963753040),(991,517973337956999210),(992,8634062630277010899082),(993,15503835248),(994,8634112167667781435434),(995,1117012560395837527),(996,896339319089083022074815307806),(997,1053945129088696492),(1002,4243233067197262110767),(1008,108203325485551235583762470),(1011,7261682063565781206096727329161263),(1015,18777373921608059924054163248659177506),(1020,9187577558973267247304),(1021,1098991022443438237),(1025,579425458704555253046377447483),(1027,7261682063566002567025611843829807),(1028,120906233092572646318964786),(1031,102816619380883),(1035,4243233054552609906714),(1041,65889888668765151050661916),(1043,14832836705),(1045,981883135527706767),(1046,12215246902),(1055,869290946692645017),(1066,15503638582),(1070,136354006147224),(1072,136903627759817),(1073,15772074038),(1077,837749804301860922),(1079,864771402066083904),(1082,113259496685702),(1084,14315123807345938333762),(1089,7822338331537795268742),(1093,2028404386284037923462673126735878),(1099,11806461178466844139537),(1104,8412584594056007590023),(1110,1117010367815032890),(1111,136903694680245),(1119,1053963273715146890),(1136,837768498281513018),(1174,1053968764360220768),(1176,1121530461929758904),(1199,130875075058983176161673230),(1205,106114617417873),(1217,783705507583754289),(1218,1639370194860736556),(1219,544997681681326127),(1221,196819561537571),(1223,11142342353119804121105),(1224,2629919),(1225,931005871798895162593184219232),(1226,1288142753595351054),(1227,8486340029205837258813),(1231,3449209),(1233,837722313356206107),(1234,1035930730914758803),(1235,1026940026482163865),(1236,14832697501),(1238,12986944725439260139551),(1240,8486484160886587252763),(1241,8043483056850581823504),(1244,86446830160559465074343983),(1245,8855473062466563088465),(1246,1080943081916342302),(1248,3481959),(1250,14765629643),(1251,544997684231667760),(1252,1058466873409683663),(1253,118761684885575),(1255,13208413754460270772294),(1256,1026937277300465809),(1257,3547423),(1260,11142297321521979711530),(1261,101167352111239),(1262,1121524965713928361),(1263,1441214007528095791),(1264,16711901397),(1265,8855419025868775497821),(1266,1080977173151883311),(1267,32342123274879160088256529),(1269,13208693013371295645766),(1272,11437499272096421175334),(1273,11142315338119512449038),(1274,131955220938833),(1276,126456051843159),(1277,7637848342013284106256),(1279,11437526296992653131814),(1280,1892382),(1281,14430118089),(1282,131957100216437),(1283,1855545175393804336),(1284,1053939631262097546),(1287,2629947),(1288,842273747645841542),(1289,1121523864993988761),(1291,869297544836251801),(1294,3514721),(1295,2892097),(1296,126458199982182),(1297,3416379),(1300,120959232483488),(1301,120410416455834),(1303,3481903),(1305,1892398),(1306,229),(1309,1441278881935401020),(1310,864791192133902366),(1312,3547439),(1313,106114617548960),(1315,127005875388591),(1316,125359158419656),(1317,1117010367546597430),(1318,1121530462063755417),(1319,1116998272918749241),(1320,515041091276092816812334497928),(1321,136901480038553),(1322,74960522101592658541912216),(1324,12550815883),(1327,11806425149669825175577),(1331,247606446115881701997610811420),(1332,1026926829389455513),(1333,132504104575136),(1334,102816418201768),(1335,8486484121853924925523),(1336,981884784526180383),(1337,13208413754460270542886),(1338,29922832695026112912244742),(1339,1053905541636317214),(1343,116560246309013),(1344,1080992019110355112),(1345,981870487116439579),(1347,1035930179346415643),(1349,102816686727315),(1350,3481969),(1352,1116994424628682904),(1353,842269349062525062),(1354,7933032288086968565895),(1355,8486484158686758821927),(1356,102816753819802),(1357,120960440549555),(1359,2170465435547780508135207559380998),(1361,13208332681418425950255),(1362,91281500304216125042147366),(1363,11142315338119445266446),(1366,14429134919),(1367,9150422825756194070571),(1368,1288061931101593614),(1371,120410080518298),(1372,1116998272918429726),(1375,9150666030035837517881),(1376,1802357),(1377,136903627784345),(1379,1035927976296177703),(1380,1026941125658230984),(1381,986406529451647123),(1383,14765433011),(1384,13651581469692323971154),(1386,8486470663288825249975),(1387,8855473083357954695207),(1388,958557),(1389,66526963794000),(1391,11142090152090762821673),(1392,11585073225236054728730),(1393,3416427),(1394,1035926881885814886),(1400,411078048925822023393198867443441444667426),(1401,1049465171377447046),(1402,282280555275775397087943393298),(1404,614090803521155593099473854511),(1409,118761685901513),(1412,1974368),(1415,118211594543239),(1416,1035947225669755014),(1418,7084387452663326171179),(1419,1040449725315375251),(1421,1116976274834137118),(1422,1035928531555958918),(1424,1925216),(1425,9150454355355659141272),(1429,16644923512),(1437,927847086824071227),(1438,14430126281),(1439,6715398548333900587023),(1440,113261912186911),(1442,15827824379233628250182),(1443,12765664862997775466522),(1444,8634067138824709456076),(1445,68916852360328629752225946),(1448,106115221397657),(1450,61479228978961233119319965065135325250),(1451,9150638968851158327395),(1452,13577312604388663763017),(1453,109412029908191688335450154),(1454,15436898511),(1455,16644431992),(1456,1998941),(1458,1747458235386396716),(1459,132504104665257),(1461,1288055334031802385),(1465,94904624852840169098043423),(1467,1117005970171936825),(1470,12765561280205473407007),(1472,1058466873409683661),(1473,15838650461),(1474,16712040629),(1475,1121530461929537689),(1477,8412557571358463312011),(1479,1058466323049865370),(1480,8043618185727237677083),(1481,113259361722383),(1483,3506368),(1488,106114214764697),(1489,127008023134343),(1491,113262181187611),(1492,1666466560019808338),(1493,1630433370859986986),(1495,14497275987),(1496,12550619187),(1497,1630361895557537869),(1498,12953321521),(1501,1933405),(1508,1612345298024603689),(1511,1121523865061097589),(1514,8634112156672665083962),(1515,8634112154473641828406),(1519,12064621012759039246370),(1520,916177787583101432530488442964),(1522,500915750973232424705161973518060919259202),(1523,1080966175620202523),(1525,13318999609771288756258),(1528,12214599767),(1529,91277847448039477437923375),(1530,120409074057373),(1531,29319808829428677921341469),(1532,127008090284167),(1534,15053083657681976754216),(1535,14905446625006609326090),(1537,15772155968),(1538,14161502355),(1540,106115221364881),(1541,127008090284233),(1542,1666466566462398514),(1543,120960977158219),(1547,13651113095329265180691),(1549,134156593627341),(1552,136904701567177),(1553,1121521666105204940),(1554,1121521666105114777),(1555,125359158403281),(1556,15772385453),(1557,1121523865061171353),(1558,130869503854043088608698382),(1559,9187518998982965002423),(1563,16711909557),(1564,15772385485),(1566,7674638247921580048399),(1571,1121523315305275561),(1573,893021),(1574,118761685901447),(1575,2150183023526277184971203076702218),(1576,101167352111273),(1579,130306826453197),(1582,53199119357155448965939336),(1589,1010267275345448851108805279782),(1594,13208413748962376736809),(1599,869297543158374545),(1602,123615100291544634567647238),(1603,117269494144196338226946082),(1604,1639371844329545772),(1606,122105197422654854925770786),(1607,106114214731921),(1612,981904030141407378),(1613,32039338462675541940101126),(1614,120960977551507),(1616,106115020071065),(1617,106114483224721),(1620,235301998436383),(1622,7637771781922016583734),(1624,12550750355),(1626,911186135677808726171221499951),(1627,9150620988537844391975),(1629,68915892971992665942253714),(1631,1026941125658214554),(1632,7933036814230610911367),(1638,7933032307882137796750),(1640,864790096045736000),(1642,995415378779332754),(1643,134156123463818),(1644,128657156038794),(1648,9150566928848098377817),(1649,1486308278656393226),(1652,12349530151),(1654,100617260753031),(1655,3367548648892260790728930442054176270729756678),(1657,16376537265),(1662,134156526633132),(1666,6494042137350181625991),(1667,9187577558973266985127),(1672,111225640025577860217970735),(1676,1974302),(1678,11584825526706189361181),(1681,75264044968212307621019794),(1682,13355929156955920621615),(1683,14429134931),(1685,1099008064873668765),(1693,134704335896755),(1696,106115221545133),(1707,15772377293),(1710,163421989087055435124835434502),(1713,106114617442449),(1715,13208386729564038815782),(1716,549957784193497929607120731413282958934050),(1718,950361788171845811),(1731,16175038637),(1735,1026919682631073959),(1736,136902151102633),(1737,101167351849095),(1740,123615100178952994213216266),(1745,68915671629080378624761991),(1756,1080943078694838302),(1757,120410617364555),(1765,1053941280395296874),(1766,102816082665619),(1767,1026919682631098536),(1768,113261778665640),(1769,1035941176207073319),(1783,1117005963795832919),(1786,747805852612901954708832616486),(1787,127005942538375),(1789,222109000056931),(1795,411078048925814595148352666896638757109794),(1798,117570471193471488694116358),(1804,14351864157160289329162),(1809,112443752355270242096021554),(1817,13872496542763753201720),(1819,891425031574052344718489354278),(1820,136903694655641),(1821,11437526291494759424041),(1822,11142045112795350163483),(1825,262474119626695491017844785186),(1828,1085492868750573725),(1830,12281389095),(1831,1666452816124330034),(1835,503637843795665278203456558679590902759458),(1837,828762946549137542),(1840,8855419025868774957083),(1842,123314123386407213708361757),(1851,91276150149420264703877134),(1855,981902378725490719),(1860,8117346603139205382289),(1866,66498483964537087903039633),(1868,986401578629161094),(1870,16175030477),(1873,9150639005139001606187),(1883,15839486109),(1884,1080962878159519856),(1894,1026919682966642856),(1895,108203104088588605979025455),(1899,869297544232272025),(1905,134156526633141),(1908,8855491099955487432747),(1912,842273747646120104),(1915,132504104542361),(1916,981887535050621074),(1922,9150566947541339070491),(1927,136903694672053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21740e3816500f1 0x10f41f04079818a 0x12c427980790fae 0x3140e3851d1186) (w 0x1e842738b5484ef 0x11d401d843b0a0a 0x23145eb84f308b2 0x113442a88cb1176)) (q (w 0x147461c43cb9132 0xf2e31f84030796 0x113442a8bd70075 0x3141f383f31196) (w 0x11343df43cd9132 0x23242dd85c71196 0x22f41e685e10846 0xf2c3eb80770866))) (q (q (w 0x54c46082770962 0x31444c81c70a3a 0x230c25884f31186 0x14cc27385a682a7) (w 0x230422c848115c6 0x232c2dd86250d4e 0x19a445e85e117ae 0x171c09a84b11186)) (q (w 0x71c28e81530cd6 0x1e43eb4135818a 0x233409a84f3087a 0x71c46384b11c92) (w 0x3141cd83951186 0x19542234079905a 0x4d63d08474818b 0x54e49e879d1185)))) (q (q (q (w 0x27620e3c2f906dd 0xbbc360427784aa 0xe5650f832486df 0xf2e17c84b70395) (w 0x5721e6c7ef0aad 0x95c16543e18e02 0x2344e884308597 0x239c05188d287e7)) (q (w 0xfce51a83f2882f 0x1fe2210c3e50cd1 0x140c2d7442386ca 0x211c55c80a28877) (w 0x724475444390b6 0x208428480a08393 0x230c46687d71182 0x94e129841e888f))) (q (q (w 0x23744a9825717e5 0x230c4a887e5129e 0x112e07285571482 0xc32228c5fd108d) (w 0x28d41d0430d946a 0x115651a89a68743 0x3a230ca351491 0x28d4004400f946a)) (q (w 0x11be51a8c228013 0x127a1d3ca35074d 0x28d4613447b946a 0x127e51a84a48927) (w 0x2b22251ca351849 0x28d465f44a5946a 0x133651a8cba8993 0x368a26eca351a45))))) (q (q (q (q (w 0x28d403544df946a 0x132e51a84ca80d7 0x2e2a273ca351b9d 0x28d45a5450b946a) (w 0x147e51a86748a2f 0x25208dca350235 0x28d41ea4095946a 0x14be51a8ecc87ab)) (q (w 0x363a2c9ca3513a1 0x28d4534459b946a 0x155651a85548b83 0x156a2e6ca351141) (w 0x28d42bb455b946a 0x17f651a87128aef 0xaa2301ca351c91 0x28d402b42a9946a))) (q (q (w 0x3651a800c80af 0x184a0edca3503b5 0x179448d464d9762 0xc5426f82ea8cab) (w 0x51c0364315832a 0x1abc34b809902c6 0x1c9c352848d00db 0x10042a885bf0b7a)) (q (w 0x51e12b83cf08fe 0x7c05a8113002d 0x8e40b1809b02ea 0x29044e986b1185a) (w 0xc6421281470f36 0x26200fc2a504ae 0x263c02386e50d5e 0x11e12b81f5049a)))) (q (q (q (w 0x3ec036869f0061 0x1004214821d03aa 0x26404d8319084a 0x1b7c3578a1d0f1e) (w 0x1b2018c2570dca 0x109407d80170d3e 0x1abc04d8a1d0632 0x8e44c781ed091a)) (q (w 0xe34000838b0062 0x1f40238257003e 0x5e16d867a8003 0xe140d581f30075) (w 0x2a8a00fc8d50712 0x313a018c3890706 0x56c01840478426 0x1b62f089048063))) (q (q (w 0x179444f8031121a 0x4d43094031920a 0xc40ab88ba8133 0x243c2f2801e8137) (w 0x7e04d89050bba 0x26204dc0290b5d 0x7e00f83870712 0x27aa04cc35b1a39)) (q (w 0x7c23a82890eda 0x22ec1c48383121a 0x139a00fc06d0062 0x22f2018c3150b6e) (w 0x36c6cc406d8092 0xd5401d40fb803e 0x146c33641138b3a 0x3844284135891e)))))) (q (q (q (q (q (w 0x16dc00441479016 0x7561348d048013 0x184a10ec2610cf5 0xc92134c5611396) (w 0x4ea152c1631322 0x116209dc4ff193a 0x2d8422c4383898e 0x27742b8438586ca)) (q (w 0xe5405043878b2e 0xe2e00f83cc8713 0x96c12f8a670a12 0x95412786ba871b) (w 0x2afc39042198432 0xe56234871113be 0xf364928b770145 0x1440b143cf86d2))) (q (q (w 0x110c70c876f0476 0x2dc15f8c87191a 0x1a4c51786970d6e 0x124424683950d9e) (w 0x25841158ad708ea 0xda44be88cd111a 0xc54004448f803e 0xc5620183a08013)) (q (w 0x24921b7c36f0e41 0x5ac63f44c78bc2 0x25bc104861a89bf 0x3ae413384c70356) (w 0xdf45d08ca1048e 0x82602488cd02ce 0x1e32133c321185d 0x129228dc1370272)))) (q (q (q (w 0x75c390459787ea 0x8bc55845b791fe 0x123413586230d2e 0x75c41b88e710b6) (w 0x4bc09b810f0ccb 0x8ac58e466d8356 0x6ac06380070ceb 0x2ac234fc64f0a96)) (q (w 0xa3c10881cd0402 0x188c2db826b0d2e 0x2584446848d0aea 0x75c41b88e710b6) (w 0x12434f8201803e 0x4bc09b810f0166 0xbec561897c84d7 0x1a0434481a313e2))) (q (q (w 0x3c4076804d126e 0xd7407088151562 0x188434b869306be 0xa5424684750aea) (w 0x43c4b0888d0166 0x4dc473885b0192 0x23344b7812f106e 0x4721aec01f04d6)) (q (w 0x476063824b16ba 0x216c08e80f1126d 0x9ae1ae826b119a 0x3c449b8b171249) (w 0x9ac02488cd10b6 0x188e16c857486bb 0x75e0eb88e70b6e 0xd743368a47119a))))) (q (q (q (q (w 0x9ac09b80c7021e 0x9ae035812f825e 0x216a1aec24117cd 0x2334135893701e2) (w 0x254c3bb845884d7 0x1ac27e8503029e 0xf7c13582af025e 0x9045f38200829f)) (q (w 0x1240a7812f0166 0x3832100c12f101e 0x223442d816301de 0x7c246869711ce) (w 0x2a9c3c185f884d7 0x16de00f8491145e 0x19ec118826b190d 0x16dc0ce82e905de))) (q (q (w 0x2cc02488ff10b6 0x24dc0658961111a 0x25d43ea8ee908d6 0x179447381ab089e) (w 0x184a065c14f180a 0x233414a85e104ba 0x25d4240879f0196 0x53c60288e7089e)) (q (w 0x80610080cb8bba 0x804466835d102d 0x2e3c4ba814f0356 0x1794473812f0196) (w 0x17842fb896e8403 0x2e3c4ba835103d2 0x80428083e7029e 0x32e492812f0196)))) (q (q (q (w 0x6aa097c53d12e9 0x2a7a0a7c01f0056 0x7c3434201803e 0xe00f800284bb) (w 0x1a3a135c01f0d19 0x7c5f242e9803e 0x11ae00f875086bb 0x21e2336c01f0e49)) (q (w 0x7c3934687803e 0x1a0600f86808d1b 0x3212342c01f0d09 0x7c0fc468f803e) (w 0x1a7e00f877a83f3 0x1dba352c01f19dd 0x7c70c46a7803e 0x1ac600f888a8d5f))) (q (q (w 0x399235bc01f1c19 0x7c29046bf803e 0x4a600f81288a43 0x148a270c01f09c1) (w 0x7c1e84523803e 0x1b0600f86cc87a3 0xa7a1e9c01f07a5 0x7c6ae429f803e)) (q (w 0x1b3600f87ee8d8f 0xa6a015c01f0055 0x7c088429b803e 0x6ee00f81ba8223) (w 0x4320f2c01f03c9 0x7c092410d803e 0x49619685b4803f 0x185228dc51b00d5))))))) (q (q (q (q (q (q (w 0x16d64a28e6113c6 0x278c2da8d2708b1 0x146c4a9830d0dbf 0x1bce07088148dcb) (w 0x1b9602488cd0dca 0x1b9409686df12a5 0x2492096c85b0a36 0x4f409682e5161e)) (q (w 0x146e0968007000a 0x1bcc0b38c7f0411 0x216c02488cd0a36 0x113c18685b48413) (w 0x82442d8925161e 0x2332096c12d12a6 0x4b442d80490de6 0x123a096c20900d6))) (q (q (w 0x55c2f281ab0846 0x4b447f83b5075a 0x882104c4ad124a 0x23fc186c5e1091e) (w 0x12c41c2892502ae 0x4b609689530412 0x198a062c2d10189 0x12459142098092)) (q (w 0xe1602486d085a3 0x2c72211c04914a9 0x55c00285e11536 0x2ac2247c5e509ea) (w 0x234c41280a5814a 0x2074015451b908e 0xaa2dac7cf1062 0x2943ec88df10d2)))) (q (q (q (w 0x94c40d40a58b6a 0x146c05287d1108a 0x39dc1b840a58356 0x1c64520816304a7) (w 0xdc65cb80e50d2e 0x29228dc3fb156d 0x55c024807d0126 0x33f403486668127)) (q (w 0x17842f28b1d1a76 0x14040ab80050bba 0x24a034c5d707f6 0x1a628d8069011a) (w 0x37c4a8872311b9 0x6ac08082890d3a 0x175c2f085e50a8e 0x123c08780050bba))) (q (q (w 0x136a034c15700d2 0x24e034800b000a 0x29603e808d04f9 0x214443e894b029d) (w 0x11bc06f88f50fca 0x17942eb83f3095a 0x28ac1cf85170bc2 0xfec002865d0272)) (q (w 0x24a034c0690092 0x129a034c0690bc2 0x11841d6816d07b6 0x179403440938a52) (w 0x234c31a88b880d3 0x230c05087d6829f 0x145c666427d919a 0xf6e27f8501090e))))) (q (q (q (q (w 0x2c441ec80d901b9 0x13fc28c8501090e 0x10cc28b843081b3 0x121c2f281ab0896) (w 0x17842ee800b0e06 0x175c27f85030a02 0x29da225c06907f6 0x24b4224853d04f6)) (q (w 0xd440f4864d0356 0x11d452087a10896 0x175c2ee85e501ca 0x178427f8503089e) (w 0x10c213dc3fb0a02 0x26f2224cb110926 0x287413e855701e2 0xb9400a8bf1091a))) (q (q (w 0x13fc28185d704f6 0x9ee1fd850100d2 0x112e1fd846109fd 0xe5c1f983ad0e05) (w 0x9ec1fd800b0896 0x1d1c5258228872f 0x113c246844301e2 0x36404f83a3002a)) (q (w 0x1acc22283bf0a02 0xee422483f315e6 0x111428084ff0bc2 0x1413d85d7072e) (w 0x6ac03483fb0016 0x1164563409f8bca 0x12b41a884b1014a 0x290403085d7085e)))) (q (q (q (w 0x140c2f085dd01ca 0x6ac04f83fb09fe 0x2030c0690bca 0x1f5c46688cb087a) (w 0x215c0d3831a8003 0x296421885b0fa2 0x2fc405280f10001 0x17940d585d70bc2)) (q (w 0x5404f808d00fa 0x13fc281806100d2 0x1f62000c5dd07f6 0x2dac59f87eb102e) (w 0x6ac246869702c6 0x123434b837e80c3 0x1a403081db002a 0x151c0008139021e))) (q (q (w 0x22e2030c5e50bba 0x208445b8247083e 0x3c405580a902d6 0xfcc1df83d901ba) (w 0x5420d83b90b26 0xfec005800503b6 0x18402c805f0266 0x409c85dd0a8e)) (q (w 0x16f41f6405980d2 0xba4692803b0e6e 0x232c466844d116e 0x3c4074886517ae) (w 0x19aa046c48115c6 0x22dc69285bb0126 0x2b8c02f8bd71196 0x1a400081390902)))))) (q (q (q (q (q (w 0x17e2f281ab0bba 0xba42bf872d0a55 0x238c43487e7034e 0x25e2049c81711ce) (w 0x323c71d8a811426 0x8bc17788fd0d4a 0xa5431a835b01a6 0x204c0d3862113e2)) (q (w 0x25744b688e5106a 0x39c07080931112 0x64046801500be 0x1be434c876d02c6) (w 0x39423a86971482 0x13940308059091a 0x6ac099810f008a 0x4e42ee85d70bca))) (q (q (w 0x1ac202cc0690002 0x17e410b82510032 0x69c24a87990cbe 0x215c422885b03e6) (w 0x164421885310b2 0x1a402285dd0bae 0x4e408785e50356 0x13f2000c5e10002)) (q (w 0x1a04343404585ca 0x17e3b581da80b3 0x1861d98aad14e5 0x1992034c15b1acd) (w 0x1e840a6408d97ce 0x19ec29e83591382 0x1b3c2d2849108ea 0x24e446896112ea)))) (q (q (q (w 0x1be40fb86e70d81 0x39431087590e22 0x25844b7809308d2 0x24e2638975111a) (w 0x251404983590e41 0x24e473818d01da 0x27e359875d1501 0x1a22052cb1511f9)) (q (w 0x6ec3df40ab8d02 0x2b8450781c681b3 0x56e35781e48267 0x13c22984c300b1) (w 0x15e41a28425080a 0x1d3c50e816316fa 0x1b1a02cc5090d2e 0x28418e827b809e))) (q (q (w 0x20a44ca8509022e 0x9543e1431b90e6 0xdfe06d826a863b 0xe5e479812711a5) (w 0x1ad21d6c68103c9 0x148c07243bf8d0a 0x1a042a9868887db 0xa540f581f10c1e)) (q (w 0x6220f8ca7502ee 0x1a1439543f38d4e 0x1dc501888287f7 0x29c057800d0b9a) (w 0x4fc06a80fd18ba 0x69c030400d86ee 0x29e26a8e3880c3 0x42c256802703cd))))) (q (q (q (q (w 0xb9462b845481ab 0x78402140fd8a72 0xe82021c0a9015a 0x32419540a9967a) (w 0x78612281aa815b 0x3a520f3c6910d19 0x119425483a10192 0x284c40240c9819e)) (q (w 0x9d402140cf85de 0x94c025869e8087 0x290423487110bf2 0x9541f6404b81ca) (w 0x25e4261835c848b 0x11fc4ba896d12ba 0x49626a812484eb 0x14ba1f6cbaf0c29))) (q (q (w 0x22bc1bc862f03c6 0x1354615832d0092 0x2ebc37a41e3824a 0x78c4728295080b) (w 0xcb45268625024a 0x49602488cb09aa 0x1a2436e8e3b03f5 0x1341af86af04d6)) (q (w 0x39c310863501a6 0xa54558811501da 0x38ec0308e4283c7 0x29ac52189750356) (w 0x184c6e58629041e 0xbbc19483230dea 0x59c2548b51089e 0x239414a81e3106a)))) (q (q (q (w 0x124465895d1112 0x1a6437c89d310b2 0x1e7c092897901ca 0x78e23a876d0902) (w 0x19a42e0852906a1 0x7ee22786f50c4a 0x7ec14485c10699 0x4220fdc1e30952)) (q (w 0xc4425680270646 0x335c66c80110182 0xd3c1218063026e 0x78c0928289069a) (w 0x1894202402783f6 0xd341a7806319ae 0x4263dc84a880c7 0xc5c0688cf31dad))) (q (q (w 0x4243338669083a 0x78c013804900c6 0x9e09280491196 0x1faa031c5e11245) (w 0x13cc177843d1812 0x25b416989750766 0x12c4092897900c6 0x3bdc6e54027804e)) (q (w 0x34422c85030e2a 0x42601380491196 0x20d403e85030019 0xf8c14f875909da) (w 0x250c0b5827f089e 0x23940ed89b90952 0x2164024895d1112 0x3601385d90356)))))))) (q (q (q (q (q (q (q (w 0x166450b8b6714d9 0x123434b874f001a 0x9c02488cb01a2 0x3608484b10a8e) (w 0x232c16584df0fd5 0x25b44ba88590092 0x17944914109801a 0x42608481e38356)) (q (w 0x12c41f6852d04e9 0x49c234878f09c2 0x42447281db1286 0x151c4b6800d12ea) (w 0x25e442c804912ba 0x360318027024a 0x232c00680f11269 0x232a006c8590092))) (q (q (w 0x204c42c804901c2 0x157c29f400d801a 0x141c5338be113e2 0x1cc433687670d7e) (w 0x82a013c1890d22 0xdd40e78027051a 0x1ec44ae888915b2 0x1be4240879f08d2)) (q (w 0x12f426184b101ca 0x9e10b84b7126a 0xdd42f882d312e9 0x158c2ea896c80c7) (w 0x39437c89ff0c12 0x3447e84750eda 0xed44b641098c82 0x10dc1318923034e)))) (q (q (q (w 0x25d408481c50222 0x18c32086290716 0x1c8410b80270aae 0x12f447e877d126a) (w 0x2574444800d096e 0x11a43d8871105aa 0x14aa013c4b10c7e 0xea00dc01b003a)) (q (w 0x2b7a00ec05100a6 0x7fc0d54063839a 0x49609c850a8213 0x16bc359858f08c1) (w 0x2ee05d845883f7 0x2d120ffc35915e1 0x1bfa00fcca9003e 0x1c7c0f2420b8772))) (q (q (w 0x1d1c29383c30756 0x90e246845909e6 0x24f2131c6c30d01 0x326c0b142759346) (w 0x1d3c34b861d168e 0x32c3c6427f891a 0x22f41e589248197 0x216a18bc8ef1252)) (q (w 0x211c42f8ab90396 0x3a407782e88647 0xca6121861d07a6 0x1234194874f0d85) (w 0x25b4471812706bf 0x215c442894114de 0x3a407782628757 0x225422b861103ca))))) (q (q (q (q (w 0x22b43e3885f12f2 0x98e37e84b5096e 0x250c444801f11f9 0x223400f89448773) (w 0xb143f043e391fe 0x19b41f181ad0ce6 0xee429e83730702 0x13cc20684750eda)) (q (w 0x10e427941ad88b2 0x5dc0ba823a858b 0xca40ac875886e7 0x1d3c46188b71722) (w 0x12043cf8633091a 0x1e7c03d80f108ae 0x37420acc0150902 0xca60838167107e))) (q (q (w 0x23421c0c4b709c1 0xf8e46488c509c2 0x128a202cc4b0801 0x106e0fd85af0a2a) (w 0x52a212c4e11249 0xba43b3442f8da6 0x1d7c11c44378a82 0x185c4b444458476)) (q (w 0x208414f88c08893 0x230c4628865116e 0x1196182867a8897 0x123e37e88ad003d) (w 0xd640e281f70d81 0x1b3c31089f101da 0x22f45bb87590266 0x235c17e89291246)))) (q (q (q (w 0x1be4477891d10e6 0x1a9c37844a781ca 0x26cc3f2429d853a 0xafc05b829c896b) (w 0x7cc1f7806e898f 0x290418081fe80df 0x394051871b03e6 0x21cc494892304aa)) (q (w 0x178c0d58925123a 0x235c16a855d0bb6 0x1abc34443ef8baa 0xcac245813e89b7) (w 0x5942548c0b0192 0xe2403f815a8193 0x3243ef8261054a 0x12c42618c0b1352))) (q (q (w 0x72c4028b3b0dfa 0x2ddc07081330796 0x24744398929117a 0xfbc46b8127124a) (w 0x1fe48c891b0baa 0x4ce130843d09dd 0x12c425b83b50df9 0x1fe2f0807e827f)) (q (w 0x23ac2a181cb11b9 0xe262f088ee82b7 0x1414336407f80fe 0x1a8434643b58312) (w 0x1ca403786a68917 0xc141ac81891c0e 0x1c6c12a80830602 0x18740d58a410146)))))) (q (q (q (q (q (w 0x246c3ac85e301ca 0x247443988d705fa 0x246416a855d1252 0x248c36186c680df) (w 0x176c0738af50e9e 0x1874246821d0032 0x235c439891d0eb2 0xf2c0e584c3097a)) (q (w 0x246c45e83cd16ee 0x1f0c03782fd1252 0x178448c85d500fe 0x1c8c44483f280df) (w 0x1544209407f8dda 0x7cc57843cd8a9e 0x1a342cf83d089bf 0x1874282843901d2))) (q (q (w 0x219446586110f7a 0x293c1808305118a 0x23ba276c12705f2 0x1b72037c5e100de) (w 0x177c0d544ef84d6 0x2e43138c168a13 0x1a2434886810d1a 0x21404183590f3e)) (q (w 0xc0418284350872 0x894122871b0966 0x97c21742258146 0x262217c35906ae) (w 0x23ac468883b052a 0x21cc11289248a37 0x235c48d8529923a 0x17542f181ab1252)))) (q (q (q (w 0x10be21781c68a5f 0xfca297c52f11dd 0xd8e2d2852306c6 0x1a9c35286d7035d) (w 0x6be1b885a5010a 0x1c8a297c5e10a5d 0x129408783e716b6 0x157e22781f30992)) (q (w 0x1af22bcc5e11251 0x1c4408a835b0c46 0x60c125459988d2 0x146426083f70302) (w 0x1ac37e43f785ca 0x72c1fb81d68983 0x12bc258810f0776 0xbe4172853900d6))) (q (q (w 0x2d0437e41d783ba 0x14bc03781d70777 0x176c2ea83ef0af2 0x6ba037c5e11236) (w 0x72c12a83050602 0x39452089751112 0x5d4345888c835f 0x178403788ee83af)) (q (w 0xdcc35b8c8680df 0x1e62129c16304a6 0x64c01f43ef9676 0xd40c9864887ef) (w 0x14be48d84ad0952 0x1c37187b509d5 0xd6297891b006a 0x20c1e186330759))))) (q (q (q (q (w 0x1d1c3ac852708ae 0x116423a87a1091a 0x13ae48c83ad89e6 0xee44bc452f8356) (w 0x98c2ec852e8773 0x1e8403d848d0e9e 0x1bf407480ef08ea 0x1bc01a891b0ba6)) (q (w 0xfba01ac8d7117a 0x1c3c1f7c923174e 0x1efa297c5d311ae 0x24840f9853d15a2) (w 0x113c23a87a11246 0x14642ec81ab1692 0x3a742e988d70a5e 0x246201ac06f006a))) (q (q (w 0x14be16a84a7894e 0x1e845a4844f1c9d 0x1464414457988ea 0x235c14a85990af2) (w 0xd42e9852f1d3a 0x180427f40358bae 0xefa297c10f022a 0x113c0c543bf8532)) (q (w 0x4540da882e8317 0x237c24741b5821e 0x123e46e88eb10d2 0x18c425e86290719) (w 0x150c0ad86cf038e 0x177446b4579916e 0x1adc49f86888b3f 0x141c34645b5824e)))) (q (q (q (w 0x247443982248a0f 0xe2c366835c844b 0x72c1ab84bd0986 0x22f45bb86cf038e) (w 0x24842be898b123a 0x249411281ab07ee 0x1c4401a8b2b0b3a 0x11d43b684690f1e)) (q (w 0x246c2ee806f0b3e 0x14a446b42258bba 0x1bc49483f70356 0x894253838b806a) (w 0x123e24788da894f 0x25244a285bf0359 0x14f424783ad1a4a 0xeac13183b901d2))) (q (q (w 0x13a40d586fd00f6 0x1d3c06f80130bca 0x2b8c23a87a1091a 0x1bc01a82250966) (w 0x15e446d41ad894e 0x237c43488eb11ce 0x98e23487b10e22 0x7dc363862b0d81)) (q (w 0x39c40b862103de 0x2344093875901da 0x25a444a894912f2 0x23320f7c4690e22) (w 0xefa049cabf0126 0x2dcc04184ed060e 0x6c2f281ab0146 0x232443288c102a2))))))) (q (q (q (q (q (q (w 0x24c07286991196 0x129c0d6826303de 0xc1e01a806f044a 0x18840b181f70d8d) (w 0x3b407380270b6a 0x97c0e5835702ea 0x261c0e389ff04b6 0xc1c14a86cf05f2)) (q (w 0x98c0f780930266 0x1a5c2348711035a 0x89423a8693091a 0x1a7a049c06f006a) (w 0x20c2df83570532 0x884688871b16e6 0x254c3ac87e11236 0x23744a58957129e))) (q (q (w 0x1e3c049893d12a2 0x1a6423a876d08d2 0x1bc01a822501ca 0x6b61fb81aa8127) (w 0x12c4013853d04d1 0xbe41e581cb0dfa 0x15f445e8027852a 0x235c49489251242)) (q (w 0x11d43d0876d0716 0x72e0378035044a 0x20c11982870075 0x1f8438d8301060a) (w 0x2f5420b82451a22 0x23ac47288e711c6 0x11a43c788df10d2 0x7be03784750eda)))) (q (q (q (w 0x20c1ab8bc9050d 0x1c6c051803b0b52 0x25f475182450a7a 0x25a444a897312f2) (w 0x98e0d584750eda 0x181c10c84650d75 0x13fc227810f0faa 0x16a41f3840909f6)) (q (w 0x3ba429e85190076 0x22344b78975011a 0x12cc57180e50d32 0x256444284de811b) (w 0xa6424a421992da 0x1e2c35b86810cfe 0x262c2a886910d12 0x20c10c857d1a22))) (q (q (w 0xd641b88a07060a 0x1c6c12a80a306ae 0x6ac0f78263011a 0xb5406f80130bca) (w 0x11d43b684690f1e 0x12cc57180e51482 0xea2046c4e500de 0x96c16381ef97be)) (q (w 0xf2c31884c30046 0x1f8463a86cf038e 0x22dc2a1815b0522 0x239447388e317aa) (w 0x1c4446f886911d6 0x11d43b684690f62 0x56e560860e8047 0x146c29e82950a32))))) (q (q (q (q (w 0x1e844b9897911a2 0x98e072869908ea 0x1b3c17c8987085d 0x256444288c9052a) (w 0x1a4c234871112de 0x20c143426988ea 0xa1e0d0803b06ae 0x11341ca82451a22)) (q (w 0x2f5c3f085e50356 0x11a43c788cb118a 0x1db4134857d1316 0x15f4013806f08ea) (w 0x8c1318269061a 0x1e843b681cb011a 0x1bc01a822508ea 0x40a011c09309ca))) (q (q (w 0xa1c38d4027848e 0x11a43c78d1103e6 0x1f840b1891b0442 0x255c4a78953036a) (w 0x24b44a888dd10fa 0x2b8c04984e50046 0x12cc34b876d0f42 0xd4112848d08ea)) (q (w 0x1a7c2db402380de 0x16a4383803a806b 0x1e2c3d68e230676 0x1e841ab83590d22) (w 0x714034408d88ea 0x1c8433d808d039e 0x13c13540938a7a 0xcec0b1803b0032)))) (q (q (q (w 0x1eb47118299067a 0xd5c1ac86910312 0x11d43d0848d0d2e 0x10a410d808a8207) (w 0xc04182836b0f46 0x16f4205408b8afa 0x34940d641b59766 0x6b410d86ba835b)) (q (w 0x20041678383080e 0x2b8c48188d310da 0x11d43b68bc90966 0xb0c037802311f6) (w 0x84c26d830a835b 0x2f242d387bf00aa 0x72e16184750eda 0x1aec5d9841115b5))) (q (q (w 0x6b407c81cb0436 0x240c47b886d0586 0x1db45e484b315c6 0x1bc01188fb08ea) (w 0x43c607839681f3 0xfdc40141ad8226 0x72e46984590c8a 0x89608784ff072d)) (q (w 0x8940a789db007d 0x6ac1f381cb0a06 0x2b8c4698d250b4e 0x23f41aa82ef0966) (w 0x1e640d4868e84c7 0x191c0d5868d00d2 0x72c5d983c9097a 0x23dc436855708b2)))))) (q (q (q (q (q (w 0x12cc57188fb11a6 0x181a0e5c8fd06aa 0x6b64698215035a 0x1aec314828f0479) (w 0x72c2818407035a 0x23f45e480f904c6 0x234c43685d306aa 0x1db42f488fb1206)) (q (w 0x2b8c072869908ea 0x3e603780230966 0x15d405b828f07a1 0x8c07c88f48397) (w 0x22e41c2836c81f3 0x9ac0c48c750b0a 0x64314844f0172 0xcec0b1823d0c26))) (q (q (w 0x1efc02a833f0426 0x234c47b886d0b4e 0x1a5c23487b111f6 0x11d43d0876d091a) (w 0x23f41aa84b315c6 0x12f43368788842b 0x11645d983c91912 0x86c131cbbb0aae)) (q (w 0x17a447b82150b76 0x23f41aa84b315c6 0xfdc35788b8842b 0x2ecc1e484bd0d0e) (w 0x23dc436855708b2 0x1544698d250356 0x1efc2598ae30b4e 0xfdc0a7405591f6)))) (q (q (q (w 0xf9c02a8503044a 0x234c69285a70356 0x23f41aa84b315c6 0x45428c882480ab) (w 0x234c30381ad072e 0x85402a85bb04c6 0x1a642f4890311ee 0x3e42598ae301ca)) (q (w 0x174c47e806f06aa 0x15601188f50046 0x50207cc0231805 0x62c112414f9a4a) (w 0x45441285190482 0x1e84469810f072e 0x62e2598ae308ea 0xa64147869f0281))) (q (q (w 0x23dc0898495009e 0x7cc110411391f6 0x53c2df88ef0226 0x158c2598ae311a6) (w 0x1db447d88ff0afa 0x23f40c5816308ea 0x3e4246869706aa 0x1bc011890300aa)) (q (w 0x156626803e8047 0x71c31882c70719 0x15445b85430d9e 0x12c445684bd11ae) (w 0x237c39e818d09c2 0x236c47188eb10d2 0x8c23487b10e22 0x27fa07cc8dd00de))))) (q (q (q (q (w 0xcf407685b50346 0x1b3c0e3821706ae 0x11a4388812710f6 0xbf2089c4750d26) (w 0xe6418a41418bae 0x338437e8687099e 0x138425b84bd0986 0x4c35b8141128a)) (q (w 0x2e4449f887b007e 0x49c4a489410226 0x8c03780f904ea 0xe7c28b88d681f3) (w 0x138425888ad0936 0x239c46e88eb11be 0x8c03788e30e7a 0xd5c1ac804a8227))) (q (q (w 0x3a8c38d82550097 0xfe42f289690356 0x2244be811f1252 0x94a0a0c9730a5e) (w 0x2ec224830102c2 0xfc0d580130ec6 0x11a43d887110bb2 0x394520848d0d2e)) (q (w 0x14640228a208027 0x151a0a7c10f150e 0x10fa0d1c1db0ba6 0x8a41ac83a504b2) (w 0x1adc22787390d12 0xc0418284fd10ca 0x140c20680f101de 0x1ef41ee80bb0892)))) (q (q (q (w 0x53c0d186fd096e 0x1d5c388810f0026 0x12343a384690f62 0x8c0378b090bd2) (w 0x3e408781130282 0x12e4414401380de 0x132428184590962 0x11617280450482)) (q (w 0x2afa0a7c12105d5 0x94c0d5814f07c6 0x120c23682ef0602 0x113c11483c308d6) (w 0x58407880ef09fa 0xf742248503081a 0x11437e84b70f7a 0x1d5c388811509ca))) (q (q (w 0x1d1c34b84690f62 0x5040728a41091a 0x8c07c810f0226 0x12a022c01300de) (w 0x6ac38d825503e6 0x246c1fc89510bca 0x47c4a9894f1296 0x43c08a876909fe)) (q (w 0x43c089804500de 0x1302009c01301f2 0x12c402a404581e2 0x237c46b88dd09c2) (w 0x23ac39e88e711c6 0x1bf41c088dc8097 0x239c47188df0096 0x3d2025c8eb0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x18c412f825b058e 0x150c36783330766 0x1cf4473804b116e 0x237c01184690f62) (w 0x1bc47188eb10d2 0x1a443d685f48097 0x164c45f8cc081eb 0x17744bc89e70fe2)) (q (w 0x179423181ab0a06 0x3134227839d0962 0x252406f8005161e 0x3e6044892912ae) (w 0x17cc55782890929 0x17742a389790bca 0x37c4ab4113800e 0x22407c89290226))) (q (q (w 0x6ac751827681f3 0x25f449485dd16be 0x23440728a410112 0x8c037897301f2) (w 0xd2044c04b0026 0x20c1ab8359016e 0x58c0f987990e46 0x2484491891d10e6)) (q (w 0x174c01ac48d0d2e 0x1bc2eb85d90356 0x2474439808a81f3 0x24944ef87971242) (w 0x44e234878f0e22 0x12520a0c59d0a12 0xbbc144867b004e 0xfc0a7812119da)))) (q (q (q (w 0x1a5c0b1807d1236 0x50401a81ab091a 0x12c04480f900de 0x130c24540278026) (w 0x1874390867b097a 0x2ddc48e887309c2 0x246c49289211232 0x3e4011806f004e)) (q (w 0x9e009804b0112 0xbbc281842105cd 0x2c3c25880bb08b2 0x25d201ac03f00aa) (w 0x112439181af09c2 0x17cc07484b70512 0x17940d580350dfa 0xfc00385dd0a8e))) (q (q (w 0x9c23487b105aa 0x8c025808901f2 0x1d2a01ac01300de 0xd5c1ac803f860a) (w 0x6ac38d80a30e46 0xb544a8894b0bca 0x3442090c5dd12a6 0xc1410c807f0aa2)) (q (w 0x28c12a835706b2 0xd4090407f8e36 0x12c04480f90046 0x125201ac0270026) (w 0x23141ab8359007e 0x261c1ca844d0146 0x177418685e50356 0x12c04480f90046))))) (q (q (q (q (w 0x9e0098035004e 0x118401686a30cf1 0x2cf421584af0962 0x143a016c2e50a72) (w 0x10fc64683630722 0x2ec2068301060a 0x1d4c3b187bd07ba 0x1a9c174891b0e76)) (q (w 0x20c01686fd01d2 0x21cc0b18b6b0032 0x1d5c34b8929123a 0x1394234848d01ca) (w 0xb62ec81ab0bd2 0xb9458781810495 0x1aa201ac64f0002 0x1a9c39187990de2))) (q (q (w 0x22644a8979007f 0x6aa016c5d70059 0x16742ef89290226 0x2b54177846c81f3) (w 0x151c29d86251252 0xb9429c84b101f2 0x2c3c0c1803481f3 0x474252806501f2)) (q (w 0x196172806b167a 0x1d8c49084490849 0x24a448d84690f62 0x22411040f9805a) (w 0xfc4ba408985aa 0x17940d5807f111a 0x3a407c85dd0112 0x29040b180650dfa)))) (q (q (q (w 0x1234072878f0d2e 0x12c16a802d08d2 0x9c009802300de 0x239c25883b28027) (w 0x3c437e81a30a72 0x23ac47188b70a86 0x151a016c02300de 0x76c33880a907ea)) (q (w 0x206428c847305ca 0x3c4070883b0dfa 0x2dda01fc8d10b32 0x230c52580bb0bae) (w 0xfc0d186fd01e2 0x8c0138013005a 0x4d4054404b80de 0x129423883f50b66))) (q (q (w 0x2cf408e854708c2 0xb940ed806b0a72 0x23341c088c280cb 0x1bf407889f9118a) (w 0xb401f804b00ca 0x1bc0098023004e 0x9e04781aa8027 0xb622a8b030741)) (q (w 0x300a01fc01305ad 0x1b0c357404b8026 0x12a434388b9089e 0x12c426184bd00aa) (w 0x23fc1c084e10dfa 0x8c30e88ef007e 0x23ec48188f710da 0x1d3c47988fd072e)))))) (q (q (q (q (q (w 0x1bc009804b091a 0x76a01fc01311ea 0x193c0be4035806a 0xd437e80f11172) (w 0x8c01f88ef0002 0x4c025806f0a8e 0xe3c206835c8027 0x10a413087de8047)) (q (w 0x24942bd84690f1e 0xbbc10e87de806b 0x27d449280350cc2 0x51a01ac0130baa) (w 0xdcc291403f89e6 0xfc03c404b9482 0x12c4279891a807f 0xd62ea89f5006a))) (q (q (w 0x20a440285030191 0x166407083ed00ab 0x19648c88d705fa 0x89c69586530add) (w 0x33403e8b3b14a2 0x374449181f3049a 0x10cc12a88d705fa 0x135c2ed81ab0b1e)) (q (w 0x99c2c885e317f2 0xd403288bd1e1e 0x1be2ea89250026 0x235c308852d0485) (w 0x1e8403d855d1232 0x246c03fc6fd08ea 0x30f4126406f80de 0x248c5d181f309ae)))) (q (q (q (w 0x374415185db0dc6 0x20a43fd80770502 0xbf418e846f17ee 0x163c219891911ae) (w 0x195c32884b10b22 0x4c2f181ab09aa 0x1bc01a85d51236 0x1dc0cc807880ef)) (q (w 0x1de037801309aa 0x235c044c4eb1235 0x1ec03c86830356 0x1e8407880ef01d2) (w 0x195c03b86fd08ea 0x1be009806f0962 0x43434081e50689 0x20c0428a1d01b6))) (q (q (w 0xbf440282a50e2e 0x9543cb891d10e6 0x6ac49280778872 0x4c13389190bc6) (w 0x198417785d51236 0x18e460583a10806 0x23e009806f0cb2 0xd404780651179)) (q (w 0x13c40f583b480cb 0x1414231408f819a 0xd64348868d08a6 0x1dc18182ff011e) (w 0x235c43982fd100a 0x10d421c8255123a 0x246c2588919124a 0x13542ea85e30356))))) (q (q (q (q (w 0x202a032c01300ca 0x38c330807f0642 0x12c404440778dfa 0x235c07780e900ee) (w 0x1e8403d85e30356 0x237203bc6fd08ea 0x196403f862502a6 0x1dc37e84750f42)) (q (w 0x1fc078807880ff 0x1bc03286fd00ee 0x1a4428340658026 0x12fc18182ff0582) (w 0x19f412a820f098a 0x21cc4028dd103a2 0x311c48c891d124a 0x26b2037c2671e1e))) (q (q (w 0x20c0428a1d021a 0x9543cb82a50e2e 0x249443982fd100a 0xbbc31c83a10806) (w 0x153c2bd86610cb2 0x246c1338c0b00de 0x19fa037c5e30356 0x201407d8af10f16)) (q (w 0x12c46b808310e6 0x1ecc2a782c30436 0x9540e8879713be 0x2a342378403124a) (w 0x1d843ad87191482 0x246c26a84b1135a 0x157403785e30356 0xd7c13f406f85aa)))) (q (q (q (w 0x1274319891905fa 0x11d43d0807b09e6 0x246c37e80e901de 0x155a037c55d00de) (w 0x22f42cc80e100aa 0xd4032806f11ae 0xd648d80130baa 0xd425884d5007d)) (q (w 0x4c2ea806500de 0xd40ac8918806b 0x1574009806500de 0x97c19240358baa) (w 0x1bf421d8610807f 0x246402ac8d70136 0xfa037c91b00cb 0xd4037403f85ea))) (q (q (w 0x2340e540358026 0x1db457180931792 0x248c23a84b30a7a 0x18fc490891d10e6) (w 0x1de093806f8026 0x1542f485d311ae 0x1fe48c8013006a 0x226091811f0d3d)) (q (w 0x36c08c835907e5 0x6ac40289df0976 0x1d6438885df0c0a 0x2474492887308d2) (w 0x2f2433d408f91ae 0x14f43b6810304be 0x21cc491847506de 0x18fc490891d124a))))))) (q (q (q (q (q (q (w 0x33600988d7024e 0x33207cc53d0205 0x1fc0098035011e 0x24841d2852680ff) (w 0x3a4174868d07a6 0x1874282804f0032 0x49c30882ed0eb2 0x1e8403d863311ae)) (q (w 0x123423a87470e9e 0xd403f86fd08ae 0x154009407b9232 0x15648d891900f6) (w 0xd5c1ac804d0155 0xfc570862101ce 0x24744928873117a 0x1c443ac81270032))) (q (q (w 0x174c072869908d2 0x19402a88d71232 0x17a403b407b8026 0x2b8203bc91911ae) (w 0x22f4491803f01f2 0x248448e892510e6 0x11a4388863f024e 0x235c48c80e50d32)) (q (w 0x15401a801300ee 0x246c009806500f6 0x19ac2e78dd0806b 0x11841d380558b8a) (w 0x1962ed8c21036e 0xffc61481b71ba1 0x19a4335863b0c16 0x28ec59d851913c2)))) (q (q (q (w 0x249403284690e22 0x235c01a80130baa 0x1de23d81fa80cb 0x140c28c8b3b09e1) (w 0x12c40d582550b5e 0x175449281fb0bc6 0xd400988d700ca 0x1ee18f8c5080cb)) (q (w 0x306c29e855f1751 0x1344237892308c2 0x6ac46b83310ba6 0x11d43d089210bb2) (w 0x4c2598ae300ff 0xd5c0cd84a0811f 0x235c0778253051e 0x1a64520848d0d2e))) (q (q (w 0x1ba055c91d01ca 0x17a446b85d302c2 0x1bf42ec81ab0156 0x11a43888035011e) (w 0x146403983e080df 0x43c5d38241073e 0x1cc292408f9ba2 0x2cec4f08e990a32)) (q (w 0x3744529808f06de 0x1ec46b85450572 0x10b40c988750026 0xd641bf818880e7) (w 0x214041830306ae 0x914051871b100a 0x4c03981ab07ae 0x235c439891d006a))))) (q (q (q (q (w 0xae2039c06f124a 0x294c2a28241078a 0x43c5d388050642 0x123434b816301c6) (w 0x146402a83fe811f 0x5841b78b3b13c2 0x23c03d88d70bbe 0x19403780730dfa)) (q (w 0x29d202ac013006a 0x160430686f50532 0x18945ac8cb500b6 0x146433586690b76) (w 0x281c1ab83591676 0x95438d80850106 0x1bf402a81ab048a 0x1e84037892500e6))) (q (q (w 0x21cc23484750f1e 0xd4490891d11ae 0x11ec254405580ca 0x1be009805b85ca) (w 0x15dc26c831f070d 0x170c34e815f093e 0x174c198854707de 0x4c2ec81ab11ae)) (q (w 0x17640d5802b0fbe 0x1540378873123a 0x16ba032c065006a 0x264414806f8a32) (w 0x1ce1b285370512 0x1c6c17784cb1675 0x4c03981ab0146 0x1a64032892511ae)))) (q (q (q (w 0x246c01a805501ca 0x2b8c03f83ba80ab 0xd402a85d50966 0xd6436040658026) (w 0x91438d8123010a 0x11a4388803f102e 0x21cc49289231466 0x235c45e85db123a)) (q (w 0x33a039c06500aa 0x27c42b182f70af6 0x1a4c0ba817b110a 0x66203dc4750eda) (w 0x30dc6e8812b065e 0x20a428c8c291aae 0x14f40ad407f8b32 0x20a428c807f1246))) (q (q (w 0x235c2cc82951242 0x11d43d08065117a 0x4c0398055006a 0xd2032c0550776) (w 0xeec009806500ee 0x3c437e403580aa 0x1de32a81aa80e7 0x6ac69286a71bf5)) (q (w 0x1d6433585e30b76 0x157448c88731246 0x2b8c07385db0052 0x22f403988d70902) (w 0x32406a407f8092 0x284c41489a902ce 0x201414f832d09aa 0x246448e891b10e6)))))) (q (q (q (q (q (w 0x3c407086fd1842 0x52a047c8d700fe 0x6141798d69102e 0x247448d829f06ce) (w 0x9ac38486d51252 0x84c02686af0d0a 0x1d64310863502ee 0x1a4c2ae8369024e)) (q (w 0x39c14a84750f42 0x23c03f891901da 0x35a203fc06d11ae 0x58c40b81eb0d4e) (w 0x1e8424686970c42 0xa5423a86931c76 0x19a43858310811f 0x2e9c1cf81670a32))) (q (q (w 0x178c0d5808f021e 0x39c07086fd100a 0x24a403f855d01e2 0x23e43988d7123a) (w 0x201422c80fd1775 0x1bf429c84b11236 0x1fc04780f101c2 0x293460684a8811f)) (q (w 0x1bf4402832d09aa 0x235c14a80f101c2 0x2ae23a87a10133 0x135429c40c9811e) (w 0x3c407086fd100a 0x22f403f808f0192 0x109c5c3407f8092 0x1fe2f0807e811f)))) (q (q (q (w 0x30aa006c00d12a1 0x91c1bb40c989aa 0x35664788e0819b 0x164c37b83d90861) (w 0x1444230851500fa 0x3adc410813b1562 0x263c2dd83e70fae 0x2f5c46687bf0b5a)) (q (w 0x123434b81f31192 0x120457180e51482 0x3be000804900fe 0x3adc3f48e890ba1) (w 0x28ac419898f0a32 0x43c08a8ad7034e 0x7cc07788171c7a 0x12403f80e51482))) (q (q (w 0x1f42aa83da81df 0x4ec558846101ba 0x1f5c75b816b1042 0x16b44c785bb07ce) (w 0x23245eb88cd0f7e 0x2904246869703e6 0x1fc2408ae301ca 0x3407780010092)) (q (w 0x263c0b487e881f3 0x45456b81a71066 0x3bc07c88171c7a 0x394520800d03e6) (w 0x38f2077c07f0092 0x3bc03688171ba6 0x340728a4103e6 0x1c32036c04900fe))))) (q (q (q (q (w 0x2dc147836704d6 0x1e6430380850106 0x5443df814516e6 0x219422588c11722) (w 0x1a640f983691192 0x3be03f804901ca 0x205c5b98a971c79 0x1a6403680ef052a)) (q (w 0x1fc02480e51482 0xaca036c00d03e6 0x234434e853507be 0x230c46686370702) (w 0x76c37e88c9118a 0x151c0d5806d0092 0x2eac27f40ef80fe 0x3ba07cc5191d6e))) (q (q (w 0x1b40ed86fd01e2 0x1fc02485470356 0x1c8c263879881df 0x1245c8886502a2) (w 0x3bc0d5806d001a 0x26c40d38e3c81f7 0x3f60728a4103e6 0x17d42a781cf0d61)) (q (w 0x85c1b381450392 0x17e438687ab089e 0x20c35385350202 0xa2414582dd05b2) (w 0x58c07380ed02f2 0x1d3c07e87230f32 0x11a424687b10d2e 0x1fc2a3836901f6)))) (q (q (q (w 0x6ac036800d03e6 0x124416806d81de 0x183c23e845c81df 0x2a0406440fb8c26) (w 0x41c54840fd92e6 0x17443b886f50a6a 0x10544dd86251a76 0x113c4b584ff0cd2)) (q (w 0x90428c8eb70682 0x1244b78a8701f2 0x2b8c234878f0a8e 0x406087807f0902) (w 0x103c2f580f10509 0xf9c28185a70aae 0x132428084fd0782 0x183c227855308fa))) (q (q (w 0x1db414a853d0c26 0x120457184750f42 0x4340ed8072821b 0xcd2039c10f0092) (w 0x350408386f50a6a 0x189469d8195031e 0x19a427f84150ba2 0x146475b8341089e)) (q (w 0x1cc5f380f90482 0x2b8c2a380490202 0x1ce087807f0902 0x2524203853d0b5d) (w 0xbbc5ac8e331046 0x19ac3b886250b76 0xc64281847f0cd2 0x25ac3f1843d0142)))))))) (q (q (q (q (q (w 0x1cc4d8818d0cde 0x1e3c3ab8115024e 0x120457184690f62 0x364407e407380fe) (w 0x20fc57240fd92e6 0x406650810702ce 0x161c4f881c50825 0x20cc069868905f6)) (q (w 0x25bc40880fd0202 0x3ec2a6853d0b42 0x7dc34080030e7e 0xa54310821302ee) (w 0x12427281db0c6a 0x1e8434984690f1e 0x1bf4072869908ea 0xa7c080883281a7))) (q (q (w 0x256444289411022 0xd9c02c80fa81fb 0x1c243d3873f1c46 0x1abc0018553058e) (w 0x84c0bb81f70c1e 0x18d414a86210a7a 0x123407884750f42 0x2012001c0ed01ce)) (q (w 0x8ac48c831b0652 0x1d3c34b84690eae 0x18dc2f28925091a 0x38406980fd0006) (w 0x1cc07880e701da 0x1fc2a3836901de 0x1660368655001a 0x8c2ab406d8bbe)))) (q (q (q (w 0xbcc4944023886a 0x27c40f581cd14ea 0x14fc0d3865f0c36 0x2ac3b3874301f6) (w 0x47c0b083730d1e 0x29043d0859d0246 0x3c407684e501ca 0x1a4c14a80590bba)) (q (w 0x1ce03681ab08ea 0x38ec6e882b51251 0xb0c1bb868904e6 0x27c40b58c8f05de) (w 0x1f7c04181eb0d5e 0x21cc48e8dd3100a 0x2dac0b186350c42 0x1242ee80e100e6))) (q (q (w 0x123434b81ab00b2 0x1fc03684750d26 0x33430d4073852a 0x58453882ef02d6) (w 0x2a5c16589f10fc6 0x12409389b1031a 0x1fc23a86930356 0x1642ee80988157)) (q (w 0x33614f83668133 0x7c2069c9691292 0xb0c04c80d31c76 0x8cc34089f10e12) (w 0x3b4041817703d6 0x58c31a862101ce 0xda414a80730156 0x1a4c24686970356))))) (q (q (w 0x1ce03684750f42 0x27245c084551009 0xb9425884590a06 0x3c407086fd0a72) (w 0x3c142bd80c88133 0x16d42a082f30ac6 0x7ac128876705be 0x197c30d868f0682)) (w 0x5840768e7f14e2 0x26c423a876d0d26 0x21ec024807f152e 0x55c18d024e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698537099),(1,2332742054721767981822578648145946),(4,1121499123834781831),(6,15705055338),(7,98967590600851),(8,1053922586415644778),(9,136352328269855),(10,14362787926),(11,35737819283495),(13,517972787932028935),(14,58830448975883),(15,20106906160968600185674331473414733855),(17,7464226349789387355821758382506061),(18,963884132261617799),(19,79724190687278),(20,995415378846400626),(21,3689641574558494613521),(22,968390482010407065),(24,9187320822454533054599),(26,8523323609142650216479),(27,75264635322574959376261330),(29,58830449360938),(31,1441214007528054825),(32,14362878139),(33,4361238062471655263555288283840646),(34,8080511658485520719903),(35,2150183024433192946639856491315210),(36,1581239),(37,130869909614858717284786190),(42,7600923351763653238815),(43,9187473961886441472114),(44,8855491103808744284191),(45,136903896260722),(46,1017933376915390550),(47,8338914727844826472562),(48,886430052355757592370125135919),(49,1360118426701742121),(50,7600923351759089836063),(51,66499000275189672045895722),(52,517972787999858726),(53,120410952908914),(54,8855306452374993199135),(55,136903895785586),(57,594269556390485700516633829407),(58,950359589014364275),(59,786478),(60,119309226369078),(61,5050889508714700591283700878467107),(63,127006546542623),(68,2089335795017553642114367187312667),(69,61146942257474661218891827075759939618),(70,4036598235580089173313597255656979784693776418),(71,1121513417552896114),(72,136903090692231),(73,492748808054210104164368166968831292932130),(74,1121508469750571122),(76,71032472413995958161301535),(77,1121516168412774514),(78,74961407666921881160179847),(79,9187559539076260094066),(80,1585329197751697425),(81,62126769504303),(82,8633941019883402027051),(83,136903627546777),(84,118211728785612),(85,326707297621951665540059639664147737862171),(86,981901281160552563),(88,1121528261564129461),(93,544988887131889720),(94,2312442301262406305528384630046738),(96,134700644655253),(97,639585922937577511),(98,134704738541683),(100,1121523864994062489),(101,1080984316354281584),(102,430133529105632585252542654066951169785887),(103,9187523502032231538712),(104,16174653495),(106,58337533795943778828296250),(108,2332742054721878693805620354924578),(110,14362787992),(111,9150666050926625734753),(114,432),(122,62476170255734852596577957397422997538),(123,129754922918058),(124,13356429084006107930666),(127,869295890736357456),(129,163354645944955315847759547251088553164831),(132,102815948431406),(136,164713947582160565438961510717025050492962),(141,132505379938449),(146,986391135013634187),(148,14942272559708702466054),(149,75264487744112172197150889),(150,1080982120619196528),(151,8855491060922825105507),(153,15200662114420499423249),(159,8523328109439380889689),(161,66526963490841),(164,981902925864427635),(166,33801217360022313011377338762068873468206637219874),(170,13825925184),(171,12550856818),(177,157232243359758),(182,8154397743114857177230),(185,80273610948643),(191,94018043199622),(192,98416089710726),(196,14905419600110310195234),(197,475425194379431181811578036251),(198,8855419042361449373723),(203,1058467423098429554),(204,113259898658847),(213,1425454),(216,100616656707630),(217,121510397894811),(218,111234531356220838533414989),(219,136904701305001),(221,19109863487005265641663488428377161762),(222,9150684070826116391064),(223,1035929631336022183),(224,1035923583082487942),(227,1441218405574606903),(234,6457139642003507781767),(235,11142914320168420458531),(236,72846414577305448212709491),(237,8338914727845095194738),(238,986406528108871734),(239,136355281010803),(240,792727004046802990),(241,15704342574),(243,247613398103517349159771635746),(247,2028453907815208552735172242718726),(252,17531121683048928624328710),(254,10994736881380184383498),(255,27586980878749665626088987342541916282733447168034),(256,264949393471234821048244518918),(260,136905372663991),(261,1121520566727778418),(262,1053937981860438154),(268,411099983824577139094696388581190034382892),(271,1925150),(272,1695790),(283,1080969473349320734),(286,70730646814484620961644594),(290,34155844045687832680062990),(293,1017933926738837618),(297,435611613816658868106777952284525629390854),(302,1787947744971800582),(308,594280738806770214743078084667),(309,1823976541990764550),(310,842273197487636595),(312,32702437332454480851705718958408879864043574444066),(316,11806425149670160793647),(317,22669056371361362313601030),(318,12987588791867315814454),(319,19109802615014026643703779301288722438),(321,62129386946608),(329,916146359718112981084990226462),(333,143617366974359995321851920390),(334,2312328408058450683973249662074895),(340,869297543158382706),(341,842274297670393994),(342,102816619585650),(343,100617327632498),(344,102816350888050),(347,819754100241612915),(349,9150666053125783519347),(350,168229171830835),(354,62128917250121),(357,4169428061659701960721),(359,1116998272919207993),(360,1116998822540869784),(361,16175153258),(368,1116976276981882910),(370,120410953375858),(372,1841990940500246534),(388,199018853261347),(391,1080990364070625361),(393,842271545871089778),(395,74962256181109477985755223),(401,74962256118053579940102174),(402,175926222979120),(403,1121515066619011186),(405,981901281160478835),(408,16712081624),(411,120409074098323),(417,136904969658482),(426,8634112159971199967296),(434,16712114290),(440,58030837683970552075902990),(441,166029410197518),(442,1693419988130267192),(448,36574212409954727766007895),(452,15503720512),(457,16174727222),(458,74962256118053577792389167),(459,8043645209524696244251),(464,14228750536),(467,136903963279560),(468,1468220762355195910),(472,134156526633137),(473,544997684231733304),(478,69521278376644494291419251),(486,202317723639856),(487,9150666037732418527279),(490,106114953076896),(491,9187559539076192723097),(497,614087779435304772844225495094),(498,134704335839346),(500,9150666053125447975027),(502,972895723186774042),(509,1472695771055865862),(510,995415378242396298),(512,1657386792527724592),(514,1657386791521091632),(517,1657386792527921232),(521,1657386792527921200),(523,8855301948767514066991),(525,1121523315506356338),(527,35738087718941),(529,9150454358104304099480),(533,1035946125889749126),(539,34458297014635613919461382),(545,9150666030035836985374),(546,747788327911460495553596801038),(547,106394327545127532753977398),(548,206724829847640),(550,8633913996085943459883),(552,1116998272918454302),(554,119311441690777),(556,6510313560),(559,70730646814484068185931814),(560,14832853192),(563,124259244089458),(564,413),(567,136903762043084),(570,420),(572,1121523315305283751),(576,416),(580,74962256289203563611160632),(582,428),(584,424),(585,14832836817),(586,32438948806682),(587,124259646742642),(593,136903761952921),(594,120410617757896),(597,124259378307186),(601,3408064),(602,981870490338172944),(613,136901546975346),(614,7121253958802984001682),(615,118211795427442),(621,247604632505755320172889235466),(622,9187460452737296728210),(624,36574212409954727766007896),(625,1017933926738862194),(627,98967590625448),(628,981902930159394931),(631,1346594981489491974),(635,1121520564580032626),(644,1925166),(645,842273746907775115),(646,12214730806),(649,559615093345517799776568885302),(655,842269348861263986),(656,2454456318477612327330280120770589),(657,1072086299564922611997169934350),(661,517972787932479526),(664,102814673166450),(665,63779392733266),(666,136904365719666),(668,120411020517490),(669,1099002568590942322),(674,1121528264047124661),(675,15705358563),(676,1062978718233084019),(677,1859759),(682,995415928601796723),(683,6510313552),(684,16712040562),(685,1121514518943989895),(692,9150666053125448015987),(693,1117008718078369907),(694,777497074875311477968066723887),(696,136904768422002),(697,986406527370879090),(705,16107561072),(708,13282160193960348811304),(709,61146921975065661993044060364001869858),(710,13282196226605859799080),(713,116562259992721),(715,1058466323049849032),(717,98967590600871),(719,15772106810),(721,481918149437308975),(722,4362567728),(727,16711909490),(732,436884901674221593),(738,136905305702581),(763,517972787932512298),(764,26391433527334),(766,1121515066552057970),(769,132505379864733),(770,1121528263040491673),(780,1117010919316668568),(781,463901001410535438),(783,136355616497779),(790,12281708608),(791,842273197957398643),(795,131957100290162),(798,569508639911113083534869594227),(805,132504104575091),(807,1017933924591100018),(815,463901001343385614),(822,1824012830304206920),(824,990912328974811250),(825,544999334170386520),(826,1035928531555631151),(827,1042382087290659613793833115686),(829,4362534960),(832,1751918947952836614),(834,1769933346462318598),(837,11142342363015744405542),(838,1837523629186318408),(840,15089887040847405711394),(841,3449143),(842,15975704562301630013454),(843,3514655),(844,3547451),(845,9150666037730405523548),(846,136904365981810),(847,255045873156951779398740230154),(850,411077715827796721407849408258558233034758),(851,14942074387581001416719),(853,3318031),(854,16175022170),(855,1751930493898842122),(857,136904768684146),(860,1103481976277581939),(862,1441187618846343197),(866,16175120486),(868,14647165183078376472610),(869,14794739135668052885538),(871,66524816007216),(876,11031603344631304355874),(880,916146359718113035518802288690),(881,981904029939548275),(885,1121528264047395029),(887,8634112117639264075814),(890,63779392602162),(892,3547447),(893,11879686237),(894,14362820694),(898,136899600736370),(903,1974318),(909,62126769537071),(910,1053962723153895571),(912,4362567736),(913,481917599077490714),(922,80273610948709),(926,16174759994),(928,80273610948638),(932,936862535235256395),(934,113648177664727395913367582),(938,1035908187906162790),(946,1010270902122921203043815292947),(949,1017931725836279922),(950,3449191),(958,96723216208178772049739824),(959,134155050057884),(960,3481963),(968,7969898764532966391943),(970,14295474290),(971,1441214007528063023),(972,481918149437284378),(975,3416435),(976,3449203),(977,13577348635934797389872),(978,30226318708690562383929350),(983,70730241089747271422132338),(987,75264635300050911911919730),(989,986406525491798130),(991,517973337956999210),(992,8634062630277010899082),(994,8634112167667781435434),(996,896339319089083022074815307806),(997,1053945129088696492),(1008,108203325485551235583762470),(1011,7261682063565781206096727329161263),(1027,7261682063566002567025611843829807),(1028,120906233092572646318964786),(1035,4243233054552609906714),(1043,14832836705),(1045,981883135527706767),(1066,15503638582),(1072,136903627759817),(1073,15772074038),(1077,837749804301860922),(1079,864771402066083904),(1082,113259496685702),(1099,11806461178466844139537),(1174,1053968764360220768),(1176,1121530461929758904),(1199,130875075058983176161673230),(1217,783705507583754289),(1218,1639370194860736556),(1219,544997681681326127),(1221,196819561537571),(1225,931005871798895162593184219232),(1227,8486340029205837258813),(1231,3449209),(1234,1035930730914758803),(1236,14832697501),(1246,1080943081916342302),(1248,3481959),(1250,14765629643),(1251,544997684231667760),(1255,13208413754460270772294),(1257,3547423),(1260,11142297321521979711530),(1263,1441214007528095791),(1266,1080977173151883311),(1272,11437499272096421175334),(1273,11142315338119512449038),(1274,131955220938833),(1277,7637848342013284106256),(1279,11437526296992653131814),(1280,1892382),(1282,131957100216437),(1284,1053939631262097546),(1288,842273747645841542),(1291,869297544836251801),(1297,3416379),(1300,120959232483488),(1301,120410416455834),(1303,3481903),(1305,1892398),(1310,864791192133902366),(1312,3547439),(1317,1117010367546597430),(1324,12550815883),(1327,11806425149669825175577),(1331,247606446115881701997610811420),(1334,102816418201768),(1337,13208413754460270542886),(1338,29922832695026112912244742),(1339,1053905541636317214),(1343,116560246309013),(1345,981870487116439579),(1347,1035930179346415643),(1349,102816686727315),(1350,3481969),(1353,842269349062525062),(1354,7933032288086968565895),(1355,8486484158686758821927),(1356,102816753819802),(1361,13208332681418425950255),(1362,91281500304216125042147366),(1372,1116998272918429726),(1381,986406529451647123),(1383,14765433011),(1387,8855473083357954695207),(1389,66526963794000),(1393,3416427),(1394,1035926881885814886),(1404,614090803521155593099473854511),(1412,1974368),(1415,118211594543239),(1421,1116976274834137118),(1424,1925216),(1438,14430126281),(1440,113261912186911),(1451,9150638968851158327395),(1458,1747458235386396716),(1461,1288055334031802385),(1467,1117005970171936825),(1473,15838650461),(1474,16712040629),(1481,113259361722383),(1488,106114214764697),(1489,127008023134343),(1496,12550619187),(1498,12953321521),(1508,1612345298024603689),(1511,1121523865061097589),(1514,8634112156672665083962),(1515,8634112154473641828406),(1525,13318999609771288756258),(1529,91277847448039477437923375),(1530,120409074057373),(1534,15053083657681976754216),(1535,14905446625006609326090),(1537,15772155968),(1556,15772385453),(1563,16711909557),(1573,893021),(1574,118761685901447),(1589,1010267275345448851108805279782),(1599,869297543158374545),(1606,122105197422654854925770786),(1612,981904030141407378),(1617,106114483224721),(1622,7637771781922016583734),(1624,12550750355),(1627,9150620988537844391975),(1632,7933036814230610911367),(1640,864790096045736000),(1642,995415378779332754),(1643,134156123463818),(1649,1486308278656393226),(1652,12349530151),(1654,100617260753031),(1662,134156526633132),(1667,9187577558973266985127),(1672,111225640025577860217970735),(1676,1974302),(1682,13355929156955920621615),(1707,15772377293),(1713,106114617442449),(1715,13208386729564038815782),(1718,950361788171845811),(1731,16175038637),(1736,136902151102633),(1737,101167351849095),(1756,1080943078694838302),(1757,120410617364555),(1766,102816082665619),(1768,113261778665640),(1769,1035941176207073319),(1783,1117005963795832919),(1786,747805852612901954708832616486),(1787,127005942538375),(1809,112443752355270242096021554),(1817,13872496542763753201720),(1819,891425031574052344718489354278),(1822,11142045112795350163483),(1830,12281389095),(1835,503637843795665278203456558679590902759458),(1837,828762946549137542),(1883,15839486109),(1895,108203104088588605979025455),(1905,134156526633141),(1908,8855491099955487432747),(1912,842273747646120104),(1916,981887535050621074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a2069c17b086d 0x374c04d85630afa 0x11d43b68921124a 0x20c37e80d30bba) (w 0x58c07880e701da 0x12403980990156 0x1a5c0d580590b3a 0x2c8403f806d091a)) (q (w 0x130c162406d80b2 0x164024886280e7 0x1b62ec805980da 0x2a5c0d380f9150d) (w 0x205c08781271c7a 0x39452081f30092 0x26603f848115c6 0x584022865f1281))) (q (q (w 0x1fc0f98127021e 0x2ae0d580458132 0x2ac5b585d70fbd 0x2ae0d5848d0d2e) (w 0x9940c380cd0d59 0x76c3748709042e 0x1bf404186af0bf2 0x58c0bc828b05ba)) (q (w 0x114391879901e2 0x1a5c04c80ab012e 0x17a40248369091a 0x6ac0f9807f0a8e) (w 0x58a022c0490726 0x1a5c05b82bf053a 0x25e24687230f32 0x164006806d0089)))) (q (q (q (w 0x162022c0590ba6 0x235a022c0451612 0xea202cc0450bca 0x3c407680e707f6) (w 0x1bf406487fe80db 0x15ec47580f101c2 0x1db447287e70fc2 0x12445b81a708ea)) (q (w 0x35204cc07f11c6 0x1ffc0b586371946 0x238c16587d901c2 0x26402488b700fe) (w 0x11447380590356 0x167a02cc0450e7a 0x2ffa022c059008a 0x186c028821104d6))) (q (q (w 0x39c07681610cbe 0x11a43c7802280a3 0x1666b181aa8047 0x178442b8bb517e5) (w 0x3945208045108a 0x1662ee8059001a 0x215c5f98d191b71 0x8842f08045108a)) (q (w 0x177400680e51482 0x10142ab405980b2 0x1e3c4de885b1b72 0x6ec551407f88d2) (w 0x1f2429e81a70133 0x2b8c23a876d10ae 0x7cc41e88530902 0x1142eb807e8157))))) (q (q (q (q (w 0x114421407f8442 0x212a02cc0590092 0x16602c80c9808a 0x214204cc0991a49) (w 0x178405540cd808a 0x114422800d0442 0x322006c0c90bba 0x1fc42540d38bba)) (q (w 0x16427082e102d6 0x217c42d8853001a 0x32202cc04510ae 0x16602c807f8bc2) (w 0x32629a8d6d0d39 0x18dc064807f0a8d 0x3402c80d30092 0x36ec01d400d819a))) (q (q (w 0x11d43d08613089e 0x212c2eb800c80b3 0x9bc0d5400d808a 0x33610381aa80ff) (w 0x832069c1b90355 0x8140d540d58456 0x3e611585e681df 0x6aa07dc22b1305)) (q (w 0x8ac0e040fd847e 0x41e11581be8203 0x6aa086c54b0355 0x33b40d54113899a) (w 0x4766c881aa8233 0x18f2090cdcd0355 0x8ac4d241278456 0x4ee28f81aa826b)))) (q (q (q (w 0x1f2a0a0c2ab0355 0x160c0d541458456 0x52e1158a08828f 0x6aa0a7c22b03b1) (w 0x7540d541519526 0x124006884282a7 0xb1c0c4400d808a 0x71c011866d04b6)) (q (w 0x130c192803f06ea 0xecc38887b1097a 0x211c429883d08d2 0x2ae442d857d001a) (w 0x214442f885705aa 0x174c2ce800d0026 0x96c1ab80f48047 0x1b3c39087b104be))) (q (q (w 0xb2022c2f908d2 0x19442240f5899e 0x16bc02d802882b3 0x5dc07986a482b7) (w 0x3ae0d389d901d6 0x218423786eb0741 0x2764026804681e7 0x11e43488e30c36)) (q (w 0xd6407588851cad 0x28c1618047052a 0x1c4412a871b007e 0x1e840728a4108d2) (w 0x132c3bf40eb88ea 0x57e1b280a305de 0x28c17780570b5d 0x58600688ee80af)))))) (q (q (q (q (q (w 0x5ee2a9854d0c1d 0x11c3c3807b0d91 0x154410d840f130a 0x33c2bd82830826) (w 0x39452084690f1e 0x3aa023c2c304aa 0x28c0238015123a 0xb5452f871b007e)) (q (w 0x58423487110c7e 0x171c2ac4047924a 0x584492805700f7 0x16742ee804702b6) (w 0x13ba011c0230a12 0x5dc10981fd016e 0x27c416f804d0032 0x11e0d3861b13b2))) (q (q (w 0x27c41ab819f1cad 0x238c442829506b2 0x11e12a8279008e 0x159437a857b179d) (w 0x12b425483a3089e 0x5426a84750eda 0x8e2e98022819f 0x217c42884b70645)) (q (w 0x586191885082b7 0x104a011c5db0045 0x564469417d84aa 0x62c0014159801a) (w 0x23ec47a88fd06aa 0x212c0328023001a 0xe1108159001a 0x25ba0acc0f10029)))) (q (q (q (w 0xa5c404412f825e 0x6c0c1c2010d96 0xbc4222868b0426 0x69c2be858113be) (w 0x239446988e7082e 0x237c4718bd50fce 0x1c4416a800d10d2 0x1db40728a4108d2)) (q (w 0xc01184750f42 0x2fcc2f68d24830b 0x23fc47e8355100e 0x33a0c3c2d511f6) (w 0x204c07581a705de 0xb544ba896d008e 0x5ec37c84690e22 0x6140c387a1052a))) (q (q (w 0x1db42408ae30006 0x8c0728a4108ea 0x297c4bc863f001a 0x11a43888975130e) (w 0x2b8c0018185030e 0x290423a876d0902 0x11e006802301ca 0x69c5f9836b13e1)) (q (w 0x2a5a075c2950b46 0x6942dd81291d6e 0xfc345858b0312 0x9a44cb82550146) (w 0xd5c1ac80eb12de 0x7cc40b85a303ae 0xa540bd8187008e 0x1c4416a800d030a))))) (q (q (q (q (w 0x1be452084690f1e 0x11d43d0876d01ca 0xc011848115c6 0x19a023ca330007) (w 0x209428c86690c4a 0x7cc40b81150ada 0x234c47e8847052a 0x11c0728699001a)) (q (w 0x178400140478046 0x212c00680648007 0x75a001c0470006 0x28ac1d3404782ee) (w 0x9543be406588c2 0x4c422406792ea 0x17140644115801a 0xc01182d50253))) (q (q (w 0x43608a810d030b 0x43412a86cf11d5 0x45600688d311ce 0x16bc04785150efd) (w 0xbbc3ff84cb012a 0x234c12a80a30b72 0x4541b288dd001a 0x23e08688e70006)) (q (w 0x20f4429857d0089 0x23c423885710be 0xe00680130006 0x34001801310b5) (w 0x3400988468007 0x217c09f884a808b 0x34009885102c2 0xd2001c2d50006)))) (q (q (q (w 0x342f088ef001a 0xc0c280230a8e 0x6142f08546806b 0xd442580230006) (w 0x2aa01ac70f0007 0xc42c88450baa 0xd4011800d0026 0x59403e80ae811f)) (q (w 0x215c170803d0cbe 0x175405d86030236 0x206c123808f0f2a 0x225c35e867b0fa2) (w 0x217c16a8ab9008a 0x11a4388884503e6 0x4c001803510b2 0x4c4288023001a))) (q (q (w 0xa34533403d801a 0x23e5f5858c808b 0xb7c10b824f0089 0x39437c87210cf6) (w 0x7b412489d8808b 0x1141b08270812b 0x2f540a687210cf6 0x21a431f80030bd2)) (q (w 0x1e843b681a711be 0x394520809508ea 0x3446988e3007a 0x2b3a055c02311ca) (w 0x14d406487b7104e 0xb542a380ab06ca 0xd42ea803d0046 0x262055c00311ba))))))) (q (q (q (q (q (q (w 0x23ec1aa81f3034e 0x2b8c3b6886d11fa 0x1e8414a817b0902 0x94c68c409988ea) (w 0x19ec0d283570462 0x11a438889f10e42 0x39437c89d31482 0x11d43d0829502f6)) (q (w 0x2ac00180350132 0x204a057c00d0046 0x69c07580f1019e 0x39437c8a4105aa) (w 0x29d404640cf852a 0x38f41ac81a5110a 0x1c8c2d1811f0246 0x18fc067896d03e6))) (q (q (w 0x120457180e51482 0x11d43d0829502f6 0xbc417b82f51a32 0x3404c80af05de) (w 0xc05585e90046 0x15c201ac035007a 0x32416485590bf6 0xb542a380350a6a)) (q (w 0x175401e80030046 0x1e3c04540038006 0x215c38d80a308d2 0x217c41e8853108e) (w 0x884006801310b6 0x17dc1f140238b3a 0x1a3404384bd009e 0x1aac46180730266)))) (q (q (q (w 0x1a440c489f30b7a 0xd643c78a4102fa 0x15f40d481a106ae 0x9542fc846901ca) (w 0x234446488cb072a 0x219446288cd089a 0x4c00188b9116e 0xd60118221001a)) (q (w 0xbc08584770139 0xcc54a81650d1a 0x214406f89bd00e6 0x6744f985bd00fa) (w 0x29040be881b0d22 0x2c6c18285f90f1e 0x107c1ab835905de 0x11a4072857d138e))) (q (q (w 0x95438d80a303e6 0x214c42c884710ae 0x216c42f8845107a 0x8c110800d0026) (w 0x340524013806a 0x4e2eb80128047 0x28c520835703fd 0xd612a80e50e36)) (q (w 0x18a009c5e10025 0x1c6c05181031482 0x23144328bd701ca 0x18fc2a381291196) (w 0x22dc00688b90026 0xc110844d119a 0xf42ae8034807b 0x22dc45c85dd089a))))) (q (q (q (q (w 0x3442188c510ca 0x175c1108003119a 0xd241448674806b 0xd542598a230316) (w 0x234c42388fd0046 0x24411085dd001a 0x388a011c0350026 0x20c353829b0f56)) (q (w 0x1e7c161803d810a 0x2cc259871b048a 0x237c5ea841710d6 0x18fc001800d10d2) (w 0x24406582210bba 0x13e00080350026 0x189453a833b0c1d 0x67468381c30bf2))) (q (q (w 0x396c17581270166 0xd6417780850106 0x28c1b8879f06ae 0x95400684b30e36) (w 0x88400080910196 0x13c00980350a8a 0x3adc40d404f8046 0x21143e4835b0b76)) (q (w 0x12cc38d804f15c6 0x32c11085dd001a 0x401a80130122 0x2dc309404f8046) (w 0x1e7c161803d08b6 0x236c259871b048a 0x239c4228bd5082e 0xc006886911be)))) (q (q (q (w 0x8842ee80130c7e 0x9fc1e183a8810f 0x1bbc2b282831286 0x17e42c081f3067e) (w 0x11d43b6869f0312 0x21435386850e56 0x11a43c783cd0106 0x1bf41eb8812811b)) (q (w 0x47c39180e901b6 0x26611080130532 0xb0c1ac808d0431 0x95438d80a306e2) (w 0x29041108003001a 0x40c1a3408d81ca 0x4bc0c6809300c6 0x25844b78ee912ea))) (q (q (w 0x29040238099011a 0x12cc0728a2315c6 0xd4009863f001a 0x8c04382210bba) (w 0x1d9434f4063809e 0x6843cf83eb0d22 0x12cc01d82c306b2 0x7cc33d85a50bf2)) (q (w 0x29dc427885904aa 0x20f4429885b10ae 0x34011808700c6 0x8842ee80130c7e) (w 0xd640444023809e 0x7cc04b85f906ae 0x5cc39a82550e36 0x44437886b0eaa)))))) (q (q (q (q (q (w 0x34000864f0196 0x88400980910006 0xe5c04b40118a8e 0x34469886d11fa) (w 0x57a027c2210006 0xd9434e82ef1262 0x4c11088e70146 0x12ac37540638a8e)) (q (w 0x3ba40c68494810f 0x14d4144808702be 0x88402780630a8e 0x177401a80130022) (w 0x40af40118046 0x14d404382af0302 0x8c008884710b6 0xd4048800d0a8e))) (q (q (w 0x178411085dd0026 0x4e66a85ae8023 0x22f2008c5d70021 0x23ba001c0110006) (w 0x212a011c00d0022 0x34001802300aa 0x4c34e40038022 0x4619c8002801b)) (q (w 0x8844fa80ff1249 0x42415d837900fe 0x33f2011c00300ee 0xd3465880358d72) (w 0x13e001802304da 0x2fd428c8acf07d1 0x2ec402c40558006 0x16649080030a7a)))) (q (q (q (w 0x145434d84550f21 0x113c33584a50a06 0xec30685bb07ce 0x11d43d0853d0f7e) (w 0x1894060892103d2 0x4dc15d8cfd02fe 0xc0f4805500b2 0x1ec4502899280ab)) (q (w 0x15418b801480b3 0x884491846900b2 0x3bc0848509009e 0x3dc31740558006) (w 0x442031c0030b76 0x1e8c12f891d16ee 0x262c0da80630816 0x2704234878f0afa))) (q (q (w 0x248429e84910f02 0x11a402c89251252 0xc49188ef04da 0x142402780550442) (w 0x2c408e8a6c809f 0x13c08480558006 0x9b402a40598006 0xd4400140558006)) (q (w 0x13c02c805480c7 0x166150800280ab 0xa03fc2a70005 0x33400140878406) (w 0x23618980028113 0xa049c1390005 0xd2c0014097826e 0x27609880028133))))) (q (q (q (q (w 0xa052c34d0005 0xd3c00140ab86a6 0x2c600881fc815f 0xa059c2ad0005) (w 0x3bc00140c18212 0x32e15880028193 0xa066ca170005 0x296400140cf9516)) (q (w 0x3ae658800281b7 0x7e2077c4f70005 0x144c00140ff8022 0x42629880028207) (w 0xa085c0110579 0x3bc4001410d9532 0x4560088df48223 0x299a08dc1210005))) (q (q (w 0x4d4001411d8022 0x4862858002823f 0xa091cef90005 0x50400141278276) (w 0x4c631780028253 0xa07bc0f70005 0x1c740014135828a 0x4e60ab8002826f)) (q (w 0xa09dc4230005 0x9b4001413f866e 0x51615480028283 0xa0abc76b0005) (w 0x1040014025804a 0x53e0a780028083 0xa0a8c1510005 0x2844001416198fe)))) (q (q (q (w 0xc6018800282cb 0xa004c0090005 0x4b400141739596 0xe0928002825b) (w 0x2f2028c01100a1 0x4402240bd8022 0x46008803c808b 0xf611085091245)) (q (w 0xadc05785550cd5 0x52092cb8502e6 0xf9c09281739682 0x14f43df803b0b76) (w 0x13c01e892103d2 0xf6110884b0442 0x1efc2dd8b850261 0x169447741259242))) (q (q (w 0x184a0bdc2110426 0x39c05b80b917ae 0x1340bd80fe8303 0x58c00c81e3024a) (w 0x43c0c080e513a6 0x11d43d0822100c6 0x3fa092c2211096 0xf4092404d809a)) (q (w 0xf6284804f00aa 0x13e12580990f5d 0x5445e80f102b5 0x884027804100ab) (w 0x14242a3803d0192 0x13c1b28cfc809f 0x13e01e85090182 0xbbc5bb811306f1)))))))) (q (q (q (q (q (q (q (w 0x1ec449089291c66 0x16c312846901ff 0x17c125853b09c6 0x18a02dc547025a) (w 0x15434e85af0366 0x14242a3805b0082 0xf60278221007a 0x2a423089c50949)) (q (w 0x13d42d7404f967a 0x59404b80ae80ab 0x14f4490405b82a2 0x46422782890c26) (w 0x1e8406f80c90f82 0xaec171405f88ea 0x304491805f0132 0x246c09c80df01a6))) (q (q (w 0x17e01e85090442 0x8da089c56903c1 0x274c03e802702c6 0x466089802781ca) (w 0x4641778d930225 0x29402c8063021e 0x246c02480df01a6 0xf402f82210272)) (q (w 0x6c4175405f8a12 0xc402d4113863e 0xf402f80c10192 0x78208cc0a500b7) (w 0x27d401385570df6 0x4a4069815305de 0x18c087809302ca 0x44402d82210092)))) (q (q (q (w 0xf402f81130232 0x9e38782211236 0xfa201ecb5712e5 0x2bc060815100fe) (w 0x1c01a405b8a12 0x142405780c100b6 0x189407f405b80c6 0x49c057819119ae)) (q (w 0x11a404480c90212 0x18c110805b124a 0x4b4078805c80b7 0x8a02ec85b119a) (w 0x2e0c56d40238112 0x1ec42f685ef06ea 0x1b3c17c85bb08d2 0x22f4492892900bf))) (q (q (w 0x22401187c511de 0x211a011c22103d2 0x29203fc8430d9e 0xd60a080eb006a) (w 0x1222011c5090046 0xde40b48ba105de 0x3f427383d5027a 0x292044c0c10192)) (q (w 0x18dc02d808901fe 0x1424234854702ae 0xa43348625025a 0x88401180270082) (w 0xc2413d85aa8113 0x12443c0805f01ce 0x17e00c84690266 0x39c02f825b0099))))) (q (q (q (q (w 0x58c45e80190d9e 0x23bc42580e513a6 0x24a42a3805d1246 0x142401182210112) (w 0x1dc013805b021e 0x12a403a80ae8047 0x13640284d5014e 0x13402dc0e11179)) (q (w 0x4a026c22102e6 0x1a7406580138136 0x14242a3804d0a6a 0x8c110884b0442) (w 0x1bac056404d804e 0x1354402405d8952 0x5402d805d00bf 0x1de110884b1682))) (q (q (w 0x1dc34e87050025 0x8842848547009a 0x4e3878023004e 0x12ba011c9a902b9) (w 0x7a026c4ad0dc6 0x13447789171bde 0x14f443989cf0746 0x247424889c10092)) (q (w 0x248406f8007028e 0x248c42589191252 0x142400980270e1e 0x4e4110891b0442) (w 0xc40a8401f8026 0x3141d840318182 0x4a403181e100ba 0xef400280d30292)))) (q (q (q (w 0x3a026c5090062 0x1514026800f8236 0xa24370404d8226 0xc423a87a1014a) (w 0x15142848113001e 0x7c1108027009a 0x14d2007c70f0026 0x3c05985090a8e)) (q (w 0xde2007c013003e 0x1a72009c2b70592 0x7a4031401f80aa 0x1a5c00c8162804f) (w 0x28cc0074019891a 0x12c408b83ec801f 0x335c06283788063 0x12a421585dd0296))) (q (q (w 0xadc03a80070016 0x1e00780af0082 0x217c4b982cb0fe1 0x1e0038062809b) (w 0xfa202ac5b103bd 0x15403bc1df0446 0x2266e9868a80ab 0x58a053c3cf11dd)) (q (w 0x154031405180a2 0x2b614480aa80ab 0x12b2059c0071805 0x3c4400801509aa) (w 0x2cc22f83a301c2 0x211c47d88b9034e 0x2ce0078055000e 0x9c00785dd0111)))))) (q (q (q (q (q (w 0x2260598491145e 0x30610986d90229 0x28bc0f480170d15 0x18c00782550922) (w 0x60400840178166 0x18fc291801717ae 0x12cc3cf80e500aa 0x12445178047000e)) (q (w 0xf3438d80a30586 0x11a43c780b304aa 0x276200bc089001e 0x5c42b8843004e) (w 0x124451780b304aa 0x17744924017801e 0xd841004047802e 0x1c84127818101da))) (q (q (w 0x2540a680450cf6 0x1e7c51789c101b2 0x25d425984910a56 0x2b5c47f8047025e) (w 0x258442d88cd12de 0x1c0078017111a 0xb7a003c0550c7e 0x35200bc28d05e2)) (q (w 0x192c15b85d30016 0x1a005c063015e 0x18a411e40458ba6 0x6040768201051a) (w 0x69c2c2852b01b2 0x21b447b88fd100e 0x211c47d89031172 0x11d43d084911382)))) (q (q (q (w 0x18a42c48374808f 0x1abc53a84c30ee6 0x16ac4a780530176 0x58c2dd81810b52) (w 0x924118822d03be 0x67c17c86cf12da 0x5d465b81a7034a 0x11a43d8848d0d2e)) (q (w 0x11d43d084910f02 0xa5c3534053801e 0x25e44ae8c8d13fe 0x175c43940559112) (w 0x1a4044c54f01b2 0x197c4ec80550a56 0x1a4c00b8491145e 0x153c100405588ea))) (q (q (w 0x604076824f00d2 0x123434b861b00a2 0x11d434980170f42 0xf40a640b382ee) (w 0x1694367821312d2 0x5dc059822f0cf6 0x12444e085e900aa 0x8ea01ec4750f42)) (q (w 0x323407682010d4e 0x27fc36781c3052e 0x25644b9896d15ca 0x14c00b803d110a) (w 0x124451785e901a2 0x14e00784750d26 0x1563df85bb03bd 0x12e119822d0095))))) (q (q (q (q (w 0x2b2029c0530725 0x69c02a82df03d2 0x210c42f8859147a 0x1a4c023805310ae) (w 0x1c005804508ea 0x1abc3b94045801e 0x3640e181f51c6e 0x69c0688aa319a2)) (q (w 0x21b447b88fd06aa 0x17a442388fb1172 0x14aa029c4911382 0x69c1698ecf0112) (w 0x2542a7814c8113 0xb4c33d853d1d9e 0x2240bb80b3045e 0x28bc31f85e9034e))) (q (q (w 0x11d43d084911382 0x1a045b240898d8a 0x1efc01d81a90812 0x2b62488a2f0476) (w 0x346404480790661 0x11431f85d300a6 0x1e003800f0016 0x123434b837300a1)) (q (w 0x31aa005c491145e 0x3b40e781f505d2 0x1e8430d865f0302 0x27040d3856308ea) (w 0xdcc005853d0922 0x23a005c491145e 0x186c32f81cf03da 0x73c1748bfc808b)))) (q (q (q (w 0x1a411c8021078e 0x16c433340518a56 0x1c03180af059a 0x3c2ee80a680a7) (w 0xbd4060868a80d3 0x22612a871b0f2e 0x65409a82cd1dc5 0x29e1e3806c811f)) (q (w 0xe8c21987490075 0x1f844e789c70466 0x2ce03e84911382 0x1c0078053011d) (w 0x3060d385f88177 0x2ea062c10d06f1 0x9c06040c98d8a 0x8bc2eb87c4804f))) (q (q (w 0x34645c2800b0b76 0x2e2f4800f0c7e 0x2c023803d1a31 0x69c0138247018a) (w 0x14c05d80070192 0x1e05d8393001e 0xfc17882db0d49 0x1e5c4ef82550017)) (q (w 0x22144ac896f11f6 0xf60b58160804f 0x2a944ef82130161 0x1a9c36e803d11de) (w 0x24943ef880510e6 0x58c04185dd1ba6 0x28bc07080e716d6 0x11a424886970e22))))))) (q (q (q (q (q (q (w 0x43c00785d3091a 0x218c10f859d000e 0x14ac2bf806c808f 0x1fac3e980539d9e) (w 0x29c2b1406d834e 0x2704446812f1546 0x14aa05dc1a70922 0x248c4398ecf014e)) (q (w 0xf42eb8026814f 0x3c49087e91022 0x4c2ff80f6804f 0x53c0638099056e) (w 0x26606c852a8027 0x7a4409880d0fee 0x23c0368131007a 0x12444e080130176))) (q (q (w 0x1b60d3808301c2 0x21b2053c1a7014d 0x14a060c17703ae 0x5c0444053834e) (w 0x304029895d11fa 0x1b405385d70176 0x3840418027034e 0x2dac00c81630302)) (q (w 0x29042348711021e 0x1db407286f913a6 0x9e00784750f42 0x1b3c33d81d30305) (w 0x3b3c3d0801b045e 0x2640f684750eda 0x39437c81a7002e 0xa5c010826a80a7)))) (q (q (q (w 0x954646804513fe 0x290400b80530472 0x2640fa80e50df2 0x11d43b68ecf078e) (w 0xd200bc1a70a56 0x7a400b88470026 0x216453b81a70132 0x9c42b883d10a6)) (q (w 0x5e023800f000e 0x42c16180b31c45 0x1c443cb871b04aa 0x9e23a87a108d2) (w 0x9c01ac5d71199 0x232c4648bd71172 0x1a9c3d586f1117a 0x58c23a87a10302))) (q (q (w 0x3944e98007021e 0x210c4328047001e 0x10246714027802e 0x1dc01d87bf00ba) (w 0x4c047813103d2 0x1e45eb80270082 0x97439988cb1192 0x20c23a87a10302)) (q (w 0x219407289d302c6 0x3c00b88430032 0x1e0238007021e 0x27943cb800b0e35) (w 0x178448e88ef124a 0x11a4388808501ce 0x2e0728a410182 0x1c2ea800f000e))))) (q (q (q (q (w 0x2e4c01e81988027 0x1c00780130bc2 0x1d402f84a88027 0x23c03180af00ee) (w 0x58c00a810f0bc2 0x3944e980e101e2 0x1c00985d5001e 0x4c50080068027)) (q (w 0x5e14481348027 0x176c0098855000d 0xc7c0954007800e 0x1bac2ad88750006) (w 0x3c08f8d5708de 0x17241fe85488027 0x21d400480871852 0x141de4009823e))) (q (q (w 0x3c08f80130012 0x24a2002c0070bb6 0x3041e689210116 0x1c6c12a8a410f1e) (w 0x23bc07284690146 0x1c2ce800f0092 0x1649285db000a 0x2c436d80e904b9)) (q (w 0x20c04285f90426 0xbac48b8245033a 0x1c6c12a82ef079a 0x11a43c7859d0146) (w 0x290406088ef124a 0x1c007804901ca 0x162a002c84b000a 0x12c410784591896)))) (q (q (q (w 0xbac2e284790b36 0x1c6c3c782ef0586 0x21cc48d84690146 0x18fc07c81b70aba) (w 0x1c002815504aa 0x148448c4009801e 0x63c1078003023a 0xfa2001c873123a)) (q (w 0x21d4001813500b2 0xc041778df7019e 0x24a4051871b060a 0x30c2b040039236) (w 0x14f43f0857d0066 0x24a457c807d1726 0x37c06082451242 0x246c520876d123a))) (q (q (w 0xc49180e508ea 0x1c02481550012 0x212c4928005001e 0x142002c5d50007) (w 0x14f400e80ad045a 0x3945208373016a 0x189400b860e8013 0x374418f85950cb6)) (q (w 0x11642818d87186e 0x11d4258853d0f42 0x824490891b1246 0x3c00180070ba6) (w 0x2e437a4013800a 0x5540034017816e 0x9e2e980028033 0x8430786290401)))))) (q (q (q (q (q (w 0x8b4055852b0512 0x92412780ad03d2 0x148c08780b5003a 0x123434b80e502c6) (w 0x7629e84750f42 0x8611782310131 0x154321804b1acd 0x4d414480590c1e)) (q (w 0x74010867b0c3e 0x21cc49489230a7a 0x1db43d08921123a 0x1c01380e508ea) (w 0x1400780030bd2 0xe42580190026 0x63c50240058bba 0x21bc1448121047a))) (q (q (w 0x58c087811f0cea 0x123434b80910092 0x21ba009c5e10bae 0x660248001027e) (w 0x10c0b7809d0045 0x21bc06b832b00e2 0x47c430839b0882 0x124007860501e6)) (q (w 0x1c2f085d70122 0x341c175401d8006 0x183440086250642 0x74478845701c6) (w 0x175c2e284750f42 0x1f6c03e85e106aa 0x6447980130102 0x3c0018091000a)))) (q (q (q (w 0x25d2009c0070092 0x92412a896f0012 0x39431f81630d2a 0x1a92004c48d0d2e) (w 0x40431281c3002e 0xb0c175819d1a0e 0x28c38d825505de 0x1240728a410182)) (q (w 0x15440be8960802f 0x2fc29940198a9e 0xb0c31280110c1e 0x19ec17782eb1a0e) (w 0x25d409780210b4a 0x21400c801712de 0x178406080130012 0x12416a800f0bae))) (q (q (w 0x290400280910c7e 0x1e84234878f01ca 0x26003800308ea 0x460008165015d) (w 0x18b2009c5e10005 0x954059401781be 0x25444ab892d048a 0x1e3c00c894f12a6)) (q (w 0x4c00b401d88d2 0x19d200bc0070012 0x5a010c00f02ca 0x290406080df003a) (w 0x1774007804901ca 0x1c00180090026 0x1f8472683b2802f 0x240c47e88fb11fe))))) (q (q (q (q (w 0x15ac031401d8092 0xb9c0ce823503d2 0x28c12a82ef05d6 0x9458780e51482) (w 0xa2427c80ae8047 0x4bc2c986131982 0x7401580230fda 0x113c24284b10892)) (q (w 0x945878c4d09d2 0x1e8406085dd002e 0x11d452087b10eda 0x3c00980e508d2) (w 0x2400380030092 0x1d02004c0030bae 0x460008011012e 0x15fc0f6801b03dd))) (q (q (w 0x158c2b3868b0472 0x20f424c8ce904aa 0xbbc024884710a6 0x36c01040179792) (w 0x9400882930512 0x1c6c1618017109a 0x124423885b0146 0x1db40728a4114ee)) (q (w 0x4c42b84750f42 0x3c004800510b2 0xc2eb80070006 0x2012002c1390007) (w 0x1e002884b00b6 0x4d42e583e50151 0x344233866b0cd2 0x2332004c003001e)))) (q (q (q (w 0x177400340118146 0x5e2f080068027 0x211c40080e11171 0x57c00dc0030272) (w 0x4b400783650a76 0x4c00b854708ce 0x28c00d40138006 0xc09c82cf001e)) (q (w 0x175c001812d0026 0x4e406e4013800e 0x19c2009c0130006 0x1eec1f884310926) (w 0x12a4046846f076e 0x400182e50496 0x107426e809e8037 0x16bc2ac801b0d3a))) (q (q (w 0x17742a381570bae 0x6e00180130082 0x7623382e5009d 0xc02085dd0a8e) (w 0x860098017000e 0x20444b98143129d 0xf940b481228047 0xb2c07086190f9a)) (q (w 0x55c233812d0042 0xb440de80410a8e 0x3c2ee85d7011e 0x4c003801b0046) (w 0x2142010c003002e 0x843fa885f0286 0x8600380170036 0x4c007813b0269))))))))) (q (q (q (q (q (q (w 0x232433988d08047 0xf9425484b10042 0x6c0de86250046 0x1042ee85d7025a) (w 0x1c00980490006 0xd0c2fe4007802e 0x4e0038003064e 0x165a00bc0030a71)) (q (w 0xb9400b845509a6 0x128a00bc0070006 0x1c001801300f6 0x4e001813900d2) (w 0x27fc2a781790179 0x4a00dc1a70cee 0xc20d40138ba6 0x1ac00a4021800e))) (q (q (w 0x151c001801f01e2 0x5c2011c0130042 0x41c082802f195a 0x13643c883af0072) (w 0x22f400080650206 0x14d400f80cb14fe 0x151c1058007001e 0xc03780030026)) (q (w 0x562000c0230042 0xe8424b8487006e 0x107425186b30b1e 0x1c1b285af0ab2) (w 0x135404f40218006 0xc29a80cb001a 0x842a38023800e 0x3262012c0130002)))) (q (q (q (w 0x1a742fe80cb09aa 0x3bc00380d10a6a 0x842a380250006 0x26a010c0010026) (w 0x14d4065800d0bae 0x21542a380230006 0x600980010042 0x28ac02b400d9402)) (q (w 0x212c011853b003e 0x4c2a3884706ca 0x346442d800f0006 0x912000c001001a) (w 0x11a43c780190016 0x2e2488a2f0182 0x3c005812d02b1 0x175442a83890006))) (q (q (w 0x36001801c8017 0x56400580130a8e 0xd200fc8bd003b 0x2324525801f09c2) (w 0x231446188d103ba 0x40058003003a 0x29cc25e87a4803b 0x4b420184e100e6)) (q (w 0x3b400a85d701ea 0x23bc23a876d01e2 0x23d448188fb034e 0x3c003800311ee) (w 0x2200fc0010016 0x3c1e780030052 0x25426d40218a8e 0xfc4b982f10106))))) (q (q (q (q (w 0x3044c380a3048a 0x175c09680670032 0x1e3c38880030042 0x3c2488a2f08d2) (w 0x2c009801f02b2 0x79a00cc01d0002 0xf8c68884bd0b7e 0x100c182830100e6)) (q (w 0x175c0168011025a 0x1c0018467117a 0x232c46288650a8e 0x11a43c788c911a2) (w 0xe042864011801e 0x23444648011002a 0x6446288b91186 0x400580130006))) (q (q (w 0xc00d800e8017 0x2dc4ff40118d26 0x175442b81a70022 0x11d4124824f0d26) (w 0x217c221807f08a2 0x400588471086 0x292000c005001e 0x16001817f011a)) (q (w 0xc049857300c5 0x12005c0010082 0x4dc172800b1746 0x402080030bb6) (w 0xdec51480cc800b 0x155a005c001000e 0x100407d8257096a 0x59c008c491151a)))) (q (q (q (w 0xa433585bb0016 0x17544fa812d000a 0xc003803d001e 0x257a002c0010082) (w 0x91c200879b1ba6 0x3340318379021e 0x19ac61485bb0b62 0x27d40968017032e)) (q (w 0x10400180490ba6 0x401e800f1726 0x102009c005000e 0x22f2006c001001a) (w 0x3e400680290012 0x3c00280130a8e 0x400180410092 0x1845b589fa800b))) (q (q (w 0x20ac0b6874d009a 0x147420c862504fa 0x43c17780a50a06 0xdec1ea800b0762) (w 0x126401e837d028a 0xb4096800f011e 0x267c003804108ce 0x3944e984750eda)) (q (w 0x175c01184690eae 0x17842a3800d0092 0x400180050bba 0x91c3d1830e8013) (w 0x173c00880cd06f2 0x2a34233802d0b76 0x59c223804d0922 0x12423487570012)))))) (q (q (w 0x175c0118041025a 0x17742f08547001a 0x401e8003000a 0x1162005c00f000e) (w 0x1f943f187cf0062 0x2a0c5b540118fa2 0x140c00880a110a2 0x240b3800b0cd6)) (q (w 0x4b4003803d001e 0x1d5c07289d30082 0x151c00685d708d2 0xc00285dd0bc2) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  intro h11 h16 h31 h39 h55 h59 h61 h79 h94 h95 h97 h112 h119 h123 h125 h126 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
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
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3925,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1057,(R Z1903 u97 97),(R u119 Z2892 119)⟩,⟨⟨Z308,Z4003,Z308,Z308⟩,Z1230,(R u34 Z2131 34),Z3317⟩,⟨⟨Z610,Z4076,Z610,Z610⟩,Z1407,(R (R Z2328 u111 111) u125 125),Z3591⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1658 u94 94) u128 128),Z2654,Z3806⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3944,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u82 Z1108 82),(R u98 Z1950 98),(R Z2962 u123 123)⟩,⟨⟨Z382,(R Z4022 u39 39),Z382,Z382⟩,Z1262,(R u11 Z2185 11),Z3359⟩,⟨⟨Z631,(R Z4108 u39 39),Z631,Z631⟩,Z1430,(R u63 Z2385 63),Z3635⟩,⟨Z924,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2707,Z3837⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3963 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u119 Z1162 119),Z2041,Z3085⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2239,Z3464⟩,⟨⟨(R Z668 u79 79),Z4127,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1464,Z2512,Z3704⟩,⟨Z966,Z1799,(R Z2778 u62 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3981,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1202,Z2091,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u11 Z518 11),Z4058,(R u11 Z518 11),(R u11 Z518 11)⟩,Z1369,(R Z2274 u112 112),Z3538⟩,⟨⟨(R u11 Z735 11),Z4145,(R u11 Z735 11),(R u11 Z735 11)⟩,Z1512,(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u82 Z1008 82),(R u98 Z1840 98),(R u127 (R u119 Z2849 119) 127),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,(R u34 Z1911 34),Z2921⟩,⟨⟨(R Z323 u39 39),Z4007,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1235,(R u98 Z2151 98),Z3323⟩,⟨⟨(R Z615 u75 75),Z4083,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1414,Z2333,Z3598⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),Z2670,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3949 u39 39),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R u119 Z1990 119),Z2969⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,Z1268,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3385⟩,⟨⟨Z637,(R Z4112 u39 39),Z637,Z637⟩,Z1437,(R u63 Z2398 63),Z3642⟩,⟨Z936,(R Z1768 u39 39),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3967 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1184,Z2053,(R Z3092 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1316 82),Z2243,Z3489⟩,⟨⟨(R Z693 u16 16),Z4131,(R Z693 u16 16),(R Z693 u16 16)⟩,(R (R Z1473 u31 31) u61 61),(R Z2538 u97 97),Z3726⟩,⟨(R u18 Z973 18),(R u34 Z1810 34),(R u126 Z2788 126),Z3885⟩⟩,⟨⟨⟨Z244,Z3985,Z244,Z244⟩,Z1211,Z2102,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u11 Z525 11),Z4062,(R u11 Z525 11),(R u11 Z525 11)⟩,(R (R Z1391 u75 75) u123 123),Z2285,Z3545⟩,⟨⟨Z817,Z4149,Z817,Z817⟩,Z1606,(R u119 Z2621 119),Z3784⟩,⟨Z1023,Z1860,Z2859,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3934,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z333,Z4011,Z333,Z333⟩,Z1245,(R u98 Z2158 98),Z3328⟩,⟨⟨Z619,Z4095,Z619,Z619⟩,Z1421,(R u126 Z2361 126),Z3614⟩,⟨(R u82 Z907 82),(R u34 Z1720 34),Z2682,Z3827⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3953,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1135,(R Z2006 u111 111),Z2994⟩,⟨⟨Z405,Z4030,Z405,Z405⟩,Z1280,Z2223,Z3399⟩,⟨⟨Z652,Z4117,Z652,Z652⟩,Z1441,(R Z2457 u16 16),Z3663⟩,⟨Z948,Z1780,(R u119 Z2730 119),Z3858⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3972 u79 79) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1189,Z2067,Z3111⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,(R u82 Z1329 82),Z2257,Z3496⟩,⟨⟨Z706,(R Z4136 u112 112),Z706,Z706⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3745⟩,⟨(R u18 Z984 18),(R u34 Z1815 34),Z2802,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z277,Z3991,Z277,Z277⟩,Z1217,(R Z2112 u97 97),(R u63 Z3235 63)⟩,⟨⟨(R u11 Z531 11),Z4068,(R u11 Z531 11),(R u11 Z531 11)⟩,Z1395,(R Z2302 u61 61),Z3560⟩,⟨⟨(R (R Z827 u79 79) u112 112),Z4155,(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,(R (R Z1630 u16 16) u31 31),(R u119 Z2632 119),Z3792⟩,⟨Z1037,Z1880,Z2878,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3938,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u18 Z1089 18),(R u98 Z1942 98),Z2958⟩,⟨⟨(R Z377 u16 16),Z4017,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1254,Z2170,Z3339⟩,⟨⟨Z624,(R Z4104 u39 39),Z624,Z624⟩,Z1426,(R u126 Z2365 126),Z3619⟩,⟨(R u82 Z914 82),(R u98 Z1737 98),Z2696,Z3831⟩⟩,⟨⟨⟨Z176,Z3958,Z176,Z176⟩,(R (R Z1154 u31 31) u55 55),Z2028,(R u126 Z3003 126)⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4035,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,Z1286,Z2230,Z3428⟩,⟨⟨Z664,Z4121,Z664,Z664⟩,Z1447,(R Z2461 u16 16),Z3689⟩,⟨Z960,Z1791,(R Z2751 u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3976 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1196,Z2080,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4054,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u11 Z1344 11),Z2269,Z3517⟩,⟨⟨(R Z720 u94 94),Z4141,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1502,(R u98 (R u82 Z2586 82) 98),Z3760⟩,⟨(R u82 Z998 82),(R u98 Z1829 98),(R u127 (R u119 Z2841 119) 127),Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3996,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1225,(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,Z1401,Z2320,Z3579⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4160,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2644 u123 123),Z3800⟩,⟨Z1044,Z1892,(R Z2884 u55 55),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3926,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z1905,(R Z2911 u128 128)⟩,⟨⟨Z314,Z4004,Z314,Z314⟩,Z1231,(R u34 Z2134 34),Z3318⟩,⟨⟨(R Z612 u75 75),Z4077,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1411,Z2329,Z3594⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1663 1) 34),Z2655,Z3808⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3945,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),Z1955,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z383,Z4023,Z383,Z383⟩,Z1264,(R Z2191 u59 59),Z3375⟩,⟨⟨Z632,(R Z4109 u39 39),Z632,Z632⟩,Z1432,(R u63 Z2388 63),Z3637⟩,⟨Z926,Z1746,Z2710,Z3839⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3964 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u119 Z1168 119),Z2043,Z3086⟩,⟨⟨(R u65 Z440 65),(R Z4041 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2240,Z3465⟩,⟨⟨(R Z670 u79 79),Z4128,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1469 u31 31) u61 61),Z2513,Z3706⟩,⟨Z970,(R u34 Z1800 34),(R Z2779 u62 62),Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3982,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1205,Z2093,(R u126 Z3220 126)⟩,⟨⟨(R u11 Z519 11),Z4059,(R u11 Z519 11),(R u11 Z519 11)⟩,(R (R Z1388 u75 75) u95 95),(R Z2275 u112 112),Z3540⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4146,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,Z1514,(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),(R u127 (R u119 Z2850 119) 127),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3931 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1071,(R u34 Z1912 34),Z2932⟩,⟨⟨Z329,Z4008,Z329,Z329⟩,Z1236,(R u98 Z2152 98),Z3324⟩,⟨⟨(R Z616 u75 75),(R Z4085 u112 112),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1415,Z2342,Z3602⟩,⟨(R u82 Z901 82),(R u34 Z1714 34),Z2671,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u119 Z1996 119),(R Z2990 u62 62)⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,Z1273,(R (R Z2220 u75 75) u123 123),Z3388⟩,⟨⟨Z638,Z4114,Z638,Z638⟩,Z1438,(R u63 Z2401 63),Z3644⟩,⟨Z937,(R Z1769 u39 39),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3969 u39 39) u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1185,Z2056,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4045,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2247,Z3491⟩,⟨⟨Z701,(R Z4133 u112 112),Z701,Z701⟩,Z1490,(R Z2539 u97 97),Z3733⟩,⟨(R u18 Z974 18),(R u34 Z1811 34),(R u126 Z2793 126),Z3886⟩⟩,⟨⟨⟨Z247,Z3986,Z247,Z247⟩,Z1213,Z2103,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u11 Z528 11),Z4063,(R u11 Z528 11),(R u11 Z528 11)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2297 u61 61),Z3546⟩,⟨⟨Z820,Z4150,Z820,Z820⟩,Z1617,Z2623,Z3786⟩,⟨Z1025,Z1872,Z2871,Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u18 Z1081 18),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z342,Z4012,Z342,Z342⟩,Z1247,(R u98 Z2160 98),Z3333⟩,⟨⟨Z620,Z4097,Z620,Z620⟩,Z1423,Z2362,Z3616⟩,⟨(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),Z2690,Z3828⟩⟩,⟨⟨⟨Z172,Z3955,Z172,Z172⟩,Z1141,Z2011,Z2995⟩,⟨⟨Z406,Z4031,Z406,Z406⟩,Z1282,Z2224,Z3422⟩,⟨⟨Z653,Z4118,Z653,Z653⟩,Z1442,(R Z2458 u16 16),Z3665⟩,⟨Z949,Z1781,Z2732,Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3973 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1190,Z2070,Z3112⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,(R u82 Z1334 82),Z2258,Z3498⟩,⟨⟨Z715,(R Z4137 u112 112),Z715,Z715⟩,(R (R Z1498 u94 94) u125 125),(R u34 (R u18 Z2561 18) 34),Z3749⟩,⟨(R u18 Z985 18),(R u98 Z1826 98),(R u127 (R u119 Z2834 119) 127),Z3898⟩⟩,⟨⟨⟨Z281,(R Z3993 u39 39),Z281,Z281⟩,Z1222,(R Z2114 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u11 Z532 11),Z4069,(R u11 Z532 11),(R u11 Z532 11)⟩,Z1398,Z2307,Z3574⟩,⟨⟨Z830,Z4156,Z830,Z830⟩,(R (R Z1631 u16 16) u31 31),(R u119 Z2633 119),Z3793⟩,⟨Z1038,Z1881,(R Z2880 u55 55),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3940 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1094 18),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z378 u16 16),Z4018,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1256,Z2172,Z3341⟩,⟨⟨Z626,(R (R Z4105 u39 39) u112 112),Z626,Z626⟩,Z1427,(R u126 Z2374 126),Z3620⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1739 98),Z2697,Z3832⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,(R (R Z1155 u31 31) u55 55),Z2029,(R u126 Z3004 126)⟩,⟨⟨(R u1 Z423 1),Z4036,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,Z2233,Z3452⟩,⟨⟨(R Z665 u79 79),Z4122,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1452,Z2488,Z3696⟩,⟨Z961,Z1792,Z2753,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3977 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1197,Z2083,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u11 Z513 11),Z4055,(R u11 Z513 11),(R u11 Z513 11)⟩,(R u11 Z1349 11),(R Z2270 u112 112),Z3521⟩,⟨⟨(R Z721 u94 94),Z4142,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1503,(R u98 (R u82 Z2587 82) 98),Z3761⟩,⟨(R u82 Z999 82),(R u98 Z1836 98),(R u127 (R u119 Z2843 119) 127),Z3903⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3997,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1226,(R u34 Z2122 34),(R u63 Z3272 63)⟩,⟨⟨(R u11 Z574 11),Z4073,(R u11 Z574 11),(R u11 Z574 11)⟩,Z1403,(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4162,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2647,Z3801⟩,⟨Z1046,Z1893,(R u119 Z2886 119),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3928 u39 39),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u34 Z1906 34),Z2912⟩,⟨⟨Z317,Z4005,Z317,Z317⟩,Z1232,(R u98 Z2145 98),Z3319⟩,⟨⟨(R Z613 u75 75),(R Z4079 u39 39),(R Z613 u75 75),(R Z613 u75 75)⟩,Z1412,Z2330,Z3595⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1666 1) 34),Z2656,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3946,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),Z1985,Z2965⟩,⟨⟨Z389,Z4024,Z389,Z389⟩,Z1265,Z2198,Z3380⟩,⟨⟨Z633,(R Z4110 u39 39),Z633,Z633⟩,Z1433,(R u63 Z2392 63),Z3639⟩,⟨Z934,Z1754,Z2719,Z3841⟩⟩,⟨⟨⟨Z194,(R Z3965 u79 79),Z194,Z194⟩,(R Z1176 u95 95),Z2044,Z3087⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),Z2241,Z3467⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,(R (R Z1470 u31 31) u61 61),Z2525,Z3719⟩,⟨(R u18 Z971 18),(R u34 Z1801 34),(R u126 Z2781 126),Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1208,Z2094,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u11 Z522 11),Z4060,(R u11 Z522 11),(R u11 Z522 11)⟩,(R (R Z1389 u95 95) u123 123),Z2276,Z3542⟩,⟨⟨Z814,Z4147,Z814,Z814⟩,(R Z1525 u62 62),(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨(R u82 Z1011 82),Z1850,(R u127 (R u119 Z2852 119) 127),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3932,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1072,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z330,Z4009,Z330,Z330⟩,Z1239,(R u98 Z2154 98),Z3325⟩,⟨⟨Z617,Z4091,Z617,Z617⟩,Z1418,Z2344,Z3603⟩,⟨(R u82 Z902 82),(R u34 Z1715 34),Z2673,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,(R u119 Z2000 119),(R Z2991 u62 62)⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,Z1274,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3390⟩,⟨⟨Z650,(R Z4115 u112 112),Z650,Z650⟩,Z1439,Z2446,Z3651⟩,⟨Z940,Z1777,(R (R Z2726 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3970 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1186,(R Z2059 u112 112),(R Z3094 u59 59)⟩,⟨⟨Z478,Z4046,Z478,Z478⟩,(R u82 Z1323 82),Z2252,Z3493⟩,⟨⟨Z702,(R Z4134 u112 112),Z702,Z702⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨(R u18 Z981 18),(R u34 Z1813 34),(R u126 Z2794 126),Z3895⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3987,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1214,Z2106,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨(R u11 Z529 11),Z4065,(R u11 Z529 11),(R u11 Z529 11)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2299 u61 61),Z3553⟩,⟨⟨(R (R Z825 u79 79) u112 112),Z4153,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,(R Z1628 u31 31),(R u119 Z2627 119),Z3787⟩,⟨Z1027,(R Z1874 u39 39),Z2872,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3936,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u18 Z1083 18),(R u98 Z1937 98),Z2947⟩,⟨⟨(R Z352 u79 79),Z4013,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1248,(R u98 Z2163 98),Z3335⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,Z1424,(R u126 Z2363 126),Z3617⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),Z2691,Z3829⟩⟩,⟨⟨⟨Z174,Z3956,Z174,Z174⟩,(R (R Z1151 u31 31) u55 55),Z2025,(R u126 Z2997 126)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4032,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1283,Z2228,Z3424⟩,⟨⟨Z654,Z4119,Z654,Z654⟩,Z1444,(R Z2459 u16 16),Z3668⟩,⟨Z951,Z1789,Z2733,Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3974 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1191,Z2074,Z3113⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,Z1341,Z2259,Z3500⟩,⟨⟨(R Z718 u94 94),(R Z4138 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3756⟩,⟨(R u18 Z986 18),(R u98 Z1827 98),(R u127 (R u119 Z2837 119) 127),Z3900⟩⟩,⟨⟨⟨Z287,(R Z3994 u39 39),Z287,Z287⟩,Z1223,(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨⟨(R u11 Z534 11),(R Z4070 u112 112),(R u11 Z534 11),(R u11 Z534 11)⟩,Z1399,Z2309,Z3575⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4158,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1649,Z2636,Z3794⟩,⟨Z1039,Z1886,(R Z2881 u55 55),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3941,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1095 18),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z379 u16 16),Z4019,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1259,(R u11 Z2174 11),Z3352⟩,⟨⟨Z628,(R Z4106 u39 39),Z628,Z628⟩,Z1428,(R u126 Z2375 126),Z3632⟩,⟨Z917,(R u98 Z1740 98),Z2700,Z3833⟩⟩,⟨⟨⟨Z185,(R Z3961 u79 79),Z185,Z185⟩,Z1156,Z2031,Z3015⟩,⟨⟨(R u1 Z424 1),(R Z4038 u39 39),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),Z2235,Z3460⟩,⟨⟨(R Z666 u79 79),(R Z4124 u112 112),(R Z666 u79 79),(R Z666 u79 79)⟩,Z1453,Z2499,Z3697⟩,⟨Z963,(R Z1795 u97 97),Z2756,Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3978 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1199,Z2086,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u11 Z515 11),(R Z4056 u112 112),(R u11 Z515 11),(R u11 Z515 11)⟩,(R u11 Z1355 11),(R Z2271 u112 112),Z3524⟩,⟨⟨(R Z722 u94 94),Z4143,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1506,Z2594,Z3762⟩,⟨(R u82 Z1000 82),(R u98 Z1837 98),(R u127 (R u119 Z2846 119) 127),Z3904⟩⟩,⟨⟨⟨Z300,(R Z3999 u112 112),Z300,Z300⟩,Z1227,(R u34 Z2125 34),(R u63 Z3273 63)⟩,⟨⟨Z605,Z4074,Z605,Z605⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3585⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4163,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2652,Z3803⟩,⟨Z1048,(R Z1900 u97 97),(R u119 Z2888 119),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R u34 Z1910 34),Z2920⟩,⟨⟨(R Z322 u39 39),Z4006,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1233,(R u98 Z2148 98),Z3321⟩,⟨⟨(R Z614 u75 75),Z4081,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1413,Z2331,Z3596⟩,⟨(R u18 Z893 18),(R u34 (R u1 Z1668 1) 34),Z2665,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3947,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),(R u119 Z1987 119),Z2968⟩,⟨⟨Z400,(R Z4025 u112 112),Z400,Z400⟩,Z1267,(R (R Z2217 u111 111) u123 123),Z3382⟩,⟨⟨Z634,(R Z4111 u39 39),Z634,Z634⟩,Z1436,(R u63 Z2394 63),Z3641⟩,⟨Z935,Z1766,(R (R Z2721 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3966 u79 79),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1182,Z2047,Z3091⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1306 18),Z2242,Z3488⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,(R (R Z1471 u31 31) u61 61),(R Z2537 u97 97),Z3722⟩,⟨(R u18 Z972 18),(R u34 Z1802 34),(R u126 Z2787 126),Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,Z2096,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u11 Z524 11),Z4061,(R u11 Z524 11),(R u11 Z524 11)⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2281,Z3543⟩,⟨⟨Z815,Z4148,Z815,Z815⟩,(R Z1526 u62 62),(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨(R u82 Z1012 82),Z1852,(R u119 Z2855 119),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z332,Z4010,Z332,Z332⟩,Z1242,(R u98 Z2157 98),Z3327⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,Z1420,(R Z2354 u62 62),Z3613⟩,⟨(R u82 Z906 82),(R u34 Z1719 34),Z2681,Z3826⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z3952 u112 112),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1132,(R u119 Z2003 119),(R u126 Z2992 126)⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,Z1277,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3397⟩,⟨⟨Z651,Z4116,Z651,Z651⟩,Z1440,Z2456,Z3661⟩,⟨Z941,Z1779,(R u119 Z2727 119),Z3854⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3971 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1187,Z2064,(R Z3096 u59 59)⟩,⟨⟨Z486,Z4047,Z486,Z486⟩,(R u82 Z1328 82),Z2253,Z3495⟩,⟨⟨Z704,(R Z4135 u112 112),Z704,Z704⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨(R u18 Z983 18),(R u34 Z1814 34),(R u126 Z2799 126),Z3896⟩⟩,⟨⟨⟨Z275,Z3988,Z275,Z275⟩,Z1216,Z2109,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨(R u11 Z530 11),(R Z4067 u39 39),(R u11 Z530 11),(R u11 Z530 11)⟩,Z1394,(R Z2300 u61 61),Z3559⟩,⟨⟨(R (R Z826 u79 79) u112 112),Z4154,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,(R (R Z1629 u16 16) u31 31),Z2630,Z3789⟩,⟨Z1032,(R Z1875 u39 39),Z2875,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3937,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1087 18),(R u98 Z1938 98),Z2948⟩,⟨⟨Z353,Z4014,Z353,Z353⟩,Z1251,Z2166,Z3337⟩,⟨⟨Z622,(R Z4103 u39 39),Z622,Z622⟩,Z1425,Z2364,Z3618⟩,⟨(R u82 Z912 82),(R u98 Z1736 98),Z2693,Z3830⟩⟩,⟨⟨⟨Z175,Z3957,Z175,Z175⟩,(R (R Z1153 u31 31) u55 55),Z2026,(R u126 Z2998 126)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4034,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1285,Z2229,Z3427⟩,⟨⟨Z663,Z4120,Z663,Z663⟩,Z1446,(R Z2460 u16 16),Z3670⟩,⟨Z952,Z1790,(R u119 Z2739 119),Z3864⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3975 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1192,Z2076,Z3117⟩,⟨⟨(R Z509 u66 66),(R Z4053 u39 39),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1343,Z2265,Z3505⟩,⟨⟨Z719,(R Z4139 u112 112),Z719,Z719⟩,Z1501,(R u98 (R u82 Z2583 82) 98),Z3758⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),(R u127 (R u119 Z2840 119) 127),Z3901⟩⟩,⟨⟨⟨Z288,Z3995,Z288,Z288⟩,Z1224,Z2117,(R u63 Z3270 63)⟩,⟨⟨(R u11 Z536 11),Z4071,(R u11 Z536 11),(R u11 Z536 11)⟩,Z1400,Z2311,Z3577⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4159,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R (R Z1653 u94 94) u95 95),(R u119 Z2639 119),Z3799⟩,⟨Z1043,Z1887,(R Z2883 u55 55),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3943,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u82 Z1103 82),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z380,Z4020,Z380,Z380⟩,Z1260,(R u11 Z2179 11),Z3353⟩,⟨⟨Z630,(R Z4107 u39 39),Z630,Z630⟩,Z1429,(R Z2377 u112 112),Z3633⟩,⟨Z922,(R u98 Z1742 98),Z2706,Z3835⟩⟩,⟨⟨⟨Z187,(R Z3962 u79 79),Z187,Z187⟩,(R u119 Z1159 119),(R Z2034 u39 39),Z3071⟩,⟨⟨(R u1 Z426 1),Z4039,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),Z2236,Z3463⟩,⟨⟨(R Z667 u79 79),Z4125,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1455,Z2511,Z3703⟩,⟨Z965,(R Z1796 u97 97),Z2757,Z3880⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3979 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1200,Z2088,(R Z3121 u123 123)⟩,⟨⟨(R u11 Z517 11),Z4057,(R u11 Z517 11),(R u11 Z517 11)⟩,(R (R Z1363 u31 31) u59 59),(R Z2272 u112 112),Z3536⟩,⟨⟨(R Z723 u94 94),Z4144,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1508,Z2598,Z3763⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),(R u127 (R u119 Z2847 119) 127),(R Z3906 u39 39)⟩⟩,⟨⟨⟨Z302,(R Z4000 u112 112),Z302,Z302⟩,Z1228,(R u34 Z2128 34),(R u63 Z3274 63)⟩,⟨⟨Z606,Z4075,Z606,Z606⟩,Z1406,(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4165,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R (R Z1657 u95 95) u128 128),Z2653,Z3805⟩,⟨Z1051,(R Z1901 u97 97),(R u119 Z2889 119),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
