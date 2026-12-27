import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2577744 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119858981978166) (lf 90119) (lf 90119)) (lf 133602810945683) (lf 12617996333166656897046) (lf 3547567)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 32439015923739) (lf 1576312102422495310) (lf 3293515)) (node (lf 1368227) (lf 47834058006599) (lf 15906726115) (lf 3252619)) (node (lf 90068884532266470469812234) (lf 15906480331) (lf 66528305913909) (lf 548892))) (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (lf 93091568025198314593337364) (lf 66526426882121) (lf 3211559)) (node (node (lf 1237015) (lf 16644874360) (lf 1237015) (lf 1237015)) (lf 4094124085) (lf 827491) (lf 3359067)) (node (lf 1368103) (lf 8486466157489772093634) (lf 68727060930605) (lf 3408255)) (node (lf 7315267629) (lf 62127843434569) (lf 66528306077785) (lf 12215148598))) (node (node (node (lf 13422895238) (lf 15435874371) (lf 13422895238) (lf 13422895238)) (lf 101717107957927) (lf 52232909840411) (lf 3309875)) (node (node (lf 31337759301653) (lf 138554706460786) (lf 31337759301653) (lf 31337759301653)) (lf 138551150198964) (lf 128108608643271) (lf 3506535)) (node (lf 127005875298439) (lf 14027399305) (lf 1695919) (lf 14630469648)) (node (lf 11745452199) (lf 120410953392339) (lf 68727329366077) (lf 15435874339))) (node (node (node (lf 11543879818) (lf 126457662455886) (lf 11543879818) (lf 11543879818)) (lf 66524279136281) (lf 51133398294557) (lf 3408193)) (node (lf 14698111115) (lf 1663171) (lf 108807751488355205353373736) (lf 3285391)) (node (lf 11879653513) (lf 129207314800843) (lf 1666395090623021106) (lf 13825064984)) (node (lf 1466419) (lf 102762974726248130400632852) (lf 8658067569) (lf 113261375242286)))) (node (node (node (node (lf 9518817198302440800262) (lf 128655075131446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133603213598867) (lf 119311441748167) (lf 3457297)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 1414162721943142426) (lf 1777873) (lf 3440975)) (node (lf 434217) (lf 47834057990151) (lf 15772442827) (lf 3449251)) (node (lf 102816082649227) (lf 8707854109071898132620) (lf 139104933028083) (lf 14630469660))) (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 12685090997) (lf 66526426767385) (lf 3162411)) (node (node (lf 47830433718279) (lf 15435956326) (lf 47830433718279) (lf 47830433718279)) (lf 33539064504349) (lf 1876195) (lf 3490139)) (node (lf 30239724199943) (lf 8486466157489704943750) (lf 110016824881924623227781164) (lf 3539327)) (node (lf 11879686315) (lf 14027448525) (lf 13872528070710125199416) (lf 1597475))) (node (node (node (lf 352267) (lf 917571) (lf 352267) (lf 352267)) (lf 828762948696850582) (lf 12765561280206010400794) (lf 3424567)) (node (lf 10330573028832560971784) (lf 175925887434800) (lf 15503777959) (lf 3309929)) (node (lf 1384489) (lf 50033081294923) (lf 62129454063665) (lf 15704342544)) (node (lf 3288719401) (lf 120410819158163) (lf 14020102025498287898684) (lf 917539))) (node (node (node (lf 3154255879) (lf 136353267253326) (lf 3154255879) (lf 3154255879)) (lf 8120639529) (lf 68725718491165) (lf 3522881)) (node (lf 981886983751221386) (lf 11953940565911115726914) (lf 1117020816129425608) (lf 3457393)) (node (lf 15637749897) (lf 8634004080183119200394) (lf 134156727894226) (lf 1875992)) (node (lf 63225878454323) (lf 14832836821) (lf 1056881) (lf 15369355310)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 3825639475) (lf 118761685926086) (lf 3391773)) (node (node (lf 14161240211) (lf 15436914790) (lf 14161240211) (lf 14161240211)) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 1482915) (lf 127007486189767) (lf 1062978719843958954) (lf 3219847)) (node (lf 8633859947400709554314) (lf 6375989319) (lf 139104664576181) (lf 15704342556))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 1499191) (lf 16711885015) (lf 3359023)) (node (node (lf 12282159251) (lf 15704391786) (lf 12282159251) (lf 12282159251)) (lf 4094074909) (lf 1892455) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 5973352521) (lf 1135037413930598604) (lf 1335312)) (node (lf 15906250925) (lf 50033618231379) (lf 136905641107641) (lf 13825761358))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 101167352037526) (lf 121510733373595) (lf 3359035)) (node (lf 32437539397643) (lf 175930450837552) (lf 62129454243913) (lf 3441003)) (node (lf 3825606697) (lf 58829174300683) (lf 13577380161131920359472) (lf 16912449552)) (node (lf 3288702993) (lf 133605361344659) (lf 139104597410012) (lf 16643981347))) (node (node (node (lf 5301985287) (lf 15369683030) (lf 5301985287) (lf 5301985287)) (lf 101717040857256) (lf 139103053766869) (lf 3227973)) (node (lf 10478164998020038557708) (lf 1679561) (lf 1925227) (lf 3391859)) (node (lf 58827026571307) (lf 5436448843) (lf 2007157) (lf 16241279000)) (node (lf 63225610002451) (lf 1761367) (lf 3260675) (lf 133052584837166)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 4094107701) (lf 118211594469526) (lf 3260709)) (node (node (lf 46732801122323) (lf 1876080) (lf 46732801122323) (lf 46732801122323)) (lf 103366643761306) (lf 8634112179769926238370) (lf 3424599)) (node (lf 1482925) (lf 127007083520135) (lf 62129722712109) (lf 3441021)) (node (lf 3288703019) (lf 14027448519) (lf 9150688575524852891828) (lf 16912449564))) (node (node (node (lf 13745036271623) (lf 827459) (lf 13745036271623) (lf 13745036271623)) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3522863)) (node (node (lf 14429642887) (lf 16241279088) (lf 14429642887) (lf 14429642887)) (lf 8389107741) (lf 1612345848116297766) (lf 3359079)) (node (lf 100616656707719) (lf 14564270279) (lf 1925327) (lf 548880)) (node (lf 26941189349415) (lf 50033618214931) (lf 136905573990584) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 117661569302606) (lf 13624500363) (lf 13624500363)) (lf 31339772813337) (lf 120960977617050) (lf 3506491)) (node (lf 50031738707979) (lf 614467) (lf 66528037642313) (lf 3178861)) (node (lf 12416524455) (lf 120410416455883) (lf 63228563054643) (lf 11677319192)) (node (lf 7583703057) (lf 8929206034056095482002) (lf 1139544861982818492) (lf 100067235512366))) (node (node (node (lf 5435957261) (lf 133055269191766) (lf 5435957261) (lf 5435957261)) (lf 1531963) (lf 1135028616763703500) (lf 3211591)) (node (lf 319523) (lf 1876173) (lf 1630362445917470794) (lf 3539315)) (node (lf 58827026554891) (lf 7315529805) (lf 68727329415253) (lf 1335324)) (node (lf 92487031319405306755432466) (lf 52232641470535) (lf 3350935) (lf 12214362166))))) (node (node (node (node (node (lf 548871) (lf 12214640694) (lf 548871) (lf 548871)) (lf 102816619585683) (lf 12617969311018801217558) (lf 3383707)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 1414163272303001642) (lf 14832836817) (lf 3342667)) (node (lf 1400995) (lf 56630151028807) (lf 15906726091) (lf 3375481)) (node (lf 102816082665643) (lf 14832771277) (lf 112434528969722038816768052) (lf 1597468))) (node (node (node (lf 319495) (lf 128655343566906) (lf 319495) (lf 319495)) (lf 12416622771) (lf 48934106505241) (lf 3309863)) (node (node (lf 30238247673875) (lf 16912449637) (lf 30238247673875) (lf 30238247673875)) (lf 4094124077) (lf 860261) (lf 3391835)) (node (lf 30239724216359) (lf 7896134315035445444742) (lf 62129722466349) (lf 3441023)) (node (lf 7315365933) (lf 62127843434513) (lf 66528306077753) (lf 12482723875))) (node (node (node (lf 13423149193) (lf 15436636262) (lf 13423149193) (lf 13423149193)) (lf 101717107957911) (lf 12765570287955625001034) (lf 3391797)) (node (node (lf 48929945346057) (lf 138555109113976) (lf 48929945346057) (lf 48929945346057)) (lf 138551150198956) (lf 15638257863) (lf 3539303)) (node (lf 6715398561535624495238) (lf 15638143177) (lf 128658297176238) (lf 827408)) (node (lf 96768768688294) (lf 133605092925651) (lf 14020102025498824900700) (lf 15436374118))) (node (node (node (lf 13691363466) (lf 128656685744206) (lf 13691363466) (lf 13691363466)) (lf 3825639449) (lf 51133398229021) (lf 3440961)) (node (lf 14698373275) (lf 1728707) (lf 136904835915977) (lf 3375473)) (node (lf 15637815465) (lf 120410416439435) (lf 134706483716307) (lf 14362001432)) (node (lf 32439284441139) (lf 14564368595) (lf 1056893) (lf 117659421818926)))) (node (node (node (node (lf 1138823) (lf 12214730806) (lf 1138823) (lf 1138823)) (lf 6863008549520194945170) (lf 119311441748119) (lf 3424537)) (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (lf 103916399648939) (lf 14765719760) (lf 3457359)) (node (lf 10773348927599370633250) (lf 56630687883271) (lf 15772442795) (lf 3473785)) (node (lf 129205167055019) (lf 1695823) (lf 136905641320661) (lf 827420))) (node (node (node (lf 10134560903) (lf 138550948364346) (lf 10134560903) (lf 10134560903)) (lf 16443187381) (lf 14564384981) (lf 3244331)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860085) (lf 1908965) (lf 3539291)) (node (lf 56628540203047) (lf 1646665) (lf 139104127639757) (lf 196624)) (node (lf 12684992683) (lf 14027448521) (lf 13872528070710125068344) (lf 1335363))) (node (node (node (lf 614411) (lf 1597552) (lf 614411) (lf 614411)) (lf 101167352135846) (lf 12765570287405265141786) (lf 3473719)) (node (lf 1269787) (lf 1441222253529727024) (lf 1044962122311188646) (lf 3342697)) (node (lf 3288670247) (lf 58829979623499) (lf 13577380161132188991568) (lf 917520)) (node (lf 3288719377) (lf 133605361377491) (lf 139104664527069) (lf 1335408))) (node (node (node (lf 5301739527) (lf 138552290541646) (lf 5301739527) (lf 5301739527)) (lf 8120639513) (lf 14832853205) (lf 3547567)) (node (lf 10478020865789331144716) (lf 1646787) (lf 1117020816129425576) (lf 3482023)) (node (lf 8560118009301034123400) (lf 8634058123378647646346) (lf 134156727894194) (lf 15435874328)) (node (lf 63225475784723) (lf 16443449557) (lf 3162371) (lf 126455514972206)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 4094074931) (lf 118761685926038) (lf 3178789)) (node (node (lf 14161436819) (lf 15704342629) (lf 14161436819) (lf 14161436819)) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3391829)) (node (lf 1417385) (lf 113812943986823) (lf 1941613) (lf 3375485)) (node (lf 8633913990596238000266) (lf 12322848423588720623686) (lf 139104933028053) (lf 917532))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 31339772796967) (lf 136903762043081) (lf 3408175)) (node (node (lf 14429642899) (lf 133056611369066) (lf 14429642899) (lf 14429642899)) (lf 8389107765) (lf 57731273482279) (lf 3162467)) (node (lf 88859811120682653817520134) (lf 7047094345) (lf 1135037413930598572) (lf 11677319184)) (node (lf 15906349229) (lf 63228026200147) (lf 136904835801273) (lf 14362001443))) (node (node (node (lf 13624254603) (lf 16644595832) (lf 13624254603) (lf 13624254603)) (lf 100617260679318) (lf 120410684874907) (lf 3391803)) (node (lf 50029725442059) (lf 1441222253529727024) (lf 62129454243881) (lf 3457387)) (node (lf 7046832169) (lf 58829979607051) (lf 1990771) (lf 229400)) (node (lf 7583703085) (lf 8043744303020015894674) (lf 139104597409980) (lf 16644333688))) (node (node (node (lf 1215997189231296518) (lf 126458199326806) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 136351858475188) (lf 139103053766861) (lf 3293509)) (node (lf 1269911) (lf 1745097) (lf 59930565173291) (lf 3424627)) (node (lf 58827831877675) (lf 6241755211) (lf 68727597867123) (lf 16643981336)) (node (lf 63225878437907) (lf 52232775721043) (lf 3285391) (lf 136351119769646)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 7852204085) (lf 1777753) (lf 3309861)) (node (node (lf 29139004497941) (lf 16241279077) (lf 29139004497941) (lf 29139004497941)) (lf 846779546229620890) (lf 8929260084949279064226) (lf 3473751)) (node (lf 1876141) (lf 127008023109831) (lf 68726792478765) (lf 3539325)) (node (lf 4094009387) (lf 114363102478534) (lf 9298262528114529304756) (lf 11677319203))) (node (node (node (lf 22541666230281) (lf 1876035) (lf 22541666230281) (lf 22541666230281)) (lf 1396146674501828630) (lf 1794139) (lf 3162419)) (node (node (lf 14429905047) (lf 16643981424) (lf 14429905047) (lf 14429905047)) (lf 139100906021045) (lf 1612345848116068390) (lf 3408231)) (node (lf 127005875314855) (lf 15638012103) (lf 1925295) (lf 1597456)) (node (lf 3154468903) (lf 63227757748243) (lf 136904768684216) (lf 1876003))) (node (node (node (lf 15944059559947) (lf 119860592590926) (lf 15944059559947) (lf 15944059559947)) (lf 3825655849) (lf 120960977551514) (lf 3522875)) (node (lf 12550627475) (lf 680003) (lf 66528037642281) (lf 3244397)) (node (lf 11342766217) (lf 113813212455051) (lf 1666395641519816786) (lf 12214255640)) (node (lf 11879694508) (lf 7852433491) (lf 1056863) (lf 102266258800686))) (node (node (node (lf 44531361882121) (lf 136353804124246) (lf 44531361882121) (lf 44531361882121)) (lf 33539064487979) (lf 6376087639) (lf 3342663)) (node (lf 352291) (lf 1876181) (lf 1630362445917470762) (lf 3277173)) (node (lf 58827831861259) (lf 7315628109) (lf 68727329415221) (lf 11677319196)) (node (lf 102816619602099) (lf 52232641470487) (lf 3416479) (lf 13087719478))))) (node (node (node (node (node (lf 548875) (lf 15369420854) (lf 548875) (lf 548875)) (lf 133603213631667) (lf 12617996333166656798742) (lf 3162383)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 1414163272303001626) (lf 1810649) (lf 3359055)) (node (lf 1466531) (lf 56630687899719) (lf 15906726059) (lf 3408249)) (node (lf 102815948431499) (lf 15906513101) (lf 112434676543674628493180980) (lf 13825064988))) (node (node (node (lf 581639) (lf 12483166266) (lf 581639) (lf 581639)) (lf 12685058227) (lf 66526426882073) (lf 3424553)) (node (node (lf 47830433718291) (lf 16913309820) (lf 47830433718291) (lf 47830433718291)) (lf 4094124061) (lf 893029) (lf 3440987)) (node (lf 56628003282983) (lf 8486430125394151096454) (lf 110016382146554406048989228) (lf 3473791)) (node (lf 7315234829) (lf 62127843418129) (lf 66527500640313) (lf 12483584058))) (node (node (node (lf 1138699) (lf 15704342595) (lf 1138699) (lf 1138699)) (lf 101717107859607) (lf 12765570287955625000986) (lf 3359031)) (node (lf 10330573028832560988180) (lf 138551150149804) (lf 15504007367) (lf 3178857)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 62129722695761) (lf 1875984)) (node (lf 1450033) (lf 118211795902611) (lf 14020102025498824900668) (lf 15704342563))) (node (node (node (lf 3154255883) (lf 13825343566) (lf 3154255883) (lf 3154255883)) (lf 8120639541) (lf 68725718605853) (lf 3473729)) (node (lf 120409073868947) (lf 1859779) (lf 136904835915945) (lf 3408241)) (node (lf 12416524425) (lf 129207314768011) (lf 134706483585203) (lf 14630469656)) (node (lf 63225610018867) (lf 14832804051) (lf 8658034801) (lf 119858445107246)))) (node (node (node (node (lf 1204359) (lf 133053121708086) (lf 1204359) (lf 1204359)) (lf 8929043885775664726162) (lf 119311441649815) (lf 3490073)) (node (node (lf 14161207443) (lf 138553095848026) (lf 14161207443) (lf 14161207443)) (lf 103916399648923) (lf 1859683) (lf 3490127)) (node (lf 1384611) (lf 98530627489893313900199942) (lf 15772246187) (lf 3539321)) (node (lf 129205167022219) (lf 5302214727) (lf 136905641320629) (lf 1875996))) (node (node (node (lf 11208302727) (lf 13825065027) (lf 11208302727) (lf 11208302727)) (lf 12685058197) (lf 136903762043093) (lf 3309867)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 33539064438813) (lf 1941733) (lf 3244383)) (node (lf 56628540137479) (lf 5973286983) (lf 139104127639725) (lf 229392)) (node (lf 15906218155) (lf 114912791199944) (lf 13872528070709319761976) (lf 1597603))) (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 101167352135830) (lf 121510733439179) (lf 3506487)) (node (lf 32437539397651) (lf 175930450870328) (lf 1908841) (lf 3359083)) (node (lf 3825541159) (lf 58829979639883) (lf 13577380161132188991536) (lf 16241278992)) (node (lf 7583703087) (lf 120410953375891) (lf 139104664395965) (lf 16241279011))) (node (node (node (lf 5301985297) (lf 119861129461846) (lf 5301985297) (lf 5301985297)) (lf 136901614297269) (lf 14832853197) (lf 3178821)) (node (lf 10478164998020038606868) (lf 1679555) (lf 1049465172316979368) (lf 3539313)) (node (lf 1400875) (lf 8634058124478159274122) (lf 134156727763122) (lf 15704342552)) (node (lf 32439284424723) (lf 14564368533) (lf 3187075) (lf 128654538260526)))) (node (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (lf 3557187605) (lf 972895731106496662) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 15705350250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3359063)) (node (lf 1482921) (lf 127008023060679) (lf 68727060930667) (lf 3391869)) (node (lf 8633913991695749628042) (lf 114912858300615) (lf 139104933028021) (lf 16241279004))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 31339772698647) (lf 16711885013) (lf 3440943)) (node (node (lf 118209782145171) (lf 136355146301546) (lf 118209782145171) (lf 118209782145171)) (lf 4094009373) (lf 56631493189671) (lf 3309923)) (node (lf 100617059377319) (lf 7047159881) (lf 1067481769849749676) (lf 12214255632)) (node (lf 8707709976289488486540) (lf 63227623530515) (lf 136905574121688) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 16912449603) (lf 11476885643) (lf 11476885643)) (lf 1515577) (lf 120960977617098) (lf 3440955)) (node (lf 50031738724379) (lf 1597507) (lf 66527500754985) (lf 3506539)) (node (lf 7046897705) (lf 99739700883462732043010058) (lf 64329148555347) (lf 286744)) (node (lf 3288670225) (lf 8929188018558074372242) (lf 139104597278908) (lf 16912449571))) (node (node (node (lf 1216014781417340934) (lf 128657222615126) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 136351858475176) (lf 16980353237) (lf 3342661)) (node (lf 1261718) (lf 1876169) (lf 59930564976683) (lf 3473779)) (node (lf 32438747488267) (lf 7315497035) (lf 66528306159701) (lf 16912449560)) (node (lf 92484965266054652776169490) (lf 52232775721031) (lf 3293443) (lf 138550143057966)))) (node (node (node (node (lf 873787397950750854) (lf 12483076154) (lf 873787397950750854) (lf 873787397950750854)) (lf 7852236853) (lf 66526426882133) (lf 3326245)) (node (node (lf 46731190542357) (lf 16242221170) (lf 46731190542357) (lf 46731190542357)) (lf 102816283967642) (lf 8929278099347788546210) (lf 3490135)) (node (lf 1876149) (lf 118211393151111) (lf 59930564993069) (lf 3359103)) (node (lf 7315234859) (lf 1712209) (lf 9298276040562678857908) (lf 11678277678))) (node (node (node (lf 40133852274697) (lf 1597541) (lf 40133852274697) (lf 40133852274697)) (lf 1396146674501730326) (lf 52233044189259) (lf 3195187)) (node (node (lf 118209782145159) (lf 16912449648) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021037) (lf 1612345298024710182) (lf 3424615)) (node (lf 100617059360903) (lf 14564335817) (lf 1892559) (lf 13825064976)) (node (lf 1360113478899417126) (lf 63228026183699) (lf 2072701) (lf 1335397))) (node (node (node (lf 24740957921293) (lf 13825253454) (lf 24740957921293) (lf 24740957921293)) (lf 3825655833) (lf 120410617757850) (lf 3350935)) (node (lf 14698111123) (lf 811075) (lf 108807456308923179341512744) (lf 3309933)) (node (lf 15637749927) (lf 129207314784459) (lf 1666395641519816754) (lf 12482723864)) (node (lf 11879694504) (lf 7852466261) (lf 25636634718) (lf 11677491246))) (node (node (node (lf 10035389090457605734408) (lf 138552827412566) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 33539064487963) (lf 6376087631) (lf 3162443)) (node (lf 417827) (lf 1026937276964864194) (lf 1630362445917274154) (lf 3309941)) (node (lf 90067113590792198824411146) (lf 14027432139) (lf 68727597867093) (lf 12214255644)) (node (lf 133602945179827) (lf 52232641372183) (lf 3449251) (lf 113261912113206))))) (node (node (node (node (node (lf 548883) (lf 126456051843126) (lf 548883) (lf 548883)) (lf 133602945163411) (lf 12617996332616565440534) (lf 3293455)) (node (node (lf 5570453523) (lf 14630649946) (lf 5570453523) (lf 5570453523)) (lf 1414163272302936090) (lf 1810641) (lf 3408207)) (node (lf 1859747) (lf 56630687948871) (lf 130307900334251) (lf 3424633)) (node (lf 129205167038635) (lf 15906611405) (lf 112434676557187076642734132) (lf 14362001436))) (node (node (node (lf 2617434119) (lf 133053390143546) (lf 2617434119) (lf 2617434119)) (lf 16443154611) (lf 66526426865689) (lf 3457321)) (node (node (lf 30238247673863) (lf 128658296356966) (lf 30238247673863) (lf 30238247673863)) (lf 8389107771) (lf 958565) (lf 3473755)) (node (lf 56628540153895) (lf 8486466154191170060422) (lf 110016824868412175078228012) (lf 3506559)) (node (lf 90673421238059478307651596) (lf 62127843385361) (lf 13872528070710125199448) (lf 548899))) (node (node (node (lf 221195) (lf 15705071722) (lf 221195) (lf 221195)) (lf 100617327796375) (lf 12765570287955624935450) (lf 3408183)) (node (lf 10330573028832560988168) (lf 4094107697) (lf 15504007335) (lf 3228009)) (node (lf 8486322021408760414342) (lf 1663051) (lf 62129722695729) (lf 15435874320)) (node (lf 3288719405) (lf 133605361361107) (lf 14020102025498824769596) (lf 15704809578))) (node (node (node (lf 5301739531) (lf 133054732320846) (lf 5301739531) (lf 5301739531)) (lf 3825541145) (lf 68725718556701) (lf 3506497)) (node (lf 120409073868939) (lf 630857) (lf 136904835670185) (lf 3441009)) (node (lf 15637881001) (lf 8043708269824413548682) (lf 133605898215603) (lf 827416)) (node (lf 32439150206995) (lf 16443416787) (lf 1056889) (lf 11677769774)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 8929061900174174208146) (lf 118211661586583) (lf 3375389)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 103916399583387) (lf 63229100089443) (lf 3162451)) (node (lf 1417379) (lf 118211393167559) (lf 129207851638955) (lf 3187075)) (node (lf 6862972516324592599178) (lf 6375989323) (lf 139104664576213) (lf 15435874332))) (node (node (node (lf 13355786375) (lf 13826023502) (lf 13355786375) (lf 13355786375)) (lf 16443220149) (lf 14564384969) (lf 3391789)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 68723570860061) (lf 2007269) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 139104127393965) (lf 286736)) (node (lf 12685025453) (lf 1728595) (lf 136905641238713) (lf 13825064995))) (node (node (node (lf 5033517067) (lf 16241942642) (lf 5033517067) (lf 5033517067)) (lf 828762948696850582) (lf 121510733439131) (lf 3522871)) (node (lf 50029725442067) (lf 175930450870320) (lf 66528037642343) (lf 3391851)) (node (lf 7046766631) (lf 50033081278475) (lf 13577380161132188794928) (lf 16643981328)) (node (lf 62125695688721) (lf 133605092909203) (lf 139104127525053) (lf 16241680498))) (node (node (node (lf 5301985291) (lf 14362124374) (lf 5301985291) (lf 5301985291)) (lf 136901614297257) (lf 16980353243) (lf 3195205)) (node (lf 10478164998020038606860) (lf 1745091) (lf 1117020815994978472) (lf 3359091)) (node (lf 32438747504683) (lf 1679437) (lf 133605831098546) (lf 917528)) (node (lf 63225878470707) (lf 16443482325) (lf 3195139) (lf 11677859886)))) (node (node (node (node (lf 1597579) (lf 113262180548666) (lf 1597579) (lf 1597579)) (lf 7852171315) (lf 118761685827734) (lf 3227941)) (node (node (lf 15944596496403) (lf 917605) (lf 15944596496403) (lf 15944596496403)) (lf 103366643826842) (lf 133606435250403) (lf 3408215)) (node (lf 1876137) (lf 118210990497927) (lf 62129722712141) (lf 3416479)) (node (lf 1417261) (lf 14027448523) (lf 9298276040563618513076) (lf 16643981340))) (node (node (node (lf 891803995751907463) (lf 14631329882) (lf 891803995751907463) (lf 891803995751907463)) (lf 30239992635415) (lf 16711885001) (lf 3457327)) (node (node (lf 12282159239) (lf 138554169589866) (lf 12282159239) (lf 12282159239)) (lf 8389107757) (lf 1612345848116297798) (lf 3342691)) (node (lf 96218610196615) (lf 14027399367) (lf 1925351) (lf 12482723856)) (node (lf 1433647) (lf 63228026216531) (lf 136905574121656) (lf 14630469667))) (node (node (node (lf 13624369291) (lf 16913031292) (lf 13624369291) (lf 13624369291)) (lf 3825655861) (lf 990912328639266970) (lf 3473723)) (node (lf 50031738707987) (lf 581699) (lf 57731273269289) (lf 3539307)) (node (lf 89464347826477860678582280) (lf 99740291233316286277107722) (lf 64329148555315) (lf 1335320)) (node (lf 7583703081) (lf 8929206032956583854226) (lf 139104060407996) (lf 16912769148))) (node (node (node (lf 1140957193) (lf 14362214486) (lf 1140957193) (lf 1140957193)) (lf 136351858458792) (lf 16980353229) (lf 3162439)) (node (lf 1335331) (lf 1745101) (lf 58830516477995) (lf 3506547)) (node (lf 58827831894059) (lf 6241787981) (lf 66528306159669) (lf 286748)) (node (lf 92487031301390908245950482) (lf 52232775720983) (lf 3326211) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 15369453626) (lf 1105927) (lf 1105927)) (lf 7852171285) (lf 48934106603545) (lf 3162407)) (node (node (lf 14228553877) (lf 16643981413) (lf 14228553877) (lf 14228553877)) (lf 1548349) (lf 1876069) (lf 3539287)) (node (lf 1026919682631073954) (lf 127008023044231) (lf 68727060930637) (lf 3383707)) (node (lf 4094042157) (lf 62127843434573) (lf 2039929) (lf 12214255651))) (node (node (node (lf 11275411590) (lf 1876163) (lf 11275411590) (lf 11275411590)) (lf 1396146124410372118) (lf 51133398278219) (lf 3277107)) (node (node (lf 963870385950048390) (lf 136355683172466) (lf 963870385950048390) (lf 963870385950048390)) (lf 103916332548268) (lf 15638257891) (lf 3457383)) (node (lf 127005875364007) (lf 15638077641) (lf 1892527) (lf 14362001424)) (node (lf 11879702695) (lf 102157552558725185994768402) (lf 68727329366109) (lf 1876131))) (node (node (node (lf 42333143965709) (lf 15369617486) (lf 42333143965709) (lf 42333143965709)) (lf 8120639543) (lf 1810525) (lf 3375425)) (node (lf 12550627467) (lf 1630403) (lf 108807751456828358694338600) (lf 3342701)) (node (lf 12416589993) (lf 120410282221707) (lf 1666395641519685682) (lf 1597464)) (node (lf 11879678120) (lf 7852499029) (lf 8658067577) (lf 13087653934))) (node (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 33539064422427) (lf 6376054863) (lf 3244363)) (node (lf 811043) (lf 1630279) (lf 1630361895557480490) (lf 3342709)) (node (lf 90068884478223274941366282) (lf 14832738507) (lf 68727597867061) (lf 12482723868)) (node (lf 133603213615283) (lf 12617996333166656897094) (lf 3482023) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cca462c3cb0821 0x12da463c1d9039a 0x12e2464c2d705ba 0x1d3a465c0f901fe) (w 0x231c2a848cd83b2 0x1ae638f86b8919f 0x1c7c32f48d18cbe 0x19a6300866891a7)) (q (w 0x198c46ac7090e0d 0x1c1c38486e691af 0x236e0ec82d091b3 0x169a46ec71f0c61) (w 0x1c742ee48df899e 0x1c7c38148e18c06 0x239638f871c91c7 0x1942473c6b90e05))) (q (q (w 0x1abc30d48e98e3e 0x23ae174810b0ce6 0x12f4476c5ff0d7d 0x2396472870291df) (w 0x23ce46f88f18bba 0x1912318c8d30c61 0xd8422a48e391c6 0x23de12a824c91eb)) (q (w 0x1c7447cc71f0dc5 0x23f62ee855111f7 0x149c30b87010db5 0x4ac0de45278216) (w 0x32c0b6829891ff 0x240e0e682d09203 0x1ca2482c7270bb9 0x1e4a483c5dd0c02)))) (q (q (q (w 0x4841294909854a 0x243626788ce9217 0x72487c5a50aa1 0x220a488c1050412) (w 0x18ea489c86d0636 0x42c0fb86130e1e 0x245605d80f48c77 0xb2a48bc25f0471)) (q (w 0x8ac2ce4919854e 0xcdc19e84169237 0x16b446c854c923b 0x177c28a84cf123f) (w 0x132626484169243 0x174a491c2230415 0x197a492c1ab035a 0xb34141892791d2))) (q (q (w 0x24ae2c4856c9253 0x24b641987b50039 0x1a32497c6eb0d15 0x17f4324468d8d62) (w 0x1c5438b86609263 0x1a8249ac2cf1267 0x1c5c32949378e3e 0x20dc3dc801c9273)) (q (w 0x223423d887c8f73 0x1f5c42b801c9277 0x20543d2801c927b 0x24fe39185dc8f4b) (w 0xbf2483c9070c9d 0x116a4a0c47708ea 0x21b24a1c47306b2 0x18da4a2c47d08fe))))) (q (q (q (q (w 0xafc2e946378bfe 0x46c08e84ad095e 0x25261d482fc928f 0x252e3ff847b1001) (w 0x2536438847b1101 0x723dfc7bf0039 0x11524a7c0dd01c2 0x19124a8c2e105c6)) (q (w 0x235c2d549538e3e 0x255e4a9865e92ab 0x7841424959847a 0x12b425785d092b7) (w 0x257e384869892bb 0x1a7a4b0c71f0d29 0x1e8400e49638c02 0x1bac39247a18ff6))) (q (q (w 0x18e6300863892cb 0x21ea4b3c95f0d11 0x25ae3ff896984be 0x1c524b6c47305f9) (w 0x57408f496f8e2e 0x1a56469869492e3 0x18640fc85f30c7d 0x21c43da811e8be7)) (q (w 0x25ce33682e88f6b 0x25d625684af0ba5 0x1f5e45287d7023d 0x17e608585f90c39) (w 0x25c230ec5890b71 0x16e42dd84af0b1a 0x12bc2b549718202 0x25e607180f492ef)))) (q (q (q (w 0x94a4bdc3cd0825 0x1ee24bec101020a 0x25fe07180df01b6 0x10624c0c0df01e9) (w 0x724c1c2df05c6 0x191a4c2c0df01b6 0x16242b549879272 0x262e38b86a29313)) (q (w 0x16242da498d8d2e 0x193c4b18404931f 0xc9e16f832692c7 0x220a4c8c36308a9) (w 0x1e624c9c8ab076e 0x1c724cac2a7054a 0x265e2ee82cf11a6 0xa943c749998572))) (q (q (w 0xa94413499b9042 0xae43fa499d8f2a 0xae445b499f8ef6 0x133c25d49a18f22) (w 0x1e743ef801c9347 0x260c4be801c934b 0x20bc3d8801c92fb 0x12a425785688f63)) (q (w 0x26a60808144934f 0x16da4d5c6b10e4d 0x1ba24d6c4ab095e 0x1c7c36649af8bfe) (w 0x180c32882868d9b 0xabc0bb82869363 0x9d408a82729367 0x9d60e582d084e7)))))) (q (q (q (q (q (w 0x19544dac7090de5 0x26de38f86ee8cab 0x171c4dcc9330599 0x26f636687129377) (w 0x26dc37149bf89f2 0x171c2fe87189383 0x8a414b47198e0e 0x25bc38249c38446)) (q (w 0x271e2d485c3138b 0xb344e4c9270509 0x273638785ea9397 0x273e08580090c26) (w 0x16aa0bcc17102f2 0x1c5c37845758aea 0x274e4db870293a3 0x191c2d583f70475))) (q (q (w 0x1bc430185fb0e06 0x16aa323c5db0dde 0xfec1f9823b11c6 0x191e2ed86470abe) (w 0x1bc637887170d75 0x22471c25f1169 0x1b922f5c5ed0bd6 0x15cc2af45ed92de)) (q (w 0x97412f877293ab 0x20a40bb87f293af 0x276e12f87d893b3 0x8f24eec0e308b1) (w 0x180432d49df8256 0x27862b985c68c03 0x3d24f1c0b301e9 0x2c407a49e58142)))) (q (q (q (w 0x27a609584bc93cf 0x126e08384a90935 0x17124f5c5ff0c95 0x15cc32349ed8a26) (w 0x27c626785ac93df 0x1992342c8f90d09 0x15c42e848f98bfe 0x176c15289ca93e7)) (q (w 0x1ba647c86e89397 0xa7c2ea48f985a2 0x8e24fbc57113eb 0x7bc4e549f9930e) (w 0x27f604680f493f7 0x25b24ffc25f10a5 0x280622a896d88e2 0x280e07283cd08b9))) (q (q (w 0x8ea502c3eb0b31 0x28261668a0792ae 0x282e2ad851313e5 0x1162506c44f0531) (w 0x1bac36940e581ca 0x175c11785d0941f 0x27ae4f586be9423 0x175c2e8822f0b31)) (q (w 0x28560f782849427 0x1b3a50bc5130ba1 0x15c42e946cf8e2e 0x286e1f383d49433) (w 0x287614f85130bad 0x13e437987090da1 0x180414146f38ab6 0x28861f785d6943f))))) (q (q (q (q (w 0x288e17082e308b9 0x19b4347c70f0d1d 0x289e26684b6944b 0x21aa33ec70f0cf9) (w 0x121c22d4a298ae6 0x236e2ed88da9457 0x28b63f781cb0e95 0x28b2517c4250b59)) (q (w 0x28b2518c1b7039a 0x176c4f84a2d918e 0x28d628a85c89467 0xa5a51bc9610dc5) (w 0xc407a4a39858a 0xc3c21582fc9477 0x3d251ec4190826 0xc3c20b4a3f811e))) (q (q (w 0xf2c22e4a41885e 0x291628a854e9487 0xbf2523c7090d79 0xd420c4a4988da) (w 0xfa417e4a4b8062 0x293e01a839a949b 0x105a528c40b01e9 0x103c07a4a53806a)) (q (w 0x295e06e80f494ab 0x15320efc11903bd 0x13ce0de84b909e6 0xbf252cc3970915) (w 0x106252dc42b085e 0xcdc17e4a5d863a 0x297e245841706fa 0x9da530c43705f9)))) (q (q (q (w 0x296c20b4a638226 0x16ac4e9855e94cb 0x1bbc2ad49d38ae6 0xf9417e46ef8c06) (w 0x16ec115859a94cf 0x12cc27d4a698b6a 0x18cc369854d037a 0x180c2fd85ff0dc6)) (q (w 0xa1c32886530cae 0x5dc2ed82af0a2a 0x18ce11282be8bf7 0x16aa328c46b1491) (w 0x44c0ed4653884a 0x11341cd41db83ba 0x195e1ac839a83bb 0x13e21cac3950821))) (q (q (w 0x27ac11e4a0b9416 0x15c42da49eb8976 0x13342dd4a6b899a 0x1afc2794a6d84aa) (w 0x17f42ff86e30c6a 0x1914324864b0c06 0x176c13084cf047a 0x88c13844f38256)) (q (w 0x16e40b384ec8bfb 0x73c27945ff8b6a 0x176c4df85c88c6b 0x26fe50784fc8c93) (w 0x1532537c0f308b5 0x73c2fd4a718966 0x25261d5894894e7 0x210c3ef8a73108d))))))) (q (q (q (q (q (q (w 0x215c29e85410a72 0x38c23788150f06 0x1cec22e84550196 0x18d44294a739096) (w 0x2ec21887fb0ebe 0x104442188470142 0xb7c29e85391306 0x1cec2a089a51096)) (q (w 0x6c41b847b1066 0x24b231ac011002e 0x26a253ac7b908f6 0x94c53bc24d02b2) (w 0x1d7c3ab801c94f3 0x18d617186348eaf 0x29ee42f847d1101 0x29f630187130b91))) (q (q (w 0xba400489cd0cd9 0x25c01e80390cdb 0x273606280c7013a 0x29fe29f853b0931) (w 0x2a060f181ed139d 0x2a0e2e6822f0b39 0x2a16434847d1115 0x1ec2086c10d0039)) (q (w 0x29a2543c7b908fa 0x1ff2544c5b5095e 0x1d92545c80108fa 0x15aa546c76108fa) (w 0x8141294a8f891a 0x216c23d88589523 0x14d42e84a93928a 0x92a54ac2fd07d6)))) (q (q (q (w 0x11fc42f4a9784aa 0x11fc4964a9990e2 0x81414e4a9b8f62 0x2a7e14f85d6953b) (w 0x20ba550c3eb0ba1 0x21d2551c83308fe 0x1cf2552c86308fe 0x1f8a553c73f08fe)) (q (w 0x2192554c7e108fe 0x206a555c87708fe 0x1e1a556c81908f6 0x1fc2557c86d01aa) (w 0x8f40f788ab0256 0x197c30186450476 0x18d2301c5db05a2 0x18d617082e314e6))) (q (q (w 0x1916439847b1105 0x29ce3f1847b0fc9 0x2ac63b1847b0ec9 0x1e421e844101dd) (w 0x2ace2ed854f09fa 0x2ad63ec825d0eb1 0x2ad412e812b0ed5 0x172255ac23b047e)) (q (w 0x2ade2ed851508ca 0x221a55cc4e70b69 0xb1255dc87708f6 0x126255ec5cd045e) (w 0x23405f44998952 0x2b0622e8a43157f 0x104a191c3390645 0xd7422d4ac38796))))) (q (q (q (q (w 0x15a2563c473158b 0xf1c22c8ac987de 0x27264e482ce9597 0x26143ed877b054a) (w 0x2616065879d0fbe 0x16d2566c46f0ba9 0x16e2567c4e70866 0x104a568c5b502ce)) (q (w 0xb42569c4190672 0x42a4abc23b12ae 0xdfc22c45f38be6 0x8142b74ad588ba) (w 0x177447285aa95af 0x1c8256cc57311cb 0x17742218adb9316 0xd241a7866c95bb))) (q (q (w 0x2b7e21884128693 0x116422a805706d1 0x178c15c82cc95c3 0x179c4aa82cc95c7) (w 0x2b96071829692ab 0x1582573c5e90bb9 0x1a82140c4ff0502 0xa7253ec44314fa)) (q (w 0x143e071845d0a1e 0x19b2574c51509f1 0x2982575c3b90762 0x1bac3534a61886a) (w 0x1b4e27f84430da6 0x2bb6113822f0529 0xb8417e83c106cd 0x156c35886f695df)))) (q (q (q (w 0x8142b54af18d52 0x2bd60f0856c95e7 0x1f6a483c9070475 0x17943f74af7852e) (w 0x2bee0c68a9c95f3 0x2bf62ee89ab0d39 0x1c5c57fc7210bb9 0x2c062e187158e2a)) (q (w 0x1afa33ac67505d1 0x259625b85dd12ca 0x122a581c7ef099e 0x239c2d64b05873a) (w 0x1fac3f784cf096e 0x2c2649985c8960f 0x1a72585c5010ad1 0x6344884b0d8d62))) (q (q (w 0x2c461d6848a961f 0x2c42589c4650ef5 0x2c5617b83eb07de 0xe4a58bc5391616) (w 0x18043944b19873a 0x2c762ee82891637 0x253e3ce87df129d 0x133c46f88d90a95)) (q (w 0x193a58fc7eb0fde 0xabc3bd464f8cd6 0x104401984129643 0x2c5629c8b149647) (w 0x1d62592c3070fc1 0xabc1424b27884a 0x2c8c19284109653 0x2cb613785ba9657)))))) (q (q (q (q (q (w 0x122a597c4310bfd 0x2c4c2e14b318862 0x177438e871f0e26 0x11f43fa85e10ae2) (w 0x14e43f087ef1616 0x1fa43ef82fd0a56 0x26a2585c513162e 0x2cce125824d0062)) (q (w 0xe0458584550fc9 0x1f7c58b82fd070e 0xf9c2ff4b0b8fd2 0xe1c1c2848a962f) (w 0xf0c21882fd166b 0x1c9c2f085dc966f 0x1a761ff869d0d62 0x1a72393c3af0fc6))) (q (q (w 0xe143fa848b0836 0x1f8c1d7852b070e 0x2c5a34ec5391552 0x1a7258bc2fd14c2) (w 0x2c5c3f18539164a 0x1f7c5858b370fde 0x2b9a34ec7eb0fd2 0x16b438387090e46)) (q (w 0x1cca383c7d904c2 0x1b8c2a58ae78746 0x11f42ee871d0e3e 0x1fcc26783cb0fca) (w 0x14e424587e10872 0x1fcc57c8b0b0a26 0x2c961c2838705ee 0x1fba47dc8fb0bb9)))) (q (q (q (w 0x1a763f5869d164a 0xf94592c5391621 0x1fa434e82fd07c6 0x12da34ecb0b0fbe) (w 0x2341264b0b899e 0x1a7629b869c9673 0x2cee2c681fd0ad5 0x1742338c67105d1)) (q (w 0x14e45954b3d8b12 0x2cf259fc7df0862 0x1fa42f087f51282 0x11b422a4b418fbe) (w 0x2d163f28b4386ba 0x2d1e3fa84771679 0x16ec5a4c15d09d9 0xd2426888ce9697))) (q (q (w 0x10141dc83b10042 0x1c7438f86e307fe 0xe4c39187090d32 0xc1c39286eb0d16) (w 0x1a662b885c68773 0xee420d899f0bfe 0x1f9c3cd87dd15ce 0x1c7c38985bd0fd2)) (q (w 0x2d043f585dd0e3a 0xee6589869d0fde 0x2b9e2c681fd0ad9 0x14e43f08aa90771) (w 0xbf45a28b3f0fc6 0xbf45a387e90fbe 0xee634e87e90fbe 0xba259fc48d096d))))) (q (q (q (q (w 0x9ac3ac46738ce6 0x15c42468568968f 0x1c0c35e88df096e 0x1c74391871f0e12) (w 0x167235ec4cf0bca 0x1c8e2b4856f044e 0x1fcc2f2826b160d 0x16f4391848d0fde)) (q (w 0x2ec3834b078fd2 0x11f458382ff0832 0x1fbc3f984cf0bca 0x106c3ac8b450fd6) (w 0xbf429c87e11656 0x1c1e1dc87e90fbe 0x1bac392c7250bb9 0x1f841838964960f))) (q (q (w 0x133c2f2847b0a72 0x12343f587ef0fe6 0x1fa41dc85bd0e46 0xbf45a287070fc6) (w 0x169a383c7e90fbe 0x2cac23e841b11e2 0x17442b885390fc2 0x1fa43ef869d1282)) (q (w 0xee43f984cf0bca 0x1c1c3fa87eb0fde 0x28061ae8a0092cb 0x179435ec6bd0bb9) (w 0x1f8c3f98b270fe6 0x29cc29c87e1060e 0x28043f289650fc6 0xbf43f587070fea)))) (q (q (q (w 0x1fbc1dc87e90fbe 0x12f40a784e08773 0x10c45954707896e 0x280651282e892cb) (w 0x17fa512c6b10d51 0xbdc3ef87e914c2 0x11725a2c3b90b16 0x2c6c2ee4b4d81ce)) (q (w 0x1a8646986a09637 0x1faa469c8f30fdd 0x234c3f54b4f9606 0xeb25a8cb2711a7) (w 0x2d562458b5385ee 0xee258acb150771 0xc1c35e4b578856 0x1fac29c87e10fde))) (q (q (w 0x1fcc5ab87e30836 0xc1c58146bd968a 0x1fcc581c7eb0fc6 0x2d6623a85d096af) (w 0x1f842b4848d16ad 0x1f7c29c8b2b0a72 0x1af635e8b15168a 0x2aa458ac42b1655)) (q (w 0xee435e85390fbe 0x2d5e06580f48d7b 0x1fba58dcb1b0509 0x23d25adc7eb1616) (w 0x2d625aeca7308d6 0x1af42ef87f50b1e 0x1a741dc8b450fe6 0x1a2e583868a8773)))))))) (q (q (q (q (q (q (q (w 0x1af62ee8adb0889 0x25042e84adb81aa 0x2d161838392960f 0xee25afc31b0821) (w 0xf9458843b98a6e 0x14e417b83e316c3 0x11f45814b638772 0x2c0e29c87e10fca)) (q (w 0x1aa635489ab0bb9 0x1f9423e80cb0d79 0x2b6c3ed49ab8fc2 0x11f43bd89ab053a) (w 0x117c1d787e10fca 0x2d8c17e846d0a72 0x158c58387f50bc2 0x1fbc3f487df0d3a))) (q (q (w 0x26ae1dc85670a16 0x24325b2c0b9082d 0x177438e871f0dc6 0x17845b3c48b073a) (w 0x9343ec4b6988fa 0x1c0c2d6825504c2 0x1d642ee871d0e3e 0x2c0c5b4841b0816)) (q (w 0x14e43f087e508fa 0x1fd42f08567091a 0x1a741dc8563160e 0x1f7c3f587ef099e) (w 0xffa4d5c9ab0fd2 0x1afc375869b164e 0x1f8c554830716b6 0x1fac1d789ab0796)))) (q (q (q (w 0xee424685390fc2 0x2aa439387ee8d7f 0x106c3f183070a72 0x1afc3f985ff165e) (w 0x1fa42b18b070fea 0x1fac1dc869d0fbe 0x51235fc5390fc2 0x516126825302b2)) (q (w 0x234393c09101e9 0xee43ef8b6307a6 0x2c0e13589549357 0x267c10289db0599) (w 0x1a8c22280d50fb6 0x1c8438f87170cbe 0x1dec22f85dd0e3a 0x2cbc3f986a388ee))) (q (q (w 0xf0c17e83af0aca 0x1c863f287e90fbe 0x1c4c5b1c99f0b8d 0x2da63fa871d0e3e) (w 0x105c12980350289 0x117c5b485dc828b 0x1f7c1e182fd08ee 0x1c842b585710fd2)) (q (w 0x1f843f2847d1356 0x1c8635f83b90a72 0x16b25b3c47d16cd 0x1c7438f870304d6) (w 0x2d9c20d87590bba 0x159459787f3099e 0x1f9423e87ef0fd6 0xd41294b698fd2))))) (q (q (q (q (w 0x2db612e82d096d7 0x2dbe3ec88c70eb2 0x1c7c32f879d028a 0x2ec5b741458e3a) (w 0x1c7438f865f028a 0x1f9423e87ef0bba 0x1fca0a2c5390fc2 0x106c218871d91a6)) (q (w 0x2da42b58571028a 0x1f9423e89ab0e42 0x1afc29c87e10772 0xa4458e87da828b) (w 0x1c7e065816d03c2 0x1c8612680310495 0x38c4cf82870fb5 0x1fcc33585890cb6))) (q (q (w 0x32c2ee8b510e52 0xffa32dc16d0ae2 0x196c2b5466b95fa 0x11b4288845b0e3e) (w 0x1f8c55482fd06ba 0x1fa40a283cb078e 0x14e41dc869d0fbe 0x17943f941458d7e)) (q (w 0x1a743f781451682 0x196e1ce890c828b 0x126224dc2e50935 0x4141074499820e) (w 0x50e0808142841f 0x16621e9c2e307a5 0x12bc2cd4599895e 0x1276083849c8b37)))) (q (q (q (w 0xc82194c2df0651 0x414106432185be 0xf5e17183d6841b 0x64a0c7c103031d) (w 0x40c0c841938206 0xd9e17083668323 0xf621eac2e307a9 0x4040a343d985c6)) (q (w 0xc9616f8324828f 0x82a2cbc4af0b2d 0x12bc48d420b820a 0x1676257859c8d3b) (w 0xdaa0cac1030329 0x12b429a436b85c2 0xda617083688a6b 0x13aa1b6c2e106d9))) (q (q (w 0x12ac27444eb8956 0x13b625584ec89d3 0x14c2277c4ab09dd 0x12b42994531895a) (w 0x1afe08289228a67 0x281238fc2e31435 0x41c53f479d895e 0xc8e16f832291a7)) (q (w 0x5fa486c3ef1505 0x179446f417f81f6 0x137625184dc91bf 0xd5a2c2c4a70b09) (w 0xb641aa435785b2 0x60607d818086ab 0x138226fc4a309bd 0x129c2c344e18946)))))) (q (q (q (q (q (w 0x160e25385828b0f 0x7da0fcc0fd03f1 0x3f40fa41f781fa 0x4be07c812e83eb) (w 0x1492294c4a50a51 0xb6c1df4525894a 0x5f607d817c877f 0x4c2099c0f90265)) (q (w 0xb5c186413181f2 0x124e07f8492861b 0x1252248c0ff0921 0x3f431d449581fe) (w 0x246e4c18a3c8c77 0xd220bcc0fb02f1 0xb6c575434985b2 0x26662f189989247))) (q (q (w 0x222fac5f50011 0x17bc00445f78bee 0x262f880088bdf 0x42a2f8c6130215) (w 0x185c08546138c2a 0x185e30c810a8c2b 0x55a085c61b0215 0x18940ab46198c4e)) (q (w 0x69e31781a682af 0xba2110c6430441 0x1a4c1f042e98cde 0x1206356848087c3) (w 0x18422eec7290bb9 0x1c5c0d346118e2e 0x88638b8220834f 0x182a1f0c71707c1)))) (q (q (q (w 0x1c240ab460b8e12 0x1826375860882af 0x183230cc6eb0c31 0x1c3c359460d8d62) (w 0x189638786768c37 0x187a302c70f0c09 0x1c3c314461f8e1e 0x18a6388863c8c4f)) (q (w 0x184a2f7c7110bdd 0x1c4417446138e22 0x18be38086c685d3 0x19c230ac7010c29) (w 0x1b84004463d8e02 0x185e37086168013 0x1a02303c6af0c0d 0x1abc2fa46438d5e))) (q (q (w 0x19be35786728beb 0x722fbc65d0bed 0x44400e41018202 0x41e083801c8223) (w 0x7207bc0f70039 0x41400e41038206 0x43e087801c820b 0x7232ec7ab0039)) (q (w 0x1f0c00e46718f7a 0x19de3e7801c8ce7 0x72340c7cb0039 0x1f4c00e46938ef2) (w 0x1abe3e3801c8d5b 0x47a00ec7310039 0x5408f400f801e 0x6600c811e802b))))) (q (q (q (q (w 0x124a08fc7ad023d 0xb74248449385ba 0x125616e84948923 0x1242249c4a10925) (w 0x128424a44918942 0x1ac641f87be892b 0x1272359c2e50931 0x12a4469449d8952)) (q (w 0x1b86257890c8d8f 0x3da083c2e5020d 0xb5432e40f78f52 0x197641e867085ab) (w 0x19ca08fc83f023d 0x213c33b46719086 0x19de42586808ce7 0x1ab2340c7830d25))) (q (q (w 0x211c357469390a6 0x7639d801c8d5b 0x19ba357c5e31231 0x122a375c421083a) (w 0x93c3ec470186fe 0x51629b8144849f 0x1fbc28a8b27163d 0x1c262ef839d0fda)) (q (w 0x1f8a387c34d1689 0xe6459547098e12 0x1fd43f987090822 0x163c2c583ef0916) (w 0x12642b4857107d6 0x1fd2384c1450fbe 0x152c2898515160e 0x1fb43f487df099e)))) (q (q (q (w 0x2c5c3f98711828a 0xf9c39289af0fde 0x1fac3ef87e905fa 0x2be458b87f28e2f) (w 0x29cc245839d0e2e 0x1c241f283c307c6 0x1c263ef87e905fa 0x2ca238bc98b0d0d)) (q (w 0xfac52c472981aa 0x11ac2b4845515c2 0x1fa417e8709078e 0x1c260a287df0932) (w 0x1cc600a800f0209 0x1c461ce87110fdd 0x2bfc49c87290ef5 0x1f7c24c85688e77))) (q (q (w 0x1a8c2454779828a 0x1a8e39289af0e22 0xc74516898501e9 0x122c1bf839b081e) (w 0x1a8c23e87e10752 0x1fd2351c1e1075e 0x1dec57182cd13ea 0x1c462ee866913b6)) (q (w 0x9ac3d4c2a50599 0x1c4410287db0ef6 0x1fd2388c5dd0cd2 0x2c1c13587ef1242) (w 0x1f841cd8381145a 0x12143ac871108fa 0x1a8c20d84090912 0x1fa42b5809307a6))))))) (q (q (q (q (q (q (w 0x5143f687df0932 0x1fac3f2870905ee 0x2b72351c7f30ef2 0x1fa42ff4711869a) (w 0x2ac53c87d88f57 0x24c4828b0d0802 0xf4c3ac800d011a 0x106c21887e314e6)) (q (w 0x1a8c3bc83af0f56 0x1fd2351c70905ee 0x2cdc58387798bc6 0x1fa43ef809307a6) (w 0x15ac57c87f305ee 0x5143ef84990ad2 0x15aa351c7090d46 0x1f823d5c3d30126))) (q (q (w 0x122c1d487ef16ce 0xbdc3f4872308ee 0xcc447547ad8fe6 0x1f7c24c87ac8663) (w 0x1eb60a287090fd6 0xb423dec3a90a85 0x19a43ac88c704d6 0x1fac3f788df0e1a)) (q (w 0x1efe3f985710836 0x1eb63f286a30f5a 0x2ad23e1c9c511bd 0x238453984130142) (w 0x1ca43ed82050fb2 0x1c6c389864f0c02 0x7842c487f50fca 0x1eb43ef84990ade)))) (q (q (q (w 0x171a3e3c1450d46 0x117c3bd87c70572 0x1eb42c487f50ae2 0x1a2c38747c78d46) (w 0x1f84595847d0fc6 0x1f1c245839d0752 0x1f7c3f687e50fd6 0x13e2345c1450e12)) (q (w 0x248c08583530a36 0x4b425a83050cde 0x10141d8814d04b2 0x2ac2008907047e) (w 0x2c3432782050fb2 0x24142ee87db0d9e 0x29cc3ac873b15fe 0x1a2c20d84310fc6))) (q (q (w 0x1f743f3856f03c2 0x1fac3ef84990f36 0x1fb43f2870906de 0x1eb42c487f5028a) (w 0x2c842e342598d46 0x1540c8430588be 0x167414b82950232 0x29e21d8c9410dc2)) (q (w 0xb1225ac00d011a 0x6ac0c8468b8356 0x1eb614e873b852e 0x197a3e3c0130122) (w 0x1fa41d847cb91c2 0xbfc1cd43b18fbe 0x11f427b87e116b6 0x1ae447082870892))))) (q (q (q (q (w 0x1c6c3898601126e 0x1f6c18280d5055e 0xe0c3bd87f50762 0x1f7c22f837f1282) (w 0x1fb43f282f70fd2 0x15941d78571028a 0x1ef424543058fe6 0x9640a283050763)) (q (w 0xb3a182c7090d46 0x171c38d8a2d0cd2 0x1ef622f87f5133e 0x153a3e7c8fb0a9d) (w 0x1ef41d847d38dd2 0x51438483050b12 0x1a8a182c6a30ae2 0x1f623dec3050f7e))) (q (q (w 0x2c3420080ab096a 0x29cc1e98759120a 0x106c3de84310fc6 0x9641d78565060a) (w 0x966351870905ee 0x1de2182c5e70fe5 0x1a8c12c83050b12 0xa7c581875884b3)) (q (w 0x1fa43f987230bae 0xa12182c5690ae2 0x24e407187db054e 0x2cc43fa8aa915fe) (w 0x122c20d83050b12 0x7841ac838106fa 0x15a42b784550196 0xbdc3ef849915aa)))) (q (q (q (w 0xd7c22d430588da 0x1de621c848a8d47 0x19aa1d8c46d0761 0x19ae1d487e1060e) (w 0xbfc18386570fc1 0x195e3358afd07fe 0x78405582530fb1 0x23a44b082850806)) (q (w 0xa9452782cf0cbe 0xbfc193877b0fb6 0x32c07180f3145a 0xea41ac845b0736) (w 0x106c3ac86571552 0xebc1e587e30762 0x11b40a287eb060a 0x1fba12cc70904b2))) (q (q (w 0x8ea12cc2590bd2 0xf9456443058c9e 0x15ac1f3856e8763 0x19ae4c6844a8caf) (w 0x1fba384c53d0fc1 0x1c9450787bd95d2 0x1fd4384834d0f7f 0x20f63f687e5091a)) (q (w 0x11f45398b5f0fc1 0xec43f2883d107f 0xfa4235847507ca 0x234e06b817c907b) (w 0x144c5ac87bd0fe9 0x12343928a0f09f2 0xe2c5aa47bd869a 0x2b843f287bd07d6)))))) (q (q (q (q (q (w 0xbf441e87ed0716 0x51412c87df0fd2 0x1efe3df87ec8f7b 0x1b8c486c1d90a9d) (w 0x9643de87089233 0x20f41f58b548f7b 0xbf412c87bd0ad2 0x14f40a287df0fd2)) (q (w 0x234c2f547bd84b2 0xdec33789730c5a 0x1241848301033a 0x13e427f84430896) (w 0x24bc5078a250726 0x1f743f38725120a 0x2c42469c34d0f36 0xbf441e87bd07c6))) (q (q (w 0x51412c87df0fd2 0x17540d985348f7b 0x1ef24c6cb59130b 0x1dea3dec2590a7a) (w 0xc2402385f5019e 0x124c1c9844b0d6a 0x2414469892f144a 0xd343cd87dd0e4a)) (q (w 0xf0c57087e491a7 0x1f7c3f08aa908fa 0x51441e87bd0a7a 0x1f7c3f482fd04b2) (w 0x20f6463854e8f7b 0xadc2fc49ab873a 0x2dc0588106856f 0x23ee47d854a938b)))) (q (q (q (w 0xf4a4edc9af0a9d 0x17dc35b49f5811a 0x1f4c1674a058926 0x231c15c83a30fa7) (w 0x1fb43f785150e66 0x17b42e24a1b828a 0x286e50d877a947b 0xb3a53fc7cb05a1)) (q (w 0x286c3844a838cbe 0x235c2d64a1b84b2 0x3c4d24ab585a2 0x15b2564c0150032) (w 0x11843bd4add875e 0xc0449188d30886 0x1a341c9802500ce 0x2bfc482834d1316))) (q (q (w 0xe741d487330fc2 0xdbc3cd87e70916 0x154c21c84770fda 0x51417b82590962) (w 0x286c3fa87e30f7a 0x14f41d187e0828b 0xb3c33289af0a9e 0xa7c3f78733118e)) (q (w 0x162459e85d50a26 0x1fd423b8259028a 0x105a0a2c7bd1436 0x231c4cb48d38176) (w 0x340744923853e 0x248e49187ee95d7 0x1fbc57cc8c714fd 0x2c7e3ac87f304d6))))) (q (q (q (q (w 0x2c7c59e83851661 0x286c3fa8477028a 0x5cc47541458f7a 0x2a3e0f08a8e9437) (w 0x932590c6a9088d 0x23da594c2070162 0x14543e748f783c2 0x2cde51689968f9f)) (q (w 0x13e27d804f06a9 0x2d061358ae30ef5 0x11625a2c99f166d 0x1cec54e4b51875e) (w 0xdf422a473b840a 0x162449185d496ab 0x1f942368b1f168a 0x1c220a2c7bd028a))) (q (q (w 0x2aa2384c7e508fa 0xc7c20c49238a7a 0x3744d280b916b7 0xf2c56a845506be) (w 0x514384846d1246 0x1fbc2f482590f7a 0x1c261de8348828b 0x1c6c3348b470599)) (q (w 0x1fc42b9899f0b8e 0x117c23a87f5028a 0x1f7c3f482fd0fe6 0x248e38a85c68f7b) (w 0x17fa41fc83f0fc9 0x1fa417e83ef07d2 0x29f25a3c7bd0fbe 0x1f8453ec515069a)))) (q (q (q (w 0x267c29b853d0fda 0x1f8c261841096cf 0x1fd41db8b6696d3 0x117c5a385b516d2) (w 0xfbc1f2847507d2 0x1fa417e846b0fca 0x1ef40a287f10fbe 0x20fc5974b478fde)) (q (w 0x11ac1f48b4714e6 0x1fa417e83ef07ca 0x1b023dec7bd0fbe 0xc1c25b8443144a) (w 0x1f2c166483f869a 0x1c6c33482d2968f 0x2da61f385d496cf 0x119415c89350b8d))) (q (q (w 0x1fd25b7c8c70ae6 0x2dbc59b8513153e 0x1fbc3de877b1356 0x5143f888e10dc6) (w 0x2a7e3f987bd0916 0x1b8c1678a1d1355 0x287646388e10cbe 0x119415c87190b55)) (q (w 0x27c43f547198ae6 0x14d4331853711aa 0x174414f81b305a6 0x231c38c87f50baa) (w 0x2dbe3f7877b04d6 0x1d625b8c29f168d 0x2a7c20d83eb16de 0x1ef43ef87e905fa))))))))) (q (q (q (q (q (q (q (q (w 0x2a7e0a287f10fe6 0x1b2a5b7c5710ab5 0x27442ad4b738bee 0x149433786dc96eb) (w 0x13e4507869a8a4b 0xd34183848f07fe 0x14dc3f546dd876e 0x2de629e87ea96ef)) (q (w 0x2d025bdc0e308b5 0x2244d24b418f96 0x116402b84131646 0x2dfe1e08b7d88aa) (w 0x122c3f78a1d1689 0x2dc45664a1d8f7a 0x1d641358b410fea 0x2a7c3f28a1d07d6))) (q (q (w 0x1fcc3ef87e905fa 0x231c13588f8943b 0x1fbc24587590cb6 0x1f9423e87e116f2) (w 0x2d065bf8aa8953f 0x19944d7865b16f1 0x1ccc3ac826b11b6 0x122c54f8b410fde)) (q (w 0x1fd450b84f88cb7 0x155c32f85730d9a 0xa944e582cd12aa 0x5143f887f304d6) (w 0x1fb43ed877b068e 0x2d743ac80cb01c6 0x29cc554845508b2 0x106c21583e307d6)))) (q (q (q (w 0x1fa417e8a1d0cb6 0x196e3f987bd0fbe 0x23aa50bc5730fe9 0x255250ec5210a3e) (w 0x2c0a54fc26b054e 0x1ef45924b038572 0x1f7c3f482fd086a 0x10d45884b258cb6)) (q (w 0x1f7c3f482fd1623 0x24641db86ee9683 0x104424785710fc6 0x14543f58b170bfe) (w 0x1fbc1ce853d0732 0x5143f88b410916 0x1fa417e84350f7a 0x1f94399865b0fbe))) (q (q (w 0x1742377cb250fda 0x26162c98919930a 0x1ef459286ef0fea 0x196c3ef87e905fa) (w 0xe5c58b84548ddf 0x1bbc2458b110a7a 0xbf432d84350f7a 0x116a32dc7df0fd2)) (q (w 0x1152377c3470196 0x16e23dec3af068e 0x2c462e382550ae2 0x154258bc2a7132d) (w 0x2d061688b258dd2 0x2d7615c8935156d 0x12d2592cb25059d 0x25bc5b144b58126))))) (q (q (q (q (w 0x8bc2cc4b6395fe 0x32c0f0829696e3 0x2dfe4da86a496f3 0x175a578caf10885) (w 0x2b225b8c5d116e2 0x17e436f4ac98fd2 0x2a861f48aa09703 0x2e0e06580d515ed)) (q (w 0x170a550caa116e1 0x2341eb4b858a2a 0xc545c3c4170822 0xc2401084049713) (w 0x16462c8856a8613 0x15742ad8087077d 0xe4c02583569717 0x2d6e05e8b5a86af))) (q (q (w 0x13e25c6c2ff082d 0x2df25c7c37b06e6 0x18bc36d4b7d8796 0x19e03385f68c5f) (w 0x10425c8c5f90d95 0x28045c54b93862a 0xa7415e81909403 0x17542b28296972b)) (q (w 0x2e6618f8416972f 0xa645cdc2250419 0xbf25cfc29d173b 0x78411d4ba1862e) (w 0x2e9632f82d09747 0x2e9e22d809107a9 0xbdc236835d1686 0x15b4065895a9753)))) (q (q (q (w 0x9a4357495b88b2 0xc1c1ff4bab83ae 0x1f1e04987c6975b 0xb2a5d7c61b0925) (w 0x15f450e826903ae 0x2ec62e485c70afe 0x2ece1798337170d 0x11e25c4c2f31711)) (q (w 0x157a5dac2f105e6 0x26bc41e4bb7875e 0xda422d483d8e4a 0xf5400980911773) (w 0x8141254bbb95c2 0x23944fb82cc977b 0x2efe2b885b693ef 0x5fe30a862b02fd))) (q (q (w 0x2d9230ac0b91731 0xd9457789a5062e 0x2bbe19d8a688c57 0x19f61ab867d12e5) (w 0x18aa5e0c317082d 0x116422d8ac7079a 0xd1c505462b8fd2 0x282e22c845b075e)) (q (w 0x94c1288223041d 0x2f1620d85b89787 0x10b6219842d05f9 0x2e625e3c055031d) (w 0xfbc5344bc9817a 0x2e9e5d384549797 0xb3a5e6c2a70599 0x9140a14bcf854e)))))) (q (q (q (q (q (w 0x105c265803102b2 0x165413685b697a3 0x14b415e85d697a7 0x165415d85d497ab) (w 0x175c147851097af 0x2f661ae8ac70a56 0xa5414c808f0419 0x2f7629b849a97b7)) (q (w 0x2f7e179833f14d1 0xe4c1798347174d 0x1f8c5d483070cb6 0x17c4313817c97c3) (w 0x6ac24d851097c7 0x253c07982bf1732 0x16541ae8ba901c6 0x14ac56385d10bae))) (q (q (w 0x1f945a2846f163e 0x1a345f08b7697cb 0x11bc245839d120a 0x18aa5f0c7e5168a) (w 0x196c5f0891d01e6 0x11bc245838b17ca 0x150a315c7e5168a 0x2e9c079894f1732)) (q (w 0xe2c17b837d08b6 0x1f945a2846f0916 0x26d42ad494f8c56 0x1fac2478b99927e) (w 0x16d42dd857117a2 0xcfc19b83af1776 0x253c32d8ae105e6 0x122c31587ed093a)))) (q (q (q (w 0xe2c3ef8b4508de 0x18ae3f28b1f0fe2 0x175c4a7c29f166d 0x11b45a28ba70702) (w 0x18ac53084350862 0x2c7c3f487df0fca 0x2cde10182528c57 0x166a5f0c26d0b71)) (q (w 0x13945964be5845e 0xbcc17b865a97cf 0x2fae0508b5697d3 0x14dc3f58307080e) (w 0x2c345128b13088a 0x1fc41db87f5120a 0xdfc5984bed8c56 0x4542cd4bef86fa))) (q (q (w 0x14dc5978bf189da 0x1f8c5348b870676 0x18ac21d87e917da 0x1f625f6cbe9163e) (w 0x9b45f9c7590156 0x2b225fac5950b72 0x14ac296865b09ce 0x78411b824e97ef)) (q (w 0x2842b885af0abe 0xd1c288424f8242 0x117c5648443124a 0x2fdc12785d115a2) (w 0x133425d83b717ea 0x2fce1378bf2849f 0x144406a83470895 0x2f540d5877b0fb6))))) (q (q (q (q (w 0x1dea5fbc52d0bae 0x117c2e684451706 0x7845f98ac917ee 0x16d42dd85710abe) (w 0x101c12783b717ea 0x2c345128a47136a 0x126c1838905127e 0x18ac1db85370fd6)) (q (w 0x93e5f68b1f0fe2 0x238437181d90aa1 0x1fbc598839d0e66 0x1f7c266833b1282) (w 0x10ec5c38bed0fd2 0x93c3f18be90c56 0x95457c424f963e 0x93c3f78b1f0b76))) (q (q (w 0x1c442aa85c2849f 0x23843df87131626 0x1454315834d0fe2 0x1fd412787ed0fde) (w 0xc1c5c387e28aab 0x2c1446747bf85fe 0x1f7c3f485551282 0x138c3f788e10dc6)) (q (w 0x2bda467cb1f099a 0x784166829f04fa 0xedc225855f0196 0x16ec12a85b50ae2) (w 0x26d451288e10cbe 0x233c3f88905127e 0x93c3f6862b069a 0x2c64598427d963e)))) (q (q (q (w 0x2e245e8894105fe 0x2414346827d0fc6 0x1f7c24e843b0fd2 0x18ac12787ed069a) (w 0x2c7c46785bb0aaa 0x1c1c317852884fb 0xccc1bc8545033a 0xe4c25b84f909fe)) (q (w 0x2bfc3468a470d9e 0x123c3df8905127e 0x15542de827d0fd6 0x93c3f6834d17d2) (w 0x10ec58f859f0fce 0x1c22127c7f10c56 0xcc191427d8766 0x15561db8bac8767))) (q (q (w 0x1f8c5bb862f95fa 0x18ac127841b0862 0x19b2384cb1f0fe2 0xc043bd80d308c2) (w 0x10041ff844b014a 0x24145868a250612 0x1c243f6834d0e22 0xdbc3f18759076e)) (q (w 0x93c20d8a610862 0x1fa43ef87f10c56 0x2c7c3cd87dd0fce 0xee419d8410849f) (w 0xee62c68be08613 0x1752230c96d1679 0xe0422a462b8366 0x11cc59e4709870e))))))) (q (q (q (q (q (q (w 0xf2c384842c8f7f 0xe0e1c182fc919f 0x15b2564c205052d 0x1efa57bc58d03fe) (w 0x1f623dfc42d119e 0x7840508243120e 0x2be61838b76919f 0x2b8a3d5c7ab0ad1)) (q (w 0x1fd43bd88e10cbe 0x51421b85b904aa 0x2d8a57ecb1f049e 0x2bf63fa8afd0ae2) (w 0x1f9258cc2051665 0x2c4e57e87f51626 0xdec33e84670ef5 0x1f9c482883d0d1a))) (q (q (w 0x10ec3fa832b0fba 0x122c57c84f1073a 0x1fbc5898b7d0fc6 0x51421b8afd08be) (w 0x20f233ecb1f049e 0xe7433e87ed0a2a 0x2bf422f87ef0916 0x93c0a284370fea)) (q (w 0xcec469467d963e 0x19f42c4883d8b6a 0x2c7c1278145086e 0x1f6c285829c91a7) (w 0x11142b580cb01aa 0x24144838a2503c2 0xebc05088d30fb2 0x95419d8309082e)))) (q (q (q (w 0x11bc3f2877b0b72 0x16242da833f0916 0x2c7c1278145086e 0x186c2f843098cfa) (w 0xad4158814b092a 0xb3416884bb096e 0x238449f865f148e 0x1f9c18487e3060e)) (q (w 0x95426685530f36 0x1dec27187eb0b72 0x51421b85890b6a 0x13c433e8b1f049e) (w 0x16d4271838b0a86 0x51421b867d0b12 0x122c22f8b1f049e 0x19f42c485b5067e))) (q (q (w 0x2c7c1278145086e 0x23d41f18ba6849f 0x19f61f188f48613 0x2e9a469c3810ba1) (w 0x164c2ff48f586b2 0x14b42e94af985e6 0x26164c282fc95fb 0x2dc2589c33f0b69)) (q (w 0x2e1a58fc2fd0a56 0x19f25b1c2f3061e 0xba433c467d87d2 0x74c0eb85f88cf3) (w 0x135409384b896ef 0x846108863a89ab 0x2df633786fd0b05 0x2ba25c1c37f1499))))) (q (q (q (q (w 0x2d4209404f809e 0x162c2b44bad879e 0x2f861e7841297a3 0x299a5f6c5710ad9) (w 0x7842b54a6786fe 0xf261e4845897e7 0x13fa5fac1ef1411 0xf8c1eb4bf782f6)) (q (w 0x2fee58686f697f3 0x1c725fec5710abd 0x14d238ec5710b12 0x2c6c3ed4bff85ee) (w 0x14d44a180cb051a 0x15ac14f81b303c2 0x93c3f085d10baa 0x10024a1c4990e3a))) (q (q (w 0xedc1ff4c01876e 0x23c647885ac9807 0x2e9a602c57312a9 0x301e530843108da) (w 0x30261e5830f0821 0x156c2b8894f0ba9 0x1fb43f589b5091e 0xedc29c853d127e)) (q (w 0x10dc21889410fc6 0x1f7c3f4824f0fc2 0x250458f4c0b968a 0x284c1c0839a963f) (w 0x2fa44a4865b1282 0x1f7c3f4824f0fc2 0x7841254c0d968a 0xedc13085610fb2)))) (q (q (q (w 0x303421787e30eb2 0x16b417f812104aa 0x123c2678b4f0972 0x1fac52389b511aa) (w 0x14e429e893f0fda 0x1f843f78c0b0fe6 0x106c3f287f1049e 0x1f6c4a78296969f)) (q (w 0x158406580d503c2 0x26d424783b7088a 0x1fb43f587e3144a 0x14f45b18905127e) (w 0x250422f87e50a72 0x2d3c245877b0fe2 0x1f7c3f48be91292 0x253e5a2824f0fc2))) (q (q (w 0x14f424c871d0f55 0x1f7c20d842f0a72 0x2d145f4824f0fc2 0x29025a7c94f028a) (w 0x1eac2b58255119e 0x2d145f485890b72 0x12645a7894f028a 0x1f8429c87df0a7a)) (q (w 0xd1c1cd48cf849e 0xc3c20883af0886 0x1eac593871c9817 0x24145128c0b0fc6) (w 0x14f424c88cf0fe6 0x2d3c245845f0a72 0x93c3f08be91292 0x2d143f287df0fd2)))))) (q (q (q (q (q (w 0x2b3224cc94f028a 0x14d408c81b30b32 0x1c762378a6116e2 0x1154467c4090735) (w 0x1c741ac8ba7129f 0x126423785390916 0x1fa45f48949168a 0x1c7612787e10fbe)) (q (w 0x106c38e853d1285 0x1264237848b0a72 0x1f845f48949168a 0x93e3f487df049e) (w 0x93a24cc5950b71 0x1b52127c7ef0bd2 0x2dd434b471d8d1a 0x2c9e30082869287))) (q (q (w 0x166a5a2c3a914c1 0x2c41074b4f87d6 0x11125bac24b04a2 0x2340804c0b81aa) (w 0x2e407a4c0d8062 0x304618e8416981f 0x6062f886270301 0x203a313c1890531)) (q (w 0x62c14e4c1384d6 0x305e0ec880a982b 0x40a60cc06d0fb1 0x1f2c3574c1b80aa) (w 0x307615c88108f97 0x287260fc2af0b91 0x1722610c4d909b6 0xa72611c4690a3e)))) (q (q (q (w 0x1ba45224c25831a 0x71c0e485f08dd3 0xa8413182cc984f 0x30ae071845c9853) (w 0x30b614c82250539 0x2a0e47082a51505 0x201400c80150f41 0x11dc60e877c985f)) (q (w 0x30be0078c2e983b 0x30c61f583e30ad1 0x1752619c3e307a5 0x21c31d4c35844a) (w 0xc261b08308986f 0x1152524c3e91491 0x27d261cc45b0122 0x19ac2aa49f587c6))) (q (q (w 0x36c3d04555876e 0x234425c466b81be 0x30be4028c2e91a3 0x2ad261dc209052d) (w 0x12ea55ac1cd099e 0x175a473c5ad11ce 0x16342b54c3d8362 0x1b43fe4c3f83fe)) (q (w 0xa5406f81909883 0xa6404782949887 0xc160508304988b 0x16d24b6c96d08b1) (w 0x2fc42ff4bcb9796 0x144c27d4bf194d2 0x3126378855a988f 0x105a625c2270419))))) (q (q (q (q (w 0x1572606c411181a 0x6e427d46f18de2 0x23b4507854d0972 0x11620dcc5db135e) (w 0x295a1f4c2fd07d2 0x9745044c4d8166 0x8941624a098bb6 0x2822628c1af189f)) (q (w 0x91c14e4c53854a 0x255e12e895698ab 0x105a62bc95905a1 0xc7452e8c5997f2) (w 0x3176045810498b7 0x117422d83e50705 0x15a4113820a8707 0x25641664c5f8ade))) (q (q (w 0x176c152825d12b3 0x104c19c832498c3 0x31961e68c638832 0x15ba633c1c50385) (w 0x89c2b74c698796 0x273a635c3cb0ad2 0x82c2b74c6d8336 0x2e7a637c3cb18d6)) (q (w 0x176c4ab4c718312 0xfa656a83e892af 0x1ba60ec86e9179d 0x25662ed89d712b1) (w 0xb3a639c25d18ad 0x7bc5044c75854a 0x27e64fc828498ef 0x31e63b180b30ead)))) (q (q (q (w 0xbf263dc2ff0979 0x83c1264c7d862a 0x2f0c4d4811502b2 0x320629c888498ff) (w 0x320e15c89351469 0x157a642c48f0ab5 0x7bc2af46558caa 0x32261ce839a990f)) (q (w 0x322e0de806902f1 0x13342b88a3d0a99 0x228251ec5bb0b72 0x19e41864c8d935a) (w 0x27442af467985ae 0x324631c81bc991f 0x1862649c1ef0471 0x14f444846198076))) (q (q (w 0x325e12e8602992b 0x6f25b6c1cd16d9 0x12844e746318c62 0xcec20b4c9985ba) (w 0x254c11c4c9b8686 0x13143594c9d8cbe 0x2b441148270993f 0x17345f24ca18b72)) (q (w 0x116c1c385109947 0x106c5c64ca586ba 0x329e64d84e8971b 0x2f3a654c41b082d) (w 0x3744fe4cab8396 0x32b62c4856893fb 0x32be05b80b11259 0x1aca5cacb95052d)))))))) (q (q (q (q (q (q (q (w 0xf9422d4cb18a7a 0x32d65a68cb387aa 0x2fe0058013017d 0x27ba65bccaf01e9) (w 0x2dc62e49ef83de 0x25b265cc2510496 0x288c179847116d2 0x78c155828296d3)) (q (w 0x176c0558c728557 0x1d0455881cb1977 0x14f43224cbd88f6 0x32f65498cbd0256) (w 0x28fe0588a3f0499 0x166c65fc52f0bad 0x16dc242843514c2 0x1334267888b0b76))) (q (q (w 0xeec6454cc1906e 0x236c2b0826704c6 0x1aec334863913a2 0x123c66084b90d86) (w 0x3c29c88851576 0x2c6414681fb1112 0x3a43a08ab10396 0x4e4322824d03c2)) (q (w 0x1ee40a080311476 0x200465c8121147e 0x21fc549894d197a 0x6dc23d8837106a) (w 0x2dc0588a748777 0x22242b9888c8d77 0x29d629c8a929477 0x221258cc1ef18a5)))) (q (q (q (w 0x164c4468a4514ea 0x2aec2a884cd0b6a 0x9541688665135e 0x1d040e5839d0776) (w 0x11ec41b89490bb6 0xdaa53ac94d1526 0x2ab44bf8a4f06fe 0x3d429c888502ee)) (q (w 0x122c5498121037a 0xfe451385b4955b 0x123c2ae85610ae2 0x14f454886451112) (w 0x11ec549808f01d2 0x3d435d825303c2 0x29d455689b70d72 0x176c168865f11ba))) (q (q (w 0x1d040e583bb04aa 0x11ec65e88010d76 0xfe623d8a931902 0x23c129853d1351) (w 0x2ac400826f01ea 0x3403289cd0142 0x20d43db887f1526 0x182c5588789036e)) (q (w 0x1d040e582d10cc6 0x106c1dd82550bb6 0x25341fc8a6106de 0x7d253ac47b106e) (w 0x123c2b0855b042e 0x3a413c8ad71112 0x20042fa864101ea 0x2841fd80ab014a))))) (q (q (q (q (w 0x20d43db887f139a 0x11ec3dc801f0f12 0x14e4359888500ca 0x29d4619853d0c8a) (w 0xfe420d8a6106de 0x2ac441b8a93129a 0x198c305865f136e 0x11ec3a081cb05a2)) (q (w 0xfe61dd82550bb6 0x191453ac53d1525 0x109455d8ab5155b 0x95455883f91116) (w 0xeee23d85db0776 0x153c2f585230be1 0xe9401c809b012e 0x176c4e680c7018a))) (q (q (w 0x17428c81a68073 0x72c0d3c2b502e2 0xd6c193839a87f3 0x253453084370a47) (w 0x3c2640ca930016 0x17e404d82b100f2 0x176c16886610c22 0xfec01c40798396)) (q (w 0x19d404e841f07c2 0x122c2b8845f00f2 0x26ac1d28c810b6a 0x20d43db887f0a9e) (w 0x2ac402281b7106e 0x19944d786630c16 0xeec29c888507f2 0x176c16886611526)))) (q (q (q (w 0x11ec3c487410396 0xfec1f989cc8073 0x16245ac87aa80f3 0x16d42448c80813b) (w 0x2744448c850ae2 0x145c28a893b00f2 0x221435980390a26 0x134c268888b0a72)) (q (w 0x21fc53a8645099e 0x11441b88350f6e 0x26dc55887890776 0xb44331860b0cbe) (w 0x1d040e585db04aa 0xe65498abb08f6 0x1e61fe83f51399 0x12dc29c848f1109))) (q (q (w 0x28bc44543e19526 0x222428a893b013a 0x14e41f088850d66 0xe9403c8a750c8a) (w 0xe42a685510a26 0x20d43db887f1576 0x1e2454983bb008a 0x235432f86b91562)) (q (w 0x19944d786630c16 0x72c2ed825505a2 0x222201cc47b0e82 0x1e449d83e1013a) (w 0x1e628985170a2a 0x1edc43f854d09d6 0x2ac43c48045106a 0x198c305865f0d72)))))) (q (q (q (q (q (w 0x9541688665135e 0x13343a081cb0bb6 0x11ec442803902ce 0x2a4c1dd85390d66) (w 0x28ba01ccabb0962 0xe4556409d8bb6 0x176c03c854c8073 0x11ec41a87b710fe)) (q (w 0x22143598abb008a 0x222c53a86450a72 0x235430589af013a 0x197c33186650d72) (w 0x2a4c1dd85db05a2 0x1d040e58ab10f12 0xc9a03cc4cd08f6 0x6d400a43e18676))) (q (q (w 0x139c2e585cd0b2a 0x16402982fd08f2 0x16e41f7839b06b6 0x2a4c4a68c810916) (w 0x17121adc00b07c2 0x25bc15c83f98a2a 0x17fc372888d0ae2 0xeac244855115f2)) (q (w 0x76c1ad839d1292 0x176c29c88851576 0x1e245498837129a 0x9ac445853d099a) (w 0x2a4c1dd81b700f2 0x11ec3a081cb1562 0x14f464040798072 0x11ec41b85bb0912)))) (q (q (q (w 0x1e401c8a930776 0x19142678aba8073 0x235404e8a930a7a 0x72c2ed82d10cc6) (w 0xe4445826b0e82 0xc9a01ccab108f6 0x235c51940798672 0x176c135842505a2)) (q (w 0xe42a08a7286b7 0x1744e740399526 0x25c076405b80b6 0x123c2ae405d819e) (w 0xfee2c48af28777 0x894288828b0415 0x14ac2e885d306fe 0x113414585108dcb))) (q (q (w 0x28324d5c5d10ba6 0xa3422d45cf8b9e 0x140c28285cf0baa 0x1eac2db86bf1356) (w 0xb8c17e842d0686 0x15ac2b480930dca 0x32322e7cc310b12 0x173c08e811704e2)) (q (w 0xaf42e945cf8b3e 0x88c25587310a5a 0x16e456885b50d7e 0x15a417180930b9e) (w 0x1d2a2e7c5890ad6 0x26ae43286e580da 0x116a506c3a30aa1 0x2e44fa8a2f88da))))) (q (q (q (q (w 0x12ac171834305fa 0x14342b48c3101ea 0x82c1718291161e 0x24c1a184ed022a) (w 0x1eaa556c56b0ad2 0xd0c17e8ca514a2 0x12ac2b482e31862 0xdc06f810c94a3)) (q (w 0xb8c3d5840b0812 0x24c08a820b1862 0x82c071856b0ad2 0x15ac2b48093022a) (w 0x13b452881691692 0x5a62558343155a 0x38c5248ac514c1 0x10dc21887ab1532))) (q (q (w 0x30c42b482e30a72 0x28be1ae8a2e94a3 0xc1c0558963047d 0x217c3b488710256) (w 0x28ba4b1c8051122 0x9644b18a6101c6 0x78421b85390a76 0x1afc528841b05c6)) (q (w 0x15ac04981690b6e 0x1eaa0b4c5690796 0x14dc61881690862 0x9662f488bc82d3) (w 0x15ac56885fd0b71 0xa620b4c1690d7f 0x287c2ee496381c6 0x18b2528c2a7143f)))) (q (q (q (w 0x19ca0bec17d0bea 0x18b644e8015001e 0x51a556c0e30539 0xa620a3c1c30a7e) (w 0x2d9c51a4ac581be 0x1a72587c2b908ca 0xa525acc56b0cae 0xa4407a4b678452)) (q (w 0x322e15e8bda9903 0x1662652c3e507a5 0xe1c29a4a219442 0x249465ec5d50ba6) (w 0x330e0d685349983 0x330417b83ef0bae 0x18ae31585d09983 0x70a5b3c22316cd))) (q (q (w 0x165a662c15f02b2 0x10c413b45979442 0x331e363856a9443 0x11e2664c45f0915) (w 0x318a665cb31131e 0x1b440b4ccd8a82 0x333629f8ccc999f 0xe4a668c0a71399)) (q (w 0x33140a34cd3869a 0x292c01a8c5899ab 0x117456a836898b3 0x303c626810299af) (w 0x31360c480e31446 0x94a66cc0bb12f9 0x4f40e14cdb827a 0xf161e282fc99bb))))))) (q (q (q (q (q (q (w 0x1cd266fc431082d 0x310439a4ce180da 0x338e10682969883 0x150a672cc5d01e9) (w 0x37c48a4ce78996 0x338e4e18ce299d3 0x33ae3a0806d10b5 0x219a676c06d0e91)) (q (w 0x15cc4594a299452 0x1d442b9874c99df 0x1caa679c06d19e3 0x16242e94cf580da) (w 0x33e6247880699ef 0x2b7267dc2bb0529 0xa2c6624add8ae2 0x33f609b81c28517))) (q (q (w 0x2d2264ecc9d0595 0x2d262db85b90686 0x166c1f582f31695 0xddc1984b4b9692) (w 0x152c0cf81510432 0x17842a685c50b86 0x33fe267854c8663 0x25042eb4d01839a)) (q (w 0x176411485b69a07 0xd342234d058b2a 0x248e2b889229a0f 0xc92624cc49096d) (w 0x23ea684cb87001a 0x13ba47dc5e10a2a 0x16ce2d981670686 0x1904099810903ed)))) (q (q (q (w 0x8c04185f50c46 0x23a40de8283050e 0x5dc165865f11ba 0x23a402382868213) (w 0xb2c084865f03ef 0x5dc0fb410982ee 0x19060bb84fa83ef 0x23aa685cb590499)) (q (w 0xb0a01ec03d0076 0x13b2160c2c10232 0x23bc39242c38a7a 0x35459048ef891e) (w 0x20a4212875c9643 0x203c212875a9a1b 0x1d5c21286929a1f 0x2dc09e80369a23))) (q (q (w 0x34560808cb89a27 0x89c2b28093041d 0x2d4e1798b529a2f 0x34665e58a690916) (w 0x346e06e80e10201 0x115a68ec97d1259 0x2caa68fc46d06be 0x1582690c4110676)) (q (w 0x348e1db8c0117f6 0x245406f80db1a39 0xcec2dd4d258176 0x62462e4d278822) (w 0x2922694c2970532 0xb9424e4d2b885e 0x1b1e17286c6893b 0x27d201cc3f10071))))) (q (q (q (q (w 0xfbc65149f58816 0x32be05d8cae9947 0x299a5c1c2e11705 0x178c5e74a6785c6) (w 0x29162f08a44979f 0x2782398c0190e61 0x178451a49e18bbe 0x300623d8c00946b)) (q (w 0x1c3a66dc0bd19b5 0xcf45d9470f88fa 0x32de48a8cb69767 0x340264cc0ff1931) (w 0x10cc6934d018bca 0x34b64a88ae09a4f 0x1c62391c9a70e45 0xbec57c47198bbe))) (q (q (w 0x2df62538b7c95f3 0x1ba2317c47d0c5d 0x288c1c146e98bd2 0x5f607d817c8707) (w 0x2d225b4c2fb16d1 0x17944794b49935a 0x2b662ef8ad891e7 0x26ea5aec5e116b9)) (q (w 0x129450e49bb8bc6 0x155623e8554943b 0x308a610c4a31841 0x17a45874c238bc2) (w 0x2eee4a88bba961f 0xfa2603c435180d 0x260c52f43e99446 0x20fe23f883e94bf)))) (q (q (q (w 0x1cc251ec5e11479 0x11ec6014731823e 0x10ce2198b629807 0x32aa239c47317b1) (w 0x4c6384bd98bc6 0x2db62f48b6c98e3 0x2c5a388c47d0e21 0x178c5284b178bc6)) (q (w 0x2c3e0ec8b0e94a3 0x2ad236ec47f0db9 0x10c46654ab58bd2 0x15c228836a9957) (w 0x195c2ce856a9997 0x34c609e8bc29a5f 0x20ac699c2b91375 0x34de24784b89a6b))) (q (q (w 0x23aa575c00b15d5 0x12ea69cc5190a2e 0x1adc24a4d3b860e 0x34fe1be83669a7b) (w 0x83a6a0c2250499 0x344d44d43811e 0xc1c4574d45841e 0xc9420b4d4790d6)) (q (w 0x352e4b78a349a93 0x15ba6a6c13f1691 0x81c1294d4f8122 0x89c6a14d518162) (w 0x230a6a1c0f5049a 0x2d826a9c8af099e 0x137a5b0c2f305ee 0x131c2b544df9722)))))) (q (q (q (q (q (w 0x32e409e81009723 0x16dc113824c9aab 0x22ac26788be9aaf 0x229c26788b49ab3) (w 0x357615f85d49ab7 0x1a4a6afc0b114ad 0x228400780150032 0x358e2a088689ac3)) (q (w 0x444968caf1305 0x21e42b9887c9acb 0x35a61a684fe9acf 0xa5a6b5c3e70825) (w 0x8145ac4d6d8112 0x35c61db855a9adf 0x229233cc4270cf1 0x35ce450889d0ae6))) (q (q (w 0x1a4c49e85730c59 0x35cc00780150032 0x35de03181b49aeb 0x90414a45318a62) (w 0x640834d798386 0x35ee254800f002a 0x4026bec1fb0e61 0xf9c2cd4d7f8032)) (q (w 0x1d341d188669b03 0x22f42b988b89b07 0xd64530848a9b0b 0x362629f86b29b0f) (w 0x2fc2687cd0f0ffd 0x133c2d44d8b87de 0x25c04d805a9b1b 0x15a204bc0ef01da)))) (q (q (q (w 0xf2c59140ed8796 0x2d361b28b4c81df 0x17b651a85ed1489 0x14426c7c9af1489) (w 0x81414a4bdd97ba 0x2ef4018824c9b23 0x35f41264d93840a 0x174a6cac0310272)) (q (w 0xce452645978b2e 0x293620984191306 0x30026cbc4cd1419 0x2ffc2cc4d99884a) (w 0x15725ffccbd0b2e 0xcf42dd49c19382 0xc4c1cd4d9b867e 0x2fee5fd855e8627))) (q (q (w 0x367610281fb0b35 0x165a378c6f10971 0x27826cfcbff0362 0x171a6d0c5df0e2a) (w 0x1c4c56ec44515ba 0x368e48288e1144a 0x36962db8b4f0b75 0x35ea6d3c1ef0475)) (q (w 0x2c8a6d4c26d04de 0x166e5a7859b07ce 0x290a6d5c2bb052d 0x320a6d6c05500b2) (w 0x14e43b7876d118e 0x1d4c2ed845f0a82 0x36c623787751b5f 0x315a6d9c1d916b9))))) (q (q (q (q (w 0x18744eb4c578bb6 0x1d6c0958c5704aa 0x29043ac80a10176 0x10bc2a08a2d16c6) (w 0x36bc3ba89411562 0x1dac3af87691b62 0x7645924daf8a7a 0x26ea592c5db0572)) (q (w 0x29526d8c2b913ae 0x11fc3b18a8d089e 0x36c252acdaf0ec2 0x2c926dac7730ae6) (w 0x13343b78db78746 0x1d6c3958db514d2 0x1dc452a84170176 0x1dd423587530796))) (q (q (w 0x2a342368a5b08de 0x11fc3b1875f0ed2 0x295622f8daf0ec2 0x15c46dac2551a65) (w 0x36ee2da85bb1b73 0x4ac07686c70eb1 0x15cc15c89590ee2 0x36ec3b98db10ae2)) (q (w 0x28405d876b0eb6 0x104420983150676 0xbf452d877514aa 0x11b423787630ea6) (w 0x1d84546847f08d6 0x117c3af87691b5e 0xfc405c8c7894ab 0x5400c875698f3)))) (q (q (q (w 0x36be3b4800f0ed2 0x32c1d786550511 0x40a144c45b08aa 0x1ec232ac019001e) (w 0x217c00c8015001e 0x218409587fc9b63 0x36f603687b09b77 0x1cda6dfc5890b6d)) (q (w 0x6546bb4ccf999e 0x37060f788229aef 0x370e3a6806d10cd 0x724f5c12b13d5) (w 0x3c3384dc5802a 0x371e44880150032 0x1772316c0190c59 0x4ac4564c919922))) (q (q (w 0x293422c4dc9901e 0x23126e5c3cb15aa 0x23126e6c33b0686 0x34826e7c337067a) (w 0x1304045810506c6 0xec407788c50ada 0x373417e8b8307de 0x2b545118dcb1486)) (q (w 0x1c921f7c3cb08b2 0x1246364b838bc2 0x23e46804c6d837a 0x18c416548f9839a) (w 0x12e42b88a8e9b9b 0x24c452385a9122e 0x7fc2c84a8f91aa 0x374e0c38d909ba3)))))))))) (w 0x8fa6eac1cd059d 0xdd783da 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(28,14630510679),(30,16617053857904990317674203731435069449),(39,60154260313955814260865013033078472780),(45,16616688715103144019930474951534026758),(46,85837127803408787347546131),(51,123615579938415747535085574),(60,1035947225669755014),(75,3166841946425577600608726120151796729356886022),(78,113643491624267574021652505),(95,117659959222411),(114,990912328639144083),(118,1099011914909573335),(119,1094495120471548039),(123,80273610948643),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,1427402879245769241826668788674593764768342050),(133,14905419600110310195234),(134,873791246241448070),(135,873793445264703622),(136,873797843311214726),(143,107214464712872),(151,10846928735012546469894),(152,10847144907794660253702),(153,10847144912192706764806),(161,819750800968704134),(162,133604085973038),(163,6715407572583371309190),(171,127243279689435022388150280),(180,9187577560622870315190),(188,2170465435547780508135207559380998),(190,163425616307353245215308726278),(191,2150183021712667094620374800023562),(192,2150183023526277184971203076702218),(199,837765199746654346),(200,1053937981860438154),(201,1053944578930204810),(202,1053944579064422538),(211,1032476148866230692937556271121),(220,8620303888645783627377463232553007),(237,1450158),(238,8154447284910453022918),(239,12148154536),(250,11289668611578937106450),(251,15237492523033526919179),(252,11289920815357093109778),(261,837769598330101906),(262,1089971177462849682),(263,1089973376486105234),(264,282280554205729115229634494482),(272,126034796609696959604080660),(295,11677712430),(300,16912490620),(313,16644513974),(314,1441222253261217809),(318,2332724719933924086383570313297926),(320,7505387856700126030729720984199195),(324,544759813427198308464242081834),(325,6973711534709368283305),(341,11585118260682304167978),(347,123617277192007761833295906),(352,16912982202),(353,128106997809320),(362,80273610948675),(372,14499591248083033849922),(386,1950141655537868850),(388,73148683047312037668110543),(390,12027664488512367419398),(393,936862535504175239),(400,1035945575865450695),(401,977398780709625990),(402,1035941177416278150),(403,1035945575462789254),(404,1035945575865442438),(408,34714767393885933500583382057903757640672481845282),(420,2028466290842674116885172300431366),(426,12175256455500821782538),(427,6775141880085588885621298107613254),(429,36574175471426185153871897),(435,981897982156300426),(436,1053955576194228362),(437,1053962173263995018),(438,1053962173398212746),(449,8412701700842472407194),(458,7969961829225159319755),(472,133605831188693),(473,977398780709626007),(476,1121529912375042229),(477,13651113095330943262770),(479,12470404365078758055954),(482,68916704768357243050016915),(484,990912328840200339),(489,981902380739747986),(490,1089988771796639890),(491,1089990970819895442),(492,1089990970954113170),(496,1049465171377447046),(500,8412701705241055789210),(503,8966167083895043580058),(508,114852675792886373922201660),(509,9335174031210079281335),(534,9187505488733838868674),(537,9187568539678377894089),(560,626472924476854024459007885506),(569,9335110971468977643707),(576,1783477685281538126),(584,194620672491619),(585,194621209362531),(586,194621209395299),(588,1139547609419415733),(589,16242229475),(590,16242262243),(602,1035943925054292115),(612,1040450275608158358),(618,13208413748962376736809),(622,13282160193960348811304),(623,2434149150677748454006948261855266),(624,13282196226605859799080),(628,136355080093896),(629,136355080093864),(630,128108541313192),(631,136355079848104),(633,20106865613482366968483541731550371862),(647,8670992152169519997106),(657,569517103277402201613847847046),(658,2271899778577775247328590166507564),(659,2515288693821595256373964144181282),(660,13429788193594314162220),(664,623992509487397469927956103306),(665,138554371817644),(666,130307833036972),(682,284757342233196325944452268058),(698,113643749955256794804297784),(705,13724918087124272185396),(706,13724936101522781667380),(707,13724936103172250435636),(712,1139544311555596466),(715,9335169527061367193780),(716,1117027414004367540),(717,9298262528113656627335),(718,1135043461982617780),(729,15638143161),(743,9335174031210683580598),(750,28992077918),(757,14351864145614343323654),(758,37783101309053563100954672),(759,14499438098204019736582),(760,14315123789751604543522),(761,2312442300355490579888528234397714),(762,14942159955973048975366),(763,15089733908562725388294),(764,15089887040847405711394),(765,20771479611374824904953459660200058906),(766,101717040849064),(767,9187577553475574890696),(768,3547451),(769,4908912629093553817875230354702358),(770,3186959),(771,3318031),(772,3481873),(773,3449113),(774,3514649),(776,3416349),(777,14499591230488700059682),(778,127008090284167),(779,14794739135668052885538),(780,1052280467530134745602920226833),(781,3187043),(782,1139547611231617208),(783,3186983),(786,3187015),(787,846779546028163211),(788,3219763),(789,139104597278893),(790,8929251051358054056050),(791,38689869442725882091987023),(792,1445681871819456550),(793,103916332540076),(794,13893132383),(795,3481903),(796,3547439),(797,282280554095039643588122443794),(798,14647165200672710262850),(800,13355929156955920621615),(801,3318091),(802,1035947775424774239),(803,299616552599009877521965965362),(804,309517654766519300482801418300),(807,3547447),(808,1026942225773822146),(809,113643749955257344492765209),(810,68915929865476964667949194),(811,133605831123122),(813,918844286824349742),(814,80273610948709),(820,3547457),(821,842273196279382070),(822,2028448957264014187361744988487686),(823,14942313105852063088706),(824,1035908187906162790),(825,1089951383434608754),(826,15052993570294320398402),(827,80273610948720),(828,20106601897586539520666268628722851846),(830,1058466323519676623),(832,80273610948636),(834,3023183),(837,138551150149803),(838,3514703),(839,3187027),(841,1116972981198831736),(842,2810177),(844,14020628948305098539068),(846,1135043461982617785),(848,2842945),(849,990912328303329419),(852,23287824478),(854,1053922586415644778),(855,1441220604195176496),(856,125903880405126),(857,15705358563),(860,3383655),(861,8043744287073070301279),(862,4722789871818260496410),(863,9187577560622266253494),(867,1859759),(870,3383659),(871,3416427),(873,264948790558054204299589271594),(878,284758853980834210783664201807),(880,136355885326525),(882,7516839983),(884,4612194984014522048529),(885,122408203798455938494070850),(887,120960976511003),(888,35063091988392191935791142),(889,35063092006408789468790858),(896,118761216123083),(899,7302553858654636807934968194465862),(900,130306826453197),(903,100949254004974105169363023),(904,4722848418613416312911),(906,25569525854),(907,2842959),(908,37783396492986990253768733),(910,2974031),(911,1103514963975757970),(912,101167352135815),(913,9298276039463033012434),(914,28455207006),(915,14161199251),(916,11585118278274758623261),(920,1026919683100868776),(925,73450877460088965743984778),(939,80273610948632),(956,9150575970139932065992),(974,1117027414004408500),(976,819735405792378934),(978,837749804301860922),(980,1441222253462618141),(981,9003105606939157643476),(982,8633918497494601515146),(984,927821796849270862),(986,963869287847886934),(988,981864992377716826),(990,120960976576587),(991,626472924476817990714052501698),(993,14056963983500848717912),(995,1053958323832209555),(997,4722929484504072912944),(999,38690238422652149052342320),(1001,4722875449006535180336),(1003,1135006073687965820),(1054,9187577545778120958135),(1055,2170475350252355925755882562535503),(1122,1094495120471548102),(1123,11677868081),(1124,196819561537603),(1125,196819561537571),(1126,136347495833649),(1127,8006855317922267128010),(1128,1445712661903589414),(1129,1139544860908953803),(1130,3449209),(1131,3088705),(1132,3088753),(1133,1441214009541328913),(1134,3383599),(1135,13872496542763753201752),(1136,27717009502),(1137,1117021357562339383),(1138,4722911482202540408888),(1139,316949223900487379383126261798),(1140,3383611),(1141,2028448957264014187371642338213922),(1142,3481959),(1143,38689869460746878073749542),(1144,4722911475605470642232),(1145,4464634545523806421080),(1146,73148129640483477639520461),(1147,100615380738099),(1148,38690090848700109735526447),(1149,4612194984016132948048),(1150,4722875446808451612720),(1151,11142297321521979711530),(1152,103366642720795),(1153,1441222257086496815),(1154,28723642462),(1155,4722789852024635015190),(1156,7516692539),(1157,100617260548135),(1158,13577380161132188794897),(1159,911162559004888571988586995760),(1160,8965991420966902775942),(1161,8043712770668483002454),(1162,14429905050),(1163,1396182408629731366),(1164,1139544861848600780),(1165,8412683686994054316182),(1166,118211527385238),(1167,316949224232551299505336025136),(1168,309521583996834513706558095408),(1169,9039481125595769438268),(1170,139104596893867),(1171,2629947),(1172,4722636731286638968874),(1173,1139547611231568050),(1174,963850593868234838),(1175,3481935),(1176,3449143),(1177,3121473),(1178,209465555517488),(1179,3383643),(1180,3416379),(1181,1135026967227105375),(1182,1134987379708313724),(1183,28186771550),(1184,1139536064882999490),(1185,1544798451580813394),(1186,119861129502799),(1187,16980418746),(1188,1026937277300465858),(1189,981902378725531702),(1190,125908712865887),(1191,66499000730108219992170698),(1192,14765744323),(1193,3383607),(1194,544999332492312632),(1195,3505129099475332309014),(1196,9150012935513577930774),(1197,777500098112323837167787278395),(1198,16980418780),(1199,3449175),(1200,3383639),(1201,120409141239978),(1202,75264118741673954950840514),(1203,2810191),(1204,1117010361103884343),(1205,1117010367546572857),(1206,76472970792326687394119834),(1207,3416445),(1208,9187573042176412975271),(1209,14315123807345938333762),(1210,16980418748),(1211,133606032556210),(1212,14698373270),(1213,986407080079573139),(1214,7932924192900087103622),(1215,102814740168794),(1216,12550586507),(1217,14430003350),(1218,626472924144776597936163848386),(1219,2580791),(1220,1139547611231699122),(1221,3416411),(1222,9335151508263737663692),(1223,1139547611231748312),(1224,990912328639307915),(1225,8929260079443331440723),(1226,16911933499),(1227,70375052902448),(1228,68725785362461),(1229,126456320278589),(1230,133053390143549),(1231,138550142541870),(1232,138554169442365),(1233,13208413754460270542886),(1234,783706608773414958),(1235,16309330130),(1236,1035923583082487942),(1237,13825343535),(1238,16711983288),(1239,3481969),(1240,1860019635412615194),(1241,94905289007684416478355482),(1242,3449203),(1243,3383667),(1244,209465555517496),(1245,563013731270230072),(1246,3121515),(1247,1914089222441615402),(1248,1661892041892446258),(1249,102816753819802),(1250,124806851911818),(1251,316950433453554850310979813432),(1252,4722636731286236299290),(1253,3505147117172510924826),(1254,3122240455364105195389349438561857214248787978),(1255,2028404384168011861222355525255174),(1256,3416435),(1257,316950433453550335714759475250),(1258,13651153631026661179442),(1259,16643465271),(1260,9150422825756194070571),(1261,15680308985535077679152),(1262,120960977617083),(1263,11437445227251558113302),(1264,14020088512500852293692),(1265,14429667475),(1266,1261591),(1267,12282183827),(1268,13208332681418425950255),(1269,31435871654542306642878486),(1270,14020592919508079771708),(1271,309521584070567438007828676663),(1272,113643749955255696299327544),(1273,139104060407925),(1274,119861331779735),(1275,792358097817877920942008238136),(1276,18136064262251954405949466),(1277,34760122461037761619271706),(1278,14698569875),(1279,136352528539703),(1280,503637179181652529255754080857739783372866),(1281,986406529451647123),(1282,282281160218219458583758716934),(1283,1445686270402904086),(1284,3505151620222382448662),(1285,7505387898412236316570225952514146),(1286,111225898279992691517685777),(1287,3481963),(1288,139104060407989),(1289,76473708765686722736128212),(1290,11585073225236054728730),(1291,9297942706013082640430),(1292,139104060145781),(1293,145657470096019569166547312004427082432546),(1294,2535581007851665260734022372622370),(1295,4722789854223926706218),(1296,977399329055998120),(1297,14698438810),(1298,3514715),(1299,1612416766616289350),(1300,9298248997517256466510),(1301,120410550648986),(1302,1425457),(1303,129207314784410),(1304,401455),(1305,113643491664804369251631160),(1306,14020088508102268911676),(1307,3023191),(1308,9298001285247925584026),(1309,9298249004114326233178),(1310,616559428347343398083389521968),(1311,12349530259),(1312,118211393167510),(1313,1094495120404332698),(1314,13577366650333239574576),(1315,3449191),(1316,8412710713540291920066),(1317,118211594215559),(1318,8412710711340798935190),(1319,936862535503896711),(1320,563001634427650090),(1321,972895728220422279),(1322,14831837208),(1323,14698070163),(1324,120960776265931),(1325,1026940026482163906),(1326,968389382498336903),(1327,68916889258322026401718422),(1328,1121521666105114818),(1329,136351858458797),(1330,8412683683694915371158),(1331,1026942225236975816),(1332,76171514204269013838266580),(1333,136903694131305),(1334,136903694032953),(1335,120960977551511),(1336,911162558709718156508953706535),(1337,981902378188660782),(1338,127008224493663),(1339,69519986937908557633470598),(1340,8486326530506415587462),(1341,125908712800351),(1342,21270183513565901537836806884918157372),(1343,70375052869680),(1344,16616688732438838669006218255830958086),(1345,576512433309745181),(1346,1117012568180719711),(1347,8043708237934213775455),(1348,9298280542513307254996),(1349,981897980679020598),(1350,119860592631832),(1351,8539496120686536751460354921783334),(1352,1094477526070509718),(1353,119861130412127),(1354,5132029054579147438046885275254956),(1355,100617260679225),(1356,125908444364895),(1357,7896134285344537362527),(1358,1094477526070542490),(1359,4612231017759880208409),(1360,9335169527061367455961),(1361,117661570195551),(1362,1053959974374162527),(1363,117661569376272),(1364,963883581632667694),(1365,117661569515615),(1366,120409074057386),(1367,981902372282785819),(1368,119861129502744),(1369,33618574480071247519865110626713449799092508270609),(1370,4464621029226359226415),(1371,940872212958198064136441004061),(1372,1121530462131003561),(1373,119861129642079),(1374,134705007009964),(1375,963886330949066886),(1376,73450324125320197769977990),(1377,1094495120471548054),(1378,103366643761291),(1379,1139539913039519898),(1380,1094478076094898330),(1381,1094498968963555482),(1382,139104597270716),(1383,1121530462063894697),(1384,136905573990569),(1385,118211594494102),(1386,120410617782426),(1387,1094498968359362743),(1388,4612231017210527285304),(1389,38689094629935189986861085),(1390,517286691759710441107412338424200550645786),(1391,136903627784342),(1392,70730278001252019864174786),(1393,175930249510941),(1394,120409141239986),(1395,1121529911972389045),(1396,13356005721448725102666),(1397,119859250946183),(1398,134702725243050),(1399,623997044361353740367232049351),(1400,287236849347507371761057022026),(1401,1099011914909311159),(1402,134156727762995),(1403,1121529911972421813),(1404,1139547610359202005),(1405,8966176068551893532811),(1406,1139544861915447469),(1407,27918336094),(1408,4722929496601989464156),(1409,4612231017759879962649),(1410,14765719633),(1411,9335151509363786055874),(1412,11843386224800560807996),(1413,13208413754460270772294),(1414,3514711),(1415,37783101309053011734274065),(1416,940909693458729988909940834361),(1417,1121530462131069129),(1418,69521167687175055829696706),(1419,68725785452592),(1420,34760122461037210118594582),(1421,4722789854223926706202),(1422,4722789853673566847002),(1423,626472622208501129054197973186),(1424,38689094629935189449990173),(1425,118761685926023),(1426,37783101295544413486030865),(1427,1950091627960025114),(1428,133603012305043),(1429,69521204589670402503540930),(1430,1121523865061089449),(1431,9187577553475574882504),(1432,136903963369680),(1433,8486331036855090659496),(1434,15906570445),(1435,842273746773524627),(1436,950360688727310483),(1437,1121529913046130869),(1438,1139547611231781084),(1439,1612413468148555846),(1440,4722875446807511892016),(1441,129207314825421),(1442,9187505488733436240066),(1443,70375052902456),(1444,1121530463070388391),(1445,623997044361362754161677336743),(1446,1058466323049701515),(1447,1135041812513890484),(1448,120960977158227),(1449,14295900366),(1450,990912328639324365),(1451,1228827),(1452,9298276039463032791218),(1453,1040449725516931207),(1454,37783101309055213106495517),(1455,1040450275608510671),(1456,118761551716558),(1457,8929206035155875651785),(1458,118761685827719),(1459,102816753819818),(1460,1139531116543705242),(1461,896316943107276935),(1462,1441214006856900633),(1463,1666466560019808338),(1464,9335169527061367455956),(1465,13318846477486608433158),(1466,8929061902373466046630),(1467,15089945614031377539106),(1468,103366642786331),(1469,120960977551547),(1470,297140974714950986839901093940),(1471,3039579),(1472,13466573562360965169186),(1473,233104854622302),(1474,114852675792886373922201692),(1475,8929206035155875692742),(1476,8929264583050610270409),(1477,916177787583101432530488442964),(1478,118207567044679),(1479,1630361895557636173),(1480,1099011915244781735),(1481,1040450275608510665),(1482,76473192009122789901680778),(1483,76473524199153047258488986),(1484,4722888963654916227154),(1485,1089975025887764626),(1486,73146911988722182323912850),(1487,8929066404872709161106),(1488,68916704772860842610278535),(1489,1396214294534086678),(1490,226507985715248),(1491,8929215044004330766538),(1492,1090000317138518221),(1493,11806479223655571611689),(1494,1094493471136735379),(1495,213862662848611),(1496,4237577170420660731499775367793933014593404962),(1497,1089990971021205705),(1498,138553297944777),(1499,1666447868389384242),(1500,70730278001249820706291850),(1501,599233709292125307270466224332),(1502,1094477526137757862),(1503,136904768422005),(1504,972895730502123655),(1505,8929061901822569136274),(1506,136905573728345),(1507,837765199746654363),(1508,1040450275608289415),(1509,76171514204269013838307544),(1510,1441222257891827768),(1511,175930249535536),(1512,1121529913046376658),(1513,1139547610493149365),(1514,1139539913106481325),(1515,1139547609687875765),(1516,1441220604195102737),(1517,8929070911221921120426),(1518,1090000867967975594),(1519,76171514204266814009647305),(1520,1094493471136465043),(1521,2028384577127457100133599765872650),(1522,1135041812513849533),(1523,1121523315305275561),(1524,117109666349102),(1525,221207),(1526,133604757094517),(1527,136903627743435),(1528,623997044361362754163825082568),(1529,134156727894067),(1530,38689869249053503781265430),(1531,13355924648406880313355),(1532,1089990971155439762),(1533,1544798451580682290),(1534,1666466560019677234),(1535,76473708765685620539818156),(1536,12618090910408166268950),(1537,12618090910408166268998),(1538,4612231017210124402744),(1539,75264561522083467676434626),(1540,8966104026902922125513),(1541,104575551798932480008347677),(1542,7969961822627082592394),(1543,14429667463),(1544,972895730904776839),(1545,1116992766971658265),(1546,1058448728716075162),(1547,100059182407697),(1548,819750794995089425),(1549,873792346357121158),(1550,995408229805039670),(1551,114852675792881974466011165),(1552,2535600816102142132265419658395682),(1553,14020088508100255383581),(1554,1058448728715903115),(1555,14315123789751940145186),(1556,1441222253462593561),(1557,120410617757883),(1558,102816485294234),(1559,819754099772031030),(1560,133605831155925),(1561,981904030141407378),(1562,1139544860908757171),(1563,282280555164959807612756787240),(1564,120960977551507),(1565,1094478076094660755),(1566,1139531664621707437),(1567,1121529913046163637),(1568,113261911916591),(1569,70729097265498520043225243),(1570,103366643761299),(1571,1630433364417462314),(1572,35063091988392191936053318),(1573,1103514961828012178),(1574,986406528444915883),(1575,138551150141612),(1576,138551150141617),(1577,28714165179373609868795926),(1578,6899906535768877908119),(1579,3505133605823738855446),(1580,73148055835466941607329927),(1581,73148055835488931839885447),(1582,873796744135131270),(1583,8966135548799832473746),(1584,28714165179367012799029270),(1585,8486470663288824971398),(1586,69521315270132641979064454),(1587,96218677297201),(1588,1094498968963571890),(1589,1094498968963571893),(1590,3367548648892260790728930442054176270729756678),(1591,73450582456316567458594962),(1592,8929066404873044705419),(1593,4722614207239979999254),(1594,1441222253462552605),(1595,34760122465543010514051094),(1596,118207634554904),(1597,1612398074918617126),(1598,69823878766432928203858114),(1599,599232499111764944048062873734),(1600,102816351084694),(1601,38690238422652148917862429),(1602,13651113095330943262802),(1603,13651113095329265180727),(1604,113813011087441),(1605,76473487157030168680571050),(1606,15369437304),(1607,1878064824006098994),(1608,4722789847626051567654),(1609,11437499272096421175334),(1610,15369625702),(1611,4908912629093553817874680128938006),(1612,29922832695026112912244742),(1613,128107534688406),(1614,38687840089188797795139622),(1615,15705333959),(1616,1121530462130905270),(1617,134706416558269),(1618,995415378779332754),(1619,1117020816129319062),(1620,118210788769881),(1621,616567590367932118753854750924),(1622,1139547611231699154),(1623,100615448510550),(1624,15705333967),(1625,73148092724475682144600210),(1626,599229175598864247485581377675),(1627,100615649837142),(1628,873799495061913738),(1629,3505273217412187340825),(1630,1139544861848338604),(1631,1139531665762648237),(1632,1139539362880913579),(1633,130307833036971),(1634,101716571013289),(1635,1099011912761753775),(1636,14497218653),(1637,1053963822531436699),(1638,968389380350853254),(1639,113262180384815),(1640,25577393810342749760629556947743772732714110763015),(1641,100949253964441708053258310),(1642,6826115059173484216454),(1643,8634062630277010899082),(1644,968374534997622918),(1645,968374537145409671),(1646,824255500577489031),(1647,136903627686038),(1648,100060860170287),(1649,73146948904731627220058258),(1650,873796744336457862),(1651,70730720754632786724634790),(1652,118210050842763),(1653,119860592590895),(1654,128649974636591),(1655,8929278042715825545322),(1656,1135040155125456912),(1657,9298248950787743539247),(1658,5301985304),(1659,1139547611231781052),(1660,8486321992267675230262),(1661,1139513522210095274),(1662,792729753094529159),(1663,111225898316026438285582384),(1664,13577348635934797389871),(1665,9335115476166841483452),(1666,9335174027362191507637),(1667,104576031423286146071388186),(1668,4908912642396202648349302899409043),(1669,76171477315281164491440278),(1670,1116994968142667834),(1671,1117010367546597430),(1672,9150242661980829327447),(1673,891813343278465159),(1674,7158165463545855164550),(1675,134704335896755),(1676,76171514204269013838266574),(1677,986394982230483078),(1678,6752183951195412414550),(1679,986403780873633931),(1680,70428415467721786926940354),(1681,284755831186615783449415794710),(1682,968376736503873622),(1683,1121514518809747640),(1684,58639839069350577686372486),(1685,8412710713540292042946),(1686,8634067138824709456076),(1687,9298276039463032750258),(1688,73146875099735434166681735),(1689,563013731270197277),(1690,76169189346985196162318365),(1691,13208386729564038815782),(1692,18777556488058129388781529378379333666),(1693,13208337187767973437478),(1694,224308023345251),(1695,981899631557959818),(1696,851281496925184150),(1697,9039994569494434865302),(1698,599232499111751435999570624679),(1699,9298194954321929101383),(1700,69521204589668203077222534),(1701,15385147569556775731260),(1702,9187577528183787217063),(1703,1094498966211616915),(1704,133602945056915),(1705,9298276032309361516649),(1706,7158165463547801387146),(1707,9187523484988258820246),(1708,9150675058121249792105),(1709,9150639029324163661929),(1710,9335151500564874297516),(1711,14698340499),(1712,1116991675178483832),(1713,136351186878542),(1714,878302542450212950),(1715,9298249001915302977622),(1716,13355924648408021327914),(1717,1103500670391722134),(1718,846779546229465235),(1719,76171477315281164759933111),(1720,13651113095330339184727),(1721,1135043461781430389),(1722,76171477310752275358351477),(1723,4787228084062333391904306187575434),(1724,56826413437437686773571754),(1725,124806650757288),(1726,8412557571359201657000),(1727,564559297457987292910505246854),(1728,1135041812513841332),(1729,1089984367172657233),(1730,1135040155125457008),(1731,616563056453391205876421451970),(1732,15705333935),(1733,5111783788315420777692592915284168),(1734,113643749955257346237980728),(1735,15680295474736128458800),(1736,1094478076094898346),(1737,1094477526137757831),(1738,68915671629080378624761991),(1739,111229772163807112736407569),(1740,103367622207080622914215958),(1741,136903225057464),(1742,9298262511619103187123),(1743,76473708765685620539818161),(1744,4612231017210527318076),(1745,4929066279031579845472555744329754),(1746,9298280542513306992820),(1747,11437499272096421175318),(1748,1121521114201645228),(1749,1139513522210095258),(1750,1094495120404078731),(1751,98967590600728),(1752,927840490828922958),(1753,37783101309055213106339857),(1754,833234658325659677),(1755,37783101295544413418922001),(1756,1103483621920702493),(1757,8486430115490425069607),(1758,7600716159789226647569),(1759,1139547611231748280),(1760,8633913959255793655859),(1761,133054732320815),(1762,68915413320611903080284176),(1763,1035926881885814886),(1764,9150620988537844391975),(1765,8966144560948835467414),(1766,38687840089184949303066662),(1767,1094495120404390089),(1768,1139544311555645621),(1769,8966176069101918019757),(1770,1441222257086529583),(1771,11437247068317056942099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577744,get4 s2577744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321a6ecc0b11aa9 0x2fac1424c87876e 0x376e4a988e91b4e 0x178c15382cd0cbe) (w 0x15c45e24ddd83de 0x12bc25585b4978b 0x1abc2f18b089bbf 0x1f2e2f187ca9613)) (q (w 0x37862f485e71175 0x29fa6f1c5150c81 0xbbc3914a7f84be 0x2f1a6f2c2e505c6) (w 0x11ce28884730a76 0x2db25e3c2050ad9 0x642503c25d140e 0x298a6f3c6c70a16))) (q (q (w 0xacc15b4a638232 0xade5bb86fe8567 0x2dd26f4c21b0b06 0x8c0994deb8aa6) (w 0x9c0984133837a 0x17c430f81328263 0x37b650784fa8267 0x13fa500c9b71401)) (q (w 0x23a436682870dde 0x2c9e59385dc8ddf 0x28326edc1ef1bb5 0x15c41fc4def83b2) (w 0x1984663896f10ee 0xa9c2f18833059a 0xfe629d88751032 0xfe46f8c25d0ec5)))) (q (q (q (w 0x195c1e943f98ffe 0x377443c4df38ade 0x20643ff8df10ffe 0x13d422343f987f2) (w 0x262c56e44f58b92 0x11b447a4add92de 0x279411d48f585ee 0x23a414280cb03c2)) (q (w 0x974166865f12a6 0xfe40f087ff0ec6 0xfe640c82a70bc6 0x161a6eec9490915) (w 0x187c2f843db87b6 0x123c29f88728b0f 0x18ce0d986328c3f 0x331a5dbc571176d))) (q (q (w 0x2fc1b44df58b12 0x2fac6d34df781ea 0x2a0a6fcc879142a 0x27cc2d44a8383b2) (w 0x27ce67f84cf0a26 0x21ec6fa86331679 0x21dc39f81d913e6 0x21f4419853f10e6)) (q (w 0x26bc33188d507f2 0x1d8c12e82cd0cca 0x20643c382a50ffe 0x197c4a988e91bf2) (w 0x1ffc3b1825d059a 0x18ce40c8787054a 0x23542d484cf10ed 0x21ec4b582cd0cc6))))) (q (q (q (q (w 0x175443985710b12 0xa941fc887d0a7e 0x18ce31988190f0e 0x37c41668ddb0cbd) (w 0xa943ff863310f2 0x1752319c8190f0e 0x17a443b49f38b12 0x2c6a319c6331bb7)) (q (w 0x2a4c5414df583de 0x11bc39f854110ee 0xfe443e88190f0e 0x23a450a43f98c66) (w 0x376c1fc46338cbe 0xab615685f087f3 0x2c5a6fcc5e51b19 0xcbc2704dfb839a))) (q (q (w 0x1cfa270c4b9097a 0x14dc4394dfd8396 0x380631886ae9bff 0x1ad428d84930c81) (w 0x7b42f585f50be2 0x7dc14182ab03de 0x4a409188e90d9a 0xa9c3578e010cbe)) (q (w 0xe44186451b82ee 0x12e425e84d70723 0x17c435a867b092a 0x842f585f50bee) (w 0x7b44a986b9047a 0x5d40b781ef03c6 0x1abc7008c9d0cbe 0x4ac15385e30f96)))) (q (q (q (w 0x1ecc43788311be2 0x37fc6fe84f110fa 0x37c470044958ffe 0x4ac6f8851a8f97) (w 0x21d40bb8dfd0f96 0x1ecc4378831092a 0x21f41fc87e30ffe 0x48c54044959032)) (q (w 0x146e0b781750252 0x13523e5c177143d 0x7b454085f71a7a 0x287e036885889ab) (w 0x21d40bb8dfd0379 0x14dc43a4d3d892e 0x15741ed85609bff 0x186c37f849107b7))) (q (q (w 0x173a700c5f10bf2 0x15dc2ae4e03892e 0x381635a810b0922 0x8f2105c0930415) (w 0x254c35c84d50042 0x373432f817502de 0x21bc4188dfd0596 0x135609585e70f66)) (q (w 0x381e0bb8dfd1b99 0x135609585e709aa 0x1352704cdfd1939 0x4ac2f38e0903de) (w 0x3826152878689ab 0x381c43a44d589aa 0x135443985e70a6e 0xfe43f1887b12d6)))))) (q (q (q (q (q (w 0xd52703c8190ffe 0x13fc28e8441071e 0x1ad434184930c82 0xa1c54085f50bee) (w 0x23a436681f711c2 0x7b40f782cb0cbe 0x14dc43a8dfd03ef 0x381c09481230a36)) (q (w 0x179c3d9886f1062 0x21ec4b584d510e6 0x20643ff83f90fc6 0xe3e6ff887286ab) (w 0x5dc49444d589aa 0x25ac2f3835509aa 0x1ffc1fc87e310f6 0xd5640c8e091032))) (q (q (w 0x1ffa26ac06d0e7d 0x380c43a451d9be2 0x48c43981f70c83 0x20c46e6812b0252) (w 0x7de3ff87b310de 0x12f426b867b0721 0x21cc54085f70972 0x146c11e8d3d014e)) (q (w 0x12340fb817502de 0x20c40f081ed1312 0x23743ff87b310de 0x197c47086b912a6) (w 0x190443941ed8596 0x3274141812b02ee 0x197c47487ff03da 0x14743b18ddb0596)))) (q (q (q (w 0x37f424a88191c12 0x7b61fc87e306aa 0xa0c0958177071d 0x197c4a988e91926) (w 0x7bc3f18dfd0592 0x21e46f88e090ffe 0xfe43ff881903da 0x14dc24e84ca83db)) (q (w 0x9b413787b483ef 0xe3e0bb828286ab 0xa1c14180830421 0x2d241138b4a8423) (w 0x8ac11485d28723 0x1256247856087f3 0x165427683430b71 0x7f42c844d797a6))) (q (q (w 0x16b41ee85848a37 0x2e04294451d8b52 0x19ee1ba85288c83 0x265a341c4d510b1) (w 0x133c47e49299c12 0x2bfc36784fe91fb 0x13346df496b891e 0x894114824a9503)) (q (w 0x32760ec873e9703 0x24b2535ca6b0b89 0x3740708caf1a62 0x38241674d3d83da) (w 0x4d45ba4dcd8bce 0x197c55789b09bff 0x26c60bb85db059e 0x2abe47c826b0ec5))))) (q (q (q (q (w 0x23d42c98a611bb9 0x21c459e85d11c07 0x26c2703c46f1066 0x1f8c43b8875039a) (w 0x382e54985410a72 0x2062706c4d50fc5 0x21dc64e887d162e 0x382e1538e0a9c1f)) (q (w 0x21d452283a30e7d 0x38462a0853b10b2 0x1f8c43a85390d05 0x2f3c33289af1c22) (w 0x135431e84809c27 0x15341ef833306ee 0x145451a8a450b8a 0x26bc70887e31c26))) (q (q (w 0x2f3c330866512de 0xa9c2f1886f1062 0x21dc64e8e0b0876 0x120640c887d1c1e) (w 0x206443b85e91251 0x21da26ac877193a 0x2a042a64929993a 0x21d470489b09503)) (q (w 0x2a4c2a085390fc6 0x32766f7873e9363 0x21cc33284cf135e 0x14dc6e6cdcd10b2) (w 0x382e43b85db0a72 0x176c29f85411b99 0x16a409282109b9b 0x1bbc46a81bd091e)))) (q (q (q (w 0x197c33188dd11d2 0x174414f8571059e 0x2abc28985190bae 0x21bc29e8873099e) (w 0x5dc2ed81ed0462 0x26c42378dcd0fc6 0x1354705887510ee 0x1f8c34188190902)) (q (w 0x206426a88771b9a 0x26bc53881bc8d07 0x197c33288dd0dde 0x2b32538c177059e) (w 0x38245384aaf9c06 0x1f8c43988750a26 0x150429e85391c0e 0x187c5054a7188de))) (q (q (w 0xd5230fc8791a7a 0xd562c48dbf0c56 0x383429d861f10e9 0x26bc64e84cd06aa) (w 0x197c33286cd136e 0x29c442c8e09059e 0x26c4237868310f6 0x12040f6881910ee)) (q (w 0xd5649484d50bb6 0x1e62240cd8f0cc9 0xb1226ac7950ae6 0x1a2c14e461f835e) (w 0xb6c2034683852e 0x754168468b85ae 0x206615c878483ab 0x5a2494c30713d1))))))) (q (q (q (q (q (q (w 0x16ea4d8c5650ace 0x2f142af4a0b89ce 0x2f1665185b894e3 0x3276470865f04e9) (w 0x304e4eb8c130eb5 0x195269ec1cd132d 0x1eaa32ac11f002a 0xad40854d8f8b12)) (q (w 0x240c167826904ca 0x22743164dbf839a 0x37361db87108c5b 0x380e3a7825f0e69) (w 0x381e3c982b91179 0xb6c41a87111089 0x382e0f08b1a9c13 0x383642d80d50f09))) (q (q (w 0x169e25384a30b4d 0x381a707c1071be5 0x36aa708c2cd1206 0x37126d5c0151afa) (w 0x230a6e2c00f0032 0x16e2709c7970572 0x276445a4e158b26 0x385e15e8dd293b3)) (q (w 0x2df270cc2a50e59 0x73453f4e1b8666 0x17a469e4e1d8bce 0x36766ce85b89a7b) (w 0x41a350c6a10885 0x34ea70fc6b30282 0xc1c25e4d3b8256 0x289e51385ba9c43)))) (q (q (q (w 0x388e431851510c9 0x3896435806d0ea1 0x1ff4713c25f10d1 0x30bc12f8d609c53) (w 0x38ae036872c9ac3 0x5400780190d01 0x3c00c86769c5b 0x20d44754019802a)) (q (w 0x23aa717c87f0f6e 0x38c63e488971092 0x16ec2db8d57169d 0x1c7638e8ae8969f) (w 0x1d1a6abc12b1a6d 0x363445a4e3380da 0x20a271ac8a71162 0x38de41088251b1a))) (q (q (w 0x38e641281771161 0x43220ac41b0829 0x6271dc2e106ca 0xc1c45440199132) (w 0x37163a28dc49c7b 0x21aa71fc36b0625 0x388c2e44e419c46 0x359c2e34e4390d6)) (q (w 0x2622722c87d10f6 0xd46314e478e62 0x1c8a724c2510832 0x2b6445c4e4b9862) (w 0x5dc45b4e4d917a 0x50468e4e4f9056 0xd463f4e519786 0x22ea729c4b51786))))) (q (q (q (q (w 0x3c53c4e4d9c9a 0x3c6bf4e558e62 0x15a208fc015023e 0x35fe2c4861d13ea) (w 0x23c272bc5891691 0xf9c6964e59899e 0x17542eb85990a5e 0x1e746b585989cb7)) (q (w 0x94401a89a89ad7 0x2ccc6a28b749cbb 0x22c46c283ba96eb 0x14546774d459172) (w 0x397e28a8b0099df 0x3a2716c78d1c59 0xd8c68a4e618016 0x28d44434e6385c2))) (q (q (w 0x399e0db85429ccb 0x39a668a81411971 0xf2c07089a71b95 0x39b62b384ca9cd7) (w 0x104c1f887271ca1 0x1b443447278176 0xdfc6654e518e9e 0xfbe25583ee9997)) (q (w 0x34926b2c0171ac9 0x11f46694d2587e2 0x37be2f48dee99a7 0x240a6b6c08b1ad9) (w 0x179467f49038bd2 0x263623a898c99ff 0x35025efc2f517bd 0x128c26f4d418452)))) (q (q (q (w 0x2d861f18b6089bf 0x14925f1c0fb17c5 0x12943204525894a 0x23e62f488f88c83) (w 0xe425a5c9ad1695 0x17a46df4391935a 0x2ec62f48bb09b7f 0x341a6b2c01b1ac9)) (q (w 0x163c4c64d0788fa 0x2f7e19e8bde931b 0x348a584c2a71611 0x179c53f447b88f6) (w 0x1f3e2f087ce94ff 0x40a239c52b08e5 0x237a691c0b70162 0x39be43288611452))) (q (q (w 0x22a2738cd2301e9 0x2ee26a2c8bb1a8a 0x335c1ea83e505ee 0x21dc6c286529773) (w 0x3492739c76f1176 0x316605d80e318b2 0x2452124c1210491 0x11bc2454e75811e)) (q (w 0x1cdc1d188169cef 0x39ee17185689cf3 0xd9a73ec48f08f5 0x1e621b3cbdd0a72) (w 0x2b646a94e7f81aa 0xc1c4414e8191e2 0x33fa741c4051802 0x1a2c4184e858a2a)))))) (q (q (q (q (q (w 0x21d4212876c8d17 0x1e3c06a88829d0f 0x33fc46c88de9d13 0x3a2e101810491b3) (w 0x3562746c4250edd 0x1daa478c8f11d02 0x3932740c873084a 0xe9c33748f191e2)) (q (w 0x3a3e05d824c9c9b 0x2e3c1ef857b11d5 0x3a461578c1f0b8a 0x1162726c3a51c99) (w 0x296c5954e938796 0x37fa74ac3cb1686 0x28741984dff822a 0x3a5e1e584548663))) (q (q (w 0x39b62d98e6d04a5 0x216a5c9cb9305f9 0xe642454e9988ca 0x3a7604d82209d37) (w 0x25ea74fc53b0d65 0x9ac55a497b816a 0x19c433b87571d43 0xd8c070845a9d47)) (q (w 0x2ef40e08aec9d4b 0x1b1c6638d6f1a5e 0x2a420e0cde5040a 0x150a753c20514ee) (w 0x2872754c36506c6 0x2cda3e2c7c5108a 0x173422d4a7794ee 0x1acc02c8af31be6)))) (q (q (q (w 0x2cde57d8297053a 0x3aae14c82bd1b55 0x36aa59bc205166d 0x2cda6d5ceab030a) (w 0x80c0814b378026 0x37ca755c299052e 0x36c3404ead840a 0x18c41674eaf81be)) (q (w 0x37c06d86768c63 0x3ace2a98c7e9d63 0x3ad606e8caf12f9 0x147275bc2470385) (w 0xb34168821d056e 0x9442a982550b52 0x2c2c09084a11786 0x87626788cb1346))) (q (q (w 0x1b9c33486b911aa 0x15ba15bc6ed0dc6 0x1a4a373c20707a2 0x219a75cc0db01be) (w 0xf8c6a44ebb860e 0x29da6a4c3d705e6 0xedc24a4a778406 0x101475d88aa892b)) (q (w 0x35246314ebb9802 0x75613481d49a93 0x27de470865f13ed 0x3aac02c80131969) (w 0x3aaa75eca2312c6 0xd9465a46278c4e 0x4145ca4eab8026 0x2ce60498b389d7f))))) (q (q (q (q (w 0x104a113c2271869 0x38475a4c358176 0x31ee35c8c7a9d6b 0x353a75ac3f11d69) (w 0x123c6b44d4f811e 0x92612a82489d83 0x196416688f70509 0x10c45e446598cce)) (q (w 0x205a53aca750ccf 0x3b0e23f87851396 0x954129835503c2 0x14f473480b71d8b) (w 0x5043338a7501c6 0x32c008800d0016 0x29d66a185b88ccf 0x122a298c2c10a61))) (q (q (w 0x14c423789850756 0x298453a826d001e 0x2c29c81950022 0x76c0068bc30272) (w 0x207a298c541016e 0xafc2e988a50bf6 0x2264448878d112a 0x12bc08d84ad0fd2)) (q (w 0x28b447a8531023a 0x14e42a086670196 0x114c4a48a4e8a63 0x442b782530cae) (w 0x17ee33385390d66 0x27ca4e4c5db1391 0x272414f899508de 0x32403d80ea94eb)))) (q (q (q (w 0x2df412a841b043e 0x133426885b70b6a 0x29141bb83df0ae2 0x26bc51a85c50a9a) (w 0x1994308896f0c16 0x145416786610cc6 0x1ee2cf85db0572 0x11bc10fc62b1ab9)) (q (w 0x12bc2fd4d5d8b12 0x199c29c86b30ad6 0x1cdc03d882a8bf7 0x2084411877f0eba) (w 0x78453a88251026 0x2cec5168d5d0bf6 0x14e435985310aa6 0x150433380cb016e))) (q (q (w 0x55c2698aaa80f7 0x17d412a810b0076 0x7cc0ba816f049a 0x18c433181e103d2) (w 0xa940e582cf1392 0x205c3d788670e7a 0x217441688610f0a 0xd54090847f0ec2)) (q (w 0x7c00685db1786 0x2aa405b86670196 0x27b4288416f80f6 0x15bc2b584530ae2) (w 0xdbc4e641e98bb6 0x6d41fa83fd00c6 0x7a42468501097a 0xb044358aa503b6)))))))) (q (q (q (q (q (q (q (w 0x35740b6817702ea 0x9b41438db10ec2 0x25bc090813904aa 0x94c12688e90d72) (w 0x78432f86610c1a 0x28b453a8c750cb2 0x205c3d782a50e7a 0x217441688610f0a)) (q (w 0x2aa40b7835508fe 0x199c065800b0bb6 0x205a0b7c07b016e 0xd540ec847f14ea) (w 0x2f0c12981e11556 0x2dc0b78aa7027a 0x1ee065800d00f6 0x19944b78a6b0371))) (q (q (w 0xae428a82cf0cc2 0x123c0b7c1cd0bb6 0x1ee071807a82eb 0xbf45f88b351a05) (w 0x7a60068bc28373 0x6e40f4828d04a5 0xf0401a83171bbe 0x10c420980ef082e)) (q (w 0x199c008807b017a 0x2504665831280f7 0x4457c89490916 0x16c44698a4e83d3) (w 0x32e20f9c24d04a6 0x175c2d8852f1b2a 0x29840f9828d0baa 0x21f40f48489090a)))) (q (q (q (w 0x15045168abb16ba 0x21b44a686670022 0xd5429c88750f0e 0xe4549800b0d76) (w 0xf9c59741e980f6 0xc5c5758a9107ae 0x104c20b8ddf006a 0x1ec0f480bd0862)) (q (w 0x3d203dc00d0cce 0x1ee03d81e9816e 0x94c47481e1071d 0x18c416781210cbe) (w 0x29821fec1770bb6 0x361c22d453186b2 0x183652c845a8bf7 0x764333c35b0ec1))) (q (q (w 0x21a423f88611556 0x2a9c03d835508fe 0x234e76183548d77 0x1aec0a08ec51cd1) (w 0x44006800b0196 0x1aee05b80f5016e 0xf524f6c2a507f9 0x25e435d4a5996c2)) (q (w 0xd6c45846bb816e 0x29ae45a88a70eda 0x1e5c3c9835b0ea5 0x29d61fe899b054a) (w 0x2094410835b0eb9 0x29d65358a751052 0x3d40718355145a 0x28b41ad87ee9b0f))))) (q (q (q (q (w 0x361c3f987eb0eb2 0x38c1aa807b0a72 0x14f405b86bb01ea 0x1dd235dc6bb0a82) (w 0x197a6c3c8c306b6 0xa9463a848f0dde 0x1bbe2ed8797117e 0xfce1f983f51891)) (q (w 0xafa6b7cd6f1b25 0x1c242eb8cb914c6 0x10bc52d8a490b3a 0x2b5c4d38a4b0856) (w 0xf2c0778c6b01da 0x1aec03d80110016 0x105c1e08ba098d7 0x36c60088a5b1646))) (q (q (w 0x245424484530735 0x2f418e8a5d082e 0x38c48a44538d76 0x3409e8bc31d87) (w 0x114c2a18ec5817a 0x31ae3598c6b0d76 0x1e52763c2b91809 0x1e62764c8271396)) (q (w 0x274c765c82b1396 0x1bba4e9c5db1d92 0x22d44ec87f30396 0x1bbe3a78829115a) (w 0x3012764c2b90efd 0x3b363f887f5133e 0x127426585b304a1 0x2d6c5e4831f0796)))) (q (q (q (w 0x1aec05e8c6b0282 0x2d0c4d38db08b67 0x1b442f4c6b8796 0x3b1422987e90e8a) (w 0x1aec05e85b318d6 0x27264ca89c88fd3 0x20a43ae826b13a5 0x33cc2d549d39392)) (q (w 0x198c46a8ecd1cde 0x33ce51685db05a2 0x1d3c434806d0fe5 0x93412a8cf31cdf) (w 0x105c20d89d303c2 0x32c07183af1ca6 0xbdc5178b43163e 0x28b43f48db105e2))) (q (q (w 0x1ec00884531d8a 0x1aec05e85b318d6 0x16b2229c5b30a6e 0x1ae446a84b70cf2) (w 0xe941d3865f0cc6 0x133c0ec8b4111b6 0x2aec2d9c26b0bb6 0x19147568879091e)) (q (w 0x251400f800d0d66 0x1cfc437807b10f6 0x2bac29c88751562 0xe40058a93196e) (w 0x114c549853d08a6 0x105c1e18ba08cf3 0x1aee0088a5b1646 0x298c2c881391ca9)))))) (q (q (q (q (q (w 0x364c1028d6f1522 0x1ec2a0891515d6 0x1fa633c80bd08a6 0x114c4a2caeb1229) (w 0x11f443049d38cf2 0x2a444a24aeb9106 0x114c3f48543027a 0x1fa63598679017a)) (q (w 0x150c4a2c00d18b5 0x2e862298679017a 0x7ec1488cc5001d 0x2e846aa8cdb14c6) (w 0x2c3f4891513a6 0x19e403d8011001a 0x2e8657989d28fd3 0x1fa42578a7b128a))) (q (q (w 0x19e405e84530d66 0xbc42958b068fd3 0x221c23e886498b7 0x2ad401a8ca898d7) (w 0x274c5468a9104d6 0x1ec5428679017a 0x31ac178814508a6 0x19e405e86bb0a72)) (q (w 0x2a444e94ca988a6 0x14e45758ca9027a 0x1fa433c80bd08a6 0x12a42578ba09953) (w 0xbdc1eb4ba19952 0x106c2898b2306ce 0x23544d78a3319fe 0xa4416886630cca)))) (q (q (q (w 0x32e41298a2d04aa 0x24544e98c590a76 0x25145428aeb18d6 0x2c2ed87e91742) (w 0x114c03d8011001a 0x1d0203dc679017a 0x11f451d47e988fa 0x39b473449d39452)) (q (w 0x50405e80110016 0x2f2421583d7063e 0x1ec5ad800d08a6 0xd8c1cd407b8cf2) (w 0x9dc21c810d0672 0x1ab219cc22b0b62 0x176c33b893d170a 0xe3e4ca838e88a7))) (q (q (w 0x3c233ccd350efd 0x17dc10a867500be 0x1a409280cd0c76 0x393c1c781bd050e) (w 0x21543ea88b7132a 0x1d443fa87991146 0x19e44ca89bb115e 0x23741aa8403083e)) (q (w 0x184432f896111d2 0x17e2ed82d10cc2 0x65c02f81851539 0x25bc2298045002a) (w 0xb44137832b0cc2 0x28b434e82fd05fe 0x11b42268a550736 0x122c079845f08de))))) (q (q (q (q (w 0x176c12a822b0672 0x2842a9807b0462 0x18d432b89490162 0x15bc1d7856b0ae2) (w 0x25c42ce405f8d66 0x44c22d846f090a 0x398c5998d1b022a 0x18d403d805f0496)) (q (w 0x1acc2b586570162 0x2f64493838e80bf 0x3c63a788c31052 0x109416886950805) (w 0x1fca092c5db04d6 0xbfc535812501e2 0x2954242839b0b72 0x25241d7856508de))) (q (q (w 0x2b2c22e845b145a 0x90c1aa80e106c6 0x17c0f08205020a 0x18d405086b300f6) (w 0x28ac1cd405f8162 0x1ac419380e106c6 0x150402f40f185ea 0x17e03d80b101e2)) (q (w 0x2544065846f1391 0x19dc08281cd1446 0x3c60f089a50f4a 0x29e2092c0e101e9) (w 0x49403d8ea701e2 0x1acc373805f0a82 0x32bc23f87b080bf 0x388c2e240f180f6)))) (q (q (q (w 0x2cec6ae896f10d6 0xa9463a88690cc2 0x1d843c2881706b6 0x176c1aa847f10c2) (w 0x2aac3598aa703b2 0x62414e421580be 0x15ac2b88215064f 0x1b9c07880e10a86)) (q (w 0x298219cc05f0d66 0x21a42dc84850d46 0x15c4430876106b6 0x90c1aa821508fe) (w 0x2a9c0ec8339040a 0x1b9c078801701c2 0x17c5558a990d66 0xce60928a9a842b))) (q (q (w 0x1acc373805f042a 0x85629c805f80f6 0x27342b583f5167d 0x16e426682550486) (w 0x17242b8851f0b6a 0x1ae44b7860b0b8e 0x197c330866314c2 0xd6c4ca8bcf10d2)) (q (w 0x218440b886b0f0a 0x11fc42e882d0f5e 0x11bc52a835503b2 0x116c57d8aa708be) (w 0x1141b280e1145e 0x28405880f1002e 0x29e2078ca990bb6 0x1ec103838f8a76))))))) (q (q (q (q (q (q (w 0x85455580f10672 0x264202fc07b00be 0x260c48d810508da 0x1b9c4d3807b0176) (w 0x318a078c3cb0ade 0xf2c03d80f10176 0x2d0c52d8c3481e3 0x269c07882e50d66)) (q (w 0xd5202fc05f0796 0x14e435980b11d5a 0xd52078c0391526 0x3c403d85411d4e) (w 0x2cb2078c0391526 0x9ac5a0421589ce 0x3c219cc5db099e 0x122a1fac05f0176))) (q (q (w 0x10ac34e44539282 0x81c1e7856e8b3b 0x46c15f8cbc8c77 0x2d7441546579282) (w 0x209440d877f1046 0x159424586571392 0x28b420481e103fa 0x150429c839b14f2)) (q (w 0x32c6928a411306 0x18ec68e891500ae 0x1ec02f803901e2 0x3a6c20b465787ea) (w 0x1e5a34ac4870912 0x1a7641488b513da 0x20844cd826b0211 0x1f04420876b114e)))) (q (q (q (w 0x22c44f68792924f 0x1a7449388d9104a 0x10c424283890a26 0x104c48d85710836) (w 0x51451689a70ad2 0x1a542a085390cae 0x2454692805700a2 0x8c42ed863b1a3a)) (q (w 0x290401c855300f6 0x195e02f80f107ea 0x2eb4594859d0ad9 0x1aca2cec207079e) (w 0x195e32b86958a72 0xb3446d8e190e6d 0x23662ed89810d3b 0x9ac519870d0cd2))) (q (q (w 0x106c2188a85151a 0xf3c68e8c6b15d6 0xfd401c80f118c6 0x1c3602f865700f6) (w 0x4841288cc504ed 0x236432f86b91346 0x15428d8a8504d6 0x295407a8bb51956)) (q (w 0x31ac575848b0a86 0x318c1e78d1d0786 0x326c17882ff0072 0x195c3868417064a) (w 0xfd402f80f100f6 0x2a14750814491b3 0x249e20d8431085e 0xafc0908a6304a1))))) (q (q (q (q (w 0x144c35c85d31346 0xadc1688cff0cbe 0x16f46558a8504d6 0xc945da82f11936) (w 0x249c20b848b05fe 0x7f42b28a8d145a 0x176c29d8ea714f2 0xf3c1e18c6b15d6)) (q (w 0x1ec1fa80f118c6 0x7f646c805f0cae 0x2474192870d082d 0x1ec1fa80f103fa) (w 0xe3a0fec05f0cae 0x318c0fe86b30ace 0x195c03d83f501e2 0x80c5ca405f80be))) (q (q (w 0x7f638f891881e3 0xe3e00980e71969 0x11721fac54118fd 0xf1448d45679966) (w 0x37721e2ca410036 0x254422a83c10816 0xe561ca84548caf 0x195c22d80e707e9)) (q (w 0x2574009807b06c6 0x6cc72d465788de 0xf045b885350232 0xd12386c46f15c2) (w 0x377a275c4eb007e 0xd7c22a48d98862 0x249e1d78c849237 0x33c24b8c42f16c5)))) (q (q (q (w 0x9ac19c85a903b2 0x114a4c8c4cf0bb6 0x10424e4caf91292 0x2b324e6c2e305be) (w 0x2a8408c81b30f3a 0xc2429a49ed88de 0x23d42378aa113da 0x2fa40798a748613)) (q (w 0x176c2a0860d145a 0xc241aa848b1292 0x11bc4a8895d00be 0x11bc071860c9457) (w 0xf2606e83c88c1b 0x17c184860d1455 0x195c65b460d8a72 0x17c03d83f11d6a))) (q (q (w 0x2e9a306c60d0caf 0x298457c848b072e 0x17c32b88f50c1a 0x1836237895d12a2) (w 0x195e17b8381174d 0x30e42b380e11535 0x195c28185349457 0x18345158aa113da)) (q (w 0x27b603d805f08de 0x2d4c5b885031775 0x28ac4f6848b06fa 0x1ec02f846f0c1a) (w 0x27b623f88688a07 0x3ad407a4a3b90f6 0x2ce466b4a758176 0x174454d85b101ba)))))) (q (q (q (q (q (w 0x29845d4838106be 0x11bc515895d12a2 0x357c54d4afb80f6 0xdf45dd83651677) (w 0x140c57d848b15f2 0x11bc3068a751456 0x3452281c05f00f6 0x1836088810d04ee)) (q (w 0x3a944a8807b1abe 0x123c1f987c295f7 0x15cc28a85c3099e 0x1a4c35686710ce6) (w 0x176c49e8677125a 0x3841b1856687e7 0x1ec6af83f30d27 0x117c02f85030a72))) (q (q (w 0xfce03d8a7515f6 0x17c3e1ca5908b1 0x1ec1f98a9b01c2 0xbc41be877895f7) (w 0x21843338868967f 0xb1475e466788fe 0x199c08a811306aa 0x121424381d909d6)) (q (w 0x2aac194850300be 0x11b417e80e1154e 0x2a6c00b8afb08d6 0xfcc54c807b1abe) (w 0x38b2194c07b14ea 0x44408689a502de 0x25442a08a61021e 0x19cc24786b111ea)))) (q (q (q (w 0x19dc33885390d5a 0x140c02f807b127a 0x1e920b7cea50652 0x1b342b38de301c6) (w 0x28d43248713068e 0x14542a089a50572 0x1a0424785390d5a 0x19dc35686710ce6)) (q (w 0x1a4c22f8539127a 0x140c02f807b02de 0x25ec68e416f9abe 0xfc405d8431024a) (w 0x5be194807b02de 0x123c71182b90c91 0x2184433886b0f0a 0x1e1c592887c87e7))) (q (q (w 0x2a941f9847f0746 0x159c22f834706ca 0xfce0708aab08b2 0xfca2b3cbdf0759) (w 0x347c5308d19099a 0x5c0708aa714b2 0x1ec6af8a991536 0x5bc194850300be)) (q (w 0xf04577832487e7 0x10c46318ddf082e 0xca40b783f30176 0x5be02f807b0a06) (w 0x29cc39f80690b65 0x21bc55d838b0a82 0x21e429c8875091e 0x2ac443d864500be))))) (q (q (q (q (w 0x148a194c16f0072 0xfce53084370912 0x36ac1f982151391 0x37f43c38b5d10fa) (w 0x15041aa8a7301be 0x2aec436894d00f6 0xe429c88751066 0xd5210ac32902de)) (q (w 0x1ec49680f501b6 0x5bc10a8039195e 0x150473a8a78842b 0x3012194c0bb00f6) (w 0xfce45788ab1336 0x2ec03d832912f9 0xf9c5f84329842a 0x4c69283f48a07))) (q (q (w 0x1ec10a80bb0652 0x176c34e421580be 0x12ec5c68a328653 0x235432f86b9099e) (w 0x24448a43f58cc6 0x2ec6318d490a47 0x17c0b782151526 0x1ec53a405f80f6)) (q (w 0x85607086a282df 0xae44aa46499676 0x1e142b98b028d27 0x219c43588690ec2) (w 0x27b234ec35508fe 0x1a7634e8355084a 0x1a8e00b801b1535 0x206a358c0b518c9)))) (q (q (q (w 0x21aa47ac81708fa 0x307a4d2c88d08fa 0x216c3c2881708ca 0x14c617085309393) (w 0x1f0a4f6c53d00bd 0x42405880f30aa6 0x205c13582a507fa 0x1ebc3b0878510d2)) (q (w 0x176c1aa847f105a 0x76454984b10462 0x14fc5548aab154e 0xff602f8537154a) (w 0xda402c8a9d14b1 0x116c5b087c7167e 0x14dc1fe80e308b2 0xff6549805f0a7e))) (q (q (w 0x1926549807b0c91 0x2a6424583fd14c2 0x1f0e4f6807b0d46 0x21ac1358e231611) (w 0xd5423f8869102e 0x2af45c88b8095df 0x2a7414b8185058a 0x14dc29f82050e76)) (q (w 0x11fc721473b81c6 0x11bc22f85db1c8a 0x3af414f89351526 0x73457780e30e76) (w 0x176c29f85371552 0x117c555805f00f6 0x27b452a8a9308de 0xa9408449358f86))))))))) (q (q (q (q (q (q (q (q (w 0x19e441687af0f0a 0x28b45528aa908fe 0x1cec1aa857104aa 0x16ec2a985370a7e) (w 0x10dc2718a690b6a 0x11b423582fd126a 0x176c3e1845f08de 0x2a4c02f84b10462)) (q (w 0x1ec4f686a31532 0x19fc249804e8213 0x11a4726863d0d6a 0x25bc4d78e43148a) (w 0x199426c857d0d9a 0x247c4aa865f0cc2 0xae40ec88db180a 0x1e14553826b084a))) (q (q (w 0x2a4c21d85db0ec2 0x2a94416885d1556 0x13e23f886b1c46 0xb3a249c91b1a59) (w 0x42233fcbcf1d92 0x1ec69246a382de 0x14bc6a082be8d6b 0x38ba39dc5d10baa)) (q (w 0x14cc4e4819708fa 0x15c02883890a26 0x15f42bf8a87122a 0x1ad439d89a50b3a) (w 0x296c1b780bb00f6 0x14dc53d83f11aca 0x16ac2b8866112de 0x23542d684d909b6)))) (q (q (q (w 0x14fc51682d10cc6 0x9ac20d85db00be 0x2a14635848b151a 0x27b435181091662) (w 0x19bc0b8810a8b3b 0x1d0235ac82d10c6 0x1cea3e1c47d0746 0x15c42ce89d31a4a)) (q (w 0xb4433188d50b56 0x1ec2ed853f145a 0x359452d841b0176 0x9ac53d805f07e2) (w 0x2cc4542848b151a 0x16764f686a30212 0x11f42ba85770d69 0x6f46758dc301f6))) (q (q (w 0x136426d85a70b56 0x1cee63585db0b5a 0x1f863f0847d0fc9 0x27223f4c7e90e79) (w 0x1ba440d491b9c46 0x246c23e83a3110a 0x4c3e387269237 0x246a393c0bb0826)) (q (w 0x24cc48dcc6b0bb6 0x1c6c3348328923f 0x3494128891b04aa 0x1fa429b8c6b0992) (w 0xc544a089a500f6 0x359405d8485082e 0x29ec02f810907e2 0x4264f686a30b3a))))) (q (q (q (q (w 0x16763c2847d0f11 0x2a82351cae30e59 0x246e2188a5b070a 0x252452d83c316bd) (w 0x27262448108926b 0x14dc3938b5307ad 0x272420981090a7e 0x5be02f80bb02de)) (q (w 0xea464a831b14c9 0xfc405d8d6502de 0x5be084805f0962 0xdf45a985371775) (w 0x42402f807b1456 0x424243816f1526 0x3a4a0b7c05f0a7a 0x91407a431b9d6a))) (q (q (w 0x16d407085630996 0xcfc19b8d9b1536 0x192469683ad07a2 0xc6c244853707fa) (w 0x5bc084805f00f6 0x17c29e8109090e 0xb4448f89a48637 0x94468b8255160e)) (q (w 0x14dc26481d904a6 0x349417e8b350fd2 0x2ec48e84130786 0x29ec54989c918d6) (w 0x5bc084807b0bb6 0x17c18d80391aca 0x2fd202fc05f0a7a 0x484265407b8bb6)))) (q (q (q (w 0x176c4dc85c48213 0xc6e5aa8ae082df 0xff65b88b350e19 0x2cd4144816d17b9) (w 0xc1448e428986fa 0xa244ea82fd0df2 0x296a144c57303de 0x315a182c2e106b2)) (q (w 0x201a324c25f0256 0x17c405875b0672 0x1c9e1b1838e8e1b 0x104248fc1d91681) (w 0x26e61cc891907ce 0x10c459883950635 0xbf24e4c9510796 0x10c421788a110a6))) (q (q (w 0x20240ba87d893db 0x2034407877d100e 0x5d602f880b1022 0x269c52d8c0905f9) (w 0x10c44e64a2b8796 0x2a6e187894094cb 0x17fa4e3c5db138d 0xfcc4564abd9b16)) (q (w 0x1ff460c873487e7 0x22ba577c05f15c3 0x2bee455878f1d8e 0xb844c180f308ad) (w 0xe8c3744b0385c6 0x1ff440487350fee 0x2552584c80b1022 0x7259dcd851c0e)))))) (q (q (q (q (q (w 0x7bc4154b3f9b7a 0x3b342d58dc30ae6 0x3b2a5aacaef0bb6 0x16ac5aa8dc30ae6) (w 0x198c46a8e6f1d9a 0x38c57789d705a2 0x3d451685db0196 0x235c1944aef8836)) (q (w 0x20a246bcb3b1466 0x22fc3cb8b5593f6 0x275c1f988d716b7 0x17c06580e31612) (w 0x106c577853f01ea 0x102c07983e895df 0x324c73c854e96c7 0x176c0de8dc31c72))) (q (q (w 0x1fc464987da96e3 0x153445d47db96e2 0x48426584cd0b5a 0x254c46a89af0fb6) (w 0x197c331866511ba 0x28b457089d705a2 0x127402f85db0a86 0x7641d183388fb7)) (q (w 0x201c39a875b15c3 0x17c40587fd101e 0x1e4c4fd882496e3 0x27ec4104ba19172) (w 0x2d6a5f4c8ab0f1e 0x198c46a8be91466 0x2dc44eb8ba10652 0x32c07187db0a7e)))) (q (q (q (w 0xe04384845b0812 0x2d8c5778a130a26 0x2c0c215841b14b6 0x16ac4ae8d728fb7) (w 0x358446d866311aa 0x46c44c88a10e8a 0x176c3ed811d022e 0x317a3edc41b00be)) (q (w 0x38c06e8419193e 0xf2c4d383e916c6 0x1a4a1f4c05f0fb6 0x2a1a3edc9a513a6) (w 0x2bbe00880170036 0x2aca5b1c9fb102d 0x15dc42d88630d6a 0x360c3e180f90aea))) (q (q (w 0x1f8414f854f0e76 0x284c29f85d50a26 0x2bac26d84d90ae2 0x28cc2d685ab0b4e) (w 0x1b3430888d5135e 0x1984331866511ba 0x31ac0ec88db0cbe 0x10ac20d85db0fb6)) (q (w 0x275c3f4859d150a 0x296c1b7805f1516 0x1ad61f48a7b15de 0x245a39dc46519d5) (w 0x1f0c74c4ab38256 0x2e862ed854f0b92 0x15fc5d085150f89 0x1fa40ec82b90afa))))) (q (q (q (q (w 0x25cc5d784f88f8b 0x334221ec3df087a 0x281427c40018002 0x404b844101a6) (w 0x216c431843d00ba 0x153c3e1882d0f5e 0x2c1c2ea8513053e 0x13642b887c5134a)) (q (w 0x16b42d585a709b6 0x235430589af1466 0x1994366861112de 0x236c32f86610cc6) (w 0x1ad42a98c6b03b2 0x275c5778a5b06de 0x2a142ce8a8d0fd2 0x176c1f48a8b14f6))) (q (q (w 0x276a1f4c41b00be 0x33c433283a303b2 0x176c4aa82cd1452 0x38c46b8afa887b) (w 0x1ad617c8a2f1d2a 0x196c44c8ab51121 0x14dc29d86b514b6 0x196e4a8841b0bb6)) (q (w 0x2c7c52d83cb1685 0x22fa35ac42b12ba 0xf2c06580e316aa 0x203c3cb8b43145e) (w 0x10ac35a865b13da 0x17c1f48c1312a2 0x1f1629b8aea8cb7 0x236c33188d51466)))) (q (q (q (w 0xfa420d87e918d6 0x17c5458a8d04c2 0x1e321f4c65b150a 0x196e4528d730d26) (w 0x213c42b8ec70d01 0x292400880170036 0x1a4e237841b0cb6 0xf2c6f289a71491)) (q (w 0x2954130869308de 0x1a4e215846d13da 0x14544edc47d1109 0x20b2502cc6b1c46) (w 0xfa25a1c5db1c12 0x276c43143e9890a 0x2d5602f8c1293b7 0xae44aa8cef0879))) (q (q (w 0x153c2bb8d38975f 0x136c26c85ab0aea 0x19945a088d5135e 0x76446d83a30cc6) (w 0x2154451875110d6 0x2ebc46088b70faa 0x22ca5f4c5db1676 0x1a3c28a84911716)) (q (w 0x133c4b9816f0c36 0x152a5fac4a30b42 0x16a467785731b06 0x21145fa4c098bb6) (w 0x236c1d1848097eb 0x1e14396879103b2 0x116260cc7930f32 0xfa42454c1f81e6))))))) (q (q (q (q (q (q (w 0xae46b989ba986b 0x22943c680ed18cb 0x11ac17e84a9095e 0x2d5461a845f08da) (w 0x114a63ac3e9139a 0x273463a846f12ba 0x37bc6784c7587d2 0x10f40b785a11452)) (q (w 0x307e60f8412887b 0x222450e81e51d39 0x119426d88350f6e 0x171c2d484270852) (w 0xae42ed89d30fb6 0x198c46a866112de 0x17c545825f15c6 0x125c5f947db934a))) (q (q (w 0x25bc50285c898ff 0x167415c8ae30cc2 0x17c545825f0bb6 0x2bbc22989a5150a) (w 0x117c63a8a7b07d2 0x186450e4c9f986a 0x232c46487e11b76 0x133c29d84290f86)) (q (w 0x31ac0ec8a330672 0x23542e4853715d6 0x15f42bf86b912de 0x197c33086630cca) (w 0x2b8c4dd8a550fd2 0x17c545825f0bb6 0x167415c845f150a 0x2bbc22989a5186a)))) (q (q (q (w 0x327c63a8a7b07d2 0x2a8c328877887d3 0x18661f48a991526 0x2a9c1adc1d906b5) (w 0x11fc555804f0ec2 0x38c57a88d28ef3 0xfac22c8c130196 0x17c2458619078e)) (q (w 0x2a4c54c8aa30ca2 0x15c463f48d387d2 0x7644aa8a090cce 0x2a9c15c80ab084a) (w 0x97c23f87850ec2 0x30d623f886a95eb 0x186417b83e31a59 0x2a4c55186510916))) (q (q (w 0x1e1230cc3e91532 0x11fc43387fd16c6 0x32c0718c1303da 0x17c24583e308b2) (w 0x10943b04b639526 0x2ea45b182fc98eb 0x2a8c32888d30c32 0xfa61f48a991526)) (q (w 0x1e3c4538b0f0e8d 0x4ac20b88a91226 0xfc411d89170142 0x170c28a8e068c33) (w 0x304c2ed85c71c6a 0x2c3c40545c380be 0x2004404877d0e6a 0x15c42b581e10c32))))) (q (q (q (q (w 0x254c4b788d50b86 0xb4432f86610cc6 0x15043598145145a 0x117c1f485db0a7a) (w 0x186602f8c13090a 0x44608281111a5d 0x4ac32480a107e9 0x14f42a088af0fea)) (q (w 0x17c408825f11b6 0x186445e875103b2 0x2acc0a243f587d2 0x78432f854112a6) (w 0x1d1444c856b11b6 0x25042578805192a 0x17c2428c13139a 0x304c57146198d66))) (q (q (w 0x1c6c33488d380be 0x22ec3cb82b9146a 0x117c1fa88c3116a 0x14f430c88a087eb) (w 0xfa431a83f51282 0x202c55988a887eb 0x1e3c15c8ab68c33 0x186455a8883114e)) (q (w 0x16ac2b8856b03c2 0x198c4a9896f11aa 0x28b4168865f0cc2 0x14f43598541028a) (w 0x304c20d83e90bb6 0x244e02f83f50916 0x23542d6853d1aa5 0x1d4445e88db0cc6)))) (q (q (q (w 0x106c1f485db1226 0x17c1fa848b1826 0x245e58788ba9227 0x230c45a87970e9e) (w 0x17c60989131116 0x15a41c088ce9227 0x1acc31a8a5b160e 0x233e245895d0a7a)) (q (w 0x26c064807701d5 0x3d414f81f90196 0x5dc00482950c7e 0x1fc0f0816d13b2) (w 0x8e40de80650142 0x1d3c6e4800118ae 0x214444f87970ee6 0x16ac71a880f0fa2))) (q (q (w 0x235430588cf0ae2 0x198c46e89530c22 0x28b4168865f0cc2 0x296c1b78541028a) (w 0x304c489895d0a7a 0x18d41fa848b0836 0xfa402f85db0aa6 0x22cc58788888013)) (q (w 0x13542b98cf11b0a 0x145426789c680ef 0xae470387910f1e 0x12e203bc0771376) (w 0x197c2d986b9025a 0x22bc46d8d53091e 0x204445b8751117a 0x14f403b88c11146)))))) (q (q (q (q (q (w 0xfc41c5845f14aa 0x3b32064c05f1826 0x2bec59d8ab50a82 0x324245841b0a7a) (w 0x241f4805f1826 0x1d3c4eb89168193 0x17c407888b0f2e 0x32606488b51186)) (q (w 0x9d432f8c7b0735 0x176c2a087ef0256 0x2a820fcc05f1016 0x22a424781f90702) (w 0x7e645c88b10e96 0x15dc33781a70215 0x1fac26c84db0aea 0x21043e087471156))) (q (q (w 0x28cc2d385ad0f1e 0x198433188d50b56 0x69e2ed8a2d05a2 0x1db44538ea10fd9) (w 0x134c0bc41a7834e 0x12e405183f583ca 0x123c63981bd0472 0x1d3c4568dc90002)) (q (w 0x22d445f87730f2e 0x203c3e88851113e 0x23744a986b90c16 0x197c33181a70fe6) (w 0x7e42a08a2d05a2 0x296c29e836f1826 0x176c4a084530836 0x241f4863500be)))) (q (q (q (w 0x29c63940018192 0x1d140ec85b3025a 0x201424f85db0ed2 0x2264064c48f00be) (w 0x227429e8891034f 0x2400088a1112a 0x61f483f10716 0x1da004c0b317c1)) (q (w 0x1e4c45e888708ca 0x446083811083f3 0x1db43ba89210ed5 0x1d44699872c89ab) (w 0x14e4000457599e2 0x24088400187d2 0xf1605983c48223 0x201445289d718c9))) (q (q (w 0x11ac3288a2b0f1a 0x39dc245845f08da 0x41f4863500be 0xc14524894e8aef) (w 0x15dc00083e90c6a 0xe2c0d38894860b 0x1ad429e889107e2 0x984349889d0cb6)) (q (w 0x2284402876901da 0x106c18284a9095e 0xfa431a805f0aee 0x49c0ab40018002) (w 0x7642148a1d0076 0x191455d8a33099e 0x15fc2be85c90a7a 0x198c4dd896f11aa))))) (q (q (q (q (w 0x21f446982b90cc2 0x20cc43d873f08a6 0x25343d988310f0e 0xfa42ed80391296) (w 0x17c609845f0002 0x3a8a01dc48b14aa 0x214c3ef8d110a7a 0x5c00d88330a82)) (q (w 0x55e00083e90022 0xae45048bf30cb5 0x22943c680ab084a 0x12bc43888a1100a) (w 0x39dc0ab86510952 0x122c6098a550076 0x2aea01dc00100be 0x55e33188d51466))) (q (q (w 0x106c4b4878711a6 0x21ec02f894b0076 0x24ec00086450072 0x69e1f480010a7a) (w 0x175414f81570599 0x250421c89690b1e 0x176c29e8645034e 0x252c01d841b07d2)) (q (w 0xe443d8833129a 0x1e1a0abc05f0002 0x106c43d89690e32 0x17c436894b0076) (w 0x401c815710f2 0xaf429c8a9482af 0x10e417b83eb0baa 0x20cc0ab893b1282)))) (q (q (q (w 0x17c01c894d03da 0x55e01d800107d2 0xec0008c310871 0xfa429c853d0d66) (w 0xfcc46b86ee834f 0x304c1f1845901c6 0x106c02f84850872 0x14f429c8541034e)) (q (w 0x55c01d800107d2 0x19f41f58918834f 0x69c237843905ee 0x55c01d800107d2) (w 0x2b2c0718c5e8003 0x222201dc05f078e 0x1aea0abc86708fa 0x69e17a82f10172))) (q (q (w 0xc1621782eb0222 0x5dc0368e0d050d 0x110427f43e9854a 0x21742b58097091a) (w 0x6ec036829f0b9a 0xfa447a829719d6 0x1b3430881230252 0x315c07e81e111d2)) (q (w 0x3cc503865f0cc2 0x1f8451688db0142 0x31ac20b89db1686 0x2e2418a85370a7e) (w 0x2a4c217805f1516 0x1fa42ce8bb508be 0x17ac0968238812f 0xa7c2c2805d042e)))))))) (q (q (q (q (q (q (w 0x39344b985d30dfa 0x33fc21385710a26 0x1ebc42d8a330b52 0x23544d7885d105a) (w 0x1f0c1d289530c22 0x197c33086630cca 0x76446d84cf0672 0x69c543804518d6)) (q (w 0xcac2ed85530012 0x2a4c217805f1516 0x1762de87e90b3a 0x123c3f0853b10c5) (w 0x1ae44d18b0b1b76 0x236c19c865f0f86 0x55c17f8c6b03b2 0x25c575805d170e))) (q (q (w 0x2a3422f8bb50fd2 0x2a142178b550916 0x4179805f1526 0x3a2414e882080bb) (w 0x1fac503844903c2 0x17c40388831152 0x146410b88ea812f 0x255c2d483a5084e)) (q (w 0x133c19c8a3319fe 0x1f643ee879b0fce 0x235402f87ef0fda 0xb4433289af0cc6) (w 0x1a42f541bb8bb6 0xe94067842712e6 0x202c38684491466 0x1e7c40188010efa)))) (q (q (q (w 0x17c0dd86490ff2 0x198c46a865f126e 0x315a0ddc5db05a2 0x17c40787f31b92) (w 0x1cd43248732874b 0x24dc04b83a50376 0xb4402280590cbe 0x28b40a4810d068e)) (q (w 0x29541d784eb0736 0x69c05080f308be 0x25c4520848b0822 0x176c217830f078a) (w 0xcac17a82f105d6 0x1742a085390a7a 0x25e02f80011826 0x145c4b980650bd5))) (q (q (w 0x2ad447c873f084e 0x29c43788310f66 0x29cc0e684f30146 0x2ac455d864510ea) (w 0x304c04b894b10f6 0x17429e85390a82 0x4195805f0072 0x25e0ec85ec80bb)) (q (w 0x22f47038d850b8d 0x6ee6f7886a834f 0xf1645c8b191049 0xfae1d182b90bd9) (w 0x1fc21f9c5750e9d 0x37bc7204439942e 0x15d40d38cff099e 0x19944d7866112de))))) (q (q (q (q (w 0xce2220c5db05a2 0x2b846c2444983b2 0xfac43e447d9452 0x1de460c81d910b2) (w 0xfae5528aa71556 0x1e12275cc3510f9 0xf52279c78708fe 0x15f622c857793fa)) (q (w 0x16165558d4b0cc1 0x163e43c847f10cd 0x38435985091581 0xc145268723062a) (w 0x17c1e580ef118a 0x10bc17a82f305e2 0x1e145148d32860b 0x10e603684388b4f))) (q (q (w 0x10e44dd806d133d 0x26bc6f744398aea 0x26ec33285a11b0a 0x306415c88d317d2) (w 0x17c60985750b4e 0xc40ad803e8b67 0xc542658417068a 0x11045a088af099a)) (q (w 0x21ac45e81d90746 0x15d42ed849d0b66 0xc1422f805f1826 0x1742178e770916) (w 0x10e42d340318002 0x21ac6a98dee82b7 0x25bc4d781a702b6 0x28b416886610cca)))) (q (q (q (w 0x15d401885370a76 0x117c02f8c130bb6 0x10bc73b848b060a 0x22b2018c00100ba) (w 0x287445a84d30a6e 0x172445d8a351bde 0x15e42bd896f135e 0x234c4dd86610cca)) (q (w 0x22fc3a787970572 0x21a43e888511186 0x122c22f83050062 0xcac2ed842f1cee) (w 0x17c0008c1300ba 0x199c50f8aa88063 0xfac0ec85370a76 0x28ec02f8c131556))) (q (q (w 0x2bd4027415b954e 0x153c1d187fd10b2 0x16fc55581d91466 0x117c245841b12aa) (w 0x17c60985db02b6 0x235415c8aa71476 0x234c33289af0cc6 0x13e01884f309d6)) (q (w 0x30144f0841b1991 0x19844b7804f0b1e 0x304c27582b911a6 0xc42798a3b00be) (w 0x56e3338872809f 0x28cc2b889190a6e 0x236c33188d50b56 0x304c2ed8aab03b2)))))) (q (q (q (w 0x39dc20d8a3b00be 0xc4553804f08de 0xc6000805d05e2 0x1044027c1dd0915) (w 0xc4187842f00ba 0xd6c3c741dd8002 0x1cb415c8e070f0e 0x7646c343058572)) (q (w 0x1d44187c8af117a 0xd6e15c8a34862b 0x361446a8d590139 0x26ec33185731ace) (w 0x304c2ed8305059a 0xc3c43e409d80be 0x17c6098575013a 0xc3e15c816e813b))) (w 0x21d21f5c6190fdd 0x7841f5443994d6 0xc142b88a350ad6 0xc16359805f0b86)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136353402126431),(4,133605160050835),(7,1026919682631073927),(10,1026919682631073931),(12,98967590600816),(14,80273610948624),(24,136353402175583),(28,14630510679),(29,8966135553749446443103),(30,16617053857904990317674203731435069449),(39,8080646797816732704966),(45,16616688715103144019930474951534026758),(46,136354073280607),(47,1499231),(51,123615579938415747535085574),(59,41875590789774393364241760081593204792),(60,1035947225669755014),(61,34760122465543010581405718),(75,37783101309053563100954641),(78,5111781311528205048246875840020505),(95,117659959222411),(100,4644971415486526349133484617547854),(114,990912328639144083),(118,1099011914909573335),(119,1094495120471548039),(120,626468388938756412872705859722),(123,80273610948643),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,1044962122311188519),(133,14905419600110310195234),(134,873791246241448070),(135,873793445264703622),(136,623996742166738281110864740486),(143,1026919682631073959),(146,14698070155),(151,10846928735012546469894),(152,10847144907794660253719),(153,411078048925814595148352666896638757109794),(161,819750800968704134),(162,133604085973038),(163,6715407572583371309190),(171,1089990970416447583),(173,614087780616310724727690485808),(180,9187577560622870315190),(183,4612208495364166615096),(186,5111766453829881993490656691740726),(188,2170465435547780508135207559380998),(190,163425616307353245215308726278),(191,2150183021712667094620374800023562),(192,2150183023526277184971203076702218),(199,837765199746654346),(200,1053937981860438154),(201,1053944578930204810),(202,1053944579064422538),(211,114857251112344407900029020),(220,5050919223809927375648787015418044),(221,111230473491368734230380561),(224,9298276039460415529135),(234,1441222257623244817),(237,1450158),(238,136353871954015),(239,12148154536),(244,12282183815),(246,117660227911766),(249,344407132008025972183677077369175869145223),(250,11289668611578937106450),(251,1089998668676251814),(252,5111766453829882002468718351474744),(254,626470808524556240240024060050),(261,950361788171845811),(262,1089971177462849682),(263,1089973376486105234),(264,52174511276858908223245567086349860904),(266,120960977576075),(270,34349280746259093481084544600124608639971890094150),(271,1139544860908798132),(272,126034796609696959604080660),(275,139102986346675),(292,824256598410469415),(295,11677712430),(300,16912490620),(313,16644513974),(314,1441222253261217809),(318,2332724719933924086383570313297926),(320,7505387856700126030729720984199195),(324,99564828066996069331043672682593621396523466228713564468758904887),(325,6973711534709368283305),(341,11585118260682304167978),(342,960671695881713977011655163933),(345,15089999657227509891106),(347,502287681838259554976542576677974474285126),(352,16912982202),(353,128106997809320),(362,80273610948675),(372,14499591248083033849922),(386,19084694380861533112475841661759487200281377559851348127350809),(388,76473708765677376149045455),(390,12027664488512367419398),(391,4612208495364166582301),(393,936862535504175239),(394,9298276032309361369175),(397,70730278001252020065517762),(400,1035945575865450695),(401,977398780709625990),(402,1035941177416278150),(403,842270998598467723),(404,1441254142924021816),(408,2329668603827925542803029412029136331589442111276283396130),(412,36574175471426184684109849),(420,2028466290842674116885172300431366),(426,14362820694),(427,6775141880085588885621298107613254),(429,14020088508102268911645),(435,73148720008353628869181578),(436,1053955576194228362),(437,1053962173263995018),(438,1053962173398212746),(449,8412701700842472407194),(455,8929210537655118815371),(456,76171514204267911373545639),(458,66499000725604620499034319),(466,614087779140183879364280451094),(472,133605831188693),(473,977398780709626007),(476,1121529912375042229),(477,13651113095330943262770),(479,12470404365078758055954),(482,599219198197234678021855846422),(484,120960977641619),(489,981902380739747986),(490,1089988771796639890),(491,1089990970819895442),(492,1089990970954113170),(493,921139219441970303187357696050),(496,1049465171377447046),(500,777492238728928285893882781713),(501,93700237342158465247608882),(503,1094502817254269082),(505,9298276038904283332624),(506,10505803156077882953738618019671408205123622682630),(508,139104060121269),(509,9335174031210079281335),(510,344406966300781603938085646908326355255490),(522,968389381894357081),(534,9187505488733838868674),(537,9187568539678377894089),(540,74962034928279074055643184),(542,500937519698341836231370195319592206172216),(548,36574175471426184683921425),(553,9335079440773289672898),(560,626472924476854024459007885506),(569,626468692609219500911581560987),(573,34760233285634986286137366),(574,5111766445363379420084786335784977),(576,11843372707404541722672),(584,194620672491619),(585,8634067138824709456011),(586,111829881547431942942285874),(588,1139547609419415733),(589,16242229475),(590,16242262243),(602,1035943925054292115),(612,1040450275608158358),(618,5111746645576305753665515534286872),(619,76473745605103084304244904),(622,13282160193960348811304),(623,297137347494716228791800496162),(624,891425031574052344718489354278),(628,136355080093896),(629,1135024767666978911),(630,128108541313192),(631,136355079848104),(633,117661569376284),(634,517286689427102108695301729244003095109658),(641,5111783788315420777692592579698888),(647,8670992152169519997106),(653,1139544311555612853),(654,7627107077052457967525339045756980),(657,118211661455507),(658,277331515939597768003812868140),(659,2515288693821595256373964144181282),(660,13429788193594314162220),(664,9187505489833484738763),(665,138554371817644),(666,130307833036972),(682,284757342233196325944452268058),(691,9298280542511763669196),(699,1089991520709935315),(702,8929215044004330766490),(705,13724918087124272185396),(706,794822190353185086298089291836),(707,10884029392041627942946),(711,1089988771393192031),(712,1139544311555596466),(715,9335169527061367193780),(716,1117027414004367540),(717,9298262528113656627335),(718,119860592631836),(743,9335174031210683580598),(750,28992077918),(757,14351864145614343323654),(759,14499438098204019736582),(760,14315123789751604543522),(761,2312442300355490579888528234397714),(762,14942159955973048975366),(763,15089733908562725388294),(764,15089887040847405711394),(765,616563056453391205876421378202),(766,101717040849064),(767,9187577553475574890696),(768,3547451),(769,4908912629093553817875230354702358),(770,3186959),(771,3318031),(772,3481873),(773,3449113),(774,9150458859502760444038),(777,14499591230488700059682),(778,127008090284167),(779,14794739135668052885538),(781,3187043),(782,1139547611231617208),(783,138551150149809),(786,3187015),(787,58639839069354977142194310),(788,3219763),(789,139104597278893),(790,1089970077414260850),(791,38689869442725882091987023),(792,4722636725238720970790),(793,11843327642267988451354),(794,13893132383),(795,3481903),(796,3547439),(797,1094498968694874259),(798,14647165200672710262850),(800,307042983687456028022492430370),(801,3318091),(802,1035947775424774239),(803,299616552599009877521965965362),(807,3547447),(808,1026942225773822146),(809,113643749955257344492765209),(810,1026919682631098536),(811,8929291605748087439565),(812,129361814882706616266219546),(814,80273610948709),(820,3547457),(821,842273196279382070),(822,2028448957264014187361744988487686),(823,14942313105852063088706),(824,1035908187906162790),(825,1089951383434608754),(826,15052993570294320398402),(827,80273610948720),(828,9297996746458153828408),(829,13429788193594314154028),(831,1441254143930900528),(832,80273610948636),(833,1135009922515615898),(834,3023183),(837,1540348726613663766),(838,3514703),(839,3187027),(842,15436898511),(844,14020628948305098539068),(846,623996742129835780815851347993),(848,11843233084270147420234),(849,175930249510928),(852,23287824478),(854,1053922586415644778),(855,1441220604195176496),(856,69521315270132644193656966),(857,15705358563),(860,3383655),(862,4722789871818260496410),(863,9187577560622266253494),(867,1859759),(870,3383659),(871,3416427),(873,264948790558054204299589271594),(878,284758853980834210783664201807),(880,136355885326525),(882,7516839983),(883,1094498968963309715),(884,4612194984014522048529),(885,122408203798455938494070850),(888,35063091988392191935791142),(889,35063092006408789468790858),(896,118761216123083),(899,7302553858654636807934968194465862),(900,130306826453197),(903,100949254004974105169363023),(904,4722848418613416312911),(906,25569525854),(907,2842959),(910,12359881541468409315402),(911,1103514963975757970),(912,101167352135815),(913,9298276039463033012434),(914,28455207006),(915,8929210537655454359691),(916,11585118278274758623261),(920,1026919683100868776),(925,8043708226386321072157),(939,80273610948632),(974,1117027414004408500),(976,819735405792378934),(978,837749804301860922),(980,1441222253462618141),(981,9003105606939157643476),(982,8633918497494601515146),(984,927821796849270862),(986,963869287847886934),(988,981864992377716826),(990,120960976576587),(991,626472924476817990714052501698),(994,1058465773024755807),(995,1053958323832209555),(997,38689574254271261716135983),(999,4612194984015461744688),(1001,4722875449006535180336),(1003,1135006073687965820),(1005,41875590750153054973469503417521250329),(1008,981897980142149678),(1012,119860592631824),(1036,113258086907965),(1054,9187577545778120958135),(1055,2170475350252355925755882562535503),(1122,1094495120471548102),(1123,11677868081),(1124,196819561537603),(1125,196819561537571),(1126,136347495833649),(1128,1445712661903589414),(1129,1441288228589789213),(1130,3449209),(1132,16711983319),(1133,1441214009541328913),(1134,3383599),(1135,13872496542763753201752),(1136,27717009502),(1137,1117021357562339383),(1138,4722911482202540408888),(1139,316949223900487379383126261798),(1140,3383611),(1142,3481959),(1143,38689869460746878073749542),(1144,5111781311528204660937307819016248),(1145,4464634545523806421080),(1146,981897980947456058),(1147,100615380738099),(1149,4612194984016132948048),(1150,38690090848697360352673840),(1151,11142297321521979711530),(1152,103366642720795),(1153,175929444204591),(1154,28723642462),(1155,4722789852024635015190),(1156,7516692539),(1157,100617260548135),(1158,13577380161132188794897),(1159,911162559004888571988586995760),(1160,8965991420966902775942),(1162,14429905050),(1164,1139544861848600780),(1165,626470808303195313005045358786),(1166,118211527385238),(1167,4722875446807511891985),(1169,9039481125595769438268),(1170,139104596893867),(1171,13651540937845836177511),(1172,108202661326189092844003375),(1173,1139547611231568050),(1174,963850593868234838),(1175,3481935),(1176,3449143),(1177,3121473),(1178,601708682971461244880112156866),(1179,3383643),(1180,3416379),(1181,1135026967227105375),(1182,1134987379708313724),(1183,28186771550),(1184,1139536064882999490),(1185,1544798451580813394),(1186,8929206034605582499975),(1187,16980418746),(1188,1026937277300465858),(1189,981902378725531702),(1190,125908712865887),(1192,14765744323),(1193,3383607),(1194,544999332492312632),(1195,3505129099475332309014),(1196,9150012935513577930774),(1197,777500098112323837167787278395),(1198,16980418780),(1199,3449175),(1200,3383639),(1201,120409141239978),(1202,75264118741673954950840514),(1203,2810191),(1205,38689869460746878073782314),(1206,76472970792326687394119834),(1207,3416445),(1209,14315123807345938333762),(1210,16980418748),(1211,133606032556210),(1212,14698373270),(1213,986407080079843475),(1214,7932924192900087103622),(1215,102814740168794),(1216,12550586507),(1217,14430003350),(1218,626472924144776597936163848386),(1219,2580791),(1220,1139547611231699122),(1221,3416411),(1222,1139544312092729548),(1223,1139547611231748312),(1224,7626810005897304618777007541059609),(1225,8929260079443331440723),(1226,16911933499),(1227,70375052902448),(1228,68725785362461),(1229,126456320278589),(1230,133053390143549),(1232,138554169442365),(1233,13208413754460270542886),(1234,1135026966690234463),(1235,16309330130),(1236,1035923583082487942),(1237,13825343535),(1238,16711983288),(1239,3481969),(1240,9187573052623585460403),(1241,94905289007684416478355482),(1242,3449203),(1243,3383667),(1244,5132029052161148215862786401099980),(1245,563013731270230072),(1246,3121515),(1247,1914089222441615402),(1248,1661892041892446258),(1249,102816753819802),(1250,124806851911818),(1252,9187573052074433929431),(1253,3505147117172510924826),(1254,14497276099),(1255,2028404384168011861222355525255174),(1256,3416435),(1257,76171255841751290015031391),(1258,13651153631026661179442),(1259,16643465271),(1261,1053962173397418079),(1262,120960977617083),(1263,11437445227251558113302),(1264,14020088512500852293692),(1265,14429667475),(1266,1261591),(1267,12282183827),(1268,13208332681418425950255),(1269,31435871654542306642878486),(1270,977399330868134008),(1271,309521584070567438007828676663),(1272,113643749955255696299327544),(1273,1139547611231649980),(1274,119861331779735),(1275,76472675234545006568734776),(1276,18136064262251954405949466),(1277,34760122461037761619271706),(1278,14698569875),(1279,136352528539703),(1280,562165746292053944971454513336003915743298),(1281,986406529451647123),(1282,8634058124472924086367),(1284,3505151620222382448662),(1285,1121515067961442473),(1286,111225898279992691517685777),(1287,3481963),(1288,139104060407989),(1289,76473708765686722736128212),(1290,11585073225236054728730),(1292,139104060145781),(1293,145657470096019569166547312004427082432546),(1294,2535581007851665260734022372622370),(1295,963883575726694417),(1296,977399329055998120),(1297,14698438810),(1298,3514715),(1299,108208048306936699987705926),(1301,73450324183883489157415106),(1302,1425457),(1303,129207314784410),(1304,401455),(1305,113643491664804369251631160),(1306,14020088508102268911676),(1307,3023191),(1308,9298001285247925584026),(1309,1117010369157464159),(1310,616559428347343398083389521968),(1311,12349530259),(1312,118211393167510),(1313,1094495120404332698),(1314,13577366650333239574576),(1315,3449191),(1317,118211594215559),(1318,8412710711340798935190),(1319,936862535503896711),(1320,563001634427650090),(1321,972895728220422279),(1322,14831837208),(1323,14698070163),(1324,1089988771729490066),(1325,1026940026482163906),(1326,968389382498336903),(1327,68916889258322026401718422),(1328,1121521666105114818),(1329,16644513965),(1330,16711868611),(1331,1026942225236975816),(1332,76171514204269013838266580),(1334,136903694032953),(1335,120960977551511),(1336,111834825621627465345155122),(1337,981902378188660782),(1338,120410953146502),(1339,69520134534379144305860742),(1340,8486326530506415587462),(1341,125908712800351),(1342,21270183513565901537836806884918157372),(1343,66526762164272),(1344,7464553207068291335794884162191408),(1345,4722875441308544245777),(1346,1117012568180719711),(1347,8043708237934213775455),(1348,9298280542513307254996),(1349,981897980679020598),(1350,119860592631832),(1351,8539496120686536751460354921783334),(1352,1094477526070509718),(1353,119861130412127),(1355,100617260679225),(1356,125908444364895),(1357,76472970801336635897733314),(1358,1094477526070542490),(1359,4612231017759880208409),(1361,117661570195551),(1362,1053959974374162527),(1363,117661569376272),(1364,963883581632667694),(1365,117661569515615),(1366,120409074057386),(1367,42041886285921169649914346473304637628),(1368,119861129502744),(1372,1121530462131003561),(1373,119861129642079),(1374,623997044361362754164160659656),(1375,963886330949066886),(1376,73450324125320197769977990),(1377,1094495120471548054),(1378,103366643761291),(1379,1139539913039519898),(1380,1094478076094898330),(1381,1094498968963555482),(1382,139104597270716),(1383,1121530462063894697),(1384,136905573990569),(1385,118211594494102),(1386,120410617782426),(1387,1094498968359362743),(1388,4612231017210527285304),(1389,38689094629935189986861085),(1390,69290938346567771454956415572857290778),(1391,136903627784342),(1393,175930249510941),(1394,120409141239986),(1395,1121529911972389045),(1396,13356005721448725102666),(1397,1035947774887903327),(1398,134702725243050),(1399,119860593451103),(1400,287236849347507371761057022026),(1401,1099011914909311159),(1402,337600488052839080034555697266544538738743),(1403,1121529911972421813),(1404,1139547610359202005),(1405,76171255895747755023990840),(1406,1139544861915447469),(1407,27918336094),(1408,4722929496601989464156),(1409,120960977658051),(1410,14765719633),(1411,9335151509363786055874),(1412,9298212968724600111158),(1413,13208413754460270772294),(1414,3514711),(1415,37783101309053011734274065),(1416,940909693458729988909940834361),(1417,1121530462131069129),(1418,69521167687175055829696706),(1419,68725785452592),(1420,34760122461037210118594582),(1421,4722789854223926706202),(1422,4722789853673566847002),(1423,626472622208501129054197973186),(1424,38689094629935189449990173),(1425,118761685926023),(1426,37783101295544413486030865),(1427,4722789854223926640666),(1428,133603012305043),(1429,69521204589670402503540930),(1430,1121523865061089449),(1431,9187577553475574882504),(1432,136903963369680),(1433,8486331036855090659496),(1434,15906570445),(1435,626471110608410154864590667915),(1436,116010826260627),(1437,9298248950787408068664),(1438,1139547611231781084),(1439,927821796849270831),(1440,4722875446807511892016),(1442,9187505488733436240066),(1443,70375052902456),(1444,1121530463070388391),(1445,76171514204267911373553831),(1446,1058466323049701515),(1447,76171514204269010885206166),(1448,120960977158227),(1449,14295900366),(1451,1228827),(1452,9298276039463032791218),(1453,614091406360364581020833865754),(1454,37783101309055213106495517),(1455,1040450275608510671),(1456,14295916750),(1458,118761685827719),(1459,102816753819818),(1460,1139531116543705242),(1461,896316943107276935),(1462,1441214006856900633),(1463,1666466560019808338),(1464,1117019165250281526),(1465,13318846477486608433158),(1466,599232499111769452597506064552),(1467,15089945614031377539106),(1468,103366642786331),(1469,120960977551547),(1470,297140974714950986839901093940),(1471,3039579),(1472,103916131229862),(1473,233104854622302),(1474,114852675792886373922201692),(1475,8929206035155875692742),(1476,8929264583050610270409),(1477,916177787583101432530488442964),(1478,118207567044679),(1479,1630361895557636173),(1480,1099011915244781735),(1481,571997214891525551191091675330),(1482,76473192009122789901680778),(1483,76473524199153047258488986),(1484,4722888963654916227154),(1485,1089975025887764626),(1486,73146911988722182323912850),(1487,8929066404872709161106),(1488,517290346629707933269834021073630450286621),(1489,1396214294534086678),(1490,226507985715248),(1491,8929215044004330766538),(1493,11806479223655571611689),(1494,1094493471136735379),(1495,343044839749772381210309884313701099962397),(1496,517282369375258677201055587897399556145186),(1497,1089990971021205705),(1498,138553297944777),(1499,1666466566462398514),(1500,599233709255209296722970951818),(1501,599233709292125307270466224332),(1502,1094477526137757862),(1503,136904768422005),(1504,972895730502123655),(1505,8929061901822569136274),(1506,9187568541327712297144),(1507,1099011913835569335),(1508,1040450275608289415),(1509,76171514204269013838307544),(1510,1441222257891827768),(1511,175930249535536),(1512,1121529913046376658),(1513,1139547610493149365),(1514,1139539913106481325),(1515,1139547609687875765),(1516,1441220604195102737),(1517,8929070911221921120426),(1518,1090000867967975594),(1519,1135044011537080521),(1521,247605539200129040543652315146),(1522,1135041812513849533),(1523,1121523315305275561),(1524,5111766453828996121889721175965725),(1525,221207),(1526,133604757094517),(1527,136903627743435),(1528,623997044361362754163825082568),(1530,152221325455680640922420853400898023092285180266398879889012260920),(1531,13355924648406880313355),(1532,1089990971155439762),(1533,1544798451580682290),(1534,1666466560019677234),(1535,76473708765685620539818156),(1536,12618090910408166268950),(1537,12618090910408166268998),(1538,4612231017210124402744),(1539,75264561522083467676434626),(1540,511845829245820097465450726435554071404600),(1541,104575551798932480008347677),(1542,7969961822627082592394),(1543,14429667463),(1544,972895730904776839),(1545,16644489273),(1546,1058448728716075162),(1547,100059182407697),(1548,9298212968718492172316),(1549,873792346357121158),(1550,995408229805039670),(1551,990912329042026706),(1552,2535600816102142132265419658395682),(1553,14020088508100255383581),(1554,1058448728715903115),(1555,14315123789751940145186),(1556,1441222253462593561),(1557,120410617757883),(1558,102816485294234),(1559,819754099772031030),(1561,981904030141407378),(1563,282280555164959807612756787240),(1564,120960977551507),(1565,1094478076094660755),(1566,1139531664621707437),(1567,1121529913046163637),(1568,113261911916591),(1569,70729097265498520043225243),(1570,103366643761299),(1571,1630433364417462314),(1572,35063091988392191936053318),(1573,1103514961828012178),(1574,986406528444915883),(1575,138551150141612),(1576,138551150141617),(1577,28714165179373609868795926),(1578,6899906535768877908119),(1579,3505133605823738855446),(1580,73147945028910507017592978),(1581,9335151508814030282946),(1582,873796744135131270),(1583,8966135548799832473746),(1584,28714165179367012799029270),(1585,8486470663288824971398),(1587,96218677297201),(1588,1094498968963571890),(1589,119860592771167),(1590,3367548648892260790728930442054176270729756678),(1591,73450582456316567458594962),(1592,8929066404873044705419),(1593,4722614207239979999254),(1594,927808049665204302),(1595,34760122465543010514051094),(1596,118207634554904),(1598,69823878766432928203858114),(1600,102816351084694),(1601,38690238422652148917862429),(1602,13651113095330943262802),(1603,111829918476942290041921591),(1604,113813011087441),(1605,76473487157030168680571050),(1606,15369437304),(1607,1878064824006098994),(1608,4722789847626051567654),(1609,11437499272096421175334),(1610,15369625702),(1611,4908912629093553817874680128938006),(1612,29922832695026112912244742),(1613,128107534688406),(1614,576512433108410385),(1616,1121530462130905270),(1617,134706416558269),(1618,995415378779332754),(1619,1117020816129319062),(1622,1139547611231699154),(1623,100615448510550),(1624,15705333967),(1628,873799495061913738),(1629,3505273217412187340825),(1630,1139544861848338604),(1631,1139531665762648237),(1632,1139539362880913579),(1633,130307833036971),(1634,101716571013289),(1635,1099011912761753775),(1637,128657693171867),(1638,968389380350853254),(1639,113262180384815),(1641,12322906976431257542726),(1642,6826115059173484216454),(1643,8634062630277010899082),(1644,968374534997622918),(1645,968374537145409671),(1646,824255500577489031),(1647,136903627686038),(1648,100060860170287),(1649,73146948904731627220058258),(1650,873796744336457862),(1651,70730720754632786724634790),(1652,118210050842763),(1653,119860592590895),(1654,128649974636591),(1658,5301985304),(1659,1139547611231781052),(1660,8486321992267675230262),(1661,1139513522210095274),(1662,792729753094529159),(1663,13577348635934797389872),(1664,13577348635934797389871),(1665,9335115476166841483452),(1666,9335174027362191507637),(1667,12765628834750780792858),(1668,4908912642396202648349302899409043),(1669,76171477315281164491440278),(1670,1116994968142667834),(1671,1117010367546597430),(1672,9150242661980829327447),(1673,891813343278465159),(1674,7158165463545855164550),(1678,6752183951195412414550),(1680,70428415467721786926940354),(1681,873798944500670602),(1682,118210050842758),(1683,1121514518809747640),(1684,58639839069350577686372486),(1685,8412710713540292042946),(1688,73146875099735434166681735),(1689,563013731270197277),(1691,13208386729564038815782),(1693,108202698242195238399959087),(1694,62128715694127),(1695,981899631557959818),(1697,9039994569494434865302),(1698,916151800548492185391416082482),(1699,9298194954321929101383),(1700,599232500292500697545736077446),(1702,9187577528183787217063),(1703,133605830647955),(1704,133602945056915),(1705,9298276032309361516649),(1706,7158165463547801387146),(1707,108203104088588605979025455),(1708,9150675058121249792105),(1709,9150639029324163661929),(1710,9335174031209609511092),(1711,14698340499),(1712,9150404814659709632569),(1713,136351186878542),(1714,13087727702),(1716,13355924648408021327914),(1717,9150688575523980214422),(1718,103366643605651),(1719,76171477315281164759916679),(1720,13651113095330339184727),(1721,1135043461781430389),(1722,76171477310752275358351477),(1723,4787228084062333391904306187575434),(1724,56826413437437686773571754),(1725,124806650757288),(1726,8412557571359201657000),(1727,76473745663672971553079447),(1728,1135041812513841332),(1729,1089984367172657233),(1730,1135040155125457008),(1732,15705333935),(1734,113643749955257346237980728),(1735,76473745663672971553325268),(1736,1094478076094898346),(1737,1094477526137757831),(1738,68915671629080378624761991),(1739,111229772163807112736407569),(1740,103367622207080622914215958),(1741,136903225057464),(1742,623997043402050974995499638963),(1743,76473708765685620539818161),(1744,4612231017210527318076),(1745,4929066279031579845472555744329754),(1746,9298280542513306992820),(1747,11437499272096421175318),(1748,1121521114201645228),(1749,76472970648196653763477643),(1750,1094495120404078731),(1751,98967590600728),(1753,37783101309055213106339857),(1754,833234658325659677),(1755,37783101295544413418922001),(1756,1103483621920702493),(1757,8486430115490425069607),(1759,1000352270272777460026809008157),(1760,8633913959255793655859),(1761,133054732320815),(1762,98967590600720),(1763,1035926881885814886),(1765,8966144560948835467414),(1766,38689869460740830558609487),(1767,1094495120404390089),(1768,1139544311555645621),(1769,8966176069101918019757),(1770,1441222257086529583),(1771,11437247068317056942099),(1772,7158165463547801428106),(1773,14362353750),(1775,16711983320),(1776,2031745),(1778,138555110088899),(1779,124806113878154),(1780,2434178864865948503441732438204450),(1781,6863017558368784269427),(1782,1914089222441812010),(1783,1657386792259280913),(1784,117653516001335),(1785,8966135553199758000274),(1786,38689869402176441069002778),(1787,70730056581773041457348762),(1788,13872496542763753201720),(1789,563012082136997935),(1791,8929061902373466005673),(1792,4125806661722910743014263376384913609589063714),(1793,136351656124432),(1794,549957784193497929607120731413282958934050),(1795,16912351293),(1797,6604510890821396422682),(1799,73450287285873046319087750),(1800,1441290427814051887),(1801,138555109081149),(1802,1139547609419653304),(1803,9335147005211651268781),(1805,2434178864865653283477311055216692),(1806,544997683627483183),(1807,8634098644228005576842),(1808,13208332681419566997542),(1810,138552290541615),(1811,1117005962520502327),(1812,1117005969499996217),(1813,5301985308),(1815,539769061058762446553242501160),(1816,33853022344527157685223464),(1817,126450682945583),(1819,931005871429762087546587136056),(1820,1053944574902657067),(1821,8670956114573656211590),(1822,1035889492785487943),(1823,579421832517504857892526833799),(1825,940910600817528768955568209980),(1827,626472924476817994559859818664),(1828,69521167673662056447795350),(1829,9298276039463033053394),(1831,9298212957725321977899),(1832,136353267253295),(1835,9335174031210347692199),(1836,38690090848697360352739384),(1838,69520577260745462375579798),(1839,38690238436166247341867100),(1840,981886983751221383),(1842,114855996206814692429742140),(1843,128658297176111),(1844,8523269561548874596490),(1845,1094495120403906699),(1848,873798944500695178),(1849,931007081019916737688244191288),(1851,139102919524560),(1853,134156727894211),(1854,284758551601751309691830812694),(1855,1134975281925677083),(1856,1035945570160394329),(1857,6937153602757642903437406078885910),(1858,111225787635561995961163824),(1859,1053959968669909081),(1860,1035947767908229147),(1861,7158178974346951868550),(1862,66527970402391),(1863,118209849516210),(1864,19084608424911073897227272737965378333444705984738815713230877),(1866,4929207435027467371293703472218306),(1867,1094495670428688586),(1870,1032477053826637493076628840473),(1871,15436898479),(1875,73450729886136376067539078),(1876,1035948324442980491),(1877,73148683042805687247913099),(1879,102814740168732),(1880,102814740168816),(1881,569508639874179046496250413171),(1882,986406528176316550),(1883,6752314572079763898519),(1884,1116995522328051832),(1885,6937183316948720518830955654995990),(1886,599229175598801197092744413318),(1887,5132029044302060292531397067882630),(1888,109412029908202684592807978),(1889,120410953179319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2954182831510f9 0x255a182c45f08de 0x21cc40383158156 0x7841f58a3309aa) (w 0x16ac2b8856b1232 0xbc4182848b0836 0x254c359805d0002 0x2354330896f0cbe)) (q (w 0x17c60982d10cc6 0x150451684390bb6 0x774018853d0a72 0x1dcc05583a48003) (w 0x17c609887b101e 0x117c04e8a54860b 0x106c5198afa813b 0x2354739809d0916))) (q (q (w 0x17c60982d10cc6 0x28b418280010bb6 0x774018853d0a82 0x2741848e76813b) (w 0x150451683050002 0x774018805d0a7a 0x17fc29b8a048003 0x26ec4b785710b92)) (q (w 0xb3422f8bb50cc2 0xae412e84311662 0x2a344d28a8b1526 0x17c2ed8a7b0b3a) (w 0x273463e40318002 0x320c552405d918a 0x17427984eb1556 0x176c29b853f145a)))) (q (q (q (w 0x36b44b18c5e813b 0x38ec08682c50d66 0x2b042c682710226 0x348469380f30b6a) (w 0x244e68965149a 0x27402f83cb01de 0x1214236846b1bbe 0x15c44dd410d88be)) (q (w 0x7762dd85b504aa 0x32ec29d8dbb1551 0xe8c3fe88591c86 0xb3c3348b250e36) (w 0x7742668aab03b2 0x13cc55384eb0572 0x29546ef809d021a 0x117c242846d08d6))) (q (q (w 0x31204ec05f0bb6 0x2ac12e810d8136 0x1ff43b0885916fa 0x119c19983a3105a) (w 0x17242e28a450a9a 0x19944b7860b135e 0xb3c28a86610cc6 0x14fc5168aab154a)) (q (w 0x2a9c02f85db0a6e 0x2a9a182c4f30572 0x26c01e4309943e 0x1ff201ec0c5018e) (w 0x31602f87ff08fe 0x31e3b0847f0ec5 0x21645be80ab0219 0x119c19983a3105a))))) (q (q (q (q (w 0x28d452285c50a9a 0x176c55581d90a2a 0xae420d8aa70aa6 0x198c305866112de) (w 0x9745718665135e 0x43627980c5018e 0x7b423f8dbb1975 0x14ec0718aa9145a)) (q (w 0x31c0868aa5145e 0x29841b78305018a 0x122c54c84eb0836 0xc404e8b3112a2) (w 0x42a9859f00be 0x25bc5c287908063 0x26ec33082b91c0e 0x202a04ec5db05a2))) (q (q (w 0x2004404877d16ba 0x117c02f809d04ba 0xc745b2410d94aa 0x3d406f8e4e860b) (w 0x2374050893d037a 0x4ac32f8c57060a 0x1d44457825d04ea 0x5142b8810d1022)) (q (w 0x14e42a08a2d0bfe 0x17c2ed80090a7a 0x377c52a8bb50062 0x2aea086c001090a) (w 0x97429c8875161e 0xc1649d87870e7e 0x2954086894b10da 0x43601c803100be)))) (q (q (q (w 0x252c43683051561 0x17c01c810d1662 0x28aa086c0310002 0xc16235846d0c6a) (w 0x202c15c85151479 0x95412e88090efa 0x32ea04ec05f013a 0x22bc3fa83a58256)) (q (w 0x15c404e881110fa 0x14f451686b30d7e 0x117c2428a55060a 0x4342a0853900be) (w 0x26b204ec0310002 0xc1608e811704e2 0x20243be89b30fed 0x1d4c4d9875c87d7))) (q (q (w 0x100c1f580ab0eda 0xfae02f88e912c2 0x176c1f5865f0cfd 0x1dd41d288ae87d7) (w 0x28b417f83eb1022 0x7b41cd853d075e 0x14c406580e308aa 0x106c21b81450bf6)) (q (w 0x274598848b12a2 0xc408685390a82 0xc602f8001060a 0x174c08c85010a69) (w 0x2b4465086bf04e2 0x17c24284770c3a 0x8a4540409d8b12 0x38c3328d5d135e)))))) (q (q (q (q (q (w 0x2aac22d82cd03b2 0x144c1c0829f04ba 0x2a9c06280c714c2 0x2cf44f98a931546) (w 0x176c04e8b310916 0xc402f8001060a 0x43629e8694813b 0x162402f84850d7e)) (q (w 0xe9604e80310002 0x2622086c10d0f55 0x38c6588d5d044a 0x43429c89510bf6) (w 0x2cc424589f3086a 0xc42c4809d074a 0xc6000805f060a 0x17fa04eca051349))) (q (q (w 0x25bc2e4809d0a6e 0x2b8c4dd86610ae2 0x176c4d28bb50572 0x167453d848508be) (w 0x295402f8a8b04ba 0x23d40798d28813b 0xeec1d781ef149a 0x29ec4ed8543190a)) (q (w 0x26dc5758a9315de 0x1fa463588db0cbe 0x295402f8a8b04ba 0x5b414a88f4821b) (w 0x8e40de8c9303c2 0x43429d87e10256 0x236c32f88dd12a6 0x15c42e68c6b03b2)))) (q (q (q (w 0xc5c19d8aeb0b6a 0x11d44a08b871712 0x55c12e809d08ee 0x2bbc3f48a8b1526) (w 0x2954242805f14f6 0x4366f78748813b 0x176c15c8a351c86 0xe940dd8750874b)) (q (w 0x1984332896f135e 0x17c58483c50652 0x2f9465041bb9832 0x2c2412e81ba874b) (w 0x2e407985431a52 0x19442718c9b0142 0x133452a845f139a 0x11ac1d283051796))) (q (q (w 0x17c242809d08de 0x9742c282cc8377 0x13ac0628aa50572 0x117c2ed81bb09e6) (w 0x6ee04e846f14aa 0x1cdc40b8def1049 0x1cd46f7880a87d7 0xa5c1f544038ffa)) (q (w 0x100c4ab860303c2 0x176c1688665135e 0x202a21cca2d00be 0x1ff43be87351b6e) (w 0x14ec21c825d1022 0x138c64d80a101e6 0x133452a89cd0ca2 0x11ac1d283051796))))) (q (q (q (q (w 0x6ec02f848508de 0x49c65d41bb813a 0x1ebc4308859143a 0x25bc1d185c9105a) (w 0x15ec33081d9164a 0x26ec1668aab0af2 0xae412e832b09c6 0x13ac062858f0ca2)) (q (w 0x6ec55184f3154e 0x176c1828bcb099a 0x2954242845f00be 0xc4000809d08de) (w 0x2ac58c8816813b 0x31402f81ed08fe 0x49c071857c824f 0x13cc063858f086a))) (q (q (w 0x274598848b1526 0x9d204ec0310002 0x1dec247812b11a2 0x1cb43c887950f1e) (w 0x14f455e41bb8bb6 0xc431a843308a6 0x41828485013a 0x1fc1fa443980be)) (q (w 0x8e462b84b900d2 0x1ae4247812b037a 0x1f8c32288dd12a6 0x236c2a0853d0cbe) (w 0x14e443a8abb03b2 0x20c4437873f04ba 0x17c21c894b10f2 0xe452a809d0062)))) (q (q (q (w 0x2fc419d839a87eb 0x17c182853d1796 0x12141fa846f08d6 0x10e604e80310002) (w 0x209c415848f15d1 0xa5c1e288231042 0x2844ab860303c2 0x10e41a3845101ea)) (q (w 0x6ec168865f0d9a 0x1504516817504ba 0x2f2c1d284cd0a7a 0x17c2ed83050a72) (w 0x27401880010b3e 0x11ac2378a55090a 0xd6c415417587ea 0x6ee3bf8823104a))) (q (q (w 0x5c40f284d30215 0x6f411c84b90bea 0x23744a986b90146 0x197c034806518ae) (w 0x2aec168812b091e 0x14f45168a730c8a 0x20c43d985db0a82 0x252c12e873f10de)) (q (w 0x21e443a805f0072 0x27401880391562 0x19600081751662 0x17c1828531174d) (w 0x122c21a8b31013a 0x194018800102ea 0x121c000c09d0a72 0x41ce84488063))))))) (q (q (q (q (q (q (w 0x2c645f589fa80cb 0x120446d409d91ea 0x1fa44eb817583b2 0x17c5458001073a) (w 0x41ce8174874b 0x31ac1d289a482eb 0x28462b43c593b6 0x540b581210992)) (q (w 0x76c1f488f5057a 0x29ec549853f0fc2 0x13342ce805f1516 0xe743f481d91682) (w 0x2a1c2ed8c6b0002 0x23a411786150082 0x197c5758d03160e 0x2446d8065070a))) (q (q (w 0x424487e9075a 0x31ac5778a7b1526 0x9cc02f8a8b04c2 0x284a1faca8500be) (w 0x45a983ad070a 0x276c01883f514f6 0x2a1a1e2ca8d078a 0xfd654980b30172)) (q (w 0x1fa44ed817518d5 0x17c5458a8d04ba 0x162465089f28873 0x2a1c3e384128883) (w 0x1126549843107ea 0x1ebc0f881e5139d 0x1a4036823b105a 0x1141eb84130142)))) (q (q (q (w 0x1f8415f84490026 0x55c30a853f0bae 0x254c2518b530882 0x26bc2a785190cbe) (w 0x44c4ed88db0cca 0xe1468282710292 0x2d0426685bb075a 0x41ce87e903b2)) (q (w 0x31ac5458a8d04ba 0x10c42ed8439134a 0x17c01883c51526 0x2bac493896480d3) (w 0x26dc2da857100d2 0x236c5a0865f099a 0x11040ab8c6b03b2 0x1fa412e8439134a))) (q (q (w 0x176c1e28431151a 0x276c5498001073a 0xc402f8a8b15de 0xe961d28c6a80d3) (w 0x764575810918e5 0x269448c856300ca 0x10440508a8d074a 0x2a4c2ed8bb3123a)) (q (w 0xc402f8a8b13b6 0xcdc19e833f05e2 0x403487e918d6 0x5d44d24109950a) (w 0x366c5d982550882 0xcf463587e90212 0x2a4c4ed803100d2 0x229a034c00100be))))) (q (q (q (q (w 0x7e445d410980ca 0x5d403b88b483f3 0xfcc0ec8b411aa6 0x17c2ed8c1303f2) (w 0x24d203bc001073a 0x41d484b1192a 0x42445a433d8c6a 0x7645a08d5302ea)) (q (w 0x304c000839d0bb6 0xe64208410980be 0x252452d83c30733 0x1a431a80010752) (w 0x1d141308174874b 0x201444a88a51132 0xe9602f83a51142 0x1dbc60984cf123d))) (q (q (w 0x176c3b9876b0e56 0xcf4000839d00be 0x1cb219ec069074a 0x4243a0875108ca) (w 0x17c60981f900ee 0x1de034833d0a7a 0x1cac3b789d7161d 0x1dd43b2876d0eb6)) (q (w 0x1de03b805f0ea6 0xea44c6895d1291 0xea44dc41f98002 0x1224018807700d2) (w 0x1943b440778002 0x228464a88990e8a 0x18d400080771292 0x133c322407780d2)))) (q (q (q (w 0xe742ed8b410a7a 0x76402f894b04be 0x455d80390e7e 0xe403b887b00d2) (w 0xcf629e806880ef 0xb3c12e82b90ea5 0x2914376866911b6 0x764000839d0bb6)) (q (w 0x17fc1f38398874b 0x377c4a483ab067a 0x1a403b84310c6a 0x36cc3c3433d8002) (w 0x21b443a8abb0e7e 0x26121ccc039067a 0x20cc1cc887d1282 0xeac03b833d129a))) (q (q (w 0x401c80690752 0xf2c24981108073 0x42438b030912 0x29c03340698072) (w 0x13740a789590146 0x11a433786750d92 0x69c21484270b52 0x25bc46a8be91b0a)) (q (w 0x1dbc46986610cc6 0x212444b87931c0e 0x219440588bb0f92 0x12c402f8c130bb6) (w 0x4244861500d2 0x3bc03440678e96 0x1a600084890072 0x34cc32f84691401)))))) (q (q (q (q (q (w 0x234c2478429084e 0x22e44548be91b0a 0x212444b87930ede 0xe421d80671176) (w 0x1a402f8c1307e2 0x194418d40679162 0x46e783cb1bca 0x19c45e40698072)) (q (w 0x1de19b841080cf 0x1d3445986e9104d 0x14542338bf4834f 0x10f44f084d90a3e) (w 0xe421d8c09175e 0x1d3a19ecc190572 0xcf41ccc8b5074a 0x41ce8b09034e))) (q (q (w 0x19844b7865f136e 0x19944d7866311aa 0x17c6098c1911a6 0x258c5cd829c867b) (w 0xdf41e6836900b2 0xcf4071845b08b2 0xe4000805f090e 0x22ca19ec06707e2)) (q (w 0x1cda1e1c74d02ea 0x291415383c583b2 0x1c2c4b789af0b8a 0x176c2b985ab0e0a) (w 0xfce28a8001073a 0x304c1f981750e9d 0x1a419e43f380be 0x7941588e9c867b)))) (q (q (q (w 0x146428b86750bf2 0x26bc26d85a10a9e 0x109c33086651682 0x2fa446d842903b2) (w 0x176c3cc87750ea2 0x1f5445b8001073a 0x97c46088a310aa 0x1a4033805f1022)) (q (w 0xeb2033c33d1186 0x403382f505f2 0xf0448d83fc80cf 0x25444ae831b0796) (w 0xe4000806708de 0xeac31a865080cf 0xf041ca40698002 0xea431a82fd14b6))) (q (q (w 0x1a603480010756 0x22420f2c0670072 0x3b4316853d0192 0x46c45088951132) (w 0x4742548117095e 0xe4033838b03ca 0x373c5ef406787e2 0x377c000846f0ca2)) (q (w 0xeb2064c431139a 0x104c079845717de 0x3246ef80690002 0xa9c03d41e58862) (w 0xcf6395873704ba 0x273417e837d14dd 0x45ef81e50782 0x3244e484311bbe))))) (q (q (q (q (w 0x105a1cac0670072 0x2fc453483950986 0x2f7c0f283c11bbe 0xe406489c90002) (w 0x339a0f2c0670862 0x16541388159198a 0xeb448c833f1b36 0x116c5f7836900b2)) (q (w 0x127402f80f3081e 0x40f2831b1392 0x10c46ef8069139a 0xda601c80670192) (w 0x9c430a84ed0b75 0x8bc15f8113021e 0x8540718d030ba2 0x297c4c2845b070a))) (q (q (w 0x2d4c1e68369123a 0x1a406481e50636 0x19c2188ddf139a 0x19e01c800100be) (w 0xbf2034c2b9012d 0x2a9a04bc8991096 0x3144eb80c982ea 0x7960338aab154a)) (q (w 0x3a04184853f1551 0x15c414f89550ca6 0x153c28985d10bae 0x198c33288d5135e) (w 0x2a9c46d806503b2 0xe742ed80c713ae 0x13ac5558a3b018a 0xc4033800103ca)))) (q (q (q (w 0x7841e38bec83cb 0xae45048b3b12aa 0x1dbc4eb80ab084a 0x19c43b80390f26) (w 0x25c02f880b1176 0x445e83a90756 0x97c405430983ca 0x38c412431b80be)) (q (w 0xf9c323896d03de 0x246418d88b90ae2 0x202c04b830903f2 0x21dc44c88bb1096) (w 0xc4033803900be 0x40f283ab0752 0xfcc4f788228613 0x19c0f683090786))) (q (q (w 0x1d1a18dc25f00be 0x152c51684cf0a7e 0x176c28a83a5148a 0x256a1b4c001073a) (w 0x16ac15383c70ae2 0x225474388231292 0x23a446a89af06d2 0xca432f86630cca)) (q (w 0x40f280670bb6 0xc401c89510612 0xe94395436984be 0x20240ba8734872b) (w 0xc2402f8c1306d2 0x5d64eb817486d3 0x17c1b48399101d 0x27bc1e143698612)))))))) (q (q (q (q (q (q (q (w 0xc2418d8c131a1a 0xc6e02f806703da 0xf0c68783f31011 0x19c02f8c130636) (w 0xc2218dc3690612 0x22d402f880f02ea 0x4220bac31b0e9e 0x7943a883090a7a)) (q (w 0x4260ba877502ea 0x38c0bac39708b5 0x79401880390212 0xfdc6d341098002) (w 0x16ac3ad87710eba 0xc6e02f85db0ca6 0x235418d8b5b101d 0x7b432f866312a6))) (q (q (w 0x32c0718c130652 0x7e42b883e712da 0x25744a889191292 0xea41d583090212) (w 0x402f803103ca 0x31da084c0670072 0x209470388b90156 0x79602f880b0ede)) (q (w 0xc520fcc3950ed9 0xcf40ec83a51b82 0x19c0f681f90156 0x1ba43fb41f980be) (w 0x69c0fc88090e6a 0x69e000839d00be 0x23043cc80ab1631 0x69c40887751056)))) (q (q (q (w 0x17c03381ed03ca 0x2a940648aaa834f 0x13ac03380c504ba 0x17fa064c067018e) (w 0x162c01d85b5097e 0x12244a889490792 0x41d58039090e 0x6c62f403b8212)) (q (w 0xea0f2c2e505c6 0x69c084805f060a 0xdf46fb403b8192 0x402f848708b6) (w 0x32601c80e300ce 0x38c064803102e9 0xee01c80010076 0x13cc09384410b1d))) (q (q (w 0x424000805f0912 0x31c01c803b08de 0xeac4c2406780ce 0x4244ae80010752) (w 0xe601c846f12a2 0xec01c80c900cd 0x13cc093858e8073 0x366c6dc85b48077)) (q (w 0x13cc3288001067e 0x31ac03287c480cf 0x2a343f48a850072 0x26c0f182208193) (w 0x38bc26887c48137 0x163413881490136 0x16d423285bf08ce 0x308c29081dd0b76))))) (q (q (q (q (w 0x2c940ec8ba1099a 0x10c401c8001073a 0x25bc3f4859d1526 0xb3433289af0cc2) (w 0x2a3412e82a70bb6 0x26e635805f1516 0x12442588c0f0649 0x17dc1d786b70ac2)) (q (w 0x3e441a8413082e 0x28c05380cb01a2 0x27ec64987290142 0x55c5d981ef00f6) (w 0x254c47489b70136 0xa9c166859d0cbe 0x23d4064843104ba 0x26945468a931516))) (q (q (w 0x13c4000805f0bb6 0x3bc088409b8072 0xd741b289a714b6 0xe44a88e970796) (w 0xe457a8aaa8213 0x7b42758a3b018a 0x17c018809b0212 0x202c14488b88223)) (q (w 0x401c895100be 0x5d629b8038824f 0x49c4c882891155 0xb3433188d5073a) (w 0xf041d785db054e 0x42448c1f02ea 0x1582093c03912a2 0x2c940f78c930966)))) (q (q (q (w 0x1d3c45f87971176 0x5d45b88127115a 0x26c1ce8c1f075e 0x1224088869d0062) (w 0x197c4db89530002 0x304c2ed82a7059a 0x30c03e412780be 0x149411e81d1034a)) (q (w 0x2e2c24889910966 0x25cc2d4861b0d1e 0x26dc46a860906f6 0x5bc213842912a6) (w 0x197c33186650cf2 0xae45718573180a 0x204c39b877f104e 0x49c41487f7103a))) (q (q (w 0x13c4000839d0bb6 0xfc404d843b0072 0x17c60981110d3a 0x158423e849080fb) (w 0x26dc1d786b70abe 0x34432f84590bee 0xb3405180a70196 0xa940f7807b13f6)) (q (w 0x1d443cc882b1182 0x230c40887d510aa 0xe427885db00fa 0x304c08880310136) (w 0x3442fb407d80be 0x28c05389cb0cea 0x1e34213842906f6 0x2a7c4dd816f00f6)))))) (q (q (q (q (q (w 0xa9c41d87bb093e 0x227402f880503de 0x22844528d73103e 0x44402f8c1300fa) (w 0x32c5a889d480f7 0x1d4c32f89cb136e 0x176c60982a7059a 0x17c3ad81ef0ee6)) (q (w 0x1ec3ba875d0ee2 0x1ee018809b0222 0x1f61e58431183d 0x119c33a83350079) (w 0x53c29081dd0bf2 0x2c942a78c23099a 0x25bc1ce85db03b2 0x26bc331860b0cc2))) (q (q (w 0x42448ae30cca 0x9742798aa71556 0x31840f1807d018a 0x217406280ab18a6) (w 0xabc23f87af105a 0x205c063807d09e6 0x1f427581ed08fe 0x1ec04d803100be)) (q (w 0xb041e081b8807b 0x10c45ef8c1f02ea 0xec03ec9510002 0x2a644f685b48147) (w 0x12bc17c82fb0956 0x28c06340a78b3e 0x1ec01e80a700fa 0x2caa01ec0310136)))) (q (q (q (w 0x1ee0008dcf0796 0x14dc032c06502b5 0x28ec5558aa703b2 0x3240188109018e) (w 0x1f6c635407d8072 0x9844d2859d061e 0x26e4e9805f1516 0x104c5ee818d07e9)) (q (w 0xbf41eb837d070a 0x2ecc5778a7b0072 0x2a12051c0011526 0x26e03e8a8d0136) (w 0x2e6c14e818d0205 0x2e44b1803900be 0x288c000891d0a1a 0x30e17e803901c6))) (q (q (w 0xe40718a2f1446 0x28e2064c3cd0782 0x32408e811b041a 0x11641e680e300be) (w 0x2aa2064c0e308b6 0x78414e818b00da 0x10944db885913aa 0xae446989550cbe)) (q (w 0x98401c84f3154e 0x163c51d8573018a 0xebc06480c709d6 0x26c071803108b2) (w 0x772018c03d00fa 0x167426682b90e76 0x10c412e81cd1682 0x2a4c5458c6b0fc2))))) (q (q (q (q (w 0x17c2ed89a5151a 0xc429d8001073a 0x117c033407d8072 0x15940b44067814e) (w 0x116c2868509053a 0x1ec275806708b2 0x38c5118a2f14c2 0x14dc053805f00fa)) (q (w 0x19e01c803d0062 0x2f7c2ff850312c9 0x45498aef0862 0x1ee01c8537014e) (w 0x38c51785670001 0xf4018806700f6 0x14e401c40318072 0x2a12018c031007b))) (q (q (w 0x2bac6358a2d0672 0x17c29b853b0882 0x2a340188039073a 0x19e0008489090e) (w 0x2a2c12e809d0b39 0x28a03dc15700be 0x14dc5d98b531a12 0x42448a930072)) (q (w 0x19e546806700f6 0x25440008dcf1d29 0xe4033846f12ba 0x19451d407b8062) (w 0x14ec2208a2d1556 0x31c033846f00be 0x1ec55380010912 0x19601c80310a6e)))) (q (q (q (w 0x31e43d28c970f41 0x3cc05c845b06ca 0xe4237805f0142 0x6ac5ee405f8062) (w 0xe0c0dc838508e6 0x247452f8b1f075a 0x25440008b531236 0xe4033846f12ba)) (q (w 0x116a03dc49b0062 0x3cc02f8ac70186 0x2d4c51683cd00f6 0x246c29d8537183e) (w 0x11bc4ae89510002 0x194018803900ce 0x2964049829c80bf 0x38c5d384590a1a))) (q (q (w 0x11bc000803b16a6 0x601c803100ce 0xc66d389871429 0x19402f8001018d) (w 0xe64708001807a 0xee2f285df1179 0x22dc4358d071119 0x17e73f888c807b)) (q (w 0x22ea032ce651109 0x1c42033c5df0bc2 0x458b407b875e 0x341c13f8a3480fb) (w 0x283c512871309fa 0x17845c1890511c2 0x24e1a680010a2a 0x317204dc2a700c9))))))) (q (q (q (q (q (q (w 0xebc56d409d8172 0x382c6d140a39656 0x1ec59540a78002 0x1aa401e40c390d6) (w 0x3161538e42807b 0x1e42063c2a7014d 0x2e4a049c7930126 0x453e40c9934e)) (q (w 0x44629f824e8213 0x25bc06a80930189 0x24e22f8aff018e 0xc92062c00100ce) (w 0x105c5da89151cc2 0x1c5404d40c78176 0x4033845f018a 0xabc06a80a6818b))) (q (q (w 0x19c22f8785024f 0x117c093879282af 0x4b464c415b80ce 0x31c25b84bb0efa) (w 0x35c290857f0606 0x2ec41e784cf01b2 0x1e3c05385c90b8e 0x1e041538bab1656)) (q (w 0x2ed429b878b0eee 0x117c09380c502ae 0x2bfc4b785dd0cd2 0x9e4033893f148e) (w 0x49c3cb800102b6 0xd5a053c06708be 0x42c44186430606 0xe84290857f0a6e)))) (q (q (q (w 0x2ec42e485c705ce 0x19a44b7868d1756 0x117c2ee8aff120a 0x1edc43f883509e2) (w 0x19c00082a710b6 0x29c062888b110e 0x14dc0008092814f 0x17fc15386988127)) (q (w 0x25bc6ef845f176a 0x29c049800115fe 0x3166ef85fe8127 0x15a2049c5e30125) (w 0x44206bc5b50982 0x3660008bcf039a 0x36206bc0d70821 0x14dc04d871b0cd2))) (q (q (w 0x26e049888708be 0x117c5da89230189 0x26c15388870bc2 0x24e00080a70126) (w 0x117c29b805f0079 0x404988bd0bd2 0x2ed40518798807b 0x22f42f4888d08be)) (q (w 0x12140008093007a 0x17e0008dfa807b 0x1e42049c34d15d1 0x26e00087111816) (w 0x2420980bb18bd 0x2bfc4c5809a8147 0xfa43a0409b8002 0x26c49c8789110a))))) (q (q (q (q (w 0x2a0c39e40a795fe 0x366000878510ca 0xebc1278001014d 0x29e00080c90a7e) (w 0x1d04088c4cf1bdd 0x1b8c4458883110e 0xebc00088e10136 0x36405386b30146)) (q (w 0x11d423b845f04f2 0x179c434409b807a 0x26e6f0809a8147 0x104c62f808b0add) (w 0x240c48482cc814f 0x42ee86691826 0x1e5c10e879281b3 0xebc2228c0b1d12))) (q (q (w 0x2ec20b841305fe 0x19a43818a4701b2 0x1774470893f1316 0x117c29d824f15fe) (w 0x14dc00485bd04f2 0x3784000803d0136 0x221c69e824e8013 0x43c482a50a76)) (q (w 0x2f02004c09b0012 0x734165409b817a 0x15ac12186be81b3 0x25042718c9b0d66) (w 0x16242da8ddf0c3a 0x55e01e8009024f 0x173c138850107f1 0x25040adcc9b0176)))) (q (q (q (w 0x162456885b51bbe 0xf400481570c3a 0x55e06486b28013 0x5a617982f10ad2) (w 0x2502053c157014d 0x5be4a38157885e 0x2601e800904f2 0x217c4d3807b1129)) (q (w 0x1ee0658914807b 0x37920bacc1305a1 0x35940f2418b94ca 0x261f882790012) (w 0x230a0d2c001132d 0x24a0d3c5e30bce 0x24e3668723091a 0x6ec0848713075e))) (q (q (w 0x20ac3bf88250572 0x6e60d388171046 0x6ee0008c13168d 0x387470941dd834e) (w 0x7740008e07183a 0x78c5e48d2483c7 0x6e429f814508f2 0x12145da845f0012)) (q (w 0x764351875083c7 0x381c2ee866905a2 0x40d38c1303ba 0x6e40f185430382) (w 0x21aa0dcc45f0012 0x131459541c19032 0xf941d8842b0822 0x1fda0dccbb50372)))))) (q (q (q (q (q (w 0x14ec063824f1c3a 0x2cac1e780010012 0x77629b8bb5090a 0x20920f1c3e51629) (w 0x6e4004882903ba 0x1774334817483bb 0x294c75341ed8002 0x7b40fcc0bb1522)) (q (w 0x14ec0a281a71462 0x2d020f6c485176a 0x7b40ee421d8746 0x2bfa0dcc1b90a6e) (w 0x1944b78001034e 0x22343c482b908be 0x34f40a240658372 0xae403288870a76))) (q (q (w 0x2ed40dc888d0f12 0x30c45b40658002 0x69e2f1888c8187 0x1cdc034c3a300d1) (w 0x208c415877f104a 0x7044dd41b9902e 0x7746998e2a83bb 0x15c426185bb04aa)) (q (w 0x2c3a06bc0d70822 0x1d843fe873d04ba 0x7763c2886310ca 0x1d244588d970b69) (w 0x110c2e3834d0ae2 0x199449b896f135e 0xae4167865f0cc2 0x240a0f6ca310002)))) (q (q (q (w 0xd3412e82618d42 0x1e443be87930ea6 0xebc00085e303da 0x349471280d703ba) (w 0x51421886150372 0x2ed4004845f0a7e 0x24cc6ea40d780ca 0xae41ad814503bb)) (q (w 0x221444381a70a7e 0x117c06b888d0f12 0x178c57f40d7976a 0x17a406141a78002) (w 0x11144c581a7117a 0x40dc86830196 0x16344b283af0862 0x259421880c50aca))) (q (q (w 0x221c03487408187 0x216c4468789110a 0x2422f80d70186 0x34f2061c065176a) (w 0x35e00088650382 0x69e3a3812b0e69 0x38ac15c806d0c62 0x35e2f18a3101ae)) (q (w 0x3892063c1f9018d 0x2ed40a280c701ae 0x158c288853b02da 0x299c23c8387018a) (w 0x14dc4b281e3079e 0x1942188ddf0186 0x60c3984065976a 0x30e14c829703fe))))) (q (q (q (q (w 0x31e0a080bd1521 0x1c4441140d79a4a 0x26f451a4145902e 0x15bc59189108373) (w 0x36a409d824a83c7 0x77451a41ed840a 0x7e62f1825883bb 0x2a3a12cc1890205)) (q (w 0x4ac405428984be 0x179c38842c19152 0x206c22f81271052 0x11d405383af1046) (w 0x29e40f815708ee 0x734144866305a1 0x4ac41284cf0607 0x14ec12785371042))) (q (q (w 0x1fdc41485e704be 0x56c2da43098002 0x16240adc61d159e 0x207c0ab89410612) (w 0x240328817014e 0x14fc70e824e814f 0xd2c33643098002 0x111422180d3019e)) (q (w 0x15c41ee8569075e 0x133c14485a9025a 0xc2435988611cb2 0x24fc57f88d51316) (w 0x1ff44a0832b10ca 0x1e1443180a31c52 0x1ebc42f885b10d2 0x19422f885d105a)))) (q (q (q (w 0x179c01e40a38002 0x24fa01ec8811142 0x1c4467543098002 0x429f824f19da) (w 0x55c06483af1bc2 0x11d423b845f007a 0x2e8a187c0650146 0x29342b7864f0142)) (q (w 0x117c38883af0bba 0x37c69443158002 0x15a459181e30dc2 0xe8c3a441e3949a) (w 0x22c43a484cf123e 0x76410e431b914e 0x220c4438741099e 0x22d218dc31b0e22))) (q (q (w 0xebc18d888b062a 0x11dc4eb854303c6 0xf40ab86b31bc2 0x29fa01ec06508be) (w 0xf405341e38002 0x100a01ec30f0146 0x202c2678725135e 0x378401e880f100e)) (q (w 0xc0a01ec001061e 0x218426787fd1b76 0x37844348e2910ca 0x394426782888147) (w 0x198c3728e330256 0x37844eb8a2d05a2 0x93c0518001049e 0x401e85370a76))))))))) (q (q (q (q (q (q (q (q (w 0x304c10e8734814f 0x201c40584cf039a 0x28c6f080a7101e 0xf429b853b049e) (w 0x435e403d8002 0x29e21881268147 0xf210ecd7b1c8d 0x2502053c065014e)) (q (w 0x12a42c4843102b6 0x19401e80a70b9e 0x20a42f38144807b 0x982053c169075e) (w 0x14fc064824f075e 0x1ec68340c98002 0x32471b8703126e 0x1d7413580a70ae2))) (q (q (w 0x208c41485e7069a 0x5bc4a08825102e 0x207c22f847708ea 0x2440d803d00ca) (w 0x364404d8c1a80f7 0x1b844a081571592 0x29e31d8af3095e 0x19405380d70d65)) (q (w 0x364203dc07b007a 0xada064cac900aa 0x2ec20b83eb05fe 0x208441284cf0bce) (w 0x16f40b78bad0a6e 0xf403d882900ca 0x26c692407b8012 0x29c254894102ae)))) (q (q (q (w 0x1ee01e807b00ca 0x16240b7883d1281 0x1ec01e8009103e 0x7b46bd40a780ca) (w 0x41c06482bb057a 0x2f1c1e783fb018e 0x27d412640c78b12 0x1acc70b8da90c3a)) (q (w 0xfec1028bc7018e 0xf403d80a70b12 0x28420a403d80ca 0x179c000890711ca) (w 0x2b5c3d082df13fe 0x78400880170036 0xb8c2b485710ade 0x15a42c4885305ca))) (q (q (w 0xb9417188150316 0xffa004c009007a 0x4223403d8002 0x1ee000844480cb) (w 0x1012053c0010885 0x420340c78002 0x516000840081af 0xe4a0abc0010895)) (q (w 0x44cc415b8002 0x5be0008ad882d3 0x23920c5c001120d 0x42ee41ed8002) (w 0xa260008afe84c3 0x1c9215bc0011209 0x457843038002 0xc560008b1c861f))))) (q (q (q (q (w 0x1b4a127c001049d 0x4528431b8002 0xce60008b208653 0x23ea19ec0011815) (w 0x4477434b8002 0xd760008b9886af 0x2c021b2c00111e5 0x46d043698002)) (q (w 0xe0e0008b1a86f7 0x13d21c2c0011705 0x43e543938002 0xe5e00087ce872b) (w 0x25aa1ccc00115b9 0x464843a58002 0xf260008b268787 0x34f21e6c0011c39))) (q (q (w 0x46fa43dd8002 0xfae00088f087d3 0x397a1f9c0011cb1 0x474143f58002) (w 0xfe6000868a87ef 0x3aea1fec0011939 0x447e43ff8002 0x600089f68803)) (q (w 0x39ea202c0cb02ad 0x9744f5440785ca 0x2c3406344158156 0x10f618380d68873) (w 0x137a221cbc50915 0x11162a8854f0346 0x13945f383230995 0x175c59a83ac8647)))) (q (q (q (w 0x112605e8c10888f 0x6240738c550385 0x114664d84ec8897 0x318a229c14d0379) (w 0x137a22ac00d096a 0x114c099445782aa 0x114e06f8c248267 0x1724239c0390e25)) (q (w 0x11fe01c865e88fb 0x692240c1770629 0x179c0004487853e 0x124615c8dd48003) (w 0x316224dcb0502b5 0x22414e44b39b26 0x2cdc16244b58406 0x7f424944bb9592))) (q (q (w 0x9320fec2c508de 0x15cc32944bf84de 0xe6c29c8cca8983 0x36c25982508987) (w 0x44c0a344b38172 0x18720a3cc4f18a2 0x28a264cd7f0f7e 0x1b412744d5876e)) (q (w 0x13761db815689b3 0x35a275c48f107d 0x24bc586815b0f7a 0x2e1a279c64b0c9a) (w 0x122c2378539024e 0x27346f08ddf1292 0x25242458a9b03f2 0x27340fc8de11bbe)))))) (q (q (q (q (q (w 0x7e429e8af8824f 0x10c409384f59bc2 0x17a404b41279bc2 0x2b440d5865489fb) (w 0x1764280c5b90452 0xbec2c984751986 0x7e41d583a909fa 0x17a445c45039bc2)) (q (w 0x21dc1db88868a4b 0x9c5b945358bd2 0x2c3425e870701ae 0x1bd437b835311da) (w 0x22a4247855b0636 0x212444b88871162 0x62013c8770f92 0x249465e85b90452))) (q (q (w 0xbfc01345679572 0x289403d80cf0736 0x159c2b8855b0dee 0xcac247831b068e) (w 0x221c45887931152 0x167c29a85e9012e 0x11dc23a845f02da 0x1492013c1f90916)) (q (w 0x1acc013831b9b1e 0x3784281848b08ea 0x14e429e81f9024e 0x14c1f0839a804f) (w 0x6d46bb853d0016 0x16e422185bb0b96 0x14e30e848b08ee 0x172c0da805100c5)))) (q (q (q (w 0x14c15e82990b72 0x11dc013812703b6 0x15040fc8de10916 0x17a400c40538a72) (w 0x17a450580968a07 0x321c5bf833c8acf 0x14c2b385028aeb 0x7e46f0847708ea)) (q (w 0x7e46f084990916 0x130c14c882480a7 0x254c32f82c9054a 0x93c516812b047a) (w 0x138c19d88a90a82 0x1dbc40580ab0b6a 0x37842ca822904da 0x21dc0298255004e))) (q (q (w 0x11d423b8097024e 0x7e424585e90f26 0x93c32789de8acf 0x14d406b85410d3e) (w 0xbfc18885251152 0x1dbc1a2898f0156 0x9bc0b281671016 0x21dc04b85670032)) (q (w 0x11d46f081270bd2 0x9540fc848b08ee 0xa54412431180a6 0x158414f82a503c2) (w 0x1a9433489b50592 0xa622b3c5e90d56 0xcf40658825057a 0x14d4247856700f6))))) (q (q (q (q (w 0x150451687ab0a4a 0x221c23a845f024e 0x7e429c88b10f26 0x22a429c86b30bd2) (w 0x9c6f085b509c6 0x25c188805304aa 0x122c23a84770bd2 0x159c19e457983f2)) (q (w 0x1446d5848f104a 0x14f403188b11152 0x76c51681b50a72 0x149429a82710a82) (w 0x15e42c485cb0b9a 0x46c2f488870f26 0x95418881190226 0x122c22f847700a6))) (q (q (w 0x9c6f0812703f2 0xea427a84fc804f 0x2092013c0270756 0x8a4281405383de) (w 0xc4656885b90c56 0x7e42c984710baa 0x122c4a8894889eb 0x7e46ef84f508de)) (q (w 0x3782013cde1004e 0x159e01384f5886e 0x3784237895d14c1 0x7e401382e106b2) (w 0xafc113856a86b3 0x316c2978b7b1962 0xbf4230858913e6 0x10d44a8895d174e)))) (q (q (q (w 0x9c0938de108de 0xd661ac81f90ace 0x202a1d4c3a909f9 0x158409581e103e6) (w 0x1a5c47689d1097a 0x1e460180330d36 0xedc454841b05fe 0x1494247839b10ee)) (q (w 0x1acc458824f1b1e 0x14f429c88a90a82 0x13f423b85e9110e 0x7e46f084350752) (w 0xd642b38027024e 0x98c0b8864083e7 0x283c16484ff04ce 0x156c37c86f50cd2))) (q (q (w 0x22c41db848f0de6 0x1f24443876f1152 0x15c414f85e910ee 0xe041bf85d10bae) (w 0x363c27e852506de 0x37843598a31086a 0x16f42a08539049e 0x159c013812703f2)) (q (w 0x14f40f9834706b2 0x49e2f48824804f 0x221a0b8c5e90f25 0x17a43b741f38bd2) (w 0xdbe5128d0686b3 0x2eea1d4c0e30f59 0x36246c7446188de 0x7e46f084350862))))))) (q (q (q (q (q (q (w 0x22a221dc43b09e2 0x20c0be452f8bd2 0x13fc140819d0046 0x1b7425e804708f6) (w 0x2124454848f060e 0x274434d8a0f11da 0x51434b898b02ae 0x17a4041c34d076e)) (q (w 0x14940db841b0a7e 0x37842188ddb0876 0x6765ab855482fb 0x2840ce853f0a5d) (w 0x106c21d852502fa 0xd346f084311bb6 0x93c2f486e482fb 0x2cf42bb417d82fa))) (q (q (w 0x6765bd89dd0702 0x27e221dc9430079 0x202c090825d03de 0x32c06e8d550386) (w 0x123c21d83af15aa 0x6bc29f852f060e 0x15c42d8829f0356 0x17442eb8525057e)) (q (w 0x106c1c08b3d1422 0x85417683591bb6 0x1b94127819d024e 0x11dc0be81f30bd2) (w 0x10c421a84f509fa 0x331a21dc1f91bc2 0x2e9c2c48d5d044e 0x1b94127819d0876)))) (q (q (q (w 0x13f423b82ed0862 0x7cc27a8de1086a 0x5f62f481f902fa 0x67601385e910c9) (w 0x93a21dc53b049d 0x22c427ac53b0dca 0x5f60ce817d0bd2 0x29a27ecb7f190d)) (q (w 0xc1c1db815b0e2e 0xd3429b88b08aab 0x136629f84d88acf 0x1d2c2bbc3070a5e) (w 0x1b421d45798bd2 0x334c2bec8b10af7 0x59c0d98d7a8aff 0x2cf44f9844115ce))) (q (q (w 0x149430e898f1b1e 0x37840fc83af076e 0x59e1f881f302fa 0x29c06984630cd9) (w 0x108c20f834902ae 0x35c01e80a50152 0x1a244c5895f02ce 0x2d4c0b8857f0d0e)) (q (w 0x1f2401385790e96 0xe742f488971092 0xd640f9817d0916 0x14fc29b87c681a7) (w 0x3542b3815682cf 0x1a1c4c58167024e 0x122c1ce857f02e2 0xebc2f481f302fa))))) (q (q (q (q (w 0x2cf41eb800d064a 0x247420983ad166a 0x21dc6f081f9082e 0x2d4c2f4874b01a6) (w 0x59e0be848b004e 0x2e1c5d984d90649 0x59c05c80bb0882 0x9c0fc874b16a6)) (q (w 0x21dc0be848b1bc2 0x140a0b3c5e901a6 0x11041dc826f0366 0x2e1c30e8b3d13e6) (w 0x21dc5a9816705fe 0x378401381f901a6 0x34e0be848b0bd2 0x59e2ca82291599))) (q (q (w 0xaf41078b6b1d69 0xeb422d8b350bae 0x2ec20b891d14be 0x122c44c802712f6) (w 0x18ac2c485e902fa 0x7e406981670a06 0x34c0b382711bc2 0x2eea107c1f91bc2)) (q (w 0x83c5d3837d0af6 0x59c281862b0b12 0x7e40698de1004e 0x17a40be848b0e96) (w 0x85430a867682cf 0x13b41be8c39174e 0x18742dd8d9b075a 0x34c6f0802702ce)))) (q (q (q (w 0x17a40be848b03f2 0xafc48e844682cf 0x9c22d8b7b01e6 0x83e0fc817d0916) (w 0x127402c8cd519cd 0x38ec33b815f02b2 0x2e419b833f1b36 0x297c04b80bb0166)) (q (w 0x454013820f06fa 0x7e456885890226 0x5f424588991bc2 0x57e0b385e901a6) (w 0x8f429d812b049d 0x2ac297830709e6 0x2cb412a880b0a6e 0x25c5dd833f1b36))) (q (q (w 0x57c6ed8ba706fa 0x59c568858906b2 0xe742f48de1004e 0x7e4069817d0916) (w 0x164c1888acc812f 0x37840be81f9012e 0x15dc6ed409781a6 0x2a6054834881a7)) (q (w 0x29c06b841f00fe 0x14d460183590abe 0x263c2da85250ae2 0x117c44b87c902fa) (w 0x226442589410656 0x25c23781f30bd2 0x57e6f08ddb03f2 0x35c20f80cf0151)))))) (q (q (q (q (q (w 0x14d4601855500f6 0xcac22f88970f92 0x17a444c884b1282 0x25c0b8846f03e6) (w 0x123418d8ddb03f2 0x138c2978359096e 0x257c523815f099a 0x1a1c344898b13a2)) (q (w 0x25046f080d30afe 0x25c23781f308ea 0x7e444c884b0e96 0x15ec35940a98bd2) (w 0x37844c78d8f09c6 0x1d2c23a846f1282 0x17a40be88991096 0x2bf2067c1f9012e))) (q (q (w 0x28b41648503053e 0x14ec334825504da 0x15c445886c30b72 0x117c624883f096e) (w 0x13340be846f03e6 0x25c4a08de109ce 0x17a444c884b03f2 0x57e247857c81a7)) (q (w 0x14bc292874b01a6 0x105440540d38bd2 0x22c429d80d3049e 0x117c2f484cd09d6) (w 0x7e404b846f03e6 0x13d2069c52f0a4a 0x123c18741678bd2 0x15c40b388b1069a)))) (q (q (q (w 0x5f429780d30b6a 0x376c0f9845f1bc2 0x149429a85e906b2 0x7e404b846f019e) (w 0x33e2f4874b09b2 0x7dc0b2802d007d 0x138c4c785bb068a 0x33c17f83070a5e)) (q (w 0x37840be80a9073a 0x212c0fc80971282 0xb66ed85e91132 0x1a944da815f0ab5) (w 0x634672403f8e96 0xd3414c88b1052e 0xcf405380cb024e 0x7cc22f803f00f6))) (q (q (w 0x2e24297852502e2 0x16d42e68571062e 0x9c0048b870676 0xb44a0847508de) (w 0x226442580971bc2 0xfe0fc817d0bd2 0x49c15280d50061 0x2cc079880b19c6)) (q (w 0xebc52680a10176 0x16ec2e68255007e 0x14945c3833b0b6a 0x7cc0b8802d0012) (w 0x2504237847508ee 0x17a44258899012e 0x5f401381f91bc2 0xb64e68832804f))))) (q (q (q (q (w 0x72018cceb049d 0x67201fc0170036 0xe45d24027804e 0x2a606f8daa812f) (w 0x35a067c3b700f5 0x11fc16640d3876e 0x154401c86e2824f 0x25c4d7890e82bf)) (q (w 0x7640f141658606 0x5c6232839882cf 0x17120becb0d01ad 0xaf465f419d88e6) (w 0x7e60e6809683e7 0xedc107cc8f0511 0xc3e419884f0593 0xc4612883b30b75))) (q (q (w 0xc0a18dc36108b9 0x283c1814325937e 0xd1629f8190867b 0x67628a85e10339) (w 0x17ca1a4c5e903f1 0x8e411e821300fe 0x74c334864f059a 0xd6604b826103ae)) (q (w 0x122c2ea85931291 0x35a42ac815686c3 0x165465e4399869a 0x37c416843b38232) (w 0x9c32f87ff03b2 0x21dc01380390e7e 0x10561b5839a8773 0xada119c23309c1)))) (q (q (q (w 0xe438144478d1a 0xc961a6832488c7 0xf4a239cc43052d 0xf4e1f2844f0122) (w 0x55a23fc12b0785 0x1ff440483b7069a 0x27c440344d99002 0x1c3a275c80f0bca)) (q (w 0xe7c33a44f3888e 0xa941e4439f8742 0x9c0d243a181aa 0xada27ac2a50793) (w 0x140e18384398872 0x11f2292c1d900f9 0x15cc1b4447d854e 0xedc247835c86d3))) (q (q (w 0xaec15e80188a5f 0x3d409e8eb08a6b 0x94a2adc2510aab 0x26d46a245679902) (w 0x2ffa2bbcd9f0612 0x7ec44c8d7d0516 0xc244da8d450ab6 0x2a4429d853f004e)) (q (w 0x70a145c1e10aaa 0xa2c0c182bd0aee 0x14ec18489b51a8a 0x7842aa8a910a7e) (w 0x25a145c02703f6 0x60c12a802718ce 0x156c145826f0032 0x1554129855503f6)))))))) (q (q (q (q (w 0x19dc75883268517 0xc9e14580b1016e 0x7f22aac28b0486 0x6bc443838f06be) (w 0x21dc21281c30106 0x22c405d8cb90ede 0x150429f853b10ca 0x155405081b71096)) (q (w 0x91c0fd84b51176 0xc9c10288b90516 0x20c5628d548107 0x1554145884b096a) (w 0x20c0c48d228107 0x289a041c28b1096 0xc242818a470836 0x3762193c307091e))) (q (q (w 0x156e2aa828b1096 0x36ac5a5822f1a99 0x226412381350526 0x2a7404185550516) (w 0x62429f800b1d62 0x124c44342938ab6 0x106c38f8ca308f6 0x640b185bb0b6e)) (q (w 0x15042478299035e 0x70c0f081fb1162 0x22a4149824b0a76 0x21dc54e853f1172) (w 0xa2c05080bb1d62 0x4c00580830aaa 0x1e4200cc55b0312 0x13fa041c8b708ca)))) (q (q (q (w 0x6345ce428b867a 0x7bc18a429388a6 0xcf60e681bc862b 0xb6416e84f91089) (w 0x124e1ef858288f7 0x1c4c153847d0b8a 0x3467244ff8072 0x2f6c02b8cb88aab)) (q (w 0x634562455b8532 0xbcc1a18d9c831b 0x7ec1028da509da 0x30021a1c2430a7e) (w 0x288c3dc83b714e2 0xa2418489d112be 0x41412180a103c2 0x32bc10282030ce6))) (q (q (w 0x21622bbc0f3004e 0x219c4318861092a 0xf8c2dc457990b6 0x29122bdcd8107aa) (w 0xc1c069457d839a 0x25245a28af881a7 0x25040f989848aff 0x7dc27284e3001e)) (w 0x11dc0f944e58022 0x15de05b857683e7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139531660124684344),(4,1094496220117393614),(7,1026919682631073927),(10,1026919682631073931),(12,102816619552880),(14,80273610948624),(19,129),(22,14497112150),(24,119860593279066),(28,3383424),(29,16912490617),(30,1540279456911474758),(31,13087326224),(39,8080646797816732704966),(41,837732760126152755),(45,16616688715103144019930474951534026758),(46,601708682971479263127449272524),(47,68727060521007),(50,1558296054712582170),(51,16644055165),(52,37783101309053563033591825),(59,972895731106586825),(60,1035947225669755014),(61,1558296054712647706),(62,8389091376),(65,1135035756072116315),(73,562188345865896851137014916450586490265679),(75,8590393392),(77,972895730502393991),(78,968380584526274698),(81,576511335945879578),(83,1558296054712647754),(84,9335079424828693086347),(95,117659959222411),(97,73450656103665879947215002),(98,1121530463070650568),(99,1540279456911376406),(100,1094478076094898315),(103,12765664863547799822362),(105,103367400792108542871592982),(107,1540278906820018198),(108,11806492730052850417711),(114,990912328639144083),(118,1099011914909573335),(119,1094495120471548039),(120,626468388938756412872705859722),(123,80273610948643),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,2596457948433337581060219975884860),(133,14905419600110310195234),(134,13577857542692556046415),(135,873793445264703622),(136,13577348635934461648913),(143,1026919682631073959),(146,14698070155),(147,8590426168),(151,10846928735012546469894),(152,10847144907794660253719),(153,411078048925822023393198867443441444667426),(161,819750800968704134),(162,1540279456911474710),(163,76169300324735050434560134),(171,1558295504352788506),(173,1504246261309063238),(175,576522881690370096),(178,4722911480552937357360),(179,66528037232657),(180,8389001245),(183,563016481593032760),(184,8458366497383761163933457907425306),(186,1441288232415264816),(188,2170465435547780508135207559380998),(190,1932092074401251350),(191,2150183021712667094620374800023562),(192,2150183023526277184971203076702218),(197,576491542320398358),(198,129205234262155),(199,837765199746654346),(200,1053937981860438154),(201,1053944578930204810),(202,1053944579064422538),(206,563013732679901244),(210,8590426160),(211,1035927973007777808),(220,13392899209596144156732),(221,136351656706108),(224,138552290164797),(234,1441222257623244817),(237,1450158),(238,38690238422652148917960751),(239,12148154536),(241,8120623152),(242,133603750527158),(244,12282183815),(246,576527280542253112),(249,139101979762861),(250,11289668611578937106450),(251,1089998668676251814),(252,70376327938095),(254,329432215540722745225565854967342843445387),(261,950361788171845811),(262,1089971177462849682),(263,576524531696025650),(264,52174511276858908223245567086349860904),(266,120960977576075),(270,76473745663674068514472104),(271,1139544860908798132),(272,126034796609696959604080660),(275,139102986346675),(281,59822521210098784730594229708680224808),(292,824256598410469415),(295,1425454),(300,7158178969948368552070),(304,3539072),(313,16644513974),(314,1441222253261217809),(318,2332724719933924086383570313297926),(320,7505387856700126030729720984199195),(324,3408000),(325,576519582752784426),(329,73148682898672904771354763),(341,11585118260682304167978),(342,960671695881713977011655163933),(345,15089999657227509891106),(347,3506304),(352,1035927977369919527),(353,128106997809320),(356,4722888963654446407730),(362,80273610948675),(372,14499591248083033849922),(385,3473536),(386,16711983286),(388,3440768),(390,12027664488512367419398),(391,73147908171420916624613426),(392,616564265157791339876579729574),(393,936862535504175239),(394,4722884429266077171738),(397,1058466323049865370),(400,1035945575865450695),(401,5050891987919620723782104919621766),(402,4722852930459380867114),(403,5050775591933592416250906051993622),(404,68723436568618),(408,2329668603827925542803029412029136331589442111276283396130),(412,4722780864068108902429),(414,1360149213027319846),(417,623997042332009209932501287063),(418,1053969317941829770),(420,7583760431),(421,563012083009781840),(426,14362820694),(427,4722884455657577693222),(428,2596430713752214895135509665071138),(429,14020088508102268911645),(430,576524531696156754),(432,626472923923379638055808286908),(434,544999334170386520),(435,73148720008353628869181578),(436,4722929499351238410332),(437,1053962173263995018),(438,1053962173398212746),(439,15827788350986566361114),(445,563016481593065532),(449,576493741612089370),(450,28455182449),(455,8929210537655118815371),(456,76171514204267911373545639),(457,63145347830456800377835441619514777626),(458,4722848401019082522671),(459,563012083009585200),(460,7343088965789655503642497999257626),(463,123314603015258981840576578),(464,576510784042254365),(466,4722884455657577725994),(468,8634062617630748295306),(472,133605831188693),(473,1139547610627408053),(476,14362787926),(477,13651113095330943262770),(479,12470404365078758055954),(481,576487143736950822),(482,102262165159985),(484,491568),(486,66528037232687),(489,121510397894811),(490,1089988771796639890),(491,1089990970819895442),(492,1089990970954113170),(493,921139219441970303187357696050),(494,7583793199),(496,1049465171377447046),(500,4722884429816101527578),(501,623996742129907795524573659192),(503,1094502817254269082),(505,4722911480553876947000),(506,4722929496602325114972),(507,846820508149126327687409426454),(508,188030850195478),(509,9335174031210079281335),(510,70372502659089),(511,846824135369716858559388114966),(512,4722911480553876881456),(513,1657437924784668726),(514,1558330689328922698),(515,16376553667),(522,70730204164734479723184266),(534,9187505488733838868674),(537,9187568539678377894089),(540,576509136654090262),(541,1925166),(542,12618036865013211848726),(544,9335174031209676865718),(545,9187568538578396356792),(546,4103511361042210280158765329497078970909524002),(547,2744448),(548,972895730905047175),(549,66195588530440015264800907),(552,1049465171444301974),(553,129205167079563),(554,69521167655635012883234963),(555,297137347494716231541116469282),(560,626470808524551736640463814860),(561,3088512),(569,8633923006042299809964),(573,199027308986435),(574,576529479028670523),(575,4722830383871055749162),(576,4722848400468722704410),(579,12684623920),(584,11806492736653476880413),(585,13724918087124272259124),(586,111829881547431942942285874),(588,1139547609419415733),(589,12323415951908559994950),(590,16242262243),(601,7932942225992777425031),(602,842273747041968275),(605,4929195050789858443869563278016651),(607,1121496924475957398),(608,930969599781064652067789275161),(609,995409880751325339),(612,5132066197314093011453614564507799),(618,4722884447410435317786),(619,76473745605103084304244904),(620,7018293144695921571928420030791706),(622,12765664862997775466522),(623,297137347494716228791800496162),(624,891425031574052344718489354278),(626,344407132454281080377447724137577289400455),(628,136355080093896),(629,931005871429744064899861381174),(630,128108541313192),(631,136355079848104),(633,38689574294820702671994959),(634,3959816221),(638,104878595014158172287361079),(639,921066079466777105720622407732),(640,9187577552375257735339),(641,4722830402015615115286),(647,8670992152169519997106),(653,1139544311555612853),(654,7627107077052457967525339045756980),(657,118211661455507),(658,68727060520977),(659,2515288693821595256373964144181282),(660,13429788193594314162220),(663,38689906390266022139224151),(664,9187505489833484738763),(665,138554371817644),(666,1139514622124294256),(682,873796744336531594),(685,4908845786379493176342371089334438),(691,842273747109200022),(698,2353044268041280957057245622231069),(699,9187320822455002652810),(700,7505090787060779112545627602010162),(701,623997044361290687221790572690),(702,13577366650333239574575),(703,76473745605127275305099458),(707,10884029392041627942946),(712,1139544311555596466),(715,9335169527061367193780),(716,1117027414004367540),(717,9298262528113656627335),(743,9335174031210683580598),(757,14351864145614343323654),(759,14499438098204019736582),(760,14315123789751604543522),(761,2312442300355490579888528234397714),(762,14942159955973048975366),(764,15089887040847405711394),(766,101717040849064),(768,3547451),(770,3186959),(771,3318031),(774,9150458859502760444038),(777,14499591230488700059682),(778,127008090284167),(779,14794739135668052885538),(782,1139547611231617208),(783,138551150149809),(786,3187015),(787,58639839069354977142194310),(788,3219763),(789,139104597278893),(790,1089970077414260850),(791,38689869442725882091987023),(792,4722636725238720970790),(793,11843327642267988451354),(795,3481903),(796,3547439),(797,1094498968694874259),(798,14647165200672710262850),(800,307042983687456028022492430370),(807,3547447),(808,1026942225773822146),(810,1026919682631098536),(811,8929291605748087439565),(812,129361814882706616266219546),(814,80273610948709),(820,3547457),(821,842273196279382070),(823,14942313105852063088706),(824,1035908187906162790),(825,1089951383434608754),(826,15052993570294320398402),(827,80273610948720),(829,13429788193594314154028),(832,80273610948636),(833,1135009922515615898),(834,3023183),(838,3514703),(854,1053922586415644778),(855,1441220604195176496),(856,69521315270132644193656966),(857,15705358563),(860,3383655),(867,1859759),(871,3416427),(883,1094498968963309715),(885,122408203798455938494070850),(888,35063091988392191935791142),(896,118761216123083),(900,130306826453197),(903,100949254004974105169363023),(904,4722848418613416312911),(910,12359881541468409315402),(912,101167352135815),(913,9298276039463033012434),(915,8929210537655454359691),(920,1026919683100868776),(939,80273610948632),(974,1117027414004408500),(976,819735405792378934),(978,837749804301860922),(980,1441222253462618141),(981,9003105606939157643476),(982,8633918497494601515146),(984,927821796849270862),(986,963869287847886934),(988,981864992377716826),(1001,4722875449006535180336),(1003,1135006073687965820),(1122,1094495120471548102),(1123,11677868081),(1124,196819561537603),(1125,196819561537571),(1126,136347495833649),(1130,3449209),(1132,16711983319),(1134,3383599),(1135,13872496542763753201752),(1137,1117021357562339383),(1139,316949223900487379383126261798),(1142,3481959),(1147,100615380738099),(1151,11142297321521979711530),(1152,103366642720795),(1153,175929444204591),(1156,7516692539),(1157,100617260548135),(1158,13577380161132188794897),(1160,8965991420966902775942),(1162,14429905050),(1164,1139544861848600780),(1170,139104596893867),(1172,108202661326189092844003375),(1173,1139547611231568050),(1174,963850593868234838),(1175,3481935),(1176,3449143),(1180,3416379),(1182,1134987379708313724),(1184,1139536064882999490),(1186,8929206034605582499975),(1188,1026937277300465858),(1192,14765744323),(1193,3383607),(1198,16980418780),(1199,3449175),(1201,120409141239978),(1203,2810191),(1207,3416445),(1209,14315123807345938333762),(1210,16980418748),(1211,133606032556210),(1212,14698373270),(1214,7932924192900087103622),(1215,102814740168794),(1216,12550586507),(1217,14430003350),(1218,626472924144776597936163848386),(1220,1139547611231699122),(1221,3416411),(1222,1139544312092729548),(1223,1139547611231748312),(1225,8929260079443331440723),(1226,16911933499),(1229,126456320278589),(1230,133053390143549),(1232,138554169442365),(1233,13208413754460270542886),(1236,1035923583082487942),(1237,13825343535),(1238,16711983288),(1239,3481969),(1240,9187573052623585460403),(1242,3449203),(1243,3383667),(1248,1661892041892446258),(1249,102816753819802),(1250,124806851911818),(1254,14497276099),(1256,3416435),(1262,120960977617083),(1265,14429667475),(1266,1261591),(1267,12282183827),(1268,13208332681418425950255),(1270,977399330868134008),(1273,1139547611231649980),(1278,14698569875),(1279,136352528539703),(1281,986406529451647123),(1286,111225898279992691517685777),(1287,3481963),(1290,11585073225236054728730),(1292,139104060145781),(1293,145657470096019569166547312004427082432546),(1296,977399329055998120),(1297,14698438810),(1298,3514715),(1302,1425457),(1303,129207314784410),(1304,401455),(1306,14020088508102268911676),(1307,3023191),(1311,12349530259),(1312,118211393167510),(1313,1094495120404332698),(1314,13577366650333239574576),(1315,3449191),(1317,118211594215559),(1318,8412710711340798935190),(1319,936862535503896711),(1323,14698070163),(1325,1026940026482163906),(1326,968389382498336903),(1328,1121521666105114818),(1329,16644513965),(1334,136903694032953),(1338,120410953146502),(1339,69520134534379144305860742),(1340,8486326530506415587462),(1348,9298280542513307254996),(1352,1094477526070509718),(1355,100617260679225),(1357,76472970801336635897733314),(1358,1094477526070542490),(1366,120409074057386),(1367,42041886285921169649914346473304637628),(1375,963886330949066886),(1377,1094495120471548054),(1380,1094478076094898330),(1381,1094498968963555482),(1384,136905573990569),(1385,118211594494102),(1386,120410617782426),(1387,1094498968359362743),(1391,136903627784342),(1393,175930249510941),(1394,120409141239986),(1396,13356005721448725102666),(1398,134702725243050),(1401,1099011914909311159),(1403,1121529911972421813),(1411,9335151509363786055874),(1413,13208413754460270772294),(1414,3514711),(1416,940909693458729988909940834361),(1417,1121530462131069129),(1425,118761685926023),(1428,133603012305043),(1429,69521204589670402503540930),(1431,9187577553475574882504),(1432,136903963369680),(1433,8486331036855090659496),(1436,116010826260627),(1438,1139547611231781084),(1439,927821796849270831),(1440,4722875446807511892016),(1444,1121530463070388391),(1446,1058466323049701515),(1447,76171514204269010885206166),(1449,14295900366),(1451,1228827),(1452,9298276039463032791218),(1455,1040450275608510671),(1456,14295916750),(1459,102816753819818),(1460,1139531116543705242),(1462,1441214006856900633),(1463,1666466560019808338),(1466,599232499111769452597506064552),(1467,15089945614031377539106),(1468,103366642786331),(1472,103916131229862),(1475,8929206035155875692742),(1476,8929264583050610270409),(1478,118207567044679),(1479,1630361895557636173),(1480,1099011915244781735),(1482,76473192009122789901680778),(1483,76473524199153047258488986),(1487,8929066404872709161106),(1491,8929215044004330766538),(1499,1666466566462398514),(1500,599233709255209296722970951818),(1502,1094477526137757862),(1503,136904768422005),(1505,8929061901822569136274),(1510,1441222257891827768),(1511,175930249535536),(1512,1121529913046376658),(1513,1139547610493149365),(1514,1139539913106481325),(1515,1139547609687875765),(1516,1441220604195102737),(1517,8929070911221921120426),(1518,1090000867967975594),(1519,1135044011537080521),(1521,247605539200129040543652315146),(1531,13355924648406880313355),(1532,1089990971155439762),(1533,1544798451580682290),(1534,1666466560019677234),(1535,76473708765685620539818156),(1536,12618090910408166268950),(1537,12618090910408166268998),(1539,75264561522083467676434626),(1542,7969961822627082592394),(1543,14429667463),(1545,16644489273),(1546,1058448728716075162),(1547,100059182407697),(1552,2535600816102142132265419658395682),(1555,14315123789751940145186),(1556,1441222253462593561),(1557,120410617757883),(1558,102816485294234),(1559,819754099772031030),(1561,981904030141407378),(1563,282280555164959807612756787240),(1565,1094478076094660755),(1566,1139531664621707437),(1567,1121529913046163637),(1568,113261911916591),(1570,103366643761299),(1571,1630433364417462314),(1573,1103514961828012178),(1574,986406528444915883),(1581,9335151508814030282946),(1582,873796744135131270),(1585,8486470663288824971398),(1587,96218677297201),(1588,1094498968963571890),(1590,3367548648892260790728930442054176270729756678),(1591,73450582456316567458594962),(1592,8929066404873044705419),(1594,927808049665204302),(1596,118207634554904),(1604,113813011087441),(1605,76473487157030168680571050),(1606,15369437304),(1609,11437499272096421175334),(1616,1121530462130905270),(1617,134706416558269),(1618,995415378779332754),(1619,1117020816129319062),(1622,1139547611231699154),(1623,100615448510550),(1630,1139544861848338604),(1632,1139539362880913579),(1633,130307833036971),(1634,101716571013289),(1635,1099011912761753775),(1638,968389380350853254),(1639,113262180384815),(1641,12322906976431257542726),(1643,8634062630277010899082),(1644,968374534997622918),(1645,968374537145409671),(1646,824255500577489031),(1647,136903627686038),(1648,100060860170287),(1650,873796744336457862),(1652,118210050842763),(1653,119860592590895),(1658,5301985304),(1659,1139547611231781052),(1660,8486321992267675230262),(1661,1139513522210095274),(1662,792729753094529159),(1663,13577348635934797389872),(1664,13577348635934797389871),(1665,9335115476166841483452),(1667,12765628834750780792858),(1669,76171477315281164491440278),(1671,1117010367546597430),(1672,9150242661980829327447),(1673,891813343278465159),(1674,7158165463545855164550),(1678,6752183951195412414550),(1680,70428415467721786926940354),(1681,873798944500670602),(1682,118210050842758),(1684,58639839069350577686372486),(1685,8412710713540292042946),(1688,73146875099735434166681735),(1691,13208386729564038815782),(1693,108202698242195238399959087),(1695,981899631557959818),(1697,9039994569494434865302),(1699,9298194954321929101383),(1700,599232500292500697545736077446),(1703,133605830647955),(1704,133602945056915),(1706,7158165463547801387146),(1707,108203104088588605979025455),(1708,9150675058121249792105),(1709,9150639029324163661929),(1711,14698340499),(1712,9150404814659709632569),(1713,136351186878542),(1714,13087727702),(1716,13355924648408021327914),(1717,9150688575523980214422),(1718,103366643605651),(1719,76171477315281164759916679),(1720,13651113095330339184727),(1722,76171477310752275358351477),(1724,56826413437437686773571754),(1725,124806650757288),(1726,8412557571359201657000),(1729,1089984367172657233),(1734,113643749955257346237980728),(1735,76473745663672971553325268),(1736,1094478076094898346),(1737,1094477526137757831),(1738,68915671629080378624761991),(1740,103367622207080622914215958),(1741,136903225057464),(1746,9298280542513306992820),(1747,11437499272096421175318),(1748,1121521114201645228),(1749,76472970648196653763477643),(1751,98967590600728),(1754,833234658325659677),(1757,8486430115490425069607),(1759,1000352270272777460026809008157),(1761,133054732320815),(1762,98967590600720),(1763,1035926881885814886),(1765,8966144560948835467414),(1766,38689869460740830558609487),(1768,1139544311555645621),(1769,8966176069101918019757),(1770,1441222257086529583),(1771,11437247068317056942099),(1775,16711983320),(1779,124806113878154),(1780,2434178864865948503441732438204450),(1781,6863017558368784269427),(1782,1914089222441812010),(1783,1657386792259280913),(1785,8966135553199758000274),(1788,13872496542763753201720),(1791,8929061902373466005673),(1792,4125806661722910743014263376384913609589063714),(1793,136351656124432),(1794,549957784193497929607120731413282958934050),(1795,16912351293),(1799,73450287285873046319087750),(1800,1441290427814051887),(1802,1139547609419653304),(1803,9335147005211651268781),(1805,2434178864865653283477311055216692),(1807,8634098644228005576842),(1808,13208332681419566997542),(1811,1117005962520502327),(1812,1117005969499996217),(1816,33853022344527157685223464),(1820,1053944574902657067),(1822,1035889492785487943),(1823,579421832517504857892526833799),(1828,69521167673662056447795350),(1829,9298276039463033053394),(1832,136353267253295),(1835,9335174031210347692199),(1838,69520577260745462375579798),(1843,128658297176111),(1844,8523269561548874596490),(1845,1094495120403906699),(1848,873798944500695178),(1854,284758551601751309691830812694),(1858,111225787635561995961163824),(1860,1035947767908229147),(1861,7158178974346951868550),(1862,66527970402391),(1863,118209849516210),(1864,19084608424911073897227272737965378333444705984738815713230877),(1866,4929207435027467371293703472218306),(1867,1094495670428688586),(1871,15436898479),(1875,73450729886136376067539078),(1876,1035948324442980491),(1877,73148683042805687247913099),(1879,102814740168732),(1880,102814740168816),(1881,569508639874179046496250413171),(1883,6752314572079763898519),(1884,1116995522328051832),(1886,599229175598801197092744413318),(1887,5132029044302060292531397067882630),(1888,109412029908202684592807978),(1889,120410953179319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeee44483bb1109 0x1fb43f58e7d0fc9 0x5a22c1c7f10fc6 0x161643e87870396) (w 0xa642c5c29f0791 0x164244839a8b1b 0x28c40d2829f0532 0x2c03c80df004e)) (q (w 0x381a2c7c0bb0aee 0x16560d2857f0aa2 0x9c01c8a310dc6 0x13344d6839d002e) (w 0x164221855a8b3b 0x7ec2ce84438736 0x163c2dd83e1002e 0x28412385410b06))) (q (q (w 0x2c12181e1040a 0xada2adc0bb0aee 0x5c2214583804e 0x110c1ce85948887) (w 0x16ec51884cd07c2 0x9c01c86e3135a 0x2c123824303f6 0x81405d8577002e)) (q (w 0x1504127855b0836 0x28dc6f743e18a7a 0x21843a38c010887 0x1d222adc8ab1106) (w 0x23b46f784b7091e 0xfdc183869b135e 0x216c73e88628b1f 0x110c1ff458f8b1e)))) (q (q (q (w 0x163c43388890e9a 0x27046f744438ab6 0x21cc42c873f091e 0x163e221887910ea) (w 0x35a4131851917c5 0x26bc50782d30a9e 0x157437c86f50cd2 0x21b439f848f0746)) (q (w 0x21e443a887310b2 0xeea169c0270ec6 0x216a1ddc55f076e 0x1bdc58683ff07ee) (w 0x259c38743f78776 0x219c4448d8307fe 0x30021fbc3f71166 0x22ac441899317f6))) (q (q (w 0x163c25182d307ee 0x6dc00c8627053e 0x5240b58543038a 0x15c405481f70082) (w 0x3694188841b086e 0x2c13c85bb0b6e 0x26b406f8045002e 0x16e44db8bfc8083)) (q (w 0x156c6f7841b0dc6 0x22ac43087471326 0x2a41a140459152 0x91c0c481c302c6) (w 0x58e12189ad0aee 0x15c41dd89d10511 0x7de10281e1004e 0x7dc2dc841b0885))))) (q (q (q (q (w 0x2ec02084cd008a 0xf842bb81fb048e 0x78410280a10486 0x22c4193886483ef) (w 0x1334022802703ee 0x7ec12380bb0082 0x28412183e10aee 0x1c3a0fbc1e1040a)) (q (w 0x1d346c18def0d0a 0x22cc43388891172 0x104266804503ee 0x91c2bb80bb07c2) (w 0x8140fd80a10486 0xf743f8404583c2 0x28b40d241f79172 0xc4614f82d3804e))) (q (q (w 0x14fc39881850532 0x127400580450646 0x2ec1f089ad01be 0x7ec12182470aee) (w 0x58c3f14045840a 0x11442c873f00da 0x8140f083e10082 0x91c12180a103f6)) (q (w 0x632020c5770176 0x15dc020853b0622 0x138c32889dc8083 0xc8c0548da50af6) (w 0x7ec10189ad1d52 0x5c00582470486 0xe3c06f8eab093a 0x10410280bb0e4e)))) (q (q (q (w 0x6bc0fe40458aee 0x1c9c1af80450896 0x1047558ebd071e 0x80c10280bb01be) (w 0x1062bb800b03f6 0x6d2022c3e707ad 0x10d470a4163830a 0xcec2618daa830b)) (q (w 0x7f64d68d9b09ce 0x213a121c2b90e59 0xccc22b431189aa 0x5644e186548647) (w 0xd0e05580c6864f 0x16ea1afca4f04a1 0x103403c438f94c2 0xf86020825080f3))) (q (q (w 0x2a421fbc3af0079 0x35b21ffc0350066 0x25da21ac4b50356 0x2a740d583271af6) (w 0xc9e1148159040a 0x40c08382e315ad 0x112e6c88d6d0887 0x23421a8de715ad)) (q (w 0x2b2221ac013096a 0x8141268253064e 0x1b1c2638ea6864f 0x10d412983271a9e) (w 0x216a21ac205001a 0x21ac3c2817101c6 0x35ec1658e170cc2 0x36445b381cd053e)))))) (q (q (q (q (q (w 0x1acc29c850b10ca 0x9c36384c7049e 0x94c126815904aa 0x5c619380cb040a) (w 0x105c22bc0e31be5 0x10d415e8d6f0b62 0x12bc00783ff064e 0x9340ac856b0456)) (q (w 0x115a24ec20504a6 0x16c413b4457840a 0x374c2a184570892 0x10d40a0800f093a) (w 0x12bc1298159064e 0x814126856b0456 0x127606f810088af 0x94c193843508ae))) (q (q (w 0x8140b88ad705c6 0x115c09e849c88af 0xc9c0b88ad705c6 0x5c621a820504a6) (w 0x38c05b80bb1c1d 0x46415e868301be 0x26a222bc435040a 0x2e042038cc71722)) (q (w 0x2192117c115045e 0x14fc29e824f07ba 0x12ec221449d853e 0x38c70744b5953a) (w 0x8bc24e84b501be 0x10d410280b70176 0x112a117c17108ae 0x5c411780c9016e)))) (q (q (q (w 0x8be4178d2282e3 0x138403a86050d89 0x72c1d2848f0096 0xcf40de88610392) (w 0x8bc12981210282 0x219c0b6859f003e 0xc2452382610c72 0x36c0874075804e)) (q (w 0x154417886300ea 0x1d614a8187052e 0x29e404481f90ced 0xf0a0e4c24f004e) (w 0x2dc12981211462 0x14f459982550392 0xa540b6805500ea 0x93c0b88027052e))) (q (q (w 0xd8423040558226 0x322a03ac46f14c2 0x38c0f441c98232 0xf861f0824a845f) (w 0xf821fbc30707ed 0x115e09c844b84de 0x27b224ecd6d01e9 0xbdc4c6442b8856)) (q (w 0x8562368214896b 0x2f32236c00d0d61 0x17a46ea44bb8bc6 0x139e4e68c0c89c3) (w 0x195a28cc2f918b5 0x3453b4387870e 0x12462f484908ab7 0x3c2260c5df0981))))) (q (q (q (q (w 0x179c0ea40f18026 0x157e4e68b2a83ab 0x340a2bbc9cd1a41 0x1784084457b92ea) (w 0x7762f081dc8213 0xfd20bfc0fb02fd 0x17a45a043f58bc2 0x10062f284008b1f)) (q (w 0xfaa149c0130525 0x9c167403b8076 0x1e60198078859f 0xfca1f5c2ed0a31) (w 0x377c28043f38bca 0xda62ef83688a03 0x135a23ec5e308f9 0x2d422a44d784da))) (q (q (w 0xee2cf803a816b 0x35ea22ac541049d 0x174228cc2bd0576 0x12bc256889d0012) (w 0x27441dd89928b2b 0x97409343bb841e 0x1d7413588288b3b 0xf3c104856e8b4f)) (q (w 0x5960ec81648b67 0x170e405825f1175 0x6ce4f981b31679 0x26543bf82b91055) (w 0x1756183803c8b93 0xfc40168a9b0821 0x176e71e88648823 0x1daa04dc09b021d)))) (q (q (q (w 0x17540a288070156 0x178612080368bbb 0xa0c026819902fd 0x954747404d850a) (w 0x3240c88d9082ff 0xa166c98ea68333 0x13aa2f1c0a10315 0x9c04b44eb9a1e)) (q (w 0x17b60d78c3c8bcf 0x20bc2fbc0270e21 0x11bc41b845f0a7a 0x20dc01683b7108e) (w 0x6bc67b884f08de 0x11dc0d8811b05fa 0x17ee27185ed08ea 0xd722ffc2eb09d9))) (q (q (w 0x6c401383b71432 0xa644104603835e 0x9c26a80cb1d12 0x6a40d78603091e) (w 0x17ec2f6846f08be 0x35414c88228c07 0x9c26a46058196 0x180c3c886050c13)) (q (w 0x17b422f81af0352 0x1b8c506885a8c07 0x9c0ed80390a82 0x221c26681c50e82) (w 0x180e2f6846f0c06 0x1c3a302c0270605 0xe2c302892f1b06 0x17b423788891172))))))) (q (q (q (q (q (q (w 0x219c2a081da8c17 0x33dc45588b30c16 0x17ec30181af0362 0x180e5c3887883b7) (w 0xf840f081210de1 0x123c2b885af052a 0x21cc43a83b90ba6 0x180c5c384cd06aa)) (q (w 0x17fc4a0833b03b6 0x6a408d81130bf6 0x6bc0d88cf708ea 0x15d20edc5ed08de) (w 0x205c3c287fd076e 0x9c19c457590b6 0xce63be88010fee 0x34ec2fdc8ed0c09))) (q (q (w 0x208427e80a68bff 0xce42ff88831326 0x17fc40640a78aea 0x93c05388ab10ce) (w 0x2e1c0c68b7506aa 0xcec29d83670a72 0x15c42d7894109c6 0x2f742e9834705c2)) (q (w 0x44c08c84cd03b6 0x11d422f81a90236 0x6bc0d88cf708ee 0xa22053c5ed08de) (w 0x6be4c581a9804e 0x16ec0edc2550bcd 0x43a053c0a7038a 0x7142f343398152)))) (q (q (q (w 0xc1c2478b0a89fb 0x1e343c189408aeb 0x17b627189408b5f 0x1e122ffc58915a1) (w 0x9743b2460b854a 0x18662ba86708c23 0x186e45c8def0e99 0x216442d82c910cd)) (q (w 0xb3427085c28593 0xe8c4864627804e 0xd8653083608c6b 0xd84187c30f106d) (w 0x178408743618592 0xbac6cd83370682 0x2982087c48b075a 0xd841c5810f061e))) (q (q (w 0x44c0228adf0152 0x15c40f980270236 0x1040f08c450c56 0xaf42eb81ad052a) (w 0x2614530809a821f 0x43c4a880e700ea 0x18ac0f9811b0b26 0x6b414c8c4517aa)) (q (w 0x258a03ac2bd0bae 0x26e15e85d7035a 0x221c45884951151 0x153c073c8771172) (w 0x43e1ce8027145a 0x26bc087853d16a5 0x33741848303136a 0x46c0898339004e))))) (q (q (q (q (w 0x78462281b10a26 0x175c5ea81ad052a 0x122c2cc82ef057a 0x46431580750f3a) (w 0x3cc6b5409b8136 0x18ac08c80750136 0xaf42eb81ad0532 0x298c72e84c280eb)) (q (w 0x44c24280f30b6a 0x133403a853d0a82 0x26bc07381cd0a9a 0x9c1848303136a) (w 0x7842a0824f0b96 0x6b415e8299052a 0x1d4237853d0a26 0x104420684c28137))) (q (q (w 0x7cc08d809b149a 0x311414c847507ae 0x1d423781ad057a 0x20dc18888328137) (w 0x26c24189490822 0x311414c83d70196 0xaf4013811b035a 0x1d4237847508be)) (q (w 0x213c29788428137 0x252441b802d108e 0x7f420a410f8906 0x9542dd82c30676) (w 0x93c334846f1206 0x26a41f041fd8a82 0x44c53085b10022 0x7f407342c38236)))) (q (q (q (w 0x98418481e1136a 0x156c022841100aa 0x15c4087838b0226 0x9c03a847508de) (w 0x174c2a082c30236 0xaf408c809b0b2e 0x152022c1f30a7a 0x165c2a080450082)) (q (w 0xe2c15e81190136 0x6341b340458a72 0xaf40f9852d030e 0x58a02ac07508de) (w 0x5c0288a61014e 0x14615e81f30236 0x29c0df85b107c1 0xa640288063036a))) (q (q (w 0x165c2e985430306 0x15415e81f30232 0x37344194051808a 0x20bc031c847109e) (w 0x29346bc8d55106e 0x3adc22f80270236 0x26e14a8c450a86 0x221443685751105)) (q (w 0x2a404d40a79116 0x6c40d68c4507ae 0x7cc08d811300a2 0x1d42378475057a) (w 0x2e22028c04500aa 0x15c4164409b94b6 0xa6414b892503c2 0x26c42c84d50196)))))) (q (q (q (q (q (w 0x216c433882f1282 0x117c15e81f30236 0x2de4107410f88de 0x117c15e83b709aa) (w 0x58e03a8571004e 0x58c43b81f90fc5 0x298427185bb04aa 0x11d40f981190b32)) (q (w 0x250401380510a7e 0x298a0b1c0750236 0x414120831909ca 0xa5462280a91cd2) (w 0x44c08c8163124a 0x250402a8051057a 0x341a0b1c0750236 0x289431b81331202))) (q (q (w 0x160c1588303012e 0x1fc445981f7039a 0x226c3e688b90f2a 0xaf4118819702c6) (w 0x43c29f84b108be 0x1d4022805500a2 0x14fc2378031004e 0xc603a804500a2)) (q (w 0x117c0188063106d 0x154028810f08de 0xc60138075008a 0x250202ac3f11ac9) (w 0x14401880550136 0x1d423781f30236 0x33dc5318d928063 0x32421a81ad0886)))) (q (q (q (w 0xc615e80311b22 0x1d4a028ca430011 0x2b46eb405584d6 0xdc41bc84f880c7) (w 0x5540a684b880eb 0x377c114821c8137 0x43e4f9861d0bfe 0x6cc4f983fb057d)) (q (w 0x123c41041338a36 0x33e4404414d9046 0x61e0bb88fe82c7 0x1e3a087c1b3021d) (w 0xd7a0cbc8af0572 0x28b20d8c39b0066 0xcfc71f41b38a82 0x13b20dac00b05e2))) (q (q (w 0x14e40da84e908ae 0x226c6b8886e836b 0x6fe25384a110fe 0x6d6117853d0369) (w 0x1e220fbc5850e7d 0x7e626e888d02d2 0x7f60138a31012d 0xa2210ec45504aa)) (q (w 0x3a1445942298776 0x90645588bf1182 0x7dc0bc8c470ba5 0x15742b08571077a) (w 0x123c04d829f0432 0x21b443a83fd07ba 0x7c39f88731062 0xc0c50788ed049e))))) (q (q (q (q (w 0xa244e880e7037e 0x8bc29e80270a82 0x32f204dc38b02e2 0x5c41ee829f008a) (w 0x16dc46141f78716 0xe742a784010b82 0x7e40cb83470362 0x7dc0f480cb07ba)) (q (w 0x6d404d82290ae2 0x2894516824f043a 0x39c01c86e3056e 0x9c2a0828913a2) (w 0xe2c0b8822f0a7a 0x2f4c022862c8137 0x145c375404588ae 0x22fc68083651b7e))) (q (q (w 0x23040fb8571008a 0x21e445987950922 0x26c3e6884d1156 0x19a412781b501ce) (w 0x6fc01c86e304c2 0x14f42a0828913a2 0x8bc1c58171004e 0x1140f08720808b)) (q (w 0x25a022c539043a 0x6c612a809b945a 0x34c20dac0b704a5 0x10c422441f7801a) (w 0x2c07481e883f3 0x6c41af40e9801a 0x2dc01385310a82 0x7e402280e90912)))) (q (q (q (w 0x8760ec84f48363 0x207c3a2878d1132 0x7e402281b1045f 0x11bc30e8aae8363) (w 0x25c14f85c904aa 0x9c00881b3034a 0x377c0fc804501d2 0x23419340e98362)) (q (w 0x81456b8df30122 0x234044831a8123 0x6ce08a81de8363 0x77e14f80c90b91) (w 0xcc20fcce4b1645 0xac613282690b4a 0x136c61082131c09 0x15cc2f285a91b1a))) (q (q (w 0x147c33782b10a42 0xda43718713136a 0x1e2c01c830906f6 0xfd42f287810eee) (w 0x1542d542bf8ae6 0x179423185730bca 0x10a43a942c38f2e 0xafc21387528593)) (q (w 0xb0c01c87030592 0x1cb215fc7970bca 0x122c1ce85e502ca 0x5bc20d82bf08be) (w 0x1d4a0b2c79700aa 0x2cc215fc0550982 0x7643a442c3873a 0x1de03b855e8593)))))))) (q (q (q (q (q (q (q (w 0x155c177c6ff09fd 0xaac27d832916ee 0x18041c28a0f0a2a 0xc3e153819d04c2) (w 0x1532177cb7705dd 0xca418785571c36 0x283c4d782ab09f6 0xf7c1308601070a)) (q (w 0x11f41bb82a7033a 0xccc50d42ab8a2a 0x153412d83770556 0xe144d786af072e) (w 0x6741ef82610cd2 0xaae28a847d054e 0x13dc0ad853d10d1 0x8406343118d1a))) (q (q (w 0x10fc04283bf0bea 0x22b4188856115d2 0x19d4197833509a2 0x2c3444f88510fa2) (w 0x27441c28a0f056e 0x6741ef80670512 0x5ec28a847d054e 0x137a063c6911052)) (q (w 0x31c1738b8f091e 0x11f41c28a0f0a92 0x19c28a82ef16ee 0x1f440e9810b1052) (w 0x358a063c89f03ae 0x2854063834b073e 0x2ddc177824f03de 0x1f4415581cd061e)))) (q (q (q (w 0x984300889f10a2 0xa9c0ce83df00ce 0x20a445a851508fa 0x31c12b84ba818f) (w 0x20a403382610cd2 0x6940ec88ba80cf 0x20a413f80270e9e 0x5ee06f8672818f)) (q (w 0x9fe3a681d91171 0x370a155cd2304a5 0x1fc2173c7f10a72 0x9d43a642ef9b86) (w 0xbbe1c582ee84eb 0x9c130866904e9 0x5ec14c42758fe2 0x6f4239816d0406))) (q (q (w 0xf8446081210062 0xa7c3ca899d0572 0x3a43a681cb034a 0x974135880d117e) (w 0xbbc433827504aa 0xb9c13086390ee2 0x14ec0bdc7f1004e 0x9d61bc8526837b)) (q (w 0x692173c54102f5 0x91c14f802718ce 0x624638829d0532 0x2032177c0df02f6) (w 0xa7c05887710b3a 0x224013817b1a52 0xbbe42782ef0ce6 0x21c455843d10cd))))) (q (q (q (q (w 0x67c2f9853f0a82 0x8ec093814b0426 0x1f3412e8097047a 0x2c34050817b1136) (w 0x9c130864f056e 0x2e43b8880d10f2 0xcc13c817b1a26 0xd0a015c2ef0056)) (q (w 0xc40e44087884a 0x4d4225419f8306 0xa545768d7d17fe 0x7643a64135997a) (w 0xbbe2f480970393 0xacc0ce821b024d 0x14fc0bd421b96ee 0x97413f80968567))) (q (q (w 0x180a13fc0270ee2 0xacc45588890e1e 0x144c6cd857a861f 0x6942a78255053e) (w 0x1b8c1ce884f012e 0x25e0e480270072 0x1b8c04b8d590c35 0xb9c43380270072)) (q (w 0x204bc8b90566 0x186a0d2c26b084a 0x219c15988ab099e 0xd1c603431185ce) (w 0xc1c387815b1112 0x213c44e843110f2 0xacc45582e710ce 0xc660bd853b1166)))) (q (q (q (w 0x2504237833b061d 0x22cc18c848b0b76 0xc4445f81850a76 0x213c44e82ef04aa) (w 0xe4371809702f6 0x219c01382b70d1a 0x360a04bc8b905ce 0x25e45c809705ce)) (q (w 0x1b8c04b81c90481 0x9c15988b90072 0x28d4249819c82f7 0x1f3410d82c70dfe) (w 0x1c4c04b88c11136 0x2d3a0c2c0270072 0x153441384cd0056 0x98c133818500fa))) (q (q (w 0x9c01c86e304aa 0x230428a827f101a 0x1e52015c59f012e 0x5ec3b8802b15c6) (w 0xe40de865f1166 0x25c46080271172 0x25e237845a8057 0x18f40f583b50ac1)) (q (w 0x190436c86db0bd6 0x6840a985470a52 0xf0c197804b004a 0x274418188ed1a6e) (w 0x123c14583750512 0x61629c876082f7 0x6f62a68541118d 0x15c43718b070a26)))))) (q (q (q (q (q (w 0x10bc20d83650072 0x1d843b784cf0bca 0x10c43b9875f0ed2 0x14540de41c98ed6) (w 0xe4371876f099e 0x1d840e487750bbe 0x10c43b9876b0eda 0x6160c287610a7a)) (q (w 0x61429f8cf50eb1 0xebc049802a837b 0xd6c08483690e26 0x24e28a84650572) (w 0x1b8c084cdef0e55 0x133c2f281850072 0x1dac21887730ede 0x111c6694185837a))) (q (q (w 0x37c2438d28837b 0x726013800b1302 0x7640e48c7901e9 0x7ae3af876f0e56) (w 0xbfc3b683a30379 0x150420b853b0ec2 0x31e40f580e30eca 0x1d7c39581d90392)) (q (w 0x726013876f030a 0xc740f5c06d0ec1 0x7243ac8185082e 0x3d463c80db0eae) (w 0x16320c2c72b18f2 0x1daa10dc76f039a 0x1b43b0853d08fe 0x34943ad821b02da)))) (q (q (q (w 0x61400580df0e56 0x1dbc0e48759039a 0x8743a94185804e 0x6143ae876f0e56) (w 0x43c2f6898e830b 0x86e0ec872a8393 0x12ea0ddc0270375 0x22120c2a71622)) (q (w 0x9fe2a086c701da 0xaa144c5cf0055 0x2ac40542b398d2 0x279411f42b78ede) (w 0xbbe237845885cf 0x2542187c56f0055 0x1564187431188de 0x1caa18cc3af091a))) (q (q (w 0x24ac01541eb83d6 0x9860138260863b 0xd72197c8cd1175 0x283c27c87110b7e) (w 0xc0e013834d0606 0x57a06cc02701b1 0x356c458415f804e 0xedc2b9835c8663)) (q (w 0x95c0264333804e 0x178a026c15103de 0x1b46dd4335804e 0xf2c0154337834e) (w 0x7fe0ff802a8673 0xaa100c2010055 0x15a4015433b8ad6 0xd062b6802a867f))))) (q (q (q (q (w 0xaa1a1c4970055 0x158c015434b9222 0xb4601382d086b7 0x832165c0270595) (w 0x154c1eb420d8aa6 0xd862c4802a86bf 0x16a21b2c0270b59 0xf1c0154367804e)) (q (w 0xdc62a983d486d3 0xaa1bac55307b1 0xf3c015437787a2 0xe162b2802a86f3) (w 0x152a1cbc0270a9d 0x9c2a6439f804e 0xeee01385c4876b 0xaa1dec0270b8d))) (q (q (w 0x8240154205840a 0x81e103802a8413 0x1542166c0270599 0x154c54443bf804e) (w 0xf2e565802a878f 0x62a1e7c7230055 0x2cf4015418b804e 0xf56548802a87a3)) (q (w 0xe21ebc4b50055 0x9c0f64039804e 0xc26013830883db 0xaa1eccb290055) (w 0x231401543b18762 0x10362a98ba687eb 0xaa208c55317bd 0x2e5c01544158f56)))) (q (q (q (w 0x10a6013862e884f 0x30a2219c5530865 0x31bc015443d804e 0x111e2a98bc2887f) (w 0xaa1fdc3fb0055 0x154c6384449987e 0x118e2a98ca28897 0xaa1abc02706ad)) (q (w 0x9c1ae44759876 0x11f65ac802a86bb 0xaa23fc9890055 0x3bc0154483998e) (w 0x3b6076802a81df 0xaa243c5531ae9 0x3644015448d95e6 0x125e5de802a8927))) (q (q (w 0xaa25ac5531a85 0x154c2cd44b98b22 0x13562a98bfe8987 0xe0a26dcaf70055) (w 0xfbc0154383804e 0x137e6e5802a87df 0xe4a271cdd10055 0x9c1ca4393804e)) (q (w 0x13964f9802a872b 0xaa274c61d0055 0x37cc01544ed8a36 0x13e6013851c89ef) (w 0xaa1c8c5530721 0x9c1d244ff9a16 0xf0e01383c2874b 0xfa228dc02711cd))))))) (q (q (q (q (q (q (w 0x154c01d43e9804e 0x14760138e908077 0xaa28fc55316e9 0x395c01545219d2a) (w 0x14a6735802a8a4f 0xff2296c5531bfd 0x18ec01543fd804e 0x150e373802a8a5f)) (q (w 0x18c22a4c0270cb1 0x154c1c3454b804e 0x15362a98944870f 0x1c9a2a7c5531a91) (w 0x353c01545518aa6 0x26004802a8aaf 0xaa0bac02702e9 0x32401545599d2e))) (q (q (w 0x30e061802a8193 0xaa2adce170055 0x9c051405d80ba 0x1106220802a8147) (w 0xaa0f2c1e50055 0x9c22245639362 0x159654e802a888b 0x11822b4c5531771)) (q (w 0x154c5ed44618aa6 0x15b66c7802a8ad7 0xaa2b7ccad0055 0x13240154407880e) (w 0x15ee2a98c4a8993 0xd6218ac0270629 0x9c3d44359804e 0x140e01385028b0b)))) (q (q (q (w 0xaa145c0270515 0x9c19245899592 0xa4e2a98292864b 0x10e2279c02709e5) (w 0x5c40154439804e 0x15e62a9857882e3 0xaa221c4430055 0x154c5cf4327864e)) (q (w 0x16462a98bf88b1b 0x83a21ac4350055 0x9c708420f804e 0xffe1ff802a8b27) (w 0x39a2cbcbd10055 0x14401540e78aa6 0x6660cc802a80a3 0x49a1d0c0270741))) (q (q (w 0x9c3e94127804e 0x166e01386348b33 0xaa240c0270901 0x16cc015459d8bfe) (w 0xa16142802a8b4b 0x26a0efc1df0055 0x9c114409b804e 0x154c0df42298aa6)) (q (w 0x7de2a981f6837f 0xaa087c10f0055 0x7e401545a99586 0x4ce099802a83f3) (w 0xaa048c0910055 0x154c0cf45ab9aa2 0x4d62a98134833f 0x6f20bdc02702f5))))) (q (q (q (q (w 0x72401541bd804e 0x9e01382408393 0x2092015c27f0055 0xd6444342419212) (w 0x9fe40087b710fe 0x49c041834d0381 0x289413f807b02ae 0x7cc52d407b8b06)) (q (w 0x1ec2718595023e 0xebc2c884311826 0xd409b84e71496 0x2c13c8121027a) (w 0x1b1c0658011001a 0x303c071853b0a82 0x7b419785e680f7 0x70c14884830ae2))) (q (q (w 0x304c01b804302c2 0x106c218842f0812 0x13f40b540378022 0x304c1d681f3001e) (w 0xc5c0178273194e 0xdc20b84410916 0xd7c00484e30b2a 0x14fc363800d16c2)) (q (w 0x1ec60780e30a82 0x4197402f8172 0x106c2428c130bce 0x2e40178b2315be) (w 0xa444ba8134805f 0xf5466d8031051a 0x14ec05c8c0f005e 0x16d413b402f80f6)))) (q (q (q (w 0x130c66284511442 0xf5466d82230522 0x1ec29f8c0f04a2 0x15aa01bc02f0172) (w 0x4d60e181b30c3e 0x10aa09bcb6106bd 0x1224609803b0712 0x2c8c56f841b090a)) (q (w 0x60c0308533026e 0xdb429f800d026a 0x1ec29d800b0a82 0x38c01780b9006e) (w 0x24c396403b981e 0x7643a787510e82 0x49c4d081c11c0e 0x304c0fc8b610bce))) (q (q (w 0x334c0ec874080c3 0x49c4d081c11c0e 0x1ee2c1868d0bce 0x16ec12e84cd0805) (w 0xe403d86e304aa 0x10c4161841705fe 0xdc01d800900c2 0x1b1c05c8185005e)) (q (w 0x303c071853b0a82 0xde01c8712805f 0x160a01dc571077a 0x55a030c46506de) (w 0x32c18783af035e 0x1ab44bf87b1069a 0x41408385410a76 0x1ee06d80df005e)))))) (q (q (q (q (q (w 0x19ac049c25d024d 0x15042a780bb18f2 0x37c14f807b01c6 0xa5429f802f01b6) (w 0xbc06d8259020a 0x24c63c407b81be 0xb8c14a829f199a 0x37c66c866b00f6)) (q (w 0x62a09ac02f01b6 0x4de0508c7904ba 0x19ac09a81e1199a 0x36c66c807b05c6) (w 0xe6209ac0df005e 0x18140c58a25141e 0x28463c825d0b06 0x5b41488983061e))) (q (q (w 0x25fc3d880cb026a 0x41c2a0853b0d5a 0x3364335807b05c6 0x1ee01780db01be) (w 0xa2c247853f0ce1 0x1ec1a6858d02da 0xbc2a087b10462 0x1ee4626858c826b)) (q (w 0x8c403d802f026a 0x41409b8982826b 0xb8c081413783c2 0x4d409b829d061e) (w 0x4d6017810700f6 0xbc09a853b0d59 0xfb4116809e826b 0xd9a04ac413012a)))) (q (q (q (w 0x278c09a409f8ae6 0xde404a413580f6 0x256059820908ea 0x4d44f18cd90f41) (w 0xaa059c07b005e 0xce44ee81470b9a 0xa7448a844b005e 0x1ec05981890532)) (q (w 0xa640a3829c8057 0x1ec05989150312 0x13240dd402f805e 0x16543638015198a) (w 0x30b422580170a82 0x24544c0829f0056 0x62414c802f057a 0xa1a00ac07b0166))) (q (q (w 0x35423282af0726 0x18142478dec8057 0x1ee01c865e805f 0x2ce41183571041) (w 0xed209ac4cf1a6d 0x135a09bc3970646 0x355c3fb4147822a 0xf6a0b0c8231042)) (q (w 0x7bc240416b8df6 0x106c609816e835f 0x4408416f901e 0x121420d8c1302de) (w 0x5d2000c431101e 0x5be01c865f182e 0x12c09b83a51011 0x17d4289852b02da))))) (q (q (q (q (w 0xad408585d70ad6 0x179c1e48263053e 0x30bc0a4880b03b2 0x298423b81f317ae) (w 0x1e7c401816f0b3e 0x1b8c3fd88050ff2 0x1df460180290072 0x2c34600875b014a)) (q (w 0xee420d88010b06 0x16c075404b8002 0x161421e82670182 0x12c3fb82a501aa) (w 0x197c3fc879f1006 0x300c01480390c1e 0x30043ad80a50efa 0x106c4008583161a))) (q (q (w 0xa639a80010772 0xee440781a50eb5 0x12e014846f0002 0xa7c39a8c17059d) (w 0x12c53083870bae 0xa423787fb100a 0x600080390cbe 0x1df439a8c1702d1)) (q (w 0x600080299022 0x3004025c95f0611 0x29603d82ca80b7 0x16e2060c3af067d) (w 0xa9c09340eb83b6 0x31e06382828217 0x18ca0a4c5af0bb1 0x208c06a8585054a)))) (q (q (q (w 0xf6a0b7c8850f22 0x17e437d86cb0466 0x6ce12b825b0c2e 0x1daa0f6c29f024d) (w 0x4c411c41f984ba 0x22c26f41318476 0x22e21f82b30aae 0x20441e78db5071d)) (q (w 0x2b5422f846f0efa 0x1fec1f783cb08b2 0x1acc07685710672 0xce44ee40ed900a) (w 0x3b2116c8050116 0x3bc02e87a1169a 0xce43fd8ad5085a 0x201404582b30412))) (q (q (w 0x2014071808a80bb 0x17423783ce8117 0x8b404583390762 0xc7c29086b280bb) (w 0x1fec20c8a5d062e 0x2e402e8339100a 0x22c06e87a08117 0xce42ac845900ae)) (q (w 0x1fec4028d2b00af 0x3b607087a08117 0x2d7c359831b0362 0x16a4077805d0672) (w 0x22407641b18116 0x1314359850900a2 0x3bc1fa85a90362 0x14602e80570116))))))))) (q (q (q (q (q (q (q (q (w 0x112a02bc9b50611 0xa8c700405d81be 0x22e13583fc8113 0xb32076c25d07f9) (w 0x5f42c140ef84be 0x6c64fe856882fb 0x220201bc0371469 0x11bc4ae405b80b6)) (q (w 0x10841588df8845b 0x14540174233883a 0x117c2fb885e84cf 0x14ec44a895d0a82) (w 0xc0c2a0885e84e7 0x123c1db82730fae 0x14fc44a87b51b8e 0x45c08e853b002a))) (q (q (w 0x12bc24688810236 0x28402d42738952 0xf1c022841b14f2 0xc0c0f088a110be) (w 0x371c24784950666 0xedc3eb84ab05f6 0x1ed418489b51102 0x123408b811d0236)) (q (w 0x1e3202dc4a9095e 0x14f442f85f708ca 0xedc3eb827300b6 0x47408d87b51102) (w 0x12a4257848d022e 0x2284243823280b7 0x25bc4d7841b078e 0x6a4302842911aa)))) (q (q (q (w 0x217c44c8dc70612 0x16c44a85390a6e 0x1eec255849f05f6 0x1ed43eb88811076) (w 0x123408b811d0236 0xf1a02dc4a9095e 0xbec17c88a10856 0x119415c837b0956)) (q (w 0x45c3eb805b0f1a 0x1234440811b023a 0x323202dc4a9095e 0x1da4093825504d6) (w 0x12bc02d85d3053e 0x524452405b895a 0xbd414f82a7054a 0x2920a4c4ad095e))) (q (q (w 0x72c6e240a584aa 0x8ce08d8117023a 0x358202dc05b045d 0x45c08e8255135a) (w 0x12a420a42738236 0x49a13fc2fb095e 0x16c13982878292 0xace26087688563)) (q (w 0xacc45281ed12e9 0x228418488d504e6 0x1ed413f805b060a 0x9fe08b811d0236) (w 0x78a158c2b1103d 0xace00a824f0466 0xc1445088050562 0x207a02dc27f00b6))))) (q (q (q (q (w 0x2364450825f050e 0x9fe46c88a10566 0x20141178ec300b5 0xae43c6422f84fe) (w 0x9fe11687d7024e 0x46c02d823104e6 0x16a139c117023a 0x46c08b811d04fe)) (q (w 0xbec59c837084ff 0x12a4257848d13ba 0x1f5c1198168850f 0x47408d8117045a) (w 0x2262119c05b0f1a 0x93c29d8895006e 0xae4143845f0466 0x1f5c13f82550f1a))) (q (q (w 0x46c117805b045a 0x9cc4028117023a 0x207c0a483c880b7 0x7646e2405b80b6) (w 0x47408b805b1132 0x2f40fb405b8236 0x2f605e854c822f 0xe2c0b8855106e9)) (q (w 0x12e02581448237 0xb3a08ec3491049 0x4641064149945a 0x7de2c687ad0322) (w 0x13a025c41b0095 0x16c17183c11292 0xe6c380836a809f 0x8be609809a845b)))) (q (q (q (w 0xf9c1d5853d018a 0xb8c4a4854107c6 0x17f4264423380b6 0x11e4117847f0b3a) (w 0x13c359835f06fe 0x14f42a083e50736 0xb8c205840f0916 0x13e02d8233011a)) (q (w 0xe6c245844d0459 0x2afc00580330096 0xebc050804f0772 0xb4a019c5390466) (w 0x5c4025c5410b92 0xf94652837108de 0x2ec046838b0916 0x14c4306404f8066))) (q (q (w 0x1e41cd805b06c6 0xb8c0278c330a7a 0xcc05d80b7011a 0xf5c0ef82d2809f) (w 0x46c2e4407986ea 0xa7c0a28b691a22 0xebc2c182d3161a 0x8b403c860c845b)) (q (w 0x46c657407985c6 0x46e05d808d06aa 0xf8c1f380eb00f1 0xb8c4a4824f1462) (w 0x46c29c854100b6 0x2dc05d804f01e6 0xce04680a10066 0xd5a027c25d0bcd)))))) (q (q (q (q (q (w 0x1e8433886ad0256 0x2361af800880f3 0xbf2075c3370785 0x16c4a0411b80b6) (w 0x8be02d8b2e845b 0x3a119c05b14c1 0x16c583400f80b6 0x9fe02d898484e7)) (q (w 0x3652143c05b1af9 0x16c26f42b180b6 0xad602d86548567 0x30a165c05b0a41) (w 0x16c05440c380b6 0x47e02d811e8153 0x72217ac05b0afd 0xaa4156405b80b6))) (q (q (w 0x34406683950bd6 0x48c09481af03de 0xf241ef8de8819b 0xde0ce8037024e) (w 0x46413682b107c1 0x93c0bb828a81a3 0x204c091c2dd05b2 0x12ec0268bce833b)) (q (w 0x2d5c0ab404d854e 0x9b616d82d90393 0xb5c09585fb0979 0x66c0c042a985ba) (w 0x20b403687388303 0xaa442082ad8a7a 0xac62a082a98fba 0x56c2a2853b08f5)))) (q (q (q (w 0x291c4978a0f096e 0xb6416b83090c0a 0x212442082a905ba 0x1582158c2b1105a) (w 0x14fc158405780ae 0x6e457442a98552 0x11bc42a81df1092 0x1fe416e82d908be)) (q (w 0x6720dcc8450552 0x38422d80590aca 0x211415487f90372 0x8141d441b98a6e) (w 0xaa43fc81231026 0x14fc0dc8537108a 0x56c1d187388247 0x1a342a0882d0373))) (q (q (w 0xb6416b8b0b0d82 0x11ea0efc84905ba 0x215423783d10a26 0x211416e82d915d2) (w 0x188c30380728563 0x12dc25e84d3025e 0x1400182dd05ae 0x1a340ad83a30552)) (q (w 0xac436886d5148e 0x77c4288541105a 0x21240db82d905ae 0x1629d81231082) (w 0xb5c302892f0371 0x212429c882d05b2 0xa2c0b68aac80e7 0xb7416c819d040a))))) (q (q (q (q (w 0x211400282a90ff2 0x11c413f400580e6 0x215438e815a80e7 0x10c4598810f073a) (w 0x212416e82d905ae 0x5c4002838b0012 0x48e15487f9108a 0x55c14f80cb0b11)) (q (w 0x1b543348a2501b2 0xc442a8ae90dae 0x1f7424b82551b52 0x24435986c7098e) (w 0xb7416c88450246 0x2124002883505b6 0x29206cc2a90ff2 0x149c16240a5853e))) (q (q (w 0x2ccc12581150226 0x2442858493014a 0x73429b8205000a 0x1fe406c853b0fba) (w 0x3a3a052c8490552 0x29415487f9040a 0xd41228cde8247 0x36429d85371352)) (q (w 0x1fe4091826f014a 0x2ec12940358552 0x1fe410280a5006a 0x101419340358552) (w 0x5f40d480a11316 0x1fe416d82d905ae 0x29600288350552 0x2ba442083431089)))) (q (q (q (w 0x1a9c4768a0f1616 0xc9c27f80cb02ae 0xb6c16e82d905ae 0xaa43fc82051092) (w 0x20d442a803510a2 0x29441880bb000a 0x1fe2052c2a90ff2 0x20c206cc2a90176)) (q (w 0xb6c16b80d902fa 0x131c1ea40d98142 0x47c15e80c88247 0x48c2d284ed05aa) (w 0x9340ac80a50282 0x1fe406c83d5040a 0x106c24d411f8552 0x133c360851b0d1a))) (q (q (w 0x2408f88411616 0x1416e82d905ae 0xf54090803510a2 0x81406c824d04aa) (w 0x21241c582a90ff2 0x3240188de6806b 0xd404885190926 0x9340ac80a5000a)) (q (w 0x1fe406c83d5040a 0xaa43fc81710552 0x1e041528548806b 0x245413680cb144a) (w 0x20d401a88130176 0xd615487f9000a 0x6a4050898b0391 0xb5c01a883102fa))))))) (q (q (q (q (q (q (w 0x1441a82db05b2 0xb6c16e8056800b 0xab43ee4035800a 0x12f405d890a80af) (w 0xd418481e1148e 0x15c42082dd05ae 0x2142052c2a90ff2 0x106c2d084cd0b6a)) (q (w 0x15c4523803d1192 0x160c1ae8309161a 0x1416d82dd05ae 0x29441880571082) (w 0x7d41518126807b 0x168c31086290c26 0x12f4464814f025e 0xd741848217148e))) (q (q (w 0x20e416e82d7006a 0xb6c00380030f4e 0x1401e81b70552 0xf2001c8511082) (w 0x14fc00140078a7e 0x10c41fc4003807a 0x133412985b50142 0x291c25e88c90242)) (q (w 0xc2458681e10ae2 0x21042c1803506ba 0xb6c16e82d7000e 0xaa43fc8003000a) (w 0x34422b82b48007 0x1e22b800e800b 0x189a01ac0191049 0xd2201ec0390cbe)))) (q (q (q (w 0x380a02bc8651c52 0x15c1a480a580da 0x1c403785ea8193 0x1fc1098c270006) (w 0x170c11e823903c6 0x1f2440582c11176 0x24c402b80c9112e 0x335a037c03d0612)) (q (w 0x2c425a40718362 0x1e068800680ff 0x15b2064c4cf06c9 0x38843e040d187ae) (w 0x33ea06cc0f901fe 0x49a007c00f050e 0x6dc53c40ff8482 0xb340a88210823f))) (q (q (w 0x48e3348601059e 0x9c20a0c0190f59 0xd042dc8ad10402 0x1e4c45e82af0076) (w 0x2b5400d82ef0466 0xddc06e845908be 0x374177414f904a 0x42c45e419d86ee)) (q (w 0x8c441285c3033a 0xd04153803a8217 0xee45e8377040e 0x42e405814f0215) (w 0x117c237803b1049 0xddc08580dd08b2 0xd2c287830e8077 0xddc01d801b001a))))) (q (q (q (q (w 0x14fc3d6410b8026 0xd2c085830f0d66 0xddc01d801b001a 0x295a01dc01301ba) (w 0x34009801b18ba 0x11741fb88768217 0x1434432841b1406 0xa5c14e85390a02)) (q (w 0x14dc2c18b0d1152 0x35a0a7c0dd0216 0x176a0cec357046e 0xebc2b0819d0a82) (w 0xd1c501845d10ee 0x6a41458b0d13a2 0x14fc454848f0b06 0x22c40a087ad1016))) (q (q (w 0x5b401d8013029e 0x53e06e810b053a 0x50600982030281 0x7bc3c980cd05cd) (w 0xc244988d5f1016 0xec44b87c9049e 0x3744fe831b1162 0x3362a08003104a)) (q (w 0x118c093814f0b85 0x39401d8297053e 0x3744fe831b0282 0x26ac066c10b019a) (w 0x93c60a8cd681cb 0x374066801301ca 0x22c2066c10b13fa 0x9743b740e5891e)))) (q (q (q (w 0x5066af880b0217 0x3740a089e51b4d 0x3341848931104a 0xee6af880b0076) (w 0xe0a027ca31009d 0x33606a858511ee 0x197c13c87930482 0x9742c240dd8072)) (q (w 0x197c3b787930283 0x9da0a7c80b0072 0x3720cec47f0972 0x53c01d88870162) (w 0x2c425f88ba8077 0x24c093880b04d6 0x1dbc14b829f0a6a 0x2c601d882501b6))) (q (q (w 0x197c40580350291 0x2c470380390126 0x21da01ac03b0ede 0x62c12782b7002a) (w 0x3a2c405825d009e 0x6c006803503c2 0xec412876f0026 0xee0018178806b)) (q (w 0xba2058c00312e5 0xc2f540dd8006 0x53e00185ee8293 0x14720bcc00318d9) (w 0xc0bd418b8006 0x984327823c8007 0x5ee405824f0582 0x5412783fd0e95)))))) (q (q (q (q (q (w 0x26a0d8c80b04ba 0x1dbc45d826b002a 0xffc0d8409b8862 0x6e469281b08373) (w 0x202a04dc09b082e 0x13e127876f009e 0x13a04dc09b0edd 0x13e04d80bb002a)) (q (w 0x1172046c08d1949 0x380a04dc1250066 0x19a41e482cd03b2 0xd8c04d412584c2) (w 0x72c167409b81c2 0x52405840e1803a 0xfcc5c689a28163 0x6e62fd8d368363))) (q (q (w 0x11120e4c255024d 0xf2437181550542 0x55601c815f0bce 0x77e3ba826b1185) (w 0x237c2ea85710181 0x7d61a88bf68183 0x160404c81e70441 0x37430982a104ca)) (q (w 0x2660978621029e 0xa8c47689b50365 0x181418485e7091e 0x22c40f1807d0792) (w 0x17c206ec7c9112e 0x1454192414f8292 0x14fc29b819483cf 0x24f415c80e08403)))) (q (q (q (w 0xe432f86810062 0x386100853f049e 0x642101cc2b106d 0x386070853f0a6e) (w 0x84629b81190689 0x44c0a184ef0995 0x41c29b853f0322 0x38408182df05d6)) (q (w 0x175c22f80648287 0x28941a681ab0196 0x160c3d881910f5a 0x1ab4661853d0a7e) (w 0x50c2b7820d0a6e 0xbb417181070f72 0x84410080e10206 0x40c17082e31856))) (q (q (w 0xc944bf41438402 0x1ab428a87b103ee 0xc943dc41f7927a 0x7dc187829119ae) (w 0x1ec435686770a2a 0x24f429e85370a7e 0x5b410080e10286 0x38608182e3020e)) (q (w 0xc24498812b05cd 0x1ec40f386768287 0x93c29d85410d5a 0x79e51187b90286) (w 0x133c38189ff06cd 0xcfc2b886770072 0x79c42b856f10a6 0x1e8418781e10522))))) (q (q (q (q (w 0x5b407086710886 0x79e081810705c6 0xba0fbc539167d 0x7dc35680790006) (w 0x8c432e80f70b7a 0xe338824f0256 0x19c435682671095 0xc017c93d03ee)) (q (w 0x79c12780e102da 0xd3410140038206 0x1fec018802e80f3 0x3840f3824f0006) (w 0x159a017c16d0206 0x35943dc80d30142 0x19dc19e81211856 0xbc0c885390f62))) (q (q (w 0x2c3431b80030ff6 0x5b412785830c0a 0x79c08182e105c6 0xa2a001c0e10ce2) (w 0x1ab43d8848f00f2 0x79c001853b0a82 0x40c17082e302da 0x20da001c0e10ce2)) (q (w 0x215c1a685d708de 0x5b424782670516 0x15043d880e10ce2 0xbb466186770d5a) (w 0x14ec0c981ab0206 0xa942d7402f8006 0x180442b82830bae 0x78417582610652)))) (q (q (q (w 0x6ac01782e3061e 0x5b429d81931986 0x1e9408182ed020e 0xe843dc402f8006) (w 0x215c2eb83110b5e 0x41c18781e10652 0x1e63d282e305d6 0x3de6f582551205)) (q (w 0x7bc18a80cb0285 0xe432f80f70f42 0x6ac33b89a900f2 0x63c28281190226) (w 0x1e94017824f032a 0x19c4081816d0006 0x14c405400381c2 0x8ac1118340805f))) (q (q (w 0x1e6511809c80a7 0xbb41f8842b0059 0x1e640b28792805b 0x19e03388c2813b) (w 0x714070c1c3049d 0x1e603c8aac81ef 0xd5a089c25d0479 0x93a011c023004a)) (q (w 0xa9c04940258306 0x8fc0f083188287 0x165a0b2c12b1252 0x357c33b418386d2) (w 0x15c40f08228831f 0x274401780e6832b 0x197c026402f8352 0x1360d489390072)))))))) (q (q (q (q (q (q (w 0xa9c01b40e780be 0x1fdc404880b006f 0x4c20e1c8030f3e 0x71c09141318b0e) (w 0x71e13585848247 0xed20f3c53f049d 0x4c20fbc4a3094a 0x80615182a103ae)) (q (w 0x1df440582a50249 0x80610080ee824b 0x80e07c833d0f91 0x38e403e82a70245) (w 0x9844128897117a 0x170c12f80668247 0x76e0ed825080cf 0x78c12f83cd0401))) (q (q (w 0x223c3e0880703de 0x24c401c865f1152 0x19ec14542018612 0x1bfc1ed827b09f6) (w 0xa8415185f90dbe 0x13ea108c309136a 0x6e20d0c1730342 0x179c10881530296)) (q (w 0x9d20a9c48f024e 0xb1c67f83bf0346 0x1dac267826504d2 0x9ac3b787670eaa) (w 0x1d428b839e8373 0x8461c0891880eb 0x84e2fc86ff09f1 0x85e25384a50775)))) (q (q (q (w 0x88619c8ad30595 0x88e12d81d705a1 0x15ba115c26f0a59 0x15dc2da42379d3e) (w 0x54c0d081b28473 0x29b425b4153891e 0x224c02688b68343 0x6ce19488ae809b)) (q (w 0x314122c3af16dd 0x54c06e40c58abe 0x246438485d081bb 0x15742b08571075e) (w 0x92e030881082a7 0x83a128cc7510d1 0x944064420f8ae2 0x219443088691c4e))) (q (q (w 0x69e03681a68193 0x96e45e802b0f25 0x82e23f820b0add 0x1d02133c2bf0f2d) (w 0xae3a8872d0056 0x1db2134c3a309e5 0x6f2043c8b5010e 0x21ac6a3888d0746)) (q (w 0x93a136c8bd0ea2 0x6dc0c8413d827a 0x6260c4824e8323 0x93a09fc13f049d) (w 0x6dc75942758d8e 0x9fe225824e84f3 0x93a141c1b71729 0x3314127428b9a26))))) (q (q (q (q (w 0xab66aa824e8553 0x3afa157c1b70a3d 0x30c12742b1836e 0xad60db87ac8187) (w 0x3c205ac1b70169 0x6dc23940f1836e 0x6600c824e857f 0x662165ccfd049d)) (q (w 0x6dc1694199836e 0xa160db828485a7 0x93a0cfc19f049d 0x54127425984b2) (w 0x17602e824e802b 0x93a0bdc1b702f5 0x8dc12741b78456 0x45e08b824e8457))) (q (q (w 0x75c0e982a10425 0xe40f181270e06 0xe8c2c741e384be 0x97c1e680fe8427) (w 0x172409342378876 0x133c0ec8212849f 0x208441288170e6e 0x197c2c287968427)) (q (w 0x7340ba42d58072 0x22ec118843b05af 0x8de11b80390cbe 0x16ec2dc8bb70aed) (w 0x3ec057817885b3 0x4ac47f823f00c6 0x23fc024818080c7 0x3802024c7a31042)))) (q (q (q (w 0x7bc15180630f82 0x88c1a482190092 0xe432f81cd07ba 0x26d4130864f0c72) (w 0x12842ae40638612 0x95c02440af894e 0x4740e683dd0446 0xe432f881d104a)) (q (w 0xb62024c2610c72 0x18c12a83b90862 0x2bc2cf82310692 0x324a031c309136a) (w 0x7bc03182c10216 0x13c411885390092 0x10ec130864f0b7a 0xd2407f4063846e))) (q (q (w 0xfac11984e904aa 0x10ec031836103ca 0x1dd2031c2370462 0x24c0c2410b96da) (w 0x9743ae41818b92 0x42e08588bc8433 0x8de21d80390cbe 0x8dc02f8bd90e95)) (q (w 0x10ec02480390cbe 0x24a024c06309e2 0x179a02fc7750b92 0x3e4098406383b2) (w 0x324c15182a10296 0x98432781270bce 0x7bc18489b5015e 0x12629b80488263)))))) (q (q (q (q (q (w 0xd720a5c1cd0769 0xd241db8255177e 0x122a11bc8251036 0x95c044423f845a) (w 0x2261a483dd0446 0x179a160c5c907b9 0x1ca10cc219078a 0x804456407385e6)) (q (w 0x74c150814e8403 0x49c07c812d0102 0x193c6498da70bce 0x26d40f780af04c2) (w 0xe432f82230612 0x1f2406e88a88103 0x2bc0d486cf148e 0x37618489b503de))) (q (q (w 0x22a207cc2191049 0x5043c840e581ca 0x7e409841418eda 0x54c0a0848f0263) (w 0x26d401c865f08de 0x3e40f780490612 0x22bc29287468283 0x7d412e8080829f)) (q (w 0x6a4367886b0eea 0xc244da848f0ac2 0x86c03e415383de 0x1340a781530286) (w 0x1240a0804d88aa 0x50c3b7414f81f2 0x3e40a0814f117a 0x53e21882388283)))) (q (q (q (w 0x54e02488e302dd 0x10c416c825502dd 0x2ac3b6416f8092 0x54c0b783b901a6) (w 0x8c443188a7110a 0x26d40f78583161a 0xc320a9c0490612 0x204096832d03ea)) (q (w 0x97c09a8b0b07e6 0x185c31286fb07b6 0x6a43678a470be2 0xe432f8223015e) (w 0xc244da848f0ac2 0x4b615182a103de 0x3ec3db8ec10f5d 0x3bc06383e882df))) (q (q (w 0x98430080390cbe 0x29c2bc40c783de 0x31c09683f1092a 0x291c118820102de) (w 0x6a43678309136a 0x202063c1ef0092 0x15e424a81f50c22 0xebc2b8814f0772)) (q (w 0x8c424785610aba 0x6a43678309136a 0x54c063813103de 0x50407c84550b7a) (w 0x90407740818092 0x16f404088b101ba 0x3e402480390cbe 0x3e4024804d0103))))) (q (q (q (q (w 0x1340c0802e809b 0x12411881410102 0x185c0f8816a805f 0xcf40cd80230076) (w 0x133c26984e104ae 0x208c412811d0256 0x2074410814d02c2 0xe432f82310f46)) (q (w 0x26d452382610c72 0x8e01780490612 0x22c45b680490ed9 0x12401780390cbe) (w 0x61c1638c928077 0x1360f783950256 0x7bc01d83951336 0x98432786390046))) (q (q (w 0x205a011c5bd005e 0xd1c1c6839d0736 0x27a4574857d05fe 0x53441188251056) (w 0x291c01c86e31042 0x1240d486cf0612 0x6ca040c023005e 0xec0f78177009a)) (q (w 0x193c01780230102 0x79c011c2610c72 0xee07d8202805f 0x197c4128b6d0eb9) (w 0xb5a026c02f0072 0x1e4c11880390cbe 0xf6118803d054a 0xe432f80891161)))) (q (q (q (w 0xc244da81ef015e 0x20613086390076 0x524042820f0ba5 0x4dc09480470a26) (w 0x88c481833d0be2 0xe4371865f039a 0xec18489b5015e 0x6bc0bb82610c72)) (q (w 0xe5415182a1053e 0xe54152879303de 0x12c401e859f0102 0xbc01185bd03de) (w 0x22da011c04d0092 0x7bc05788b101ce 0x42a01ec309136a 0x8c01e81770652))) (q (q (w 0xe432f804d03de 0xeca011c049005e 0x8c423f820b044a 0x1aca017c0230092) (w 0x78a01ec02f03ce 0x266c3c58777099e 0x49c2c282d501fe 0x79c01c865f1826)) (w 0x8c401185bd01f2 0x1ec049007a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119309226369078),(1,94018043199622),(2,9187320822454533054599),(3,1121499123834781831),(4,995415378846400626),(7,76471457997162163891142791),(10,14429937710),(12,102816619036718),(14,80273610948624),(17,12483190839),(18,102815948431406),(19,114859759901112008570535995),(20,16912924726),(21,940939013525975979596590833680),(22,14430003320),(23,1139547610090520631),(24,139100771770541),(25,14161666199),(26,1204336),(27,309521281802300121994276331554),(28,413),(29,20267261987),(30,139100703612974),(31,13087326224),(32,1121499123834839191),(34,963884132261617799),(36,15772106807),(37,16913129658),(39,118210050277488),(40,986406528108871734),(41,115461137539186),(42,8120639516),(43,1117005969499996207),(45,9335174024612338483314),(46,842273195205484590),(47,138550948364343),(48,4612167953620597448730),(49,7583760401),(50,1558296054712582170),(51,76171477274726777544450103),(52,37783101309053563033591825),(55,1117019165250994223),(56,70730241085243671794761843),(57,76473745623136726280667330),(58,111234531356220838533414989),(59,8486475169637500330190),(60,66196621566119241565003914),(61,321),(62,8389091376),(63,9039742366815723085939),(65,1135035756072116315),(67,103372308216011947134992439),(69,66523607801873),(70,8154442781860782784658),(72,8338910223695779127410),(73,4026982425),(74,968376734557823090),(75,139102919409818),(76,312047499297970129331802322202770304161591971738107910),(77,14698537099),(78,138555109040156),(79,13872514559911175979064),(81,50583642456090),(82,1116992768448077871),(83,59487983428382150590640564383324520527),(84,1139513522344231051),(88,247613398103517339262421909510),(89,70730646787462470421659686),(90,8486470661088258187311),(94,8043748803868984664179),(95,117659959222411),(96,62480652945560966867165760774480781391),(97,6936818037214422122542),(98,7505108117011886765905585816625250),(100,113648177664776872191967287),(102,96720817753091287584038941),(103,12765664863547799822362),(104,76473745623140574906990706),(105,103367400792108542871592982),(107,1540278906820018198),(108,1612415116274950179),(112,96768433111086),(114,1053968764360327267),(116,136903090692231),(117,8486430115488411803690),(118,30239724085265),(120,76473192009125537338515503),(123,93469628833838),(124,12482723895),(127,12483166264),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,1657386792259280920),(134,13577857542692556046415),(135,1139547609688113266),(136,13577348635934461648913),(137,1396146123604959254),(139,7932937721840172687406),(141,116561924391106),(142,102258474156079),(143,8486326530504804843567),(145,76170960549680344446976047),(146,136351656140854),(147,491576),(151,10846928735012546469894),(153,9335174021863827759218),(154,108203325485551235583762470),(158,100616522227758),(159,127005875298350),(161,68723436609561),(162,1540279456911474710),(163,1139547610358931637),(165,1657386792527921199),(166,8634112156672665083962),(170,297139765346391497843291848738),(171,1558295504352788506),(173,1504246261309063238),(175,62129386946608),(177,8634112154473641828406),(178,7261870192064704909931283600498710),(179,66528037232657),(180,8389001245),(184,102816619053134),(186,175938504933424),(188,411077715827796721407849408258558233034758),(189,8486321990614984810518),(190,47834259308566),(191,118209782366265),(193,1121520566727778418),(194,1761304),(196,102815813951534),(197,284382826427598206187929266003379983757773406944378909),(198,129205234262155),(199,986388932970201200),(200,1053936882281431087),(201,1053944578930204810),(202,74055340563570306096980055),(203,138553900974141),(204,70729097265501268687601711),(206,9335070416529591173234),(207,1139513521672708142),(208,108208048306892169431007289),(210,1139531660124676121),(211,1035927975155327015),(212,416),(216,886430053425704782943010357286),(218,100617260679303),(219,9187316318854703898670),(220,111229661465332671828172857),(221,16644489276),(222,481935193277063238),(223,1666451723256750181),(224,138552290164797),(225,70729023455975086385676342),(227,1441218405171699737),(228,1515580),(234,175929980952593),(237,100616455241776),(238,4612194984015327363119),(239,138555109113913),(242,107214867447922),(243,1892398),(244,12282183815),(245,13824811032),(246,1548344),(249,139101979762861),(251,202317723639856),(254,458799),(255,102816485367922),(258,102816619585650),(259,100617327632498),(260,102816350888050),(261,76473745587089785239273586),(262,819754100241612915),(264,9335151509913944686795),(265,8486430117692334096440),(266,14698520715),(267,208915598712892),(269,7583703064),(270,62126366629905),(271,1139544860908798132),(272,581901339779398861847520264306),(273,175929444196393),(275,139102986346675),(276,70730646931578211273465906),(277,9335174024062179360814),(278,139103053611202),(279,1121530463070642376),(281,136903761952962),(283,5050894461380814227770967794860079),(287,1139529466940817602),(288,12483166269),(289,8389107728),(290,1666466566462398562),(292,824256598410469415),(293,623976789872637226950875914266),(295,16912957496),(296,1117005963258945614),(300,7158178967747667476526),(301,940939013525975921322474823739),(304,432),(307,13873068504864365666332),(308,34156102471265843266838545),(310,76170813119893521187037271),(313,1139544861982654658),(314,1859630),(316,569508639874070957905364803631),(318,2332724719933924086383570313297926),(319,6899902023371278147630),(320,7505387856700126030729720984199195),(321,76473192009122788559372335),(322,69520134538887691735285807),(323,842273747646120104),(324,9335174026812032729202),(325,891813340661211182),(329,8670811987839701573747),(340,101716235460654),(341,7158160957199126675594),(342,7158165463545855164462),(343,569508639911113083534466506799),(344,5132029044302060202455005937057839),(345,986406526230118514),(346,8633918497493259206703),(347,100063075033111),(351,8633923006042299793455),(352,138550948274223),(353,136903963369553),(356,128650444619825),(357,792727004248072238),(358,21475328056),(359,21475328048),(360,21475295280),(361,491567),(375,139102919475354),(378,9335174024062113013954),(388,420),(392,16980336835),(393,936862535504175239),(398,1139547609016713330),(400,1035945575865450695),(403,842273745968218226),(408,1117021365884239977),(410,83016886444082),(411,1035941176207073319),(412,120410953375858),(413,134155586650226),(414,1360149213027319846),(420,7583760431),(426,14362820694),(427,517972787932479526),(429,134705409843314),(430,63779392733266),(432,139104933027954),(436,120410819158130),(437,1053962173263995018),(443,120410684416114),(449,32989308665882),(450,134704335839346),(456,76171514150199426742018163),(459,1657386792527724592),(460,7343088965789655503642497999257626),(464,50031738830877),(473,1139547610627408053),(476,14362787926),(479,1657386792259289136),(481,26391433527334),(484,491568),(487,9298276030116244635762),(489,121510397894811),(490,842273746773524594),(491,139103926132850),(492,101167351881842),(494,7583793199),(496,1121499123901980838),(509,9335174021861613166706),(510,3758481425),(511,896319142465953906),(512,544997684231667760),(515,16376160370),(518,8117553798412569755763),(520,1135044009322422387),(522,9003029041347177382002),(531,76472675608380615521681522),(532,4243215057748501389391),(537,9187460451637516640371),(538,102816619323506),(540,48384350666774),(541,1925166),(542,175925820301337),(547,6863013045421294633075),(548,1121520564580032626),(553,129205167079563),(554,1695790),(560,626468390119487666072776704115),(566,8486488680436113793171),(574,9298276030114432434290),(575,1139547610090455154),(582,1099002566443196530),(584,1441220607818981405),(585,846779546565165170),(586,111829881547431942942285874),(587,842274297670320242),(588,1139547609419415733),(590,103366643630227),(601,7932942225992777425031),(602,9039742366815723110515),(618,76473708729631534216478835),(620,7018293144695921571928420030791706),(621,1121511768487010418),(622,12765664862997775466522),(626,1139547609687883890),(627,972895730300936330),(628,1139547609419415666),(629,931005871429888218022766116918),(633,3948067152569081397327),(634,3959816221),(635,8338910223695174844530),(641,463919145969901590),(652,1139535512979595432),(657,118211661455507),(660,986406525961592946),(663,1017931725567844466),(673,1017933924591100018),(677,270242369075757094),(679,569518312461471699435135221875),(682,873796744336531594),(685,9335110950026084720754),(689,9187537010630480781426),(693,6936818044912748806259),(695,1139547610090717298),(698,886401642377635721902182555727),(701,1103481976277581939),(705,428),(706,175925820325917),(707,10884029392041627942946),(708,846779546565034098),(709,1548336),(710,6899902032168378056819),(713,175938772336687),(716,508966136889966640),(717,1657386792527716369),(718,1139547609419292786),(723,136351924568121),(725,100616455217266),(740,16912957501),(749,1035941171509780551),(750,103371643899028217363316815),(755,458800),(768,3547451),(770,424),(772,517964540790104090),(773,113254932652091),(774,9150458859502760444038),(776,119852807692343),(778,127008090284167),(780,487322567697236210098364656279447784841295),(796,3547439),(807,3547447),(820,3547457),(821,842273196279382070),(827,80273610948720),(833,1135009922515615898),(854,1053922586415644778),(857,15705358563),(860,3383655),(871,3416427),(939,80273610948632),(976,819735405792378934),(984,927821796849270862),(1125,196819561537571),(1126,136347495833649),(1134,3383599),(1137,1117021357562339383),(1142,3481959),(1153,175929444204591),(1162,14429905050),(1164,1139544861848600780),(1174,963850593868234838),(1175,3481935),(1176,3449143),(1182,1134987379708313724),(1193,3383607),(1199,3449175),(1212,14698373270),(1214,7932924192900087103622),(1215,102814740168794),(1216,12550586507),(1229,126456320278589),(1232,138554169442365),(1237,13825343535),(1239,3481969),(1242,3449203),(1250,124806851911818),(1267,12282183827),(1287,3481963),(1298,3514715),(1303,129207314784410),(1304,401455),(1311,12349530259),(1312,118211393167510),(1314,13577366650333239574576),(1315,3449191),(1329,16644513965),(1334,136903694032953),(1338,120410953146502),(1355,100617260679225),(1366,120409074057386),(1384,136905573990569),(1391,136903627784342),(1393,175930249510941),(1394,120409141239986),(1413,13208413754460270772294),(1414,3514711),(1417,1121530462131069129),(1432,136903963369680),(1436,116010826260627),(1439,927821796849270831),(1444,1121530463070388391),(1446,1058466323049701515),(1462,1441214006856900633),(1472,103916131229862),(1515,1139547609687875765),(1545,16644489273),(1557,120410617757883),(1563,282280555164959807612756787240),(1568,113261911916591),(1570,103366643761299),(1585,8486470663288824971398),(1604,113813011087441),(1616,1121530462130905270),(1630,1139544861848338604),(1632,1139539362880913579),(1639,113262180384815),(1643,8634062630277010899082),(1648,100060860170287),(1650,873796744336457862),(1652,118210050842763),(1653,119860592590895),(1663,13577348635934797389872),(1674,7158165463545855164550),(1678,6752183951195412414550),(1681,873798944500670602),(1695,981899631557959818),(1714,13087727702),(1718,103366643605651),(1740,103367622207080622914215958),(1748,1121521114201645228),(1751,98967590600728),(1757,8486430115490425069607),(1781,6863017558368784269427),(1783,1657386792259280913),(1807,8634098644228005576842),(1816,33853022344527157685223464),(1820,1053944574902657067),(1828,69521167673662056447795350),(1832,136353267253295),(1843,128658297176111),(1844,8523269561548874596490),(1848,873798944500695178),(1860,1035947767908229147),(1861,7158178974346951868550),(1862,66527970402391),(1879,102814740168732),(1880,102814740168816),(1884,1116995522328051832),(1888,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf41188067049d 0x1d5401b40478092 0x50c10b876d0ede 0x17c01c8713054e) (w 0x12401e804d81f2 0xf601180470b3e 0xe432f8a3102e9 0x17e01e8231008f)) (q (w 0x1394033c29f05a5 0x20602d8437045a 0x8c401781e50d66 0x12401e805f0046) (w 0x8c2cf804c805f 0x8e017804900be 0x1162017c2270415 0xa0426e403d86d2))) (q (q (w 0xc244da8583144a 0x1261db81a90d9e 0x13645b82c900f9 0x18a02fc2f700e5) (w 0x1ce41287370b4e 0x10c421982f5047d 0x9e203ec59f005a 0x2ec48a811f011e)) (q (w 0x7f427a8054810b 0x1e5a02ac0731462 0x22ec0e6808989ea 0xd24124833c811f) (w 0x31e02a8828815f 0x3763b7826b01fd 0x31c047805508a9 0xa941ee405588aa)))) (q (q (q (w 0xddc18e408f8efa 0x41419d40c7840e 0x3a404d80c7020e 0x8ba063c361080e) (w 0x15bc20a80331482 0x39e1b083d70d66 0x202a063c0c70a7a 0x23e22a8023011e)) (q (w 0xcf40bb807f0d59 0x9546f581211692 0x3a404d818f0692 0x98431c808f028e) (w 0xd52077c05508aa 0x15c413d8229010a 0x37ac0908b49067a 0x3a41a483dd04aa))) (q (q (w 0x98431c808f028e 0x216077805508aa 0x3e61a48255147d 0x23e011808f0fed) (w 0x57405d823706a9 0x37ac15782790136 0x53412a80f91a2a 0x115440a8825023a)) (q (w 0x15404780e90a72 0x38e41d0879281d3 0x115404280ef110e 0x23c0a380e90a72) (w 0x48a025c04b00aa 0x31c22a80230582 0x12c29c808f00aa 0x29d42a7404b8a7a))))) (q (q (q (q (w 0x45c05d8447027e 0x64c15440558096 0x26aa042ca6304ee 0x4943fb408f8096) (w 0x11b402a40c78046 0x169c10940e98096 0x1d82077c04b1052 0x42207cc869034a)) (q (w 0x22207dc4cf034a 0x3ec07c4089919a 0x71c10d40f988de 0x197c2e4809d0792) (w 0x6943b540fb8072 0x22407d846f01f2 0x3bc01c86e306aa 0x3e602580c701d2))) (q (q (w 0x179c2c281d90e59 0x153c59c825500e6 0x31c08b80bb18c6 0x12c07c82610cd2) (w 0x2084088873680e7 0x3ee0258829102e 0xe9c1a9830b0131 0x12458580750346)) (q (w 0x4d467f83c9077e 0x216c0ec81d5091e 0x12c011873d10c6 0x19a450789af0352) (w 0x23b426788cb04c2 0x15d408640498c0a 0x26bc267843b0092 0x126044860511da)))) (q (q (q (w 0x1d60ec899b0791 0x3ec02480998e8e 0xd540df8605135e 0x3e418489b500e6) (w 0x1ce0e281da8093 0x140a07cc035088d 0x48407c80a11d1a 0x176c21d88b106ae)) (q (w 0x219406380e906aa 0x12445d88a90096 0xd547468428820f 0x22ec083888700aa) (w 0x12401a88651152 0x2462024c04b018e 0x122c2088077048a 0x26d421880c505e2))) (q (q (w 0x9c40840c58612 0x197c389845f08de 0x1fdc0b18039018a 0x8c21880e90876) (w 0x161a062c0490096 0xf2409781a304c6 0x764035859b0bce 0x12dc269875d0e6e)) (q (w 0xc1c21d80b3029a 0x8c3d1881d102e 0x181447689af0096 0x16140b181a080d7) (w 0x1ff43be83070876 0x23b402580230002 0x613086690c0a 0x1cf40ec860b0791)))))) (q (q (q (q (q (w 0x1fc00e40b38096 0x10c1d185b10516 0x8540ad848b0642 0x11841a3837d05e2) (w 0x11bc10f805f081a 0x181449781470622 0xd54183843b036e 0x151c0c540438096)) (q (w 0x1d0c396875109a2 0x75c0e981d9096e 0x172402683c9091e 0x2cc06c83070086) (w 0xd5403580010876 0x1c4c3028a0f11da 0x26402480c50072 0xf240ec87348003))) (q (q (w 0x1fdc3be82a50087 0x148c56f405f8046 0x179a035c0550176 0x7646f7841b14da) (w 0x205c40d87370852 0x1fe01c86e30096 0x1d0439682a50199 0x95425a85b6818b)) (q (w 0x7646f785e7099a 0xe4371865f018a 0x1d02066c07f0166 0x2840698789043a) (w 0xd5403f80b3019a 0x160c586805f00d6 0x31202fc0010092 0x8c40380bb00ea)))) (q (q (q (w 0x1ae13086691042 0x55445383010379 0x1d1c0ec83a30876 0x20842cf806b06aa) (w 0x220c02588610f82 0x6024800100be 0x106c2dd825501fd 0x133407c80a10872)) (q (w 0x3941ab84b70242 0x23b421d85db1162 0x22a402a860506aa 0x124000880b006a) (w 0x4ca000c04b0046 0x14c042403588de 0x359472482210a52 0xfc402883390176))) (q (q (w 0x1caa024c04b0046 0x133c0608def084a 0x26bc3818b0d0112 0x181401c85830166) (w 0xd5407780518d66 0x26400080490876 0x12406e88ba8093 0x11fc237802e8093)) (q (w 0x167c01181c31022 0x1d0c01b8750805f 0x76416487370e5e 0x167c01a85c90792) (w 0x38c201bc2750876 0xcac0e8846908ce 0x8cc08d874b004e 0x1dbc156843d042a))))) (q (q (q (q (w 0x22f4334871302a2 0x98401c84f504aa 0x20943c980ff006a 0xbc2a180371096) (w 0x12421d82750306 0x9ac3cb40278002 0x6140ec85e709ea 0x98433480bb018a)) (q (w 0x9c30289af01f6 0x3a241c1402f818e 0x13dc02881e11336 0x3ec359802f06aa) (w 0x421d8605135e 0x764015402f804e 0x19a42e4804d059e 0xe438982610c02))) (q (q (w 0x672015c583144a 0x16ac103803582b2 0x1acc015802f07b2 0x10ec30289af01f6) (w 0xbe06380270002 0x55c1c18173186d 0xd3406a83a104ca 0x22ec45882cf02a2)) (q (w 0x225c4128865110e 0xbc120879301fe 0x289413086690046 0x9c025843b0b06) (w 0x78423f402f8002 0x167c0e183831022 0x8c3fb877d054a 0x20043be86b301aa)))) (q (q (q (w 0x401187f70876 0x232011c02f004e 0xf5c09980d10a5e 0xde21d86b30456) (w 0xae0ec802b0e6d 0x2094443825b1161 0xdc2e483c90056 0x8c01380010876)) (q (w 0xe438982610c02 0xbc0258583144a 0x8e0258cce8003 0xa94396806d0165) (w 0x4011c2d30046 0x79c000804b1356 0x404780230003 0x1d94069876a8003))) (q (q (w 0x238c04f40238ec2 0x202445a88b70662 0x2013c0390e06 0x7fc000402b83f6) (w 0xde15d8000805f 0x2024c0e30001 0xa44000404b81be 0x1461468000809b)) (q (w 0x2029c0db0001 0xa640004055852a 0x1ae14d800080bf 0x203ac2970001) (w 0x814000407f853a 0x960128000810b 0x2044c1890001 0xaf4000408d8412))))))) (q (q (q (q (q (q (w 0x2661478000811f 0x204fc97f0001 0x2f5c00040b387aa 0x31621380008183) (w 0x2063c66b0001 0x311400040cd87f6 0x356224800081a7 0x206cc27f0001)) (q (w 0xa1c00040db8506 0x37e5a6800081bb 0x2071c48d0001 0x125c00040e58926) (w 0x3be26d800081d3 0x207cc2b10001 0x3ae400040fb9302 0x41e757800081ff))) (q (q (w 0x2061c0c30001 0x3ac400041098d06 0x43615a80008217 0x2088c56b0001) (w 0x12cc000411788a6 0x3c60788000823b 0x2054c0a90001 0x64000411f857e)) (q (w 0x48e2c480008033 0x2092cd6d0001 0x7cc00041298526 0x4b60c680008257) (w 0x2097cc2b0001 0x1464000413182e2 0x4d61f080008267 0x2020c0410001)))) (q (q (q (w 0xc9c0004137893a 0x5062c68000827f 0x20a1cae50001 0xffc0004147886a) (w 0xc601880008293 0x20a6c1990001 0x244000414f850a 0x11602280008123)) (q (w 0x20a8c19f0001 0x156c000415399d2 0x55e556800082ab 0x20acc9790001) (w 0x254000415b84b2 0x5600a8000812b 0x202ec05d0001 0x14000415d9d16))) (q (q (w 0x1e0038000800b 0x2007c00f0001 0x1e4000404f809e 0x10e021880a8003) (w 0x1e6028844f09c9 0x4d2047c08f001d 0xa7c02a41618722 0x5ae2bd8cbc82c7)) (q (w 0x201c4008ec10ff9 0x34c0b5805482df 0x216c053888681a7 0x5ae0f08074814f) (w 0x16012800502b5 0x174024845500e1 0x39c2012c0150876 0x28fc156405d8112))))) (q (q (q (q (w 0xf6235803c8113 0x11bc2e8821108b5 0x204415c82ce82e3 0x5bc40441738efa) (w 0x1ee03d817282df 0x1e623f80790add 0x32f20b5c29f02d5 0x5c20bac075032a)) (q (w 0x9d421d836100f2 0x5de589822e80f3 0x5d40c0c29f0375 0x5421d83b902a2) (w 0x2b8c04e4175804a 0x304c0ba802704da 0x98433484550772 0x9e01280150876))) (q (q (w 0x3241c6834d010d 0x9c06584d909ba 0x160c5128b0d0772 0x115405380390e06) (w 0x9421d860511da 0x18643d84025802a 0x60406240278d5a 0x1caa043c46f05de)) (q (w 0xadc055877302ce 0xee415b84eb014f 0x65a062c0390e06 0x5141288127060e) (w 0xf3c1d780c502fa 0xf42c18b0d010e 0x115421d8c130d66 0x541dc80250092)))) (q (q (q (w 0x21e275880a807b 0x78403a829f0599 0x304c06280870476 0xe4334864f0e06) (w 0x13da062c01504c2 0xee4053823b03c2 0x304c04382610c9e 0x9400a80390e06)) (q (w 0x14c21d86b3007a 0x3640384025818a 0x3284061403d802a 0x2840a2841b15a2) (w 0x335c1d7838502b2 0x3ea038c0150772 0x422043c015017e 0xf406a807900e2))) (q (q (w 0x2c3404386b3004a 0xf621d84550b06 0x974049816b0669 0x5bc07a80a10046) (w 0x2c341dc814102da 0xf43028a0f0b06 0x1c621d8455002a 0xa7c01180930085)) (q (w 0x2c3407a81370142 0x115401e80710b06 0x1db2011c0150772 0x1dbc3b5872b04d2) (w 0xcd4308825d0ec2 0x13dc0f080f50052 0x94359802301a2 0xee421d8455007a)))))) (q (q (q (q (q (w 0x2340844029802a 0x8c06a80d10052 0x10ec359803d002a 0x24c3b04023804a) (w 0xedc1ae40298382 0x218442d8863091e 0x1d043088062807b 0x107c0584043910e)) (q (w 0xdcc1a7876d0846 0x182426e83990bba 0x7c401e8043076e 0x7c2b8822901fa) (w 0x5b404c815b197a 0x18145078b0d00a6 0x32c2c18a2509b2 0x12418489b5037e))) (q (q (w 0xee4011843b08aa 0xb2a01ec151002a 0xb3c6d78757038a 0x34c14f80370126) (w 0x54401e82610cd2 0x289426c80530096 0x115402480cb0b06 0x541dc80230876)) (q (w 0x13741a68082807b 0x184457140438c12 0x10c031c88d0f12 0x19a42c18a250052) (w 0xee426c803d04c2 0x11542c18a250196 0x5421d80230092 0x1db44d08092807b)))) (q (q (q (w 0x1e3c134872c8087 0x10c13680610f26 0x19a41dc802900c6 0x115401e80d104c2) (w 0x32c02480250d66 0xa600a843b0046 0x20243be824b0ff9 0xf406880291002)) (q (w 0x8c065804908aa 0x10ec3598025002a 0x1d3c0d887468047 0xa609e8100804b) (w 0xcac42c87b304f9 0x8b406780650146 0xf62c18a2508be 0x10e015805109a9))) (q (q (w 0x1fc028c05d0045 0xf2414f805e80bb 0x3ec12380e1038a 0x7a4028805d02ba) (w 0x13415540518046 0x14402580530052 0x9c496404d8046 0x9e029804b01fe)) (q (w 0x9c05b807301c1 0x10ec30288ed08aa 0x183200cc019002a 0x13400c8085036a) (w 0x14402580530052 0x3dc2f340198046 0x224002802904aa 0x64028804b00a6))))) (q (q (q (q (w 0x35a002c1e70046 0x7dc0bc401982ca 0x197c1ee8223039a 0x98431c80390dc6) (w 0x860108235015a 0x22344618d990ee9 0x9bc09d81348047 0x47c01584d4804f)) (q (w 0xae01b83b28053 0x128c252814b112d 0x26c0ae810c806f 0x494057404d800a) (w 0xa7c02a816d0206 0x1460ae800507ba 0x1d5a014c0310051 0x12c063810b16da))) (q (q (w 0x19c03a405d80a6 0x155406d405f841a 0xac002805f0026 0x14602886768027) (w 0x64202fc2b903b9 0x4340a0820d0232 0x1dbc248875280c3 0x18e2c9825d0eea)) (q (w 0x1d82032c0bd0089 0x162a038cdbb0226 0xc1c00c40738396 0x1d651880ea8033) (w 0x1e60b680050a6e 0x1fe0948ce500fe 0x18e4028858b0259 0x279c0028a3104c2)))) (q (q (q (w 0x11a03fc53900fe 0x4e002807f0026 0x98403d866900c5 0x119402f40839462) (w 0x21e041800480bf 0xff409382430ea1 0x21a046c2550113 0x304c04440138026)) (q (w 0x28c40318172810f 0x2a5c0f6806a8127 0x4c0ae81030202 0x140138e668133) (w 0xa60338028804f 0x21ec39f808b0ec5 0x2a401380288117 0x1040354029800a))) (q (q (w 0x4841e1816d01ea 0x179c14f8255026a 0x1060028a3105a6 0x72c395826b0e9d) (w 0x1c0c133808902d2 0x22404dc1df0072 0x26401480410116 0x1403f8013122a)) (q (w 0x1352014c01313ce 0x3e4054811500ce 0x104002803101e2 0x22a04cc07f0026) (w 0x28c404e81690046 0x3d40508583161a 0x24540208099009a 0x1403f80290026)))))))) (q (q (q (q (q (q (w 0x3403c81408027 0x1403085390026 0x7a4009800d0016 0x1cc02a400b8026) (w 0x140828103003a 0x3600580530096 0x44406084850931 0xb4c0fe829f04aa)) (q (w 0x4e29b807502da 0x4e0098031000d 0x954011c1610499 0x3cc00980830112) (w 0x2c00680050a6e 0x7f40dc8e50801b 0x14dc01c86e305a6 0x3427880050b7a))) (q (q (w 0x2240b481de8027 0x340098a31013a 0xf4675400d800a 0x8cc07585d70c2a) (w 0x154095816d035a 0xdc169829f023e 0x174015801f041a 0x19a402980cb1462)) (q (w 0x12401c86e304c2 0x24c002800d0016 0x4e00282610cd2 0x40400e8a9707f9) (w 0xc406e8007003f 0x2c029804b004e 0x1e0098005001a 0x24f4085846500d1)))) (q (q (q (w 0x41c35687b1003a 0x9e029804b013e 0x14c0258e690045 0x9c05b808d0016) (w 0x4c00380050016 0x11c0024007801a 0x7a011c0070027 0x14c0258005020a)) (q (w 0x10c129401f8016 0x2dc00781390062 0x8c0188191003e 0x1c002800d0096) (w 0x26c045400d8016 0x21c0448255023a 0x1c0068087003e 0x179a003c00b000a))) (q (q (w 0x365188057014a 0x72011c539000d 0x12c3ab87a101da 0xc4c08d401d80a6) (w 0x4440958cc106d6 0x1240258005023e 0x2c029820d000e 0x14f400e82f500ce)) (q (w 0xac0058005000e 0x18e4028401d8046 0x1f400e8261008a 0x124029804b0a7a) (w 0x4e00980070016 0x4c00ec065003d 0x4e003800b0092 0x124002801d0105))))) (q (q (q (q (w 0x1e00980070016 0x3bc28383d300d5 0x4cc13885d3005e 0xd84274859d021e) (w 0x9743fe400b8512 0x643b540138ec2 0x257c498800504ba 0x6143b14019948e)) (q (w 0x53a00cc25d0032 0x33429b8da9138a 0x21408b800502aa 0x348c09f401d800e) (w 0x1c042804902ae 0x2e40018000803f 0xce404a82b301be 0x1bc00240018092))) (q (q (w 0x69c11e40238a6e 0x7aa013c00500e2 0x6401340298156 0x3104002802900e2) (w 0x24c32f866312a6 0x411983b90016 0x14dc0028049145e 0xcdc19e4001800e)) (q (w 0x144c69f851102da 0x158c1ad8397022e 0x5dc03b88dd135e 0x2cc4161865f0cca) (w 0x13c0048b6d039a 0x1429b81850862 0x5ea000c001000e 0xada004c349056e)))) (q (q (q (w 0x6412b803b0042 0xc2400486390026 0x14dc00083b904c2 0x33840024001800a) (w 0x601180010ffa 0x20c003836102e1 0x2e02480050002 0x2c006c00d0009)) (q (w 0x4e1a4804e8017 0x1c00280811ccd 0xe432f80628033 0x1400080190043) (w 0x1cd41d185988033 0x9cc2728513053e 0xd8402d8437045a 0x1440581cd000e))) (q (q (w 0x8c02f88108047 0x20243be880b1002 0x473380190ffa 0x4a000c00b000a) (w 0x32005c005000e 0x72407440018002 0x23740b6833c801b 0x48409c865f001e)) (q (w 0x13c4be80b31206 0x1405d817f016a 0x1c0aa8085022e 0x387c01a400f8a6e) (w 0x434059824d00a6 0x21400281530176 0x32009c0070002 0x16c4273400d898e)))))) (q (q (q (q (q (w 0x387c0a480e308fa 0x2cc12680530202 0x140a980bb021a 0x23a00cc007010a) (w 0x142c05980e50272 0x7c3068091016e 0x21408b801d001e 0x25a007c007028e)) (q (w 0x12400f815700b2 0x24200ec007010a 0x53414f801d001a 0xc400780131cce) (w 0x3600280070002 0x1b421886b90049 0x52416884e70cbe 0x34740e6812104aa))) (q (q (w 0x13c05a80b3049a 0x21400283f10176 0x26aa007c0070262 0x271412682550692) (w 0x14dc00f800f0122 0x1c0028085022e 0x152c0908b80801f 0x6ac14f8a31058a)) (q (w 0x2140ab814302da 0x48a009c005000e 0x76002800700ce 0x14c4e28e1f0165) (w 0x4c048801d0096 0x1c006800f0032 0x241dc40018002 0x3629e80008013)))) (q (q (q (w 0x39a007c5390001 0x1c2b7803302b2 0x401080138d66 0x660068005001e) (w 0x6440581cd00f5 0x1c002838b0262 0x3c000800d0026 0x140058008801f)) (q (w 0x4c4006800f1826 0x600380010716 0x44000400585ca 0x261718000800f) (w 0x2005c2df0001 0x6c000400d802e 0x461708000801f 0x34003800f0005))) (q (q (w 0x3c0038b3e8007 0x5e0f38013801a 0x20cc27983a3007d 0x4c21d8015108e) (w 0x5c421812f106e 0x4003882f0cee 0x24008800d001e 0x57a007c539001b)) (q (w 0x133c01f81cf1912 0x14f4421884b005a 0x44005800d1066 0xf72009c0070002) (w 0x34424a81e102c6 0x1004522885310ae 0x14f41ce88471086 0xfc441b839b001e))))) (q (w 0x18144d78309136a 0xfc0e78013025e 0x1400080031096 0x1c008800b001a) (w 0x115400640018012 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h32 h55 h59 h61 h79 h80 h95 h111 h112 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577744 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4040,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1271,(R Z2193 u59 59),Z3339⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1464,(R (R Z2404 u15 15) u48 48),Z3668⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,(R u119 Z2727 119),Z3854⟩,⟨Z1048,(R u98 Z1937 98),Z2981,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1311,Z2231,Z3500⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,(R u32 Z1501 32),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨Z917,Z1793,Z2768,Z3882⟩,⟨(R u18 Z1089 18),Z2017,Z3085,Z3984⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4091,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,Z1369,Z2291,Z3560⟩,⟨⟨Z568,Z4166,Z568,Z568⟩,(R (R Z1549 u78 78) u96 96),Z2623,Z3791⟩,⟨Z963,(R u98 Z1838 98),(R u127 (R u119 Z2852 119) 127),(R Z3908 u72 72)⟩,⟨(R u119 Z1168 119),Z2091,Z3195,Z4005⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4108,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1404,Z2336,Z3615⟩,⟨(R u79 Z659 79),(R u98 (R u65 Z1692 65) 98),Z2673,Z3823⟩,⟨(R u82 Z1008 82),Z1892,(R (R Z2938 u59 59) u61 61),(R Z3928 u76 76)⟩,⟨Z1235,Z2140,(R u63 Z3266 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4045,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1280,Z2198,Z3395⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1473 u31 31) u61 61),(R u112 (R u80 Z2479 80) 112),Z3683⟩,⟨(R u18 Z891 18),Z1764,(R u119 Z2738 119),Z3861⟩,⟨Z1063,Z1955,Z2992,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1325 82),Z2243,Z3517⟩,⟨⟨Z521,(R Z4154 u120 120),Z521,Z521⟩,Z1506,(R u98 (R u82 Z2577 82) 98),Z3739⟩,⟨Z934,Z1798,Z2779,Z3886⟩,⟨(R u82 Z1103 82),(R u112 Z2039 112),(R Z3093 u59 59),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4095 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1388 u95 95),(R Z2301 u61 61),Z3575⟩,⟨(R Z591 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u119 Z2639 119),Z3799⟩,⟨Z970,Z1854,Z2878,(R Z3913 u72 72)⟩,⟨(R u32 Z1187 32),Z2097,(R Z3201 u61 61),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4112,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u32 Z1412 32),Z2349,Z3619⟩,⟨(R Z669 u78 78),(R u34 (R Z1729 u2 2) 34),(R Z2694 u120 120),Z3829⟩,⟨(R u82 Z1012 82),Z1901,(R (R Z2959 u123 123) u125 125),(R Z3933 u76 76)⟩,⟨Z1242,(R u98 Z2154 98),(R u63 (R u32 Z3273 32) 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4049,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3452⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1490,Z2511,Z3706⟩,⟨(R u82 Z903 82),Z1778,(R Z2751 u125 125),Z3868⟩,⟨Z1072,(R u7 Z1976 7),Z2998,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1341,(R u112 Z2255 112),Z3536⟩,⟨⟨(R u79 Z550 79),(R Z4158 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1512 32),Z2594,Z3763⟩,⟨Z940,(R u34 Z1810 34),(R Z2800 u120 120),(R Z3899 u72 72)⟩,⟨(R u82 Z1115 82),Z2065,Z3113,Z3994⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1392 u95 95) u123 123),Z2311,Z3589⟩,⟨Z626,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2653,Z3805⟩,⟨(R u18 Z981 18),Z1868,(R Z2884 u55 55),(R Z3917 u72 72)⟩,⟨(R u32 Z1196 32),Z2109,(R (R Z3224 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4117,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R Z1441 u76 76) u96 96),Z2361,Z3635⟩,⟨(R Z697 u16 16),(R u98 Z1735 98),Z2700,Z3835⟩,⟨Z1027,(R u34 Z1906 34),Z2965,(R Z3937 u76 76)⟩,⟨Z1251,Z2170,Z3323,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨⟨Z469,(R Z4146 u120 120),Z469,Z469⟩,(R (R Z1497 u95 95) u125 125),Z2537,Z3719⟩,⟨(R u82 Z910 82),Z1782,Z2757,Z3876⟩,⟨(R u18 Z1077 18),(R u119 Z1990 119),Z3015,(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z146,Z4087,Z146,Z146⟩,(R (R Z1363 u31 31) u59 59),(R Z2273 u76 76),Z3543⟩,⟨⟨(R u79 Z556 79),(R Z4162 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1516 32),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z951,(R u98 Z1827 98),(R u127 (R u119 Z2846 119) 127),(R Z3904 u72 72)⟩,⟨Z1130,Z2077,(R (R Z3120 u123 123) u128 128),Z3998⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4103,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1397,(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2664,Z3810⟩,⟨(R u82 Z998 82),Z1880,Z2932,(R Z3922 u76 76)⟩,⟨(R u32 Z1202 32),Z2116,(R Z3229 u128 128),Z4017⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4121,(R u7 Z357 7),(R u7 Z357 7)⟩,Z1447,(R Z2380 u78 78),Z3644⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨Z1039,(R u34 Z1917 34),Z2971,(R Z3942 u78 78)⟩,⟨Z1260,Z2181,Z3328,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4042,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1273,(R Z2194 u59 59),Z3341⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1469 u31 31) u61 61),(R u112 Z2472 112),Z3670⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R u119 Z2729 119),Z3858⟩,⟨Z1051,(R u98 Z1942 98),Z2989,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1316 82),Z2232,Z3505⟩,⟨⟨Z515,Z4151,Z515,Z515⟩,(R u32 Z1502 32),(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨Z922,Z1794,Z2769,Z3883⟩,⟨(R u18 Z1094 18),Z2021,Z3086,Z3985⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4092,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1370,(R Z2297 u61 61),Z3564⟩,⟨⟨Z574,Z4167,Z574,Z574⟩,(R (R Z1550 u78 78) u96 96),(R u119 Z2626 119),Z3792⟩,⟨Z964,(R u98 Z1839 98),(R (R u119 Z2855 119) u120 120),(R Z3910 u72 72)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2093,(R Z3198 u61 61),Z4006⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4109,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u32 Z1406 32),Z2338,Z3616⟩,⟨(R u79 Z660 79),(R u98 (R u65 Z1694 65) 98),Z2681,Z3826⟩,⟨(R u82 Z1009 82),Z1893,Z2946,(R Z3929 u76 76)⟩,⟨Z1236,(R u98 Z2145 98),(R u63 (R u32 Z3268 32) 63),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1282,Z2200,Z3434⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1478,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3684⟩,⟨(R u18 (R Z900 u2 2) 18),Z1766,(R u119 Z2739 119),Z3862⟩,⟨Z1064,Z1958,Z2994,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1329 82),(R u112 Z2250 112),Z3521⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,Z1507,(R u98 (R u82 Z2583 82) 98),Z3741⟩,⟨Z935,Z1799,Z2787,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z1107 82),(R u112 Z2042 112),(R Z3094 u59 59),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4096 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3577⟩,⟨Z618,(R u32 (R Z1628 u31 31) 32),(R Z2644 u123 123),Z3800⟩,⟨(R u18 Z971 18),Z1860,(R Z2880 u55 55),(R (R Z3914 u72 72) u120 120)⟩,⟨(R u32 Z1190 32),Z2102,Z3220,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4113,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u32 Z1413 32),(R u112 Z2356 112),Z3620⟩,⟨(R Z692 u16 16),(R u98 Z1730 98),(R Z2695 u120 120),Z3830⟩,⟨Z1021,Z1903,(R (R Z2960 u123 123) u125 125),(R Z3934 u76 76)⟩,⟨Z1245,(R u98 Z2157 98),Z3317,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1494 u95 95),Z2512,Z3708⟩,⟨(R u82 Z906 82),Z1779,Z2753,Z3873⟩,⟨Z1074,(R Z1979 u55 55),Z3003,(R (R Z3957 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1343,Z2257,Z3538⟩,⟨⟨(R u79 Z551 79),Z4159,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1513 32),Z2598,Z3765⟩,⟨Z941,(R u34 Z1811 34),(R Z2801 u120 120),(R Z3900 u72 72)⟩,⟨(R u82 Z1120 82),Z2070,Z3117,Z3995⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4100,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1393 u95 95) u123 123),Z2320,Z3591⟩,⟨Z627,(R u32 (R Z1632 u16 16) 32),Z2654,Z3806⟩,⟨(R u18 Z983 18),Z1872,Z2912,(R (R Z3918 u76 76) u78 78)⟩,⟨(R u32 Z1197 32),Z2112,(R (R Z3225 u125 125) u128 128),Z4014⟩⟩,⟨⟨⟨(R (R u7 Z321 7) u15 15),Z4118,(R (R u7 Z321 7) u15 15),(R (R u7 Z321 7) u15 15)⟩,(R (R Z1443 u76 76) u96 96),Z2363,Z3639⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1736 98),Z2707,Z3837⟩,⟨Z1032,(R u34 Z1910 34),Z2966,(R Z3938 u76 76)⟩,⟨Z1254,Z2171,Z3324,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1303 18),Z2223,Z3495⟩,⟨⟨Z471,Z4147,Z471,Z471⟩,(R Z1498 u125 125),Z2538,Z3721⟩,⟨(R u82 Z912 82),Z1789,Z2762,Z3879⟩,⟨(R u18 Z1081 18),(R (R Z2006 u71 71) u111 111),Z3016,Z3981⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3553⟩,⟨⟨(R u79 Z557 79),(R Z4163 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1533,(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨Z952,(R u98 Z1828 98),(R u127 (R u119 Z2847 119) 127),(R Z3905 u72 72)⟩,⟨(R u7 Z1141 7),Z2080,(R (R Z3122 u123 123) u128 128),Z4002⟩⟩,⟨⟨⟨Z249,Z4104,Z249,Z249⟩,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1668 1) 34),Z2665,Z3813⟩,⟨(R u82 Z999 82),Z1882,(R (R Z2933 u59 59) u61 61),(R Z3923 u76 76)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R u34 Z2125 34),(R u63 Z3235 63),Z4018⟩⟩,⟨⟨⟨Z366,Z4122,Z366,Z366⟩,Z1452,(R u63 Z2394 63),Z3651⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨Z1043,(R u34 Z1922 34),Z2972,(R Z3943 u78 78)⟩,⟨Z1262,Z2183,Z3331,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4043,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1274,(R Z2195 u59 59),Z3382⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1470 u31 31) u61 61),(R u112 (R u80 Z2474 80) 112),Z3680⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,(R u119 Z2730 119),Z3859⟩,⟨Z1057,(R u98 Z1943 98),Z2990,(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4061 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1319 82),Z2233,Z3510⟩,⟨⟨Z516,Z4152,Z516,Z516⟩,(R u32 Z1503 32),(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨Z924,Z1795,Z2776,Z3884⟩,⟨(R u18 Z1095 18),Z2027,Z3091,Z3986⟩⟩,⟨⟨⟨Z194,Z4093,Z194,Z194⟩,Z1375,(R Z2299 u61 61),Z3572⟩,⟨(R Z588 u16 16),(R (R Z1552 u78 78) u96 96),(R u119 Z2632 119),Z3793⟩,⟨Z966,Z1850,Z2871,(R Z3911 u72 72)⟩,⟨Z1182,Z2094,(R Z3199 u61 61),Z4007⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4110 u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u32 Z1407 32),Z2339,Z3617⟩,⟨Z663,(R u98 (R u65 Z1695 65) 98),Z2682,Z3827⟩,⟨(R u82 Z1010 82),Z1898,Z2948,(R Z3930 u76 76)⟩,⟨Z1239,(R u98 Z2148 98),(R u63 Z3269 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1285,Z2205,Z3437⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1479,Z2488,Z3686⟩,⟨(R u82 Z901 82),Z1768,(R u119 Z2742 119),Z3864⟩,⟨Z1069,(R u7 Z1971 7),Z2995,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1331 82),Z2252,Z3524⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,Z1508,(R u98 (R u82 Z2586 82) 98),Z3753⟩,⟨Z937,(R u34 Z1801 34),Z2788,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z1109 82),(R (R Z2060 u72 72) u120 120),(R Z3096 u59 59),Z3992⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1390 u95 95) u123 123),Z2307,Z3578⟩,⟨Z624,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2647,Z3801⟩,⟨(R u18 Z972 18),Z1866,(R Z2881 u55 55),(R Z3915 u72 72)⟩,⟨(R u32 Z1191 32),Z2103,Z3222,Z4011⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4114,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1424,(R u112 Z2357 112),Z3632⟩,⟨(R Z694 u16 16),(R u98 Z1731 98),(R Z2696 u120 120),Z3832⟩,⟨Z1023,Z1904,(R (R Z2961 u123 123) u125 125),(R Z3935 u76 76)⟩,⟨Z1247,(R u98 Z2158 98),Z3318,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1296 18),(R Z2220 u123 123),Z3489⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,(R (R Z1495 u95 95) u125 125),Z2513,Z3716⟩,⟨(R u82 Z907 82),Z1780,Z2755,Z3874⟩,⟨Z1075,Z1985,Z3004,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1349,(R u112 Z2261 112),Z3539⟩,⟨⟨Z554,Z4160,Z554,Z554⟩,(R u32 Z1514 32),Z2610,Z3773⟩,⟨Z948,(R u34 Z1813 34),(R Z2802 u120 120),(R Z3901 u72 72)⟩,⟨Z1126,Z2074,(R (R Z3118 u123 123) u128 128),Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4101,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨Z628,Z1659,Z2656,Z3808⟩,⟨(R u18 Z985 18),Z1874,Z2920,(R Z3920 u76 76)⟩,⟨(R u32 Z1199 32),Z2114,(R (R Z3226 u125 125) u128 128),Z4015⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4119,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,(R (R Z1445 u76 76) u96 96),(R u112 Z2367 112),Z3641⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u98 Z1737 98),Z2710,Z3839⟩,⟨Z1037,(R u34 Z1911 34),Z2968,(R Z3939 u76 76)⟩,⟨Z1256,Z2175,Z3325,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4057,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1306 18),Z2226,Z3496⟩,⟨⟨Z472,Z4148,Z472,Z472⟩,(R (R Z1499 u95 95) u125 125),Z2539,Z3722⟩,⟨(R u82 Z914 82),Z1790,Z2763,Z3880⟩,⟨(R u18 Z1083 18),Z2011,Z3017,Z3982⟩⟩,⟨⟨⟨Z159,Z4089,Z159,Z159⟩,(R (R Z1366 u31 31) u59 59),Z2278,Z3555⟩,⟨⟨Z558,(R Z4164 u120 120),Z558,Z558⟩,Z1535,(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨Z960,(R u98 Z1836 98),(R u127 (R u119 Z2849 119) 127),(R Z3906 u72 72)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2083,Z3177,Z4003⟩⟩,⟨⟨⟨Z261,Z4106,Z261,Z261⟩,(R u32 Z1400 32),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1669 1) 34),Z2670,Z3816⟩,⟨(R u82 Z1000 82),Z1886,(R (R Z2934 u59 59) u61 61),(R Z3924 u76 76)⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R u34 Z2131 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4020⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4123,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1453,(R u63 Z2396 63),Z3661⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨Z1044,(R u98 Z1932 98),Z2977,(R Z3944 u78 78)⟩,⟨Z1265,Z2188,Z3333,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4044,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1277,(R Z2196 u59 59),Z3388⟩,⟨⟨(R u1 Z426 1),(R Z4129 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1471 u31 31) u61 61),(R u112 (R u80 Z2476 80) 112),Z3682⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2733,Z3860⟩,⟨Z1058,(R u98 Z1948 98),Z2991,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1323 82),Z2239,Z3512⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,(R u32 Z1504 32),(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨Z926,Z1796,Z2778,Z3885⟩,⟨Z1100,Z2030,(R Z3092 u59 59),Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1381,(R Z2300 u61 61),Z3574⟩,⟨(R Z590 u16 16),(R u32 Z1617 32),(R u119 Z2633 119),Z3795⟩,⟨Z967,Z1852,Z2872,(R Z3912 u72 72)⟩,⟨(R u32 Z1184 32),Z2096,(R Z3200 u61 61),Z4008⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4111,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u32 Z1411 32),Z2348,Z3618⟩,⟨Z664,(R u34 Z1719 34),Z2693,Z3828⟩,⟨(R u82 Z1011 82),Z1900,Z2958,(R Z3932 u76 76)⟩,⟨Z1241,(R u98 Z2151 98),(R u63 (R u32 Z3271 32) 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1286,Z2211,Z3451⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1481,Z2499,Z3697⟩,⟨(R u82 Z902 82),Z1777,Z2745,Z3866⟩,⟨Z1070,(R u7 Z1973 7),Z2997,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1332 82),(R u112 Z2254 112),Z3528⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,Z1510,(R u98 (R u82 Z2587 82) 98),Z3756⟩,⟨Z938,(R u34 Z1802 34),Z2799,(R Z3898 u72 72)⟩,⟨(R u82 Z1113 82),Z2064,Z3112,Z3993⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1391 u123 123),Z2309,Z3579⟩,⟨Z625,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2652,Z3803⟩,⟨(R u18 Z974 18),Z1867,(R Z2883 u55 55),(R Z3916 u72 72)⟩,⟨Z1192,Z2106,Z3223,Z4012⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1429,(R u112 Z2358 112),Z3633⟩,⟨(R Z695 u16 16),(R u98 Z1732 98),(R Z2699 u120 120),Z3833⟩,⟨Z1025,Z1905,(R (R Z2964 u123 123) u125 125),(R (R Z3936 u76 76) u120 120)⟩,⟨Z1248,(R u98 Z2160 98),Z3319,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4053,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨⟨Z460,(R Z4145 u120 120),Z460,Z460⟩,(R (R Z1496 u95 95) u125 125),Z2525,Z3718⟩,⟨(R u82 Z909 82),Z1781,Z2756,Z3875⟩,⟨Z1076,(R u119 Z1987 119),Z3013,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4084,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1355,(R u112 Z2266 112),Z3540⟩,⟨⟨(R u79 Z555 79),Z4161,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1515 32),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z949,(R u98 Z1826 98),(R u127 (R u119 Z2843 119) 127),(R Z3902 u72 72)⟩,⟨Z1129,Z2076,(R (R Z3119 u123 123) u128 128),Z3997⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4102,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1395 32),(R Z2324 u111 111),Z3594⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2657,Z3809⟩,⟨Z995,Z1877,Z2921,(R Z3921 u76 76)⟩,⟨(R u32 Z1200 32),Z2115,(R (R Z3227 u125 125) u128 128),Z4016⟩⟩,⟨⟨⟨(R u7 Z354 7),(R Z4120 u120 120),(R u7 Z354 7),(R u7 Z354 7)⟩,(R (R Z1446 u76 76) u96 96),(R u112 Z2369 112),Z3642⟩,⟨Z830,(R u98 Z1739 98),Z2719,Z3840⟩,⟨Z1038,(R u34 Z1916 34),Z2969,(R Z3941 u78 78)⟩,⟨Z1259,Z2177,Z3327,Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4058,Z88,Z88⟩,(R u18 Z1308 18),Z2227,Z3498⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z4149,(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,Z1500,Z2541,Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),Z1792,Z2767,Z3881⟩,⟨(R u18 Z1087 18),Z2014,Z3071,Z3983⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4090,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R (R Z1367 u31 31) u59 59),Z2281,Z3559⟩,⟨⟨(R Z562 u76 76),Z4165,(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1547 u78 78) u96 96),(R u119 Z2621 119),Z3789⟩,⟨Z961,(R u98 Z1837 98),(R u127 (R u119 Z2850 119) 127),(R Z3907 u72 72)⟩,⟨(R u119 Z1162 119),Z2086,Z3194,Z4004⟩⟩,⟨⟨⟨Z262,Z4107,Z262,Z262⟩,(R u32 Z1401 32),Z2329,Z3614⟩,⟨(R u79 Z658 79),(R u98 (R u65 Z1689 65) 98),Z2671,Z3817⟩,⟨(R u82 Z1007 82),Z1887,(R (R Z2935 u59 59) u61 61),(R Z3927 u76 76)⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R u34 Z2134 34),(R u63 Z3265 63),Z4021⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1455,(R u63 Z2399 63),Z3665⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨Z1046,(R u98 Z1936 98),Z2978,(R Z3945 u78 78)⟩,⟨Z1268,(R Z2191 u59 59),Z3335,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
