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
private def s2577036 : Store4 := (node (node (node (node (node (lf 548871) (lf 1646665) (lf 3490135) (lf 548871)) (node (lf 50031738724379) (lf 12617996332616565440534) (lf 835600) (lf 50031738724379)) (node (lf 12685025453) (lf 1612345848116297766) (lf 1876014) (lf 12685025453)) (node (lf 101717040857256) (lf 14020102025498824900668) (lf 14630559834) (lf 101717040857256))) (node (node (lf 581639) (lf 120410282221707) (lf 3228009) (lf 581639)) (node (lf 1466531) (lf 16711885013) (lf 835608) (lf 1466531)) (node (lf 63225475784723) (lf 16980484269) (lf 136351656640566) (lf 63225475784723)) (node (lf 4094124077) (lf 3187075) (lf 16643981414) (lf 4094124077))) (node (node (lf 5301985291) (lf 1728595) (lf 3277173) (lf 5301985291)) (node (lf 56628540203047) (lf 68725718605853) (lf 835612) (lf 56628540203047)) (node (lf 7852171315) (lf 133605831098546) (lf 14362001475) (lf 7852171315)) (node (lf 175930450870328) (lf 3522863) (lf 175930450870328) (lf 175930450870328))) (node (node (lf 47832447000599) (lf 8929188018558074372242) (lf 3441023) (lf 47832447000599)) (node (lf 15637881001) (lf 1777873) (lf 14631067738) (lf 15637881001)) (node (lf 828762948696850582) (lf 9298276040562678857908) (lf 14630469710) (lf 828762948696850582)) (node (lf 1745091) (lf 3440961) (lf 1745091) (lf 1745091)))) (node (node (node (lf 1204359) (lf 14564270279) (lf 3440987) (lf 1204359)) (node (lf 14698111115) (lf 118761685926038) (lf 16912449552) (lf 14698111115)) (node (lf 3288719403) (lf 13282196222757233557544) (lf 16643981358) (lf 3288719403)) (node (lf 1414163272303001642) (lf 139104664395965) (lf 133055537627226) (lf 1414163272303001642))) (node (node (lf 891803995751907463) (lf 7315529805) (lf 3391851) (lf 891803995751907463)) (node (lf 1482915) (lf 12765570287955625001034) (lf 16912449560) (lf 1482915)) (node (lf 92487031301390908245950482) (lf 15906709713) (lf 12482887738) (lf 92487031301390908245950482)) (node (lf 68723570860061) (lf 3449251) (lf 136355683172466) (lf 68723570860061))) (node (node (lf 3422773267) (lf 63228026216531) (lf 3424633) (lf 3422773267)) (node (lf 92370185240710) (lf 14832853197) (lf 16912449564) (lf 92370185240710)) (node (lf 16443154611) (lf 112434676543674628493180980) (lf 827459) (lf 16443154611)) (node (lf 581699) (lf 3408183) (lf 581699) (lf 581699))) (node (node (lf 118209782145171) (lf 14832804051) (lf 196624) (lf 118209782145171)) (node (lf 58827026571307) (lf 125359560868002) (lf 16241680498) (lf 58827026571307)) (node (lf 100617260679318) (lf 13872528070710125199416) (lf 868430) (lf 100617260679318)) (node (lf 1745101) (lf 3227973) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1335435) (lf 15638143177) (lf 3318163) (lf 1335435)) (node (lf 1269911) (lf 1777753) (lf 12214255640) (lf 1269911)) (node (lf 3288719405) (lf 1630362445917470794) (lf 13087719478) (lf 3288719405)) (node (lf 103916399648923) (lf 139104060407996) (lf 1876074) (lf 103916399648923))) (node (node (lf 13422895238) (lf 14832771277) (lf 3342701) (lf 13422895238)) (node (lf 1482925) (lf 121510733439131) (lf 12214255644) (lf 1482925)) (node (lf 133603213615283) (lf 1666395641519816754) (lf 15369453626) (lf 133603213615283)) (node (lf 95509714816837451367415836) (lf 3383707) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 12013723795) (lf 120410953392339) (lf 3375485) (lf 12013723795)) (node (lf 7046766631) (lf 16980353237) (lf 12215148598) (lf 7046766631)) (node (lf 1499191) (lf 136905641320629) (lf 1597542) (lf 1499191)) (node (lf 1630403) (lf 3359035) (lf 1630403) (lf 1630403))) (node (node (lf 118209782145159) (lf 16443482325) (lf 12214255632) (lf 118209782145159)) (node (lf 94569476931722) (lf 893029) (lf 12214255662) (lf 94569476931722)) (node (lf 3825655849) (lf 136905641238713) (lf 119861129461846) (lf 3825655849)) (node (lf 1630279) (lf 3440975) (lf 1630279) (lf 1630279)))) (node (node (node (lf 873787397950750854) (lf 50033081294923) (lf 3408231) (lf 873787397950750854)) (node (lf 417827) (lf 136903762043093) (lf 14362001432) (lf 417827)) (node (lf 11879678120) (lf 1941613) (lf 12214640694) (lf 11879678120)) (node (lf 846779546229620890) (lf 8658067577) (lf 16644874360) (lf 846779546229620890))) (node (node (lf 11476885643) (lf 12322848423588720623686) (lf 3391859) (lf 11476885643)) (node (lf 1368103) (lf 120960977551514) (lf 14362001436) (lf 1368103)) (node (lf 6863008549520194945170) (lf 134156727894226) (lf 136351925076026) (lf 6863008549520194945170)) (node (lf 138551150149804) (lf 3309861) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 14161436819) (lf 133605361377491) (lf 3539325) (lf 14161436819)) (node (lf 11879653543) (lf 6376087631) (lf 639011) (lf 11879653543)) (node (lf 1396146674501730326) (lf 139104933028021) (lf 16643981379) (lf 1396146674501730326)) (node (lf 598083) (lf 3522875) (lf 598083) (lf 598083))) (node (node (lf 10330573028832560988168) (lf 12617996333166656897094) (lf 14362001424) (lf 10330573028832560988168)) (node (lf 7315267629) (lf 1941733) (lf 639022) (lf 7315267629)) (node (lf 8120639541) (lf 136905573990584) (lf 14362165334) (lf 8120639541)) (node (lf 47834057990151) (lf 3359063) (lf 47834057990151) (lf 47834057990151))))) (node (node (node (node (lf 548875) (lf 7047028807) (lf 3539287) (lf 548875)) (node (lf 12550627475) (lf 119311441748119) (lf 868368) (lf 12550627475)) (node (lf 15906250925) (lf 1612345848116068390) (lf 835630) (lf 15906250925)) (node (lf 136351858458792) (lf 14020102025498824769596) (lf 15369715802) (lf 136351858458792))) (node (node (lf 11208417415) (lf 112163810721930) (lf 3309929) (lf 11208417415)) (node (lf 1859747) (lf 16711885001) (lf 868376) (lf 1859747)) (node (lf 32439284424723) (lf 139104127393965) (lf 138550679928886) (lf 32439284424723)) (node (lf 4094124061) (lf 3285391) (lf 16912449638) (lf 4094124061))) (node (node (lf 5301985287) (lf 50033618231379) (lf 3342709) (lf 5301985287)) (node (lf 56628003266567) (lf 68725718556701) (lf 868380) (lf 56628003266567)) (node (lf 7852236853) (lf 2007157) (lf 14362894422) (lf 7852236853)) (node (lf 175930450870320) (lf 3162419) (lf 175930450870320) (lf 175930450870320))) (node (node (lf 47832446984211) (lf 8929206032956583854226) (lf 3473791) (lf 47832446984211)) (node (lf 8560118009301034123400) (lf 14765719760) (lf 835619) (lf 8560118009301034123400)) (node (lf 101167352135846) (lf 2039929) (lf 827470) (lf 101167352135846)) (node (lf 1679561) (lf 3522881) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1335431) (lf 15638012103) (lf 3473755) (lf 1335431)) (node (lf 14698373275) (lf 972895731106496662) (lf 229400) (lf 14698373275)) (node (lf 3154468903) (lf 16712016073) (lf 16912449582) (lf 3154468903)) (node (lf 1414163272303001626) (lf 139104597410012) (lf 136354072559706) (lf 1414163272303001626))) (node (node (lf 22541666230281) (lf 14027432139) (lf 3457387) (lf 22541666230281)) (node (lf 1417385) (lf 12765570287955625000986) (lf 286748) (lf 1417385)) (node (lf 92487031319405306755432466) (lf 129757943038128) (lf 117660227125306) (lf 92487031319405306755432466)) (node (lf 4094074909) (lf 3482023) (lf 138555109113976) (lf 4094074909))) (node (node (lf 5570256915) (lf 50033618214931) (lf 3449251) (lf 5570256915)) (node (lf 1384489) (lf 16980353243) (lf 376867) (lf 1384489)) (node (lf 12685090997) (lf 112434676557187076642734132) (lf 1876035) (lf 12685090997)) (node (lf 614467) (lf 3424567) (lf 614467) (lf 614467))) (node (node (lf 12282159239) (lf 16443416787) (lf 229392) (lf 12282159239)) (node (lf 58827831894059) (lf 1876069) (lf 16643981347) (lf 58827831894059)) (node (lf 1515577) (lf 13872528070710125068344) (lf 16241279054) (lf 1515577)) (node (lf 1876173) (lf 3260741) (lf 1876173) (lf 1876173)))) (node (node (node (lf 1597579) (lf 14564270217) (lf 3514795) (lf 1597579)) (node (lf 1261718) (lf 66526426882073) (lf 12482723864) (lf 1261718)) (node (lf 3288719401) (lf 1630362445917470762) (lf 12214452278) (lf 3288719401)) (node (lf 103366643826858) (lf 1139544861982818492) (lf 16241279077) (lf 103366643826858))) (node (node (lf 1138699) (lf 15906513101) (lf 3285391) (lf 1138699)) (node (lf 1876141) (lf 120960977617098) (lf 12482723868) (lf 1876141)) (node (lf 102816619585683) (lf 1666395641519685682) (lf 12483084346) (lf 102816619585683)) (node (lf 139100906021045) (lf 3424537) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 14161207443) (lf 133605092925651) (lf 3391869) (lf 14161207443)) (node (lf 3825606697) (lf 16980353229) (lf 12482723875) (lf 3825606697)) (node (lf 31339772796967) (lf 139104664576213) (lf 868419) (lf 31339772796967)) (node (lf 1663171) (lf 3391803) (lf 1663171) (lf 1663171))) (node (node (lf 963870385950048390) (lf 1761367) (lf 12482723856) (lf 963870385950048390)) (node (lf 1417261) (lf 958565) (lf 12482723886) (lf 1417261)) (node (lf 3825655833) (lf 136905641107641) (lf 14362124374) (lf 3825655833)) (node (lf 47834058006599) (lf 3457359) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 1105927) (lf 58829979639883) (lf 3424615) (lf 1105927)) (node (lf 811043) (lf 14564384969) (lf 14630469656) (lf 811043)) (node (lf 1466419) (lf 68726792478765) (lf 15369420854) (lf 1466419)) (node (lf 102816283967642) (lf 1056893) (lf 16913309820) (lf 102816283967642))) (node (node (lf 13624369291) (lf 1712209) (lf 3424627) (lf 13624369291)) (node (lf 30239724216359) (lf 120410617757850) (lf 14630469660) (lf 30239724216359)) (node (lf 8929043885775664726162) (lf 134156727894194) (lf 138550948364346) (lf 8929043885775664726162)) (node (lf 4094107697) (lf 3326245) (lf 4094107697) (lf 4094107697))) (node (node (lf 29139004497941) (lf 133605092909203) (lf 3359103) (lf 29139004497941)) (node (lf 12416524455) (lf 6376054863) (lf 1335374) (lf 12416524455)) (node (lf 1396146124410372118) (lf 9298276040563618513076) (lf 16644595832) (lf 1396146124410372118)) (node (lf 630851) (lf 3277117) (lf 630851) (lf 630851))) (node (node (lf 1269787) (lf 12617996333166656897046) (lf 14630469648) (lf 1269787)) (node (lf 11879686315) (lf 2007269) (lf 14362001454) (lf 11879686315)) (node (lf 8120639513) (lf 136904768684216) (lf 133055269191766) (lf 8120639513)) (node (lf 118210990497927) (lf 3408215) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 9518817198302440800262) (lf 7047094345) (lf 3359067) (lf 9518817198302440800262)) (node (lf 14698111123) (lf 118211661586583) (lf 16241278992) (lf 14698111123)) (node (lf 15906349229) (lf 1612345298024710182) (lf 868398) (lf 15906349229)) (node (lf 1531963) (lf 14020102025498287898684) (lf 14630568026) (lf 1531963))) (node (node (lf 13355901063) (lf 1679437) (lf 3342697) (lf 13355901063)) (node (lf 10773348927599370633250) (lf 1117012018962530504) (lf 16241279000) (lf 10773348927599370633250)) (node (lf 63225878470707) (lf 1941713) (lf 12482797626) (lf 63225878470707)) (node (lf 8389107771) (lf 3293443) (lf 16643981418) (lf 8389107771))) (node (node (lf 5436219409) (lf 63228026200147) (lf 3252619) (lf 5436219409)) (node (lf 56628540137479) (lf 68725718491165) (lf 16241279004) (lf 56628540137479)) (node (lf 12416622771) (lf 68727597867123) (lf 14630469699) (lf 12416622771)) (node (lf 175930450837552) (lf 3277107) (lf 175930450837552) (lf 175930450837552))) (node (node (lf 12282159251) (lf 7852433491) (lf 3506559) (lf 12282159251)) (node (lf 1400875) (lf 63229100089443) (lf 1335398) (lf 1400875)) (node (lf 101167352135830) (lf 66528306077785) (lf 1876046) (lf 101167352135830)) (node (lf 1745097) (lf 3547567) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1597575) (lf 14564335817) (lf 3490139) (lf 1597575)) (node (lf 120409073868939) (lf 118761685827734) (lf 286744) (lf 120409073868939)) (node (lf 1360113478899417126) (lf 16712016041) (lf 102266795671606) (lf 1360113478899417126)) (node (lf 1414163272302936090) (lf 139104597409980) (lf 138553095848026) (lf 1414163272302936090))) (node (node (lf 40133852274697) (lf 14832738507) (lf 3178861) (lf 40133852274697)) (node (lf 1482921) (lf 12765570287955624935450) (lf 1335324) (lf 1482921)) (node (lf 102816619602099) (lf 1990771) (lf 119859250413626) (lf 102816619602099)) (node (lf 8389107765) (lf 3514795) (lf 8389107765) (lf 8389107765))) (node (node (lf 5570453523) (lf 63228026183699) (lf 3539321) (lf 5570453523)) (node (lf 3288670247) (lf 139103053766869) (lf 1335342) (lf 3288670247)) (node (lf 16443187381) (lf 139104933028083) (lf 1876163) (lf 16443187381)) (node (lf 680003) (lf 3473719) (lf 680003) (lf 680003))) (node (node (lf 14429642887) (lf 14832836821) (lf 1335312) (lf 14429642887)) (node (lf 58827026554891) (lf 827491) (lf 16644333688) (lf 58827026554891)) (node (lf 3825655861) (lf 13872528070709319761976) (lf 16643981390) (lf 3825655861)) (node (lf 1876181) (lf 3293509) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1335443) (lf 8560262142083443769480) (lf 3309923) (lf 1335443)) (node (lf 319523) (lf 66526426767385) (lf 1597464) (lf 319523)) (node (lf 3288719377) (lf 1630362445917274154) (lf 117659958689846) (lf 3288719377)) (node (lf 103366643826842) (lf 1056863) (lf 16242221170) (lf 103366643826842))) (node (node (lf 221195) (lf 15906611405) (lf 3482023) (lf 221195)) (node (lf 1876149) (lf 990912328639266970) (lf 1597468) (lf 1876149)) (node (lf 133603213631667) (lf 1666395090623021106) (lf 12483117114) (lf 133603213631667)) (node (lf 139100906021037) (lf 3178789) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12013756563) (lf 133605361361107) (lf 3416479) (lf 12013756563)) (node (lf 7046832169) (lf 1135028616763703500) (lf 548899) (lf 7046832169)) (node (lf 1396146674501828646) (lf 139104664576181) (lf 1597546) (lf 1396146674501828646)) (node (lf 1728707) (lf 3473723) (lf 1728707) (lf 1728707))) (node (node (lf 48932092846103) (lf 48934106587159) (lf 1597456) (lf 48932092846103)) (node (lf 7315234859) (lf 1876195) (lf 548910) (lf 7315234859)) (node (lf 8120639543) (lf 136905574121688) (lf 15369683030) (lf 8120639543)) (node (lf 56630687899719) (lf 3490127) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 188423) (lf 50033081278475) (lf 3457383) (lf 188423)) (node (lf 1368227) (lf 16711885015) (lf 827416) (lf 1368227)) (node (lf 32439284441139) (lf 13429788191944442740780) (lf 12214648886) (lf 32439284441139)) (node (lf 1548349) (lf 1056889) (lf 868454) (lf 1548349))) (node (node (lf 13624500363) (lf 1712333) (lf 3473779) (lf 13624500363)) (node (lf 56628003282983) (lf 1810525) (lf 827420) (lf 56628003282983)) (node (lf 8929061900174174208146) (lf 134156727763122) (lf 639043) (lf 8929061900174174208146)) (node (lf 175925887434800) (lf 3359023) (lf 175925887434800) (lf 175925887434800))) (node (node (lf 1237015) (lf 133605361344659) (lf 3383707) (lf 1237015)) (node (lf 12416589993) (lf 1810649) (lf 14362001443) (lf 12416589993)) (node (lf 101717107957911) (lf 9150688575524852891828) (lf 16913031292) (lf 101717107957911)) (node (lf 11953940565911115726914) (lf 3375425) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 32437539397651) (lf 12617969311018801217558) (lf 827408) (lf 32437539397651)) (node (lf 12684992683) (lf 56631493189671) (lf 14630469678) (lf 12684992683)) (node (lf 136901614297269) (lf 2072701) (lf 136353804124246) (lf 136901614297269)) (node (lf 109964519030918) (lf 3424599) (lf 109964519030918) (lf 109964519030918))))) (node (node (node (node (lf 1138823) (lf 14027399367) (lf 3391835) (lf 1138823)) (node (lf 12550627467) (lf 118761685926086) (lf 16643981328) (lf 12550627467)) (node (lf 26941189349415) (lf 1908841) (lf 16241279022) (lf 26941189349415)) (node (lf 33539064487979) (lf 139104664527069) (lf 14630600794) (lf 33539064487979))) (node (node (lf 13356032135) (lf 7315497035) (lf 3359083) (lf 13356032135)) (node (lf 1384611) (lf 1794139) (lf 16643981336) (lf 1384611)) (node (lf 63225610002451) (lf 1908945) (lf 13087752250) (lf 63225610002451)) (node (lf 68723570860085) (lf 3350935) (lf 16912449642) (lf 68723570860085))) (node (node (lf 3422740499) (lf 63227623530515) (lf 3375481) (lf 3422740499)) (node (lf 100616656707719) (lf 14832853205) (lf 16643981340) (lf 100616656707719)) (node (lf 12685058227) (lf 68727597867061) (lf 14631329882) (lf 12685058227)) (node (lf 1597507) (lf 3359031) (lf 1597507) (lf 1597507))) (node (node (lf 14429642899) (lf 14564368595) (lf 3539327) (lf 14429642899)) (node (lf 32438747504683) (lf 106994141352965631956762658) (lf 1335402) (lf 32438747504683)) (node (lf 101167352037526) (lf 13872528070710125199448) (lf 835662) (lf 101167352037526)) (node (lf 1876169) (lf 3178821) (lf 1876169) (lf 1876169)))) (node (node (node (lf 1204363) (lf 15638077641) (lf 3539291) (lf 1204363)) (node (lf 981886983751221386) (lf 118211594469526) (lf 376856) (lf 981886983751221386)) (node (lf 1450033) (lf 1117020815994978472) (lf 12214362166) (lf 1450033)) (node (lf 103916399648939) (lf 139104597278908) (lf 1876070) (lf 103916399648939))) (node (node (lf 11275411590) (lf 15906480331) (lf 3244397) (lf 11275411590)) (node (lf 1876137) (lf 12765570287405265141786) (lf 376860) (lf 1876137)) (node (lf 133602945179827) (lf 1666395641519816786) (lf 12483076154) (lf 133602945179827)) (node (lf 8389107741) (lf 3547567) (lf 8389107741) (lf 8389107741))) (node (node (lf 10403111059) (lf 102157552558725185994768402) (lf 3187075) (lf 10403111059)) (node (lf 3825541159) (lf 139103053766861) (lf 12214255651) (lf 3825541159)) (node (lf 16443220149) (lf 136905641320661) (lf 835651) (lf 16443220149)) (node (lf 811075) (lf 3522871) (lf 811075) (lf 811075))) (node (node (lf 14429905047) (lf 16443449557) (lf 376848) (lf 14429905047)) (node (lf 102815948431499) (lf 860261) (lf 16912769148) (lf 102815948431499)) (node (lf 31339772813337) (lf 136905641238745) (lf 16912449614) (lf 31339772813337)) (node (lf 1026937276964864194) (lf 3408207) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 1597587) (lf 1663051) (lf 3359079) (lf 1597587)) (node (lf 352291) (lf 14564384981) (lf 639000) (lf 352291)) (node (lf 3288702993) (lf 1630361895557480490) (lf 119858981978166) (lf 3288702993)) (node (lf 103366643761306) (lf 25636634718) (lf 16643981413) (lf 103366643761306))) (node (node (lf 614411) (lf 5436465227) (lf 3359091) (lf 614411)) (node (lf 1026919682631073954) (lf 120960977617050) (lf 639004) (lf 1026919682631073954)) (node (lf 133602945163411) (lf 134706483585203) (lf 133053390143546) (lf 133602945163411)) (node (lf 103916332548268) (lf 3260709) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 14161240211) (lf 120410819158163) (lf 3441021) (lf 14161240211)) (node (lf 7046897705) (lf 6376087639) (lf 1597603) (lf 7046897705)) (node (lf 1396146674501828630) (lf 139104933028053) (lf 16241942642) (lf 1396146674501828630)) (node (lf 1859779) (lf 3506491) (lf 1859779) (lf 1859779))) (node (node (lf 10330573028832560988180) (lf 47834326425623) (lf 638992) (lf 10330573028832560988180)) (node (lf 4094042157) (lf 1908965) (lf 1597486) (lf 4094042157)) (node (lf 66524279136281) (lf 136905574121656) (lf 14362132566) (lf 66524279136281)) (node (lf 56630687948871) (lf 3277139) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 319495) (lf 58829979607051) (lf 3506535) (lf 319495)) (node (lf 1400995) (lf 136903762043081) (lf 1875992) (lf 1400995)) (node (lf 63225610018867) (lf 16980484301) (lf 12214681654) (lf 63225610018867)) (node (lf 4094124085) (lf 3162371) (lf 16241279078) (lf 4094124085))) (node (node (lf 5301985297) (lf 1712329) (lf 3506547) (lf 5301985297)) (node (lf 30239724199943) (lf 51133398294557) (lf 1875996) (lf 30239724199943)) (node (lf 3825639475) (lf 1099011914909499570) (lf 1597518) (lf 3825639475)) (node (lf 1441222253529727024) (lf 3457327) (lf 1441222253529727024) (lf 1441222253529727024))) (node (node (lf 47830433718291) (lf 8043744303020015894674) (lf 3408255) (lf 47830433718291)) (node (lf 12416524425) (lf 1810641) (lf 14362632278) (lf 12416524425)) (node (lf 100617327796375) (lf 9298262528114529304756) (lf 14362001486) (lf 100617327796375)) (node (lf 1679555) (lf 3408193) (lf 1679555) (lf 1679555))) (node (node (lf 50029725442059) (lf 12617996333166656798742) (lf 1875984) (lf 50029725442059)) (node (lf 15906218155) (lf 1612345848116297798) (lf 827438) (lf 15906218155)) (node (lf 136901614297257) (lf 68727329366109) (lf 138552827412566) (lf 136901614297257)) (node (lf 117661100425350) (lf 3473751) (lf 117661100425350) (lf 117661100425350))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa2d6c259050d 0x7ba2d7c1c9039e 0x117420b45b1841a 0xf722d9c3dd082f) (w 0xebc1f145b588ba 0x16de03d819487c7 0xf842dcc44b0891 0xec422d83968b77)) (q (w 0x16fe22e845a8b7b 0xee21e8c45d07a1 0x77405283ed0822 0x10761d5841c8b83) (w 0x16fc22345c3860a 0xef62da83bc8b7f 0x16c22e2c16b02c9 0x30408645c78456))) (q (q (w 0x172e23283968b93 0x17361cb83af08cd 0xf0a2e7c0b902d1 0x29409483b5089e) (w 0xf0e03780928253 0x6fa2e8c17502a9 0x5341b045d3834a 0x16de0ce85b68bab)) (q (w 0x622ebc3d107b9 0x11422ecc54309be 0x10d41f943b18762 0xfd620983f48bb7) (w 0xf7a1e5c3a90795 0x70c2eec45308aa 0x178622e84048bbf 0xf4a1d6c3ad07ad)))) (q (q (q (w 0xeb420643d388aa 0x151c2708018875b 0x13bc2ae801887af 0x1186230839689c3) (w 0x7ba2e6c5cd079d 0x15c22f1c2d305a2 0xefa2b8c2d905b6 0x6dc1c643ab8756)) (q (w 0x2cc05a82f905f6 0x74c0ea82b2877f 0xf1e22e83c68bcb 0xf722ddc5bb06d5) (w 0x17a60ac85e7878e 0x17ae17c82fb0715 0x621fec44b07f9 0xf02268c51109a2))) (q (q (w 0xff41f843c1875e 0x14540ba857c8bdb 0x17c616781ee8bdf 0xfe22f9c45508a5) (w 0xe8c1e243f98b6a 0x2da095c3b70256 0x2da1d1c57509be 0xeea1e2c59b09de)) (q (w 0xde21d3c0a5074e 0xbec19d43bb869a 0x65401c819289bf 0x17d6045809289df) (w 0x17de04e80a102d1 0x22c043808307ad 0x7440ea828e8bf3 0x17f61a6833a8bf7))))) (q (q (q (q (w 0xfec2ffc455080d 0x180e11e82e28c03 0xd5c18585e303de 0x15f2302c37906f6) (w 0xd341ba4607873a 0x167c12485848c13 0x6940d184c88c17 0x70c2da845a8c1b)) (q (w 0x18460d7860f872e 0x184e29981a30981 0x185625781af0a15 0x133626684f70031) (w 0x17de2fd85f70031 0x136e29f84db0031 0x185e17a82fb0671 0x1192064c09d0191))) (q (q (w 0xbec1bb44658826 0x1174213461985ee 0x186e075818c884f 0x4540e2461d8352) (w 0x10ee225843a8c3f 0xf74310c45d086d 0x189606e81188c47 0xe0c313c5dd0381)) (q (w 0x18ae2ee83828c53 0x64a316c4550791 0xec421b462f8236 0xe0c1d484568763) (w 0x52c0ca43a98892 0x175c0c54437828a 0xe7a22bc1c10893 0x141da844f889e)))) (q (q (q (w 0x3a40768631814a 0x18ce22a843881db 0x106231ac621088d 0x1220cc43908aa) (w 0xcca1cfc3a1073e 0x5d425343a1868a 0x175c0c6443982e6 0xe540d285d78382)) (q (w 0x14e407585088c6f 0x18ee0ba84f08c73 0xf6231ec03d0335 0xd141c143af875e) (w 0x18fe02e809287b3 0x712320c0650125 0x68c22b464382ea 0x6741c74457872a))) (q (q (w 0x24a323c3430c8b 0x5d42ad464980a6 0x17c616685f08c97 0x55a326c26f06b9) (w 0x10aa2f3c1c10bce 0xf561ea864f886a 0x19461c8814f0715 0xe441c5814f06b9)) (q (w 0x1956092818a8ca7 0x3ac18a83d50319 0xf5622a8428862b 0x9ac13044298792) (w 0x19661d781888caf 0xaea32dc2710721 0xdaa32ec1d303aa 0xc1c17f465f8686)))))) (q (q (q (q (q (w 0x198e1a2856e8cc3 0xaea332c0550125 0x112c20d466784b2 0x19a616481ee8837) (w 0x19ae0118027051d 0x24a336c26d03dd 0x9c146466f8506 0xa1614280928ce3)) (q (w 0x7ba339c0850125 0x7ba33ac2970536 0x18b420346778546 0x19e605581828c5b) (w 0xd141b586350665 0xdec0a6835e8c6b 0xb1c334467b86ea 0x19fe149836a8cfb))) (q (q (w 0x602340c0dd0301 0x36c0644683828a 0x1a1e0b4868582ca 0x1a262b282d90b05) (w 0x774002844f07cd 0xe240a7836087cf 0x15b416c858a889f 0x29e05380188d17)) (q (w 0x1a361eb82d909b5 0x19ea347c23f03dd 0x144a348c37505f6 0x126a349c51705b2) (w 0x5a234ac49705b2 0xb5c2af4697826a 0x58a2b8c5710ac2 0xb6c2b2469982d6)))) (q (q (q (w 0xb6c2ec469b8aea 0x4d40cd469d89b6 0x1a86087832a8d3f 0x14fa351c26f0715) (w 0x15e2352c54305b6 0x11da353c56905b6 0x13ea354c47905b6 0x454355c4f905b6)) (q (w 0x45427c46ad8d52 0xb5c27e46af88ee 0x5cc24746b189f6 0x30425046b389e2) (w 0x56c35981730d6b 0xbd417446b382ae 0x1ade138833885d3 0xe3a224c4490385))) (q (q (w 0x3841bc46b98596 0x82414446bb86ea 0x4ac05246bd851e 0xaec11682b68257) (w 0x1afe09a8340845b 0x16fe1cb85bf06d5 0x17fc22f46c1868a 0x1b161cb82a90d87)) (q (w 0x86610c821d07cd 0x88a10ec29d0511 0x1b1e15b82b30076 0x1b261cd81af0381) (w 0x1b2e0a4833706b9 0x16ee1ce85bb0381 0xf9a366c08b0329 0x19da125c24b0486))))) (q (q (q (q (w 0x8f434746778542 0x10ac21a840a8d1f 0x86c18b82a90857 0xcbc209843e8d9f) (w 0x4d419d46d1881a 0x17362e681568da7 0x32236ac19d032d 0x119420046d781b2)) (q (w 0x117c1cb4465872e 0x114e22984550db3 0xe1236dc23b05c5 0xca41ba43858bba) (w 0x100620984008bbb 0x1b2236ec3af08cd 0xf941e746df87c6 0xf960d484ae879f))) (q (q (w 0x9614380250511 0xa1a370c1a90315 0xdea371c02503fa 0xa7417146e582fe) (w 0x1ba601180c88dcf 0x1ba2375c16302ca 0x1ba60b18165015a 0x7bc11a823305c5)) (q (w 0x772119c253053a 0x53c0ca43e987d2 0x1bbe13583748ddb 0x772378c34d0715) (w 0x5ec24743ed87da 0xd040a483608de7 0x118c1cb46f58672 0xc2221ac43508c7)))) (q (q (q (w 0x34617f830501a2 0x103237bc29d0dc5 0x23415d440d8826 0x104e36e8396811b) (w 0xe2a202c5b50809 0xb341c545b585a2 0x1b7614b86e2859b 0x16d2209c4130315)) (q (w 0xe6428585b586a6 0xfce21a83f28df3 0x10d61cb86c30555 0x8e2361c5e30715) (w 0x1ec21a46fb83ee 0x1bfe0bd85ba8dfb 0x185409a863b0381 0x101c155808109e6))) (q (q (w 0x117c22e845507ba 0x12bc15e839708b6 0x18541c1440785a6 0x116e232827888ab) (w 0x4f2174c0a305d1 0x75412f413d8142 0xd7617d835c84bf 0x7fa1afc2fb06bd)) (q (w 0x28409d41ff83a2 0x98e0ea82628277 0x982078c09f01e1 0x7440fe426183aa) (w 0xd6e17d835a83fb 0x175209cc0a10271 0xbec1b0445d85f6 0x88e0e9822286c3))))))) (q (q (q (q (q (q (w 0xc3a22fc1d30b8d 0x75432b430f85ee 0x175617d864c8b8f 0x113a326c2fb0d95) (w 0xbcc1a4444f84e2 0xc2617783088693 0xc721a5c2f30695 0x734127431d85e2)) (q (w 0xb9e04d82e6849f 0x3b2094c0990251 0x72c10c40ed812e 0x92e0e6824a8433) (w 0x1842302c6190c09 0xe9400246118736 0xe961da80a4800b 0x2921dac3b70149))) (q (q (w 0xfac0ee40a58772 0xe5e233839683bb 0x10821d9c44b0765 0x11141f443b7888a) (w 0xed621983b48773 0x120eec43303b9 0x10441f640058822 0x27604e801887d3)) (q (w 0x62054c0a90031 0x27c00c40a38146 0x2860508018813f 0x621f5c4e50031) (w 0x12b400c43ed89d2 0x108627680188823 0x62219c4e70031 0x2c05b401988da)))) (q (q (q (w 0x4600880b68017 0x2da00ac015016d 0x73c17340b789ae 0x75c17442e785da) (w 0x112e135864c888b 0x28a227c2fb089d 0x153405b40a383ae 0xfae2a883ea816f)) (q (w 0x10421f6c55707d9 0x156c2104411896a 0x10ce2aa84328843 0x174a00cc4750031) (w 0x86c37d44678736 0x176c23ac4f908db 0x13ec35884ad88c6 0x140c11d850509fa))) (q (q (w 0x142c28486e30732 0xd4c1a7827105c6 0x13dc174833904de 0x13ec256850489af) (w 0x13dc28081ef04a6 0xc9437c44ad8a06 0x139e193837489cb 0x8ec25684e50a12)) (q (w 0x99c13586b105c6 0x7bc26b826904a6 0x12b627e84f70a02 0x11d226bc5ff07dd) (w 0x20437044758476 0x95416386c689cb 0x13dc28081ef095a 0x4400580a0895b))))) (q (q (q (q (w 0xf4c27284ae89d3 0x20422b44ed8db2 0x13dc17483388a9b 0x8f420382e28ba7) (w 0x193616c84f8880f 0x142a203c241080e 0x12bc36481c10c8a 0x195e1cb83e30c76)) (q (w 0x5ec365c1a30381 0x195c09a84f3095e 0x123c326839707c6 0xba419d840705ba) (w 0x174c27e84ad09ee 0xaac04084ae880f 0x101c2844657857a 0x1b1610d86c4880f))) (q (q (w 0x8f417182bd09f2 0x141425682410c9a 0x18434384f08dc3 0x1642e5840104f6) (w 0x97c247800900a6 0xa4414e84fb0d62 0x101c2e982410dc2 0x101e27e84ad03d2)) (q (w 0x1b0a2e9c39b0a15 0xe64370c50b063e 0x174a37cc50109ee 0x16412f82330d86) (w 0x14240f4850109ee 0xba419c833b0df2 0x8ce256840709ee 0x101e12f80590675)))) (q (q (q (w 0x140437a82d30c05 0x12b427b82e903d2 0xcac08781c28d87 0x111c1b383070df3) (w 0xb641cb85bd07c6 0xc7c1c8819d09f2 0x140437a82d3047a 0x12b40f484f705d2)) (q (w 0x1b0c14885090686 0x1aca1b3c4fd0466 0x16f4358828900ba 0x1394279813509e2) (w 0x116422883cf075e 0x46c1a6850b09fa 0xd9c27b82e90682 0x6bc1c144e58466))) (q (q (w 0xd0c15e84af09ca 0x8cc1b3834d0a16 0x13ec1f9846c89cb 0x8ec27c86e305b2) (w 0x13f428184e505c6 0xc421f9c4f70a0a 0x92c052821f0636 0x31417e81f507d2)) (q (w 0x9fc12180cf02de 0x18413d85cd02b6 0x10041e7813509e2 0x172c1cb84f307aa) (w 0x1ac424784ed0db2 0xfcc148829d09f6 0x13d427f83410236 0x140c27b82e90996)))))) (q (q (q (q (q (w 0x141427e84ad044a 0x8cc1b3834d0a16 0x58c03586d6818b 0xf941c140cf82ca) (w 0xe4078416f857a 0xd840ca81930162 0x1a1a0fac5e3089e 0x6e210fc00900a6)) (q (w 0x3f4078436781fa 0x15c1f2c19b032a 0x16f41ee43f3801e 0x13dc28081f489cb) (w 0x114432685bc83eb 0x142c0fa84f302de 0x7a428084f70bc6 0x180c19b834309fa))) (q (q (w 0x7d62568233018a 0x17fc1c185b70555 0x13f42de86d908a2 0x13b615e850b0482) (w 0x116435783e30385 0x13b416c86150706 0x13b615e850b09fa 0xb642dbc6af0385)) (q (w 0x11441f185e10cae 0x13cc0b781a908b2 0x90427e84af09da 0x7d41a686030a16) (w 0x31419b8343095a 0xa0c0b2416f8466 0xdac152816b0c76 0x142414885bd088e)))) (q (q (q (w 0x13f425681e90c9a 0x8cc06283370686 0x87c27841f582de 0x172c200827b00c2) (w 0x13ec358825f091e 0x5bc14881f5053a 0x7a40628241066e 0x1422062c233095a)) (q (w 0xd342e9416f873a 0x8cc062816f03eb 0x67437f848e818b 0x140428486f50722) (w 0x62a119c3390686 0xf4c04584f3034a 0x1b9c28586ab0db2 0xb8c1488233069a))) (q (q (w 0x1ec08d822f0456 0x8b419c83410566 0xb240f484f705d2 0x8ce11082b88317) (w 0x180a276c2a505c5 0x7dc22d46038592 0x180c14886ab09f2 0x62c120825909f6)) (q (w 0x31625680c50a06 0xe6c370418b82de 0x62c0fa850109ee 0x1ada062c4ad018a) (w 0x9ac1a0418b84d2 0x14c12f41f58676 0x12b627281c488b7 0x23a301c06f0519))))) (q (q (q (q (w 0x46c2e2408f8012 0x18ee0f482a48b8b 0xe441a1819d0b75 0x5ec36484ae8caf) (w 0x1ade11582b28d67 0xfc6197843b07e1 0x141210cc24d0431 0x13dc37184fb08ea)) (q (w 0x93627c82d90a06 0x11641f186f30381 0x141c1a286150706 0xaf4168850b018a) (w 0x13dc28081ef0a12 0xaa4206841e88b3 0x107e10d81f705fe 0x92428284f905ca))) (q (q (w 0x1b0c37b84fa8d87 0x3142838375060e 0xb1c27e8269057a 0x7bc138826d0a06) (w 0x1b0e22c84f70a02 0x1ac236bc4e50381 0x9a422c86c30dee 0x13dc28081ef058e)) (q (w 0x6bc2ef838288b3 0x1b022efc3450582 0xea41b546b182f6 0xea61a282c1035e) (w 0xe3c360c19d0dad 0xfa61f484228d87 0x142a211c633065d 0xea425746d78d86)))) (q (q (q (w 0xea6247829302f6 0x7dc23a85ed04f1 0xa4c17185050a06 0x11d612484f9091e) (w 0x11d427d84f70dc5 0x11d6062850708b2 0x185436482c10c55 0x5ec1be8345095e)) (q (w 0x11d413586c28c57 0x123c0bd862b0a16 0x116427b850103de 0xffa23ac0c50a0e) (w 0xb9413c83110c9e 0x18ae124821b03ee 0xc64282850309f2 0x11641d4850b0716))) (q (q (w 0x9bc14880c50a0e 0x7bc23a829709f6 0x1b5a1d4c4f70a02 0x142223ac17b0d62) (w 0x94437143a98752 0x139627286b28d63 0xa24012804f0999 0x94415982b70076)) (q (w 0x116427b86c68077 0x123c1498474899b 0x14040f784cd04d6 0x1164062850709ee) (w 0x133401d84fa899b 0x116427b850103de 0x13361d484fd0a12 0x139428586c10d71)))))))) (q (q (q (q (q (q (q (w 0x1334137848f02f6 0x14040f783a909fa 0x13f21d4c50909ee 0xec35544cd8c9a) (w 0xa5c355403b899a 0x14040f783a90076 0x142a01dc45909ee 0x6bc37f43a9868a)) (q (w 0xfbc124842289cb 0x9ac37b824d09f6 0x140c1ba82e50686 0x31428382e3064e) (w 0x13dc28081ef0542 0x141427e803b08b2 0xfbe19386ee849b 0x93415082e30d8e))) (q (q (w 0x14040f7803b08b2 0x1ec15c403b89ee 0xd5c1c54217842e 0x87e02c821e849b) (w 0x115636c85f308a9 0x65222cc14f06b9 0x1022326c07b0236 0x1b4415446b38876)) (q (w 0xe2c22c83908d83 0x1b0e1d3843088b3 0x1a8e22c826d0d45 0xa34143805304c5) (w 0x7e400e827e8da3 0xd4c1298338803b 0x1b5e1aa833a83f3 0xcc4197804d049d)))) (q (q (q (w 0x93e1db842e809b 0xede0cd81b501e1 0x1b861b0845d0dd1 0x66c0cb81470275) (w 0x1bce0fd81ee8dd3 0x4d4278817702ad 0xf740e241578236 0xae402b826082ef)) (q (w 0x1bfe0fb82788df7 0x123c0bd86150381 0x1c061cb83e30a12 0xea1f9c05907e5) (w 0x1c0e171823f047a 0x1c160f282070da1 0x1c1e0f181e505a9 0xae2329c31f0ca5))) (q (q (w 0x3c02b87098446 0x16fa385c6c704c2 0x123c23a817b0686 0x141c28487030522) (w 0x39436a81c088eb 0xb94247831702f6 0x1ec040850309e6 0x10341ea83e3055a)) (q (w 0x86c2e586d9072e 0x13f425782bd0a12 0x141c38084750596 0x4d40b144758a0a) (w 0x16fc32381c08dab 0xe5c1f1817b0c8f 0x123c14887010a12 0x90c1a4470d8e06))))) (q (q (q (q (w 0xed428284410d8a 0x70406a81170286 0x5ec2df836d038a 0x13fc247846f0526) (w 0xaf4196837d0996 0xe5c1f184610b72 0xb2c27e84750a12 0x55a08bc7010e1a)) (q (w 0x904144834100ba 0x13cc28282e90d8a 0x123c0bd81c10346 0xb7415e850909ee) (w 0x13ec16584fd095e 0xf8c23083cb022e 0x1c0423a870d072e 0x50e0fd828c822f))) (q (q (w 0x4f20abc31f0715 0x90e0b48167028a 0x7ba174c29106f1 0x19ea14cc29f0532) (w 0x8c42d8434984e2 0xc2c33d423184da 0x1bec159436d83ca 0x11d60d281c288df)) (q (w 0x13ce1ac817d06ed 0x64c0cb80550275 0x794107867a8b63 0xec280836c841f) (w 0x45c27e87030592 0x19ec16587028cf7 0x10ec197467b89fa 0xb9433046fb88c2)))) (q (q (q (w 0x43c281832b03ee 0x118420d84af0c22 0x117c117850b0a0a 0x19dc16482a108de) (w 0x13ec27e84f70a02 0x141c08b867b053a 0xdbc0ce86f88cc3 0x117c117838b0722)) (q (w 0x16f41ee866108de 0x19dc150829d0592 0x140427b84fd0cf6 0x5f41bc445f822e) (w 0x19ee07d81188cc3 0x1be60f281e90075 0x7c40fb86d109f5 0xbfc18386908e03))) (q (q (w 0xb94230841b0e02 0x141428382a70a06 0x1c3637c811708be 0x3d4068824f0639) (w 0xc4418b82050452 0x106c1ea823905fe 0x172c23086d907ea 0xdf428182e50e02)) (q (w 0x141410d86f90e1a 0xa9c08b836309fe 0x862068c50708be 0x92437f40f5848a) (w 0xf9a10cc465040b 0x7cc257807f057e 0x9ec13c82af00be 0x172c200840d003a)))))) (q (q (q (q (q (w 0x924282821b0d8a 0xa7411284fb091e 0x117c06882910cee 0x13fc28084f70a0e) (w 0x7608b84cb09ea 0x1bc202fc3510cc1 0x4141c7407f8be2 0x8d411782b281a3)) (q (w 0x8d616786f083e7 0x91612c81f30531 0x8d2127c1350329 0xe3211ac299048a) (w 0x101c19c42458642 0x16f41ee86c8857f 0xde40b5850b095e 0x45c00e80c50546))) (q (q (w 0xf9c1a1845487cf 0xa8c38143e78a16 0x741f382bd018a 0x82c30143e7822e) (w 0xc2c1ba440786ea 0x31415183e7069a 0x7ba00ec117003a 0xc34064411784d6)) (q (w 0x17c412681ee87cf 0x4a609f812888ab 0xada09fc25b0511 0x4942f3425784ae) (w 0x1196133826288bf 0x116221fc401087d 0x9ea22cc1e9063e 0xd142dd44af8492)))) (q (q (q (w 0xaa430082808997 0xeb61d6818c89ff 0x13e2301c38706e9 0xd641bc401d803a) (w 0xe2c11883748cc3 0x1be61cd801c8463 0xe2a37fc16f0039 0x1a3c1ab82d10652)) (q (w 0xd5c1ba850109ee 0x1c0628084f70d1e 0xb941a1842307f5 0x140c282838b040a) (w 0x13ec2838249063e 0x19dc14e82dd018a 0x142c28084f70546 0x13e437f82910df2))) (q (q (w 0x1bc0c0442389fa 0x90412484fb0512 0xcac17280dd0d82 0xd341ac83870a0e) (w 0x14141ba821b0686 0xaf4302830b0a06 0xb8c27b85010bc6 0x13e437c850b0846)) (q (w 0x108e00e816f09fa 0x1c0237fc3af0319 0x1be637c850b05c2 0x108e00e816f0846) (w 0xc7c0f782670d8d 0x66c02c82608e03 0x3c40db808b056e 0xd641b7832b0202))))) (q (q (q (q (w 0x8bc11083910716 0xa7415080c508de 0x140427b82a30cee 0x108c1cd850b0596) (w 0x1c04351422f803a 0xb2c28084f7018a 0x74117816e8e03 0xa84115846e845f)) (q (w 0x3143808677053a 0x142c165822f041a 0x7428084f70736 0xb2c2e9422f8846) (w 0x8bc211801d05c6 0x7600e816f0df2 0x4f20b7c26f06bd 0x8be0b1816700ca))) (q (q (w 0x1482211c0810555 0xfc278446f82f6 0x13de01c809e89e3 0xe92280c1af0a45) (w 0x2922e9c1110226 0x12c2052c1110226 0xce2280c2d30a02 0xe3a137c26f04ce)) (q (w 0x9b43344147828e 0x116e133845a8cd3 0xcea37cc1030721 0x144a380c13106a2) (w 0x21c0784703807e 0x20430e470d8326 0x1c3e2f882b68c3b 0xcba1a4c34906e9)))) (q (q (q (w 0x9b415b44198832 0x5cc2f3471183de 0x7122f3c1a3072a 0x119414647138bd2) (w 0x1c5e02880a08e2b 0xd0419c81490271 0x17a62f481c08e33 0xa3c144820903f9)) (q (w 0x1c7612c83408e37 0x96419c81490681 0x1c4611687108e3f 0x17a61ca84390bd1) (w 0x70a389c1730e25 0x4f40b247218346 0x90c06480ad01b6 0x30c05e86308e47))) (q (q (w 0x30e30c8598817b 0x432318c6330665 0x4940aa47258782 0xef61de810c8e4f) (w 0x846108820b0519 0xde435d814b0301 0x11d608a84748e53 0xce2324c0850c91)) (q (w 0x1942ec472b869a 0xedc0ca472d80d6 0x98413482b8876f 0x1ca046c08d0e5f) (w 0x1c5a398c007001e 0x1cce0b3816300d6 0x47608e81a70311 0x16320d3c3230721))))))) (q (q (q (q (q (q (w 0x179a191c589068a 0xb942c345e7824a 0x1cde17283308e6b 0xde239cc34d0da5) (w 0x1a0e19d86bb0d06 0xe5a39dc08b032d 0x1cf60d286598cb2 0x98a39fc08b0335)) (q (w 0x11723a0c2b104d2 0x16c222ec33b03ea 0x9a412f4743836a 0xd7632d835c8e8b) (w 0xd6a068c0d10715 0xaf4171435b86ba 0x196e01f852886bb 0x1c523a3c21b0471))) (q (q (w 0x88a38ac66b004e 0x17da3a4c2bb045a 0xfc238474b80de 0x1c0e38184708e9b) (w 0x24a3a7c13b0329 0x10dc3a747178e2e 0x11ec01f85608e9f 0x198e331856a8ea3)) (q (w 0x1d4e24483450909 0xe323aac03f08d1 0x6cc0c94757869a 0x1d6e185832a8eb3) (w 0xb8a187c30f0655 0x86c156475d8d1e 0x106620c82fe8ebf 0x98c368800903f9)))) (q (q (q (w 0xf4401a818c8ec3 0x3ac189403581d6 0x1d9622e81648ec7 0xae016802b0b81) (w 0xb617285c308c5 0x17622e0c0590279 0xec41c045c38bee 0xb2411082b48763)) (q (w 0xa1c10586e28ecf 0x12bc21f83348ed3 0x20c2e1443f8492 0x170e03783c3010e) (w 0x1dae143820b06f5 0x1d0222dc28308b5 0x1bc396474180ae 0xb361a982cc8e5b))) (q (q (w 0xf62274c01509d1 0xb5c25743d98732 0x11b616c846c895f 0x812382c20d0e09) (w 0x79c1b6420585b2 0xa7e14f876a86db 0x1bd23b5c5e50d8d 0xb6410c46f58c2e)) (q (w 0x1b3e16c86ce8433 0x18a22efc3990bbd 0xb5c27f46298736 0x2f604a80bc89ff) (w 0x1c42385c5e50e15 0xb6c20f47118cba 0x13a605b84e8883f 0x1b1223ac39b08e9))))) (q (q (q (q (w 0xe6c39e46c585b2 0x18ae16d862a8e7b 0x1db60fa83610675 0x14ec3b7c1af0c51) (w 0x1dce17283008ee3 0x24c047c007011d 0xc0e0fb83028eeb 0x3223bbc0550279)) (q (w 0xa3209ec13d0012 0x15c1a0477983fa 0x5940a487768ef7 0x6dc1c747778126) (w 0x19ce03286728efb 0x2c00880150841 0x1cb42fd477f8b32 0xc5a2ecc00d0bb2))) (q (q (w 0x13c0ca47818436 0x117609a845c8f07 0xcba3c2c3210721 0xd6c12247878492) (w 0xd142cd47898642 0x28a3c5c5990b2a 0xbd40058011002a 0x1e3e09684e88f1b)) (q (w 0xd7a3c8c0150139 0xed41ed479384d6 0x1e5612c833887b7 0x64a3cbc2590049) (w 0x8c0b24799826a 0x59236ac1350daa 0x8e01180c70f1e 0xe3a1adc35b0719)))) (q (q (q (w 0x19b23cdc44b0e82 0xa2414785fb0412 0x4d4096835e8413 0x19b6124841e86bf) (w 0x114e1cc845307b1 0x5be1bb816f06f5 0x6521d8c3b10661 0x1bb4369479d8366)) (q (w 0xe401e86668ddb 0x6bc21c86288ccf 0x1a5415882848f3f 0xa1624b82db0932) (w 0xdb425383450f3d 0xa14146806f0922 0x7bc2458259094a 0x19d416584a9058e))) (q (q (w 0x125424f86950592 0xaf424b82db0932 0xd0c0b5876e850b 0x123a3cfc37506f6) (w 0x1e7c0d785e90182 0x17403784a10922 0xa1414382890416 0x122c0f786750952)) (q (w 0xb1c16482cb0932 0x127c24b869505b6 0x27a142c2bd092a 0x136a24ac0150016) (w 0x159400a80110016 0x159c06085128bd3 0x1e8601f84da8f3f 0x11ca336c2e50cd9)))))) (q (q (q (q (q (w 0x10a40aa465b8cb6 0x49417280c10ec6 0x89c13283e88853 0xcc410180d50612) (w 0xc041828317066a 0xb940758429021a 0xf34327841d0756 0x4940aa83c90c66)) (q (w 0xfc2b543c98182 0x1cc04943cd890a 0xfa6008801880e7 0x4400a800b07d5) (w 0x1c941cb44298b1e 0x148406085a0890b 0x1f603e80bc8e4b 0x2f6103820d0b59))) (q (q (w 0x56a0dfc3bd037d 0xd0c174415b8246 0xbec17b837485d3 0x119c1cd83848b5b) (w 0x12b60ba84ac870b 0x75c0ea81e10de9 0x19e6058867883c3 0xc4a1d6c3ad0559)) (q (w 0x85c18b47a38c9e 0x85e1e88427031a 0x126237fc6ff072d 0x7d412f47a582e6) (w 0xc7c33b47a78682 0x996132834a8f53 0xd2e04987310445 0x104a3d5c34d071d)))) (q (q (q (w 0x80c1844413824a 0x11e2184c301060a 0xef423347ad822a 0xc6c17387628f5f) (w 0xe7c00283a5082a 0x62408e81250246 0x2ec1e88427006a 0x119c3d783dd017e)) (q (w 0x1eba01ac0eb034a 0x1e9401a40bb8f4a 0x3ac3d680bb0182 0x13742b985410af2) (w 0x14ac2bf84fb0a2a 0x2ee0758658806b 0xcd205fc03f0abd 0x43208ec33104ca))) (q (q (w 0x16409c40e781ce 0x3ac3d681be80b3 0x48e060839d0af2 0x48c09cc1a30971) (w 0x13ec2be85ef0aee 0x11e2091c52b0a2a 0x1e9428a41bf807e 0xb9e060857684cb)) (q (w 0x105608d84450bf9 0xf1c20a82e702a9 0x4e413281bd07ba 0x1eb401a85150a56) (w 0x1c9a01ac4fb0246 0x6f41ee83c705ce 0x4e428a84fb0f5a 0x14ac01a857b0f4a))))) (q (q (q (q (w 0x3ac0c440358a2a 0x62402481288247 0xb9419a4049831a 0x4e609786d68253) (w 0xc72132c6c30639 0x6fc2af42e7844e 0xe9c2128308882b 0x14ae20a84fa884f)) (q (w 0x66a2f7c1150c85 0x2921b3c19506ce 0xf6c0d84005800a 0x6c61748332814b) (w 0x187a174c27106bd 0x11a21afc5bd07ba 0x12421edc47102e6 0x1252237c43908de))) (q (q (w 0xafa24ac0b70022 0xfc23d4643869a 0x1b0e0da87848cb3 0xab4154804b073d) (w 0x12e0218041046e 0x8de2b08081096d 0x1d8e008878f0f39 0x56005801507d1)) (q (w 0x16921f4c35706f1 0x7dc18246398c72 0x4c00b83ea8f0b 0x15bc01f84888f3b) (w 0x144c0ba856c8f4b 0x1ebe01f846a8f5b 0x14e23d8c0c10ee5 0x165c2d285a90792)))) (q (q (q (w 0x53c19d47b38ab2 0x1ed6148828a829f 0x52330c17d0cc1 0x13a42fe401588fe) (w 0xa3c013871a88ff 0x3ac2d347b782ce 0x2c3c847b98a76 0x8ba008c011016e)) (q (w 0x15b205bc6eb027a 0x176209ec487007e 0x9cc2e1422f8026 0x176616c87468b87) (w 0x1bb23a3c0510f05 0x79c10746ed825a 0x1e0e0588788841f 0x12a132c2f104c9))) (q (q (w 0x5c117404b85b2 0x1d7e16c875e845f 0xe12106c20d041d 0xe742f7420f834a) (w 0xb5e16b843e870b 0x27a21fc39d0959 0x1c22256c06b00ca 0x1d24130826903d2)) (q (w 0x22c38a85c28bdf 0x9ac1c545c380de 0x5942e087b68e13 0x1c5616582e28b83) (w 0xb5a3a4c1d50671 0x20426442d785ca 0x12bc0fb85848f13 0x2042c2479184fe))))))))) (q (q (q (q (q (q (q (q (w 0x4cc05047b78982 0x15dc14984a08f77 0xd1417283b08f7b 0xc560ce83148763) (w 0x4d422286ed0ed9 0x4d434286968ddb 0x1efe04386ec8d0b 0x1b4c3d383890571)) (q (w 0x6540cd8445007a 0x65c0da87628f83 0x1f0609a87c08f87 0x1d8e3e180ef0ec5) (w 0x27a3e0c00f0f81 0x1f0e0cb81950266 0x1f1604380830821 0x1c8a1dec3bd0385))) (q (q (w 0x1cb42fb4723865a 0x94c19e45f7810a 0x4dc12e8340867b 0x1f1e0fb856a84bb) (w 0x98c0f282670ef1 0x4a612481288ef3 0x12bc13f87c70b3d 0x1de63bc871a8f8f)) (q (w 0x191e2de83dd0c8d 0x1f0c01e800f0119 0xeda046c65d0e76 0x5240a347c38142) (w 0x1f260378288828f 0x1a7c1db86670f81 0x2242fb43b7826a 0x1543bd45f784e6)))) (q (q (q (w 0x1dee172878080ab 0x11221dbc3b70dd9 0x3443be4449872a 0x63407586a68ddb) (w 0x1abc39083dd07a2 0xb6c25b85290346 0x1ec1ca86ab0a56 0x16b43ae477d8116)) (q (w 0xa7414482b104a2 0x1df6006877d00e2 0xfbc37347c18ae2 0x23c34b874104c6) (w 0xa74144828d004e 0x243be87c100e2 0x1f0603580928efb 0x46c091477d8efa))) (q (q (w 0x2e41ee816907a2 0x3ac1ca83bd0386 0x2400385ee8247 0x1aac35681228bdf) (w 0x12dc29481a30d4e 0x17d4035852b05b6 0x46c224412380d6 0xf72224c60d0eca)) (q (w 0x68c39082e5042e 0x1d961ca84c70b52 0x6da22ec45d0da9 0x7cc1c887330cf2) (w 0xa6c33a866906c2 0x1afc30b866b052e 0x9643cb871f0f2a 0x48c3be800d000e))))) (q (q (q (q (w 0xa3412886f283e7 0xd860068675004a 0xec22e0c1830b81 0x129425184a90c1a) (w 0x13121d8c3950926 0x1322252c53708ae 0x129431a853b08ae 0xec42504457872a)) (q (w 0x1d921d8c45702f6 0x169431c8509022a 0x115e24385390b42 0x132c0d281af0965) (w 0x132a252c3cd0f4a 0x1316283850b0c2a 0x46c0b2816b094a 0x116418c84570762))) (q (q (w 0x2d408c8361061e 0xa4414d85c10162 0xa3403d82b105c2 0x19ac01383c30482) (w 0x1df40048243018e 0x48c22281f300e2 0x48e09180710bea 0x121c2b6803f0a11)) (q (w 0xac6091857083e7 0x9414682530de5 0xf0a1b0c00d0cea 0x23e1588123011e) (w 0xec62c282d90acd 0x19e406383550015 0x1b5434b86d308ba 0xac4038877d011e)))) (q (q (q (w 0x117616c847a86ab 0x142608a84c98d5e 0xc8a1aac44506a9 0xe82191c66305b2) (w 0x16342c4861f0c46 0x177a1d0c39508f6 0x15ac2b784b70d5e 0x9043cd83a105b2)) (q (w 0xe5433a803b004a 0xee08d868b001a 0xf8c0e2861f0991 0xc8c262836b089a) (w 0xcac012831f0522 0xec0f4823d04c6 0x37c06e802903f6 0x4b40c884e901c2))) (q (q (w 0x1ccc0b4867902d6 0x1a2c1e1808f0b86 0x1c1ca868906aa 0x48c3be800d0012) (w 0x12ca012c2b100e2 0xfe413e40298ee2 0xe540bd8293038a 0xa430686288077)) (q (w 0x23e1a9833c8053 0xd0206fc5e305c5 0xaea070c13704b6 0xbc10a41238e5e) (w 0x64611082b2826f 0xa1a014c17b0051 0x95a110c1d503a2 0xb6c24b4257810a)))))) (q (q (q (q (q (w 0x9f616d856c84b7 0x17dc04942b18afa 0x19cc34e433d80de 0x167c30984ca86ab) (w 0x9419e436b8b46 0xef417e82168743 0x68c39080eb07ba 0x125c25b85290076)) (q (w 0xb6c02e85670ada 0x2241db852b0126 0x99c10f870b0d3a 0x941ca86c70482) (w 0x1a9c35685710bca 0x78c31d403b8d56 0x224119403b8076 0x179401d867706aa))) (q (q (w 0x1a6c2b8802505ba 0x2260d785ba8077 0x125c25b834509c9 0xb6c2b5856f0ada) (w 0x1f41de42178a56 0x3ac1a3831b0c6e 0x5ec01481af041e 0x15bc2b684b70a52)) (q (w 0xb6c2b1853d0ace 0x1a7401987bf0a56 0xaf4012839504ba 0xb8c14285710596) (w 0x1a9c01d86ad088a 0xa4c13e40298d56 0xa4019c2170a56 0xb8c14285710596)))) (q (q (q (w 0x1b9401740298076 0x1a72017c30b042a 0xa203ec013002e 0xb2416381ef005e) (w 0x7fc2b8803b05c6 0xa6012807d0d36 0xbe295803304b5 0x9ac12a83750716)) (q (w 0x8f419383250d8e 0xa434782c705c2 0x15c4012807d0d36 0x14b2019c3a10053) (w 0x112401dc52905b2 0x55c28483c300f6 0x112c3bc86d3018a 0x1c6c2228687043e))) (q (q (w 0x19d414d802500de 0xb8c139822f0d12 0x1f601980290dce 0x83e2c682d90add) (w 0x158425b854d0a51 0xb6432c84fc842b 0xdd4345817b042a 0x1a5414681fd0416)) (q (w 0x1de4342833705ba 0x1c6c343821f0236 0xcc014802500de 0xcf4344403380fa) (w 0x1bc117828d0cea 0xcc11f823d03fa 0x96012802904e6 0x11da014c1910ed5))))) (q (q (q (q (w 0xb6425d403388ba 0xe5422f407d896e 0xe5431383808323 0x82e35b86c683fb) (w 0x8562f282590dce 0xa6c2cc855b03dd 0xa741104217853a 0x96e1b585a08467)) (q (w 0x11c212ec4a50f65 0x9f6012851309e2 0x10e412d825d0989 0x8b212dc45704fa) (w 0x116412d808b0cde 0xad2116c2910cea 0x7540e985fb0122 0xbe408c830e84b7))) (q (q (w 0x96c11680af0166 0x8b63d080188233 0x22c04284450e31 0x46412c86170e22) (w 0xc8c0444085804a 0x5c3464119841e 0x46212ec00d0026 0x1a2c14b82910ca6)) (q (w 0x94349843900fa 0x214344825d0cea 0x46c06085d08233 0xcec06283b104fb) (w 0xf741a183c7088a 0x83c0d786c90b76 0xad603e80250d26 0xad418f865702ad)))) (q (q (q (w 0x10e412e86750232 0x21434986890d16 0x12fa042c291004a 0x2262cd878b0112) (w 0x21208cc2d90b0d 0x4642b4408585ba 0xad6012846e8233 0x18a217ec08505c5)) (q (w 0x12fc3ca81af0f16 0x7bc17a82fb0b36 0xbf415e82c9058e 0xc3e0428221056a) (w 0xc3c16585eb01bd 0xcea187c0850442 0x111426683b104fa 0xc8c1e380250d26))) (q (q (w 0x1b2431483dd0686 0x1a4c0ba807d035e 0x37c107868b004a 0xc3c344808504ba) (w 0x1daa042c2fd057a 0x13b206fc1e904aa 0x1a6c2b886a50cfa 0xb6c2b7427d810a)) (q (w 0x7a4133876a85fb 0x1a9433e82e304fa 0x216042869b0ae2 0x1db213ec293092d) (w 0x1b22054c0a10152 0x4fa187c02508de 0x28c054413f80ce 0x12243b7846a8153))))))) (q (q (q (q (q (q (w 0x4fc05443238ea6 0xc1417283cc8153 0xb642c4433d8182 0x1b41b042d98ad6) (w 0x6321a3c1e703c6 0x68c075803f046e 0x634043803a831b 0xf7402e83d10126)) (q (w 0x30430f81150e26 0x1a4c1ca8119099a 0xd1c346807d004a 0xcc2b8829b027e) (w 0x187c2d9833c8077 0x1a4c1ca8119099a 0x7c419ec033004a 0x1a541d8803b0da2))) (q (q (w 0x7942b8829b056a 0xea4283403b810a 0xd1e01f850a856b 0x12da17ec2fd0afd) (w 0x9821aac4b905b6 0x15aa1b0c2b70c92 0x1bd21b5c57b05b6 0xe060f28259088a)) (q (w 0xe8625b86630edd 0x185215ac03f0569 0xc8c15a8629007e 0xad6012846f0742) (w 0xc8c15a83470add 0xe0415e802508de 0xec14d871505c6 0x5520f9c1f3010a)))) (q (q (q (w 0xfc01285130f3e 0x1114355833b0236 0x18a4191c343056b 0x6bc354802508de) (w 0xbf418783dd078e 0xc8c2dd434786aa 0xd1c15e82e30522 0x1aa4158802508de)) (q (w 0xc3c1ee83c7035e 0xc8e0f9835505fa 0x132c1ec829106b9 0xf7c2f9832306d6) (w 0x11bc17e81af061e 0x7cc1aa82b1004a 0x16e432f82b48647 0x187c1ee83e1078e))) (q (q (w 0xa4438583950d56 0x1aa419182cb0e2a 0x7940f181f30562 0x94042846f0076) (w 0x514222833a8077 0xd0c1bc86bb0302 0xa7437382bd0c52 0x1a4c2b881af02e6)) (q (w 0x9403e8695041e 0x1cec38c40858076 0x29c0dc84450cce 0xdd41a881810156) (w 0x88437b8769053e 0x9412c8797027e 0xd0c31440a785ba 0xc2c1bd837502d6))))) (q (q (q (q (w 0xd5417e81ef035e 0xb1c2d680a70d4a 0x29e15e82dd0592 0xaa05fc0bf0d51) (w 0x18403b807900b6 0xb6c29e84d90a26 0xb0c178831b017e 0xad41a1862903fa)) (q (w 0xf1c35586a9004a 0x70c1f083b307ba 0xe541aa81af0d5a 0x145416d85128057) (w 0xb6c24c405b804a 0xa440154077892e 0x1a9c02d807702e6 0x1a6c17e8677044a))) (q (q (w 0x29c37385e505c6 0x1862015c03b010a 0x1e605a80af0302 0x974042c30b0bc5) (w 0x1e416e82cb06ea 0x1ea2053c34d004a 0x1b9c17186f10d4a 0x9401d8079014e)) (q (w 0x7c4368402b8056 0x1bdc17282ff04d2 0xb6412e81190762 0x1a242b88349060e) (w 0x1c1c36483dd082e 0x5cc03e82dd041e 0x29e14280250d26 0x1b440f8833d0761)))) (q (q (q (w 0x15c40b980a705a2 0xa1416e80250d26 0x2fe1b6867c814f 0x29c16580790442) (w 0x2fa08cc02505ba 0xb2c16e81190d4a 0xec0128079014e 0x179c29440a78056)) (q (w 0x9401a82db00c2 0x22c1b040bf80b6 0xdac15080bf0233 0xb8c2b8835500ee) (w 0xac01d80a70dce 0x1b8a01dc2df0057 0x177c3a840a784a6 0x133408a80a705b2))) (q (q (w 0x8f433a868b041e 0x97434780330ae2 0xce03e802b0d12 0xcc19287090dc5) (w 0xac11e868f0cea 0xec12e86890ae2 0x1a3c1f786f68067 0xa7412e86890056)) (q (w 0x1eaa019c5710066 0xe4a03ec34d0e52 0x1a3c1ab87290bba 0xca053c02b004a) (w 0x2a2019c02b047e 0x96c17082590052 0xa6019802b05be 0x2a634782510415)))))) (q (q (q (q (q (w 0xb8401987970051 0x1ac434740298056 0x96c0a2c2e1047e 0x606019802b05be) (w 0xfdc02682e50b1d 0xf7414a81dd0c42 0xc3c04482c3058a 0x1e2c25f849f0ede)) (q (w 0x152c2cc85910b2a 0x11bc014818105d6 0x9cc01982a7004a 0x15742cd81448053) (w 0xa6019802b0052 0x2a2026c207050d 0xa416585e50bd6 0x832014c0330056))) (q (q (w 0xac165867d017a 0x22614e82210b5a 0x2a614e82210ded 0x9442d682210d1d) (w 0x854015820d0152 0xa414e80330112 0x16b41108089014e 0xa60198029053a)) (q (w 0xcc01d80df005e 0xac34d86a50d1e 0x18f434e402f8052 0x6cc2f781230276) (w 0xd5403b80bf0116 0x82c12b85c70d72 0x1a3c06f836b005e 0xec019802b004a)))) (q (q (q (w 0xbe014869b0d4a 0x8fc347867d01bd 0x1a6c35280330056 0x6441b5403b8052) (w 0x1840b981a50076 0x16c03b82fd0a52 0x94014803505b6 0x75400b8718806b)) (q (w 0x8ac1a5403b83ae 0xac01282df0572 0x16e019808b0052 0x1f41b54035806a) (w 0x941708355017e 0xd4165802f0056 0x16c01480770066 0x1632014c5bd004b))) (q (q (w 0x904362402b8f12 0x2040d483ac805f 0x3ac37f4033804a 0xe6c0d28569003a) (w 0xd601282370ade 0x86c07580330f5d 0x108c20284748067 0x9401984c30906)) (q (w 0xaf437182410cb2 0x94383801d006a 0x86c30683ac8067 0x169c2c6802b0f72) (w 0x7401a82bd0066 0xeb2015c025030a 0xbc37140338436 0x16e18686e4806b))))) (q (q (q (q (w 0x175a015c2dd0055 0x15a40d1817b01d6 0x15b411b84b7092e 0x1b1421184c280ef) (w 0x1bc38c407d804a 0x1f2044c13f0512 0x1f601286d90bfe 0x12ec2c3818d08f5)) (q (w 0x90436c807d07a6 0x1dc15e84450112 0x1de0128185003a 0xca03ec39d0ad9) (w 0x169431c80810346 0x940c2839d098e 0x29e1ce858a8067 0xca044c2410111))) (q (q (w 0x1dc03e80a7057a 0x1c64028834080ef 0x1c40a140518512 0xcec0ae868280e3) (w 0xeec2f18211088a 0x2a61a683750b5a 0x14203bc02b00ee 0xa6c2f14051888a)) (q (w 0x61405fc3bf017b 0x1642015c02b00ee 0xbe2b28617005e 0xea03bc23303c1) (w 0x9cc0c2802b045e 0x48e012860e8057 0x169424183850a3d 0x9400e85b70d8a)))) (q (q (q (w 0x50e012839707c6 0x5161cd839d0b55 0xaf429480350a69 0x4d43704035828a) (w 0x9040a181818da6 0x51415e86e3088a 0x50e0158707006a 0x1e7c06086c50b39)) (q (w 0xaf4237850102aa 0xaac03d81950236 0x1b641cb85ff079e 0x604012819d057a) (w 0x1b8c2228241018a 0x1c1c01580350286 0x1b8a01ac2d5028a 0xb74383803504d2))) (q (q (w 0x50e13486dc806b 0x6161cb81750dbd 0x63634b86710d09 0x50c0c081850a2d) (w 0x16340a28707088a 0x12ec2c5802b0a5a 0x1b2201ac025006a 0xe0c1a1837902d6)) (q (w 0x103c2f083e308a2 0x86c1cd81af0552 0x14a429a853b0966 0xd9a0a2c0250a5a) (w 0xa7434183370dfa 0x9422287010482 0x45423d41818dee 0x163425d81af0c1e)))))))) (q (q (q (q (q (q (q (w 0x60601280c50302 0x4d41b380910319 0x9040a287010302 0xac14e84450dee) (w 0xd63838035057a 0xd40a2c39b0f49 0x11c201ac707018a 0x14d20c0c4810182)) (q (w 0x1b120c2c5290d8a 0xaf40548539073a 0x14412085350a5a 0xd42948531017a) (w 0xd7c23b40518056 0x1f43d68025003a 0x16641ce802e831b 0xd7c240402f8b06))) (q (q (w 0x942304191804a 0x10cc22784ee8373 0xa3412081fb0d8a 0x46c02e833b0682) (w 0x6e41e585d102b2 0x111415e81910182 0x121a09fc751027e 0x178c21c813f06be)) (q (w 0xd415e802f017a 0x14400e818d004a 0xe7409e402f804a 0x9400e802f00a3) (w 0x940c6801d0e9a 0x4fe012843e805f 0x2a20c6c0250869 0x1e3423f40a9853a)))) (q (q (q (w 0xd4054802e8323 0x14e41ce8184805f 0x2a422280888153 0x14b401a82bd017e) (w 0x1c427b40898056 0x178c05e824f0f32 0x38436982fb089e 0x2240178035088a)) (q (w 0x93c01c87988113 0x2fc20385e28073 0xbc0158531069a 0x592054c0350112) (w 0x111439c40bd88b6 0xd401780890152 0x16fc02e87b4805f 0x192c1ce80250b9a))) (q (q (w 0x5c35f84d103a2 0xd0408d800d0026 0x75c0ea83390686 0x1dc19c834d0ab6) (w 0xbc0eb81d50a4e 0x50c3b0402b8056 0x9e2017c02b0dc6 0x941564035804a)) (q (w 0x22601282aa80ef 0x9fa054c0250551 0x9414040bf804a 0x50e012827a81c3) (w 0x8e20c2c025055d 0x9430841d1804a 0x78601285cc83bb 0xe5a0f9c0250b7d))))) (q (q (q (q (w 0x9436c41fd804a 0x82e01285ca840f 0x1b02106c02508c5 0x9400e420f804a) (w 0x846012873c803b 0xb210ac0250845 0x9437d402d804a 0x8be0128452844b)) (q (w 0x121205dc0250175 0x9437f4239804a 0x96e012841284af 0xd7a12ec0250f21) (w 0x943e34269804a 0x96012864684e7 0x141a017c67d005d 0x1ea41954279879a))) (q (q (w 0x1d2213dc68f0eba 0xc7c0f7827f83ae 0xa062f586f1069a 0xcfa142c401017d) (w 0xe6c2ae40bd817a 0xa040a280c4850f 0xa0414340c58546 0x3142d6823f0d1e)) (q (w 0xb8a062c0c505c6 0xd3c27380c50542 0x31613c80c50542 0x4da140c6810655) (w 0x1bc035813783fe 0x5160a2801c83ff 0xb441658445057d 0x2141ba4287869a)))) (q (q (q (w 0x9fc143829d0b5a 0x3140a28287869a 0x1bbc3b540c584f2 0x1d7417181e9064e) (w 0x45a14ac5e50b5a 0x45e1bd83790616 0x87e004821f0e35 0x9214dc02907b9)) (q (w 0x1b6c0e84025873a 0xaae36a85c28553 0x13e099804f0335 0xe2c156c32505c5) (w 0x19fa158c267055f 0xaac0b342b5868a 0x632155c06d0106 0x9240c242bf8492))) (q (q (w 0xb1621583108587 0xb262aa82e5083d 0xbc3ae83ef05c5 0xe7429c42d58dc6) (w 0xb6e1ce85a885b3 0x169216ec35706e9 0xe743bf42e1873a 0xbc61ce842085d7)) (q (w 0xbf6040839d098d 0xb82187c40d0ebd 0x1f218dc5550cee 0x19da191c53f0cee) (w 0xce61ce85a10aa2 0x34009801705e1 0x9be222826e85e3 0xe7425380610a41)))))) (q (q (q (q (q (w 0xc6431583388677 0xc6c19182910d46 0xa5c303826f04f2 0x99c0f6876b014e) (w 0xa840a2826d03d2 0x9b6165870a83d3 0x17fc35182bd0151 0x18ac12483fb0632)) (q (w 0x9b4053821b040a 0x51433a83390c0e 0xb84178807d0522 0x2bc05982ea84df) (w 0xb4c22c4339816a 0x51419c826f067b 0x1e02137c27903d2 0x193c00e83050216))) (q (q (w 0x7dc17283ff083a 0x150c2a3879d040a 0xc8c33b831b001a 0x9bc14e82790522) (w 0x2a430082048217 0xaf410d82490b1e 0x17ac2ba85910b06 0x514136810b0aca)) (q (w 0xa7413c81e90522 0x5cc0de410b84de 0xc8e250851d0637 0xb94251831b0a3d) (w 0xccc08d80cf0646 0xfec1f18633065e 0x144a067c10f0806 0x125c06c806102ce)))) (q (q (q (w 0x147218dc05d0bd2 0x128406c806102ce 0x17418d82050852 0x105412480cf04e6) (w 0x4640db40cf803a 0x404067801d0ea2 0x77c1b7827b033a 0x55c1a1837303d6)) (q (w 0xc7c16986510722 0x9bc14e810b028a 0x33e14881e904f2 0x4f2085c39d0b41) (w 0x74067832d018a 0x17b407040cf873a 0x11b417283f08233 0x135c05441df8492))) (q (q (w 0x7460fb824903a2 0x7a610d82e5041d 0xd64102c3870501 0xaf4019860506ea) (w 0x1da417180cf028a 0xa9c06786e30e0a 0x564316807684df 0x5cc060821b057a)) (q (w 0x124c29a85330eba 0x1b8c0f2826f0a1a 0x1740a283bf003a 0xa2403780cf0512) (w 0x9be19680cf0a56 0xa7c1ba83890e9d 0x79c3ae809100a2 0x1da4037806703ca))))) (q (q (q (q (w 0xcb406782890dc6 0x6fc033c145003a 0x74124824104de 0x9be1108542837f) (w 0x6fe12480cf037e 0x19a139c76906e9 0x181c17e82d905e2 0x1d741b8820480cf)) (q (w 0x33c2d686050d1e 0x9cc0a2835706b2 0x33c144806f0442 0x6fc033852b040b) (w 0x72033c2410492 0x14603380c500a2 0xacc171822b0ed5 0x33c0a280a70596))) (q (q (w 0x6fe165829480cf 0x33c0df87510039 0x9040288067028a 0x9ee18f876a80a3) (w 0x86c17282c50151 0x342aa85470f3a 0xb8c15e85e30596 0xc6417c830b0652)) (q (w 0xa0430182ac8503 0x5140678051018a 0x151c0ef85548503 0x1d742a8826f037e) (w 0x8ec1ba834305f6 0x6fe16e80c505c6 0x15520efc21b041d 0x7a62a8854703d2)))) (q (q (q (w 0x14417281df0ea1 0xd0c16582bd018a 0x18bc30941df828a 0xf8c21d81bd0666) (w 0x86c054840f0812 0x31402881df0b0a 0xe241a182cb057a 0x1acc04441df828a)) (q (w 0x65c08d807b0666 0x10140de41938326 0x64c29a81a3042a 0x19ec0ef84c30b0e) (w 0x1a3c195810f01ba 0xdec0b5801d03d2 0xaf416e80c500a2 0xe2417d83430596))) (q (q (w 0x5140678281037e 0x15520dec0cf06ea 0x9bc0fb841905ca 0xd0c1b886050aa2) (w 0xb2413741bf860e 0xb2c2f185470aa2 0xc2c0df838b057a 0xa040de830705ee)) (q (w 0x1440678145018a 0x99411481d0837b 0xbac10480cb0c0e 0x6d40d987410122) (w 0x46c0a0838d0336 0x25c07280e90632 0xcbc3678311066a 0xcc00e82e505b2))))))) (q (q (q (q (q (q (w 0xcf419c837d0216 0x102c3278145065a 0x86c05484090876 0xaf402881bd05c2) (w 0xe2a065c1bd014e 0x32c1574141864a 0x181a065c145019e 0x8fc135846d0dc6)) (q (w 0xb8c3ae85db0476 0x83c19782bd087a 0x42c170821b05ca 0x33c05380cb0686) (w 0x6f419c82f100a2 0x1d7413581408197 0xa9c165806705c6 0x6f419c82f10196))) (q (q (w 0xc52033c145019e 0xc641c782fd0436 0x37c2da8353014e 0x19c16d814505a2) (w 0x29a065c1bd05c2 0x1d7415e82cb0066 0xce4178801d0196 0xb640a280cf037a)) (q (w 0x7dc08c4033837a 0x1b4c303846d0676 0x37c1a981f9014e 0x144171875d0476) (w 0x514067833905e2 0xb84085806705b6 0x32e0198445037a 0xcec35f83f304bd)))) (q (q (q (w 0x86c30381f709fe 0xb2c16880a70056 0x111401980cb057a 0xb6c0a2805105c2) (w 0xce0de810b00ce 0x1a1a028c6030655 0x19603280090cca 0x159429f824d0eb9)) (q (w 0xcc03e80cf028a 0xb8c3ae83570bba 0xcc29f856500fa 0x1d0a033c145019e) (w 0xf242f4852901f6 0xdd40b580dd06b2 0x158c289801d0c0a 0xb7c028839d0a7a))) (q (q (w 0x19c2b485e30616 0x14fc03e80c5065a 0x159c0a28565019e 0x64c3ba40a78066) (w 0x8142af81370492 0x3ec0ff806504c6 0xdd42f483430712 0xcb4053805b09e6)) (q (w 0x158416882bd018a 0xc2c16f80510596 0x19c2b2853f0bc6 0x514067803300fa) (w 0x19e01481768067 0x22203ec0870ec5 0x92407040898492 0x31614d81c0814f))))) (q (q (q (q (w 0xac222818b0c85 0x17a419086f100fe 0x14fc304805f0616 0x186a03fc05b0aca) (w 0x6d425b85290102 0x1f242af40cb833a 0x17a2067c2410492 0xde41c6817d0196)) (q (w 0xebc06782250686 0xc2c2f840cb83fa 0x11da067c3750716 0x46c375816b04d2) (w 0x158406783430662 0xb940dc843b0196 0x159429f856909f2 0x1fc2b5805b0ace))) (q (q (w 0x16c33085e90642 0xa2c2af407f8066 0x7840f8805d04ee 0xde4183816b05fe) (w 0x9040dc841b06ea 0x49419883350686 0x144c0dc843b0ace 0x48a065c03300fe)) (q (w 0x1dac186822b0d42 0x6740da85e90566 0x32c294827b0722 0xd0c112824106b2) (w 0xb2067c56b0066 0x1b4427c81f10f3e 0x9242af856b0ace 0x8941ab80cf0ac2)))) (q (q (q (w 0x1fc2b580330686 0x8401b8004819f 0x1e7c18b810d005a 0xe242d884f901ca) (w 0xcc4093811f019e 0x14f42b1834306b2 0x6e421d856709b2 0x8341d5820707aa)) (q (w 0x14a403f85130066 0x13e2002c56b0196 0xdd418383010f3e 0x6e420d8567000a) (w 0x1a0a002c03300fe 0x1203fc07f069a 0x111403f856b05ca 0x69a002c5690ace))) (q (q (w 0x18c4103407f836a 0x33e327820c8197 0x11e424c817304d1 0x37627d85150066) (w 0xc22023c0470255 0xfd410540df82a6 0x42e386819481f7 0x4c40588445029e)) (q (w 0x92410d8184821b 0x46628b85130a3e 0x48a095c0fb08d9 0x4c60d181238066) (w 0x4de0fb82850415 0xba0a0c24b0069 0x130a017c6e7053a 0xc5a0a2c5a70582)))))) (q (q (q (q (w 0x5d429c40cf819e 0x9240d884ae829f 0x18cc1fe865d07ae 0x17408d82070372) (w 0x4cc1f680a102ba 0x244019872d026a 0x159c094855e82ef 0x4a62b0856b0ad2)) (q (w 0x1e4c130826706f1 0x29e0fb80a6830b 0x5da03fc2d300fd 0x84c018417780d6) (w 0x1cdc2c3403181c6 0x1cdc26140e38b12 0x140c16b84fc8327 0x65628384fb0a0a))) (q (q (w 0x66e240813708f1 0x4de09b860b0285 0x15fc25c811503b9 0x10ec094819b026e) (w 0x1d9c0ca81b907fa 0xa44019801303de 0x21c02e811b0542 0x1bc1858133030a)) (q (w 0x4b430c816f02ee 0xb8a099c13502ba 0x4cc1bc82e9064e 0x574096813502de) (w 0x65c0ce8122825b 0x4a401f819a8267 0x2340ca81b90876 0xc40878133031e)))) (q (w 0xc3402d80330522 0x1bc043812d00fa 0x17409a811b0c32 0x5dc003815f02ba) (w 0x63 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,139104932790350),(5,1026919682631073927),(8,1026919682631073959),(10,98967590600720),(12,80273610948624),(14,46),(17,68915671629080378624761991),(18,1139531660124684344),(20,3383424),(21,133605495619799),(22,4722884455657577693222),(23,9187505487633857446082),(24,1121499123834839191),(25,129),(26,1540279456911474758),(28,1094478076094898315),(29,133603750527158),(35,2312442300355490579888528234397719),(36,52174511276858908223245567086349860904),(37,7890714018136336801458602056736802),(38,972895731106586825),(39,842273747041968275),(40,76473745614130626738913456),(42,133605830647955),(44,950361788171845811),(45,136903694672041),(47,1121529912375042229),(50,1499283),(51,8590393392),(56,972895730502393991),(57,963870386151374982),(59,1558296054712582170),(60,16711983286),(62,9335079424828693086347),(63,139101979762861),(66,9335174025712655638722),(68,12765664863547799822362),(71,1139544310817661106),(78,873790146729820294),(79,873792345753075846),(80,873796743799586950),(81,124804368777350),(82,2515266397298923014271456770277404),(83,103367400792108542871592982),(84,1558296054712647754),(91,8929061902373466046632),(93,4722848401019082522671),(94,604188189753717388217981264050),(95,1540279456911376406),(97,15369437304),(98,8590426168),(100,11275657350),(101,576524531696025650),(103,576519582752784426),(104,139104597278893),(110,14362787926),(111,7302553858654304744000000899833896),(112,1540278906820018198),(113,111834567520333371437432882),(115,11142099159290017587238),(118,2170465435547780508135207559380998),(120,11544125578),(122,2332724719933924086383570313297926),(125,2744448),(133,103366643826860),(134,16308986037),(139,75264044959201809361551544),(140,104580126996799920915529754),(142,921139219441970303187357696050),(145,491568),(148,13651680605516021219378),(149,38689574294820702671994959),(152,3959816221),(156,1139544311555612853),(157,1089971177462849682),(158,16643981359),(159,8120623152),(160,465522895143708307142464802077541291606022),(162,138545579401307),(163,139102986346675),(167,1116994966062047287),(171,139104597278925),(173,11437247068317056942099),(183,9298280542513306992820),(192,100058712563728),(197,133605831188693),(198,576511335945879578),(200,76473745663674068514472104),(201,13651113095330674393116),(220,3440768),(238,8389001245),(240,576491542320398358),(249,576527280542253112),(250,133605831123122),(252,1139544311555875029),(254,3539072),(259,3408000),(261,3506304),(262,3473536),(264,68723436568618),(267,977399330868134008),(268,38689869442725882091987023),(270,136903627784342),(271,118209782136979),(272,14497276099),(273,13691871370),(274,576524531696156754),(278,80273610948655),(279,563016481593065532),(280,626472924513747514806054297794),(281,16711868611),(282,626472924476817990714052501698),(283,119852002402331),(284,576487143736950822),(289,8929061901822569136274),(290,139104597016749),(295,1094478076094898330),(299,576493741612023834),(301,4722884429816101527578),(302,103371200875429273300230166),(304,1089988771796639890),(305,1089990970819895442),(306,37480722140563735033741346),(308,70372502659089),(310,9335142492817743053004),(311,14497112150),(313,9187577545778121031874),(316,1982578),(318,66526426882126),(319,16376553667),(323,139104933011677),(330,136903963402456),(332,9187505488733838868674),(340,12323415951908559994950),(341,7932942225992777425031),(344,1139544860909019347),(346,930969599781064652067789275161),(351,4722884447410435317786),(353,12765664862997775466522),(358,1139544312226996437),(362,9187505488184083022018),(371,1639378441399263276),(385,13208337187767973437478),(391,15827788350986566361114),(398,1639378441399271468),(414,139104865894605),(420,76171514204269013838307544),(429,9335169527061367193780),(435,1135009922515615898),(438,1135044011537137865),(450,1441218404903411729),(463,14351864145614343323654),(465,963869287847886934),(466,14315123789751604543522),(467,15089887040847405711394),(471,3547451),(474,14794739135668052885538),(476,14647165200672710262850),(477,1139547611231617208),(480,3547439),(481,14429905050),(482,1135006073687965820),(487,3547447),(490,3416427),(493,12214280208),(497,3547457),(498,102816283836554),(499,136904835391622),(500,1139547609419653304),(501,80273610948710),(506,3514703),(510,3449175),(512,3514711),(518,3514715),(520,80273610948636),(525,3449191),(526,3481959),(531,59485386955573298366970991795922845730),(532,98967590600806),(537,80273610948714),(539,102816753819802),(540,16643465271),(541,3449203),(546,227),(551,136355885326525),(554,626472924218563573681246240962),(557,119861331779735),(562,1089990971155439762),(563,1441220604195176496),(567,16644489273),(570,1441220604195102737),(586,1026919682631098536),(598,873798944500670602),(599,12618090910408166268950),(621,80273610948686),(623,133606032556210),(624,1134987379708313724),(661,1753174),(726,16711983320),(727,196819561537603),(732,3449209),(738,100615380738099),(739,1103514963975757970),(740,11142297321521979711530),(743,100617260548135),(745,14315123789751940145186),(746,1117027414004408500),(748,12322906976431257542726),(753,1139536064882999490),(754,14765744323),(757,16980418780),(762,14698373270),(764,102814740168794),(765,14430003350),(766,1139547611231699122),(770,1139547609419497656),(773,1089990963436904531),(774,16911933499),(782,94905289007702009469853725),(783,1441222253261217809),(786,12416589996),(793,3416435),(799,1261591),(800,12282183827),(801,76473745663672971553325268),(802,139104597278781),(805,136352528539703),(806,103366642786331),(807,3481963),(810,11585073225236054728730),(813,12482723887),(822,284758551638698843234070356047),(826,1026940026482163906),(827,1121521666105114818),(828,16644513965),(834,1094477526070378630),(839,125358554357954),(840,9298280542513307254996),(843,1094477526070509718),(844,100617260679225),(847,1094477526070542490),(858,30239724199960),(861,136905573990569),(862,118211594494102),(863,1094498968359362743),(865,139102986395821),(866,4722848418613416312911),(869,1441222253462618141),(870,120409141239986),(873,1099011914909311159),(874,1094477526137757831),(875,1139544311555596466),(881,972895731106513090),(883,136903963369680),(884,8929066404872709161106),(885,101167352135848),(886,1139544860908798132),(888,1139547611231781084),(892,1139531664621707437),(897,12214255663),(898,1089990971021205705),(903,76472970792326687394119834),(907,873796744336457862),(908,8966135548799832473746),(910,1094498968963571890),(913,6863013036624933077107),(914,1116992771199459367),(915,11437499272096421175334),(917,1139547611231699154),(920,117659959222411),(922,981847947598389338),(924,9335174031210079281335),(927,120409074057386),(929,76473487157030168680571050),(930,995415378779332754),(931,103366643605651),(933,968374534997622918),(938,5301985304),(939,1139547611231781052),(940,1139513522210095274),(941,1121526063547621552),(942,1026941675816779970),(943,12765628834750780792858),(950,9298276039463032750258),(953,13208386729564038815782),(955,9039994569494434865302),(956,8929206034601757261958),(957,109412029908202684592807978),(960,13355924648408021327914),(961,1139547061408465069),(962,13208332681419566997542),(963,13651113095330339184727),(966,124806650757288),(967,8412557571359201657000),(972,1094478076094898346),(977,1914089222441812010),(979,8966135553199758000274),(981,1139547611231649980),(984,108203104088588605979025455),(987,119853613015067),(989,7158178974346951868550),(990,117655865180249),(992,12282183815),(993,76471716269583697118838918),(994,102814740168732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577036,get4 s2577036 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577036 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x38a046c0330415 0x1582071c3330492 0x9ac131412d84ba 0x4de15083e88267) (w 0x12520a1c1af08d5 0x17a0aec0db086e 0x5f40978351017a 0xc6018816680bf)) (q (w 0x2f602780fd0e8d 0x3f40ae878d09bd 0x52c06d81350d3e 0x28c0ea86be81fb) (w 0x2f407840a3813e 0x93a027c00f009e 0x4d40b2816901fa 0x240278684817b))) (q (q (w 0x3f60588742809f 0x120a018c03102c5 0x5fc018412f822a 0xa5c10b415d818e) (w 0x58e1cc82b482bf 0xd220b4c2210dc5 0x75408b41778b5a 0x61601981c2822f)) (q (w 0xc02034c069043d 0x38c305418f85de 0x1432071c0cb0c66 0x414378414f829e) (w 0x6bc29d41058f56 0x1a120cac60d0966 0xcc03341978daa 0x66e08086f880cf)))) (q (q (q (w 0x120d3c0330d89 0x155413785510cda 0x1618385470aae 0x8320d8c033057d) (w 0x1404241b38066 0xb2c08081030eae 0x16059819b057a 0x81a042c41d0365)) (q (w 0x5ac03341038066 0x16002810f06f6 0x178a087c10f00cd 0x1aea0cdc4bf096a) (w 0x68c25b41bd869a 0x70e0758568837f 0xdcc00680c90061 0x2ae05980ab0cee))) (q (q (w 0x92415f864d0195 0x178c347875a8197 0x32c2a141d185a2 0x7442a382210aae) (w 0x9141a180ab000a 0xaf416587830642 0x1fc01980b30d86 0x19e436a4005836a)) (q (w 0x13c07f80a30eae 0x6d400287990072 0xe60bd848a800b 0xe92051c32d06d9) (w 0x5b40b885d301ce 0x18e031815a8157 0x6f42d6814b0321 0x6da065c7ab0776))))) (q (q (q (q (w 0x4e408287ab0e72 0x14d4172853281cf 0x4e607585c881ff 0x15ca065c1050195) (w 0xbb42c085930f0e 0x38c103414b85e6 0x15c02980bc81c7 0x14e09a86bf0f4e)) (q (w 0xe601c81630915 0x92026c04d02d1 0xae202bc17b0526 0x91c19a415b8596) (w 0x10bc1cf83b90242 0x35418e8265085a 0x80c01b802101f2 0x83420e87730472))) (q (q (w 0x33c11382070c66 0x1d54247403785ca 0x1d74129804c81f3 0x3ec2ec404d85c6) (w 0x3e607c849681f7 0x49439381070311 0x48638e8278820f 0x92424d82930b15)) (q (w 0xada070c0bf01c2 0xb2c2f241638596 0x6de01981fc8323 0xc44362837f0449) (w 0xcc10d820d0c9e 0x74612c8278837b 0x4ea0e2c0330389 0xcb4131413b865a)))) (q (q (q (w 0x7a61a6827883bf 0x9e20f8c03306d1 0xcb413041fd84aa 0x80e19b827883ff) (w 0x70209ac13504f1 0xcb42e341c18066 0x81e19685d4840b 0x9e2104c32d0d21)) (q (w 0xcc0f0420b8d7e 0x83634b827883c3 0xa20fcc1f904f1 0xcc0f940298066) (w 0x6e601981b883e7 0x9e20c5c18b04f1 0xb3413c41f583ea 0x84e11a8278841f))) (q (q (w 0x86210ac32d0e09 0xcb412142178066 0x87e39c82788433 0xb20bbc32d02ed) (w 0xcc112402d8066 0x8962fe82788443 0x1e0a113c76d04f1 0x1b4c13c4229865a)) (q (w 0x8d63ab82788457 0x9e211dc32d0eed 0xcb41ad423f8dae 0x90e38c82788483) (w 0x8e205dc0330175 0xcc30f42398066 0x91e0198256848b 0x2da125c03304b5)))))) (q (q (q (q (q (w 0xcc13440b7865a 0x93e3428278849b 0x1de2047c08f04f1 0x15413c4253865a) (w 0xae015827880ab 0x9e20c6c0330319 0xcb419e403b8076 0x95e196826c84ab)) (q (w 0x9e212cc64304f1 0x9fc13c425b8e56 0x986143827884bf 0x33a131c0330d95) (w 0x43413c40cf8066 0x4ae019812a821b 0x4a20b7c32d02dd 0x2f413c4129865a))) (q (q (w 0x99619686e8817b 0x9e2133c32d08c9 0xcb4099404f809e 0x17e02f82788267) (w 0x9e207ec32d01f9 0xcc0624105820a 0x65e0cb8278818b 0x38e196803301c5)) (q (w 0x9e20a5c32d0295 0x39c13c40cb8196 0x14e029827881cf 0x9e201bc033006d) (w 0xcc07d404d809a 0xb04187808c8067 0x9a60b980c481f7 0x9ae0d982e50f45)))) (q (q (q (w 0xf7202fc44500bd 0x110408e426d8052 0x12bc1fe81b884df 0x90c02a82b684ef) (w 0x90e0ba81f280ab 0x7040558043073d 0x1c9429c804100c6 0x15642cb84eb0ada)) (q (w 0xf3c1e083e302a2 0xa443ae4041836e 0x2cc06e80410486 0x1540e88151003a) (w 0xd0c0ce820f088a 0x544361803b01a2 0xee19082cb0722 0x115418582310655))) (q (q (w 0x8d4167825f0202 0x2cc01d810503d2 0x2ec097403b8642 0x48a020c125030a) (w 0x104021c473022a 0x6740db83e3003a 0xc8416583910d86 0x6d4120403b8076)) (q (w 0x66c1c940418162 0x14e409c85a080ab 0x2ae0d1824a80c7 0x110421280df0239) (w 0x5b40b883b5074e 0x74084878081a3 0x14b406880670a52 0xdf429784d30a6a))))) (q (q (q (q (w 0x6e421d841b01e6 0x37e01d81b30c9e 0x304080c113084d 0x19c00e80c1031e) (w 0x66e0dc841b01e6 0x66c0688153031d 0xd0c1988099023e 0xdf406f81b5071a)) (q (w 0x10ec20d832101e6 0x4bc11c40998372 0x7406080fd01ca 0x54404c82e501fe) (w 0x674062409986c6 0x8a4020814f01bf 0x93424040418642 0x3f40b984a081fb))) (q (q (w 0x5440208099003a 0x1edc05584c08083 0x160439a80d08133 0x6240ba8081012e) (w 0xdf40d182630caa 0xebc1f1812501e6 0x6e421d841b036e 0x20601d80410132)) (q (w 0x64a04bc2e50985 0x2ae190838d0686 0x3140ba809701a1 0x12ac25e80ab033a) (w 0x106c21d80990102 0xdf402081250372 0x412020c03b01e6 0x10e4062408184c2)))) (q (q (q (w 0x562040c0410102 0x3741e780c104ea 0xac0db81f3003a 0x192c29f83eb034e) (w 0x5c2a385550ab6 0xec0a8800d0026 0xe4415e8041046a 0x2040ce838d0686)) (q (w 0x934243403b8642 0xc1c087832a812f 0x6e42dc809703e2 0xec347801d0686) (w 0x2cc1c8838d04e2 0xc84040819d046a 0x10411a84390082 0xee1908081033a))) (q (q (w 0x6e2020c373040d 0x17405f40818876 0x26608a8130812f 0x17aa055c17b0499) (w 0x6f42b240bf8596 0x9241e2842905ca 0x2d405983a30b06 0xbd417d822b015e)) (q (w 0x57c10440f38b22 0xbdc0f681eb0b32 0x12fc16081af045e 0x2d405783c501e6) (w 0xbec11585830166 0x5ec06140f385ea 0x30e24f80c502d6 0xbec079838d033a))))))) (q (q (q (q (q (q (w 0x1542cd40f385f2 0x79c0ce81a50346 0x5202ac2f905f6 0x2cc05780b5022a) (w 0x14c402a80c2802b 0x5409f405581e6 0x1e42cc851b003a 0x540ee405580aa)) (q (w 0x2cc05780bf078a 0x7402a84bf016a 0x1560ef802a802b 0x178a03cc01503dd) (w 0x5433a40af802a 0x2d600a868e8167 0x2a05fc0150ced 0x5414c400b802a))) (q (q (w 0x3ce00a82128187 0x1d7207ec0150e1d 0x543c74105802a 0x8e00a8022821f) (w 0x1f2097c01505a9 0x5408b407d802a 0xbe00a802e822f 0x132008c0150021)) (q (w 0x8c0184015802a 0x33a026c0b102fa 0x73c0e5801d01d6 0x21418241318a4a) (w 0x153c0e781c90182 0x20419a414f89ea 0x33c072873e8103 0x73c0e58131026a)))) (q (q (q (w 0x54e2a9814f0a1e 0xa4415e82a90a79 0x100420681410152 0x72c0e4808d07ea) (w 0x426a854903b6 0x15040ec81cd0006 0x154a000c1530a8a 0x55c06140038262)) (q (w 0x65a054c1e90196 0x116c148802502d6 0x89410582e30ab2 0x23c22280b50056) (w 0x40e38153026a 0x96001814f0a1e 0xac11380b50dcd 0x4d4222810d03ea))) (q (q (w 0x71c00080250006 0x60a9814f0a1e 0x40e681cf0101 0xc1403785ce8007) (w 0xc0dc811b0836 0x143c2a781cf0392 0xdd42ac4003829e 0x16bc1488365060e)) (q (w 0x10041a1841b006a 0x72404682210372 0x153c00081cd039e 0x2a2000c0030a82) (w 0x57400540038056 0xd60a3813a804b 0x712012c04d0049 0x6dc1f18033008a))))) (q (q (q (q (w 0x26c3c284e28067 0x43c3ac4045812a 0x5cc122400b8016 0x89411f81828103) (w 0x25600080ec811f 0xda025c0010095 0x53402040018002 0x10602a8744806f)) (q (w 0x1dca017c233005d 0x5ec2d54055810a 0x413540858952 0x91c0d484108003) (w 0x1114113409b80f6 0xa34133828e8153 0x17ec35e80788187 0x7c010802c80f3))) (q (q (w 0x860d28268803f 0x98a076c2770259 0xb9c067412d82f6 0x110c08e81870626) (w 0x67c0d083a70862 0x152067c1b90876 0x19c06780d5019a 0x162a066c2e5018a)) (q (w 0x9ca067c5a1014e 0x3560e881e901e6 0x15b2079c2110b45 0x29c294411d84fa) (w 0xaea098c5330a5a 0x16412d409b8136 0xe42634059844a 0x5060b984928073)))) (q (q (q (w 0xf3c1d7810708cd 0x9ba083c1a507c6 0x25604a83b5024e 0x30409c81bb0e4d) (w 0x3cc093c1250176 0x11aa079c12501d6 0x5d4126847304c6 0x53600e802907ba)) (q (w 0xf040318115090d 0x53400e85a5036e 0x44c08f80a480c7 0x314033815501ee) (w 0x1722052c1b7079e 0x40207bc0e90222 0x31403380a50356 0xd8c1be80ff01a2))) (q (q (w 0x106c060852f09a6 0xf0407b81b90876 0x14d42998063036e 0xe06a8002814b) (w 0xf3c1e081270945 0x72068c173036e 0x30424040a5814a 0xf74393801d048a)) (q (w 0x2940db83cf0052 0x49e14e860481ab 0x167426081a30175 0x49406a801d01a2) (w 0x51c02c40a5814a 0x11140528261044a 0x40202cc06302a2 0xf740e08067035a)))))) (q (q (q (q (q (w 0x18e0dc841b0052 0x18c0b68171084d 0x14cc29d80c101ee 0x134c297853501fe) (w 0x6e420d81b70782 0x344083406380b2 0xe1423940a58b3a 0x7401483dd00c6)) (q (w 0x3cc05285a680c7 0x6dc1e783c100c6 0x11a031c01d00b2 0x5540ac81ad0226) (w 0xa41ee81c100ce 0x3dc0a081b7079e 0x14cc29d801d0182 0x18c269852f0a6a))) (q (q (w 0x11e02c81b70782 0x168c09c81150911 0x1640db83c10b4e 0x11a202cc01d008e) (w 0x7402c802108ea 0x8601483dd008e 0x11aa023c1fd056d 0xf740bd812d049a)) (q (w 0x70c29440598052 0x158408e84ae80c7 0x33c3de825c814b 0x29607080a503ee) (w 0x23a05dc2cb01cd 0x9c10c408f81b6 0x1bc03480c304a6 0x1a60108702804f)))) (q (q (q (w 0x30e29483030a65 0xbc165830b02ed 0xa7412880b5020a 0x120c04c84c2819f) (w 0x11dc04c84b681a3 0x98c2e281888133 0x26401f846b0346 0xa41ee80d101d6)) (q (w 0x91a06ac1b7075e 0x18e0318237037e 0x196c04c80590ea9 0x16600e813d003a) (w 0x266046840101d9 0x85c0fb80750065 0x14cc09884930a6a 0x23420084730a5a))) (q (q (w 0x1d606684c28067 0x2da034c0690039 0x16c1bc86eb0292 0xde01b823a80b7) (w 0x98c25e80750981 0x6cc327802907ba 0xa4402e809880eb 0x87205bc05b02ce)) (q (w 0x1a402c806f019e 0x55c0488036819b 0xa8c05f81ff01fa 0x16416582950542) (w 0x3541488096806f 0x11dc239805b03ee 0x31408a816b0902 0x14ac01b81950246))))) (q (q (q (q (w 0x10040348065019a 0xde00e8059011a 0xca031c0630a51 0xa4404c805d01aa) (w 0x18c03480270a56 0xca032c01d006e 0x19402d816b00ea 0xd8c1be8063008a)) (q (w 0x9c29581b3083a 0x16400e803700d2 0xc1c06a80c28067 0x46c071834306ee) (w 0x2e404c805d02ca 0x5ac02d80b70522 0x14ac0198195018a 0x6cc20e8037004e))) (q (q (w 0x9e0348059003a 0x1bb4222818b04b1 0x9c02f800303d2 0x72001c06900b2) (w 0x2ec019c1950086 0x1640138069088a 0x3ac23e8048806f 0x34c0888115075e)) (q (w 0x31409181b701a2 0x2ec0ca80370087 0x1a400e8021088a 0xca01bc02700b2) (w 0x8402180370006 0xc0ca8027003a 0x3ac04d4003806e 0x7540c8855d0aaa)))) (q (q (q (w 0x3400b852703a6 0x9e00e80030026 0x14ac053805d0e45 0x100401085110e96) (w 0x4c0068017011a 0x9c2a3853f0aa2 0x187425a40218006 0x8412d85550aba)) (q (w 0xebc00e80270a8e 0x7540eb8059036e 0x22c001c0030a4e 0x9e04380028043) (w 0xa019c0830005 0x4d400140378332 0x11607780028087 0xa024c5f90005))) (q (q (w 0x83400140598416 0x17e10f800280b7 0xa031c10f0005 0x8ac00140238046) (w 0x1a6127800280cb 0xa03ac7c30005 0xd9c00140838f8a 0x22e1f28002810f)) (q (w 0xa048c2ab0005 0x42c001407d80fa 0x2660868002812f 0xa03fc07f0005) (w 0x2f400140318062 0x29e13280028137 0xa05bc6cd0005 0x14001404f809e)))))))) (q (q (q (q (q (q (w 0x14e0298002800b 0xa05dc73f0005 0x13400140bd8bea 0x30e3dd8002809b) (w 0xa012c0250005 0x1dec28940038016 0x136a005c51d0a2e 0x1ec041804901f6)) (q (w 0x11a024c033004e 0x6bc0c24047858e 0x147a041c4b10a46 0x9b4041400b8016) (w 0x29631f80a48107 0x6c4161821b0289 0x157c26e80f4819b 0x22403b818d0402))) (q (q (w 0x23420682bd015e 0x47c0b6815480ef 0x6000802c8113 0x4fc03380d70129) (w 0x1ec421d801f0212 0x407481b90836 0x6dc1e780c10112 0x7e01181668003)) (q (w 0x8e0bc81ab0381 0x702016c31f0655 0x5ac09980af0c8a 0x94c00f828900e2) (w 0x5ba00fc0050166 0xc41f380c9015a 0x4ec05880f080e3 0x22a044c08b014e)))) (q (q (q (w 0xb94000408b8e2e 0x127425184a1091a 0x189402881048003 0x49c0f282150616) (w 0x562028c29d025e 0x2c04080958302 0x40c1f183cf07aa 0x56c028846f036e)) (q (w 0x394022803d00ba 0x7403a80a70126 0x50c244400b81f2 0x5ac022c24d018a) (w 0x5a411e811700a3 0x7414e80a3005e 0x11bc022402f8016 0x2c00e802f00eb))) (q (q (w 0x3c045400b80e6 0x37c01b400b8016 0x30c04f809d0d32 0xb405f400f8016) (w 0x181418680d9016a 0xb60bf8031026e 0xb2c12b82050561 0x2ac24c402f82c6)) (q (w 0x29401bc57d08f2 0x2342008255005e 0xbe00e807d005a 0x14600e805100e1) (w 0x454234817b090d 0x111c01c804503ba 0x11401cc0850052 0x3c0178051006e))))) (q (q (q (q (w 0x190400e800b0786 0x1c044400b8016 0x2c3e0800b0012 0x10cc02484e0800f) (w 0xa340fd812e8013 0x252005c06d053a 0x4040817300c2 0x8b400580dd0232)) (q (w 0x6dc1e783e306fa 0x84019808d081a 0x74003807b004e 0x20c04080f88003) (w 0x402283db022a 0x600e81b707c6 0x27400c86990499 0x1403180250017))) (q (q (w 0x1c0198027005a 0x22007c001003a 0x1c0078033004e 0x15e402a85768013) (w 0x161c02a85848033 0xc1c0948019019a 0x5940b780b90236 0x10ec0b580310122)) (q (w 0x2340dc8045081a 0x8403d804d00d6 0x1c000800f0012 0xaf401a4001803a) (w 0x6743af803b012e 0x120c23b847b08e2 0x234206824d018a 0x84019807b08de)))) (q (q (q (w 0x260038001003a 0x9c00e80a10015 0x15a005c0070066 0x11a4243847b00ee) (w 0x6e421d814b00f6 0x4a2007c0070042 0x5ac0b0811b007e 0x7c01b800f049a)) (q (w 0x6dc0dc83e30876 0x1ac00180c704aa 0x14078800b0036 0x8401980270012) (w 0xe0038001003a 0x5ac0488039006d 0x1d40058075008a 0x1c00e80010006))) (q (q (w 0x125c0b985128003 0x1a406380108007 0xa0c054807f00b6 0x2d400a86e70166) (w 0x16409081f50082 0x10c02784450132 0x2fc06540058002 0x40f4826102ae)) (q (w 0x840e88162800f 0x2ec256809a8013 0x2e00080430042 0x80c0f0805d00f1) (w 0xe3c04b831f0236 0x401d81f90722 0xc01f83da801f 0xe00e8007008a)))))) (q (q (q (w 0x78c11187310179 0xb2c0ad8105054a 0x401080470012 0x74001846f008a) (w 0x11c40ce800e800f 0x74015824d018a 0x1114001846f000e 0x18435a40098002)) (q (w 0x25c08d81e102aa 0x6dc1e7801d0076 0xaf402585d2801f 0x147402b80230256) (w 0x124429084b10a2e 0x133c28c85130a3e 0xf74206819d001e 0xa40468067018a))) (q (q (w 0x1c00e800901ba 0x74022800308de 0x23a001c00308de 0x1bc02d8165088a) (w 0x1e00080030086 0x2dc01e844f0571 0x17c010800b0176 0x1c222806500a6)) (q (w 0x1e00080030086 0x2640298021010d 0x10c0028007088a 0x34000c0010006) (w 0x1600980008007 0x8b2000c0170001 0x7400280010006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2577036 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1799,Z3722,(R u1 Z11 1)⟩,⟨Z628,(R Z2196 u59 59),(R (R Z3912 u72 72) u115 115),Z628⟩,⟨(R u82 Z1113 82),(R (R Z2616 u55 55) u59 59),(R Z4027 u87 87),(R u82 Z1113 82)⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z3199 u61 61),Z4125,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1887,Z3795,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2261 112),(R (R Z3934 u76 76) u115 115),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1245,(R u120 Z2794 120),Z4048,Z1245⟩,⟨(R u32 Z1502 32),Z3318,(R Z4156 u115 115),(R u32 Z1502 32)⟩⟩,⟨⟨(R u7 Z316 7),Z2064,Z3847,(R u7 Z316 7)⟩,⟨Z935,Z2339,(R (R Z3955 u78 78) u115 115),Z935⟩,⟨(R u18 Z1297 18),(R (R Z2964 u123 123) u125 125),Z4081,(R u18 Z1297 18)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3543,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩⟩,⟨⟨Z522,Z2114,Z3883,Z522⟩,⟨(R u82 Z1011 82),(R u112 (R u80 Z2479 80) 112),Z3998,(R u82 Z1011 82)⟩,⟨(R Z1388 u95 95),Z3017,(R Z4104 u103 103),(R Z1388 u95 95)⟩,⟨(R u98 Z1732 98),Z3616,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u98 Z1827 98),Z3737,(R u65 Z25 65)⟩,⟨(R u79 Z659 79),(R (R Z2219 u111 111) u123 123),(R Z3917 u72 72),(R u79 Z659 79)⟩,⟨(R u7 Z1132 7),(R Z2673 u56 56),(R Z4032 u87 87),(R u7 Z1132 7)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3222,Z4130,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R Z139 u71 71),(R u34 Z1917 34),Z3803,(R Z139 u71 71)⟩,⟨(R u82 Z903 82),(R Z2297 u61 61),(R Z3939 u76 76),(R u82 Z903 82)⟩,⟨Z1259,(R u120 Z2897 120),(R Z4053 u103 103),Z1259⟩,⟨Z1510,Z3333,Z4165,Z1510⟩⟩,⟨⟨(R u1 Z423 1),Z2076,Z3860,(R u1 Z423 1)⟩,⟨(R (R Z966 u87 87) u115 115),(R u112 Z2357 112),(R Z3960 u78 78),(R (R Z966 u87 87) u115 115)⟩,⟨(R u82 Z1323 82),Z2990,Z4087,(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3574,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z554,(R u98 Z2148 98),(R (R Z3895 u72 72) u76 76),Z554⟩,⟨Z1027,(R (R Z2537 u115 115) u117 117),Z4012,Z1027⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3093 u59 59),(R (R Z4109 u103 103) u117 117),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z3635,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1839 98),Z3756,(R u65 Z29 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2223,(R Z3923 u76 76),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u32 Z1184 32),(R (R Z2721 u55 55) u61 61),Z4037,(R u32 Z1184 32)⟩,⟨Z1479,(R (R Z3227 u125 125) u128 128),(R Z4144 u117 117),Z1479⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u98 Z1942 98),Z3817,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z910 82),Z2309,(R Z3944 u78 78),(R u82 Z910 82)⟩,⟨Z1268,(R (R Z2934 u59 59) u61 61),Z4058,Z1268⟩,⟨Z1525,Z3341,Z1525,Z1525⟩⟩,⟨⟨(R u65 Z446 65),Z2091,Z3873,(R u65 Z446 65)⟩,⟨(R u18 Z974 18),(R u112 Z2367 112),Z3984,(R u18 Z974 18)⟩,⟨Z1341,Z2995,(R Z4092 u115 115),Z1341⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3589,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z558,(R u98 Z2160 98),(R Z3901 u72 72),Z558⟩,⟨(R (R Z1072 u87 87) u117 117),(R u34 (R u18 Z2560 18) 34),(R Z4017 u87 87),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u32 Z1399 32),Z3112,Z4114,(R u32 Z1399 32)⟩,⟨Z1746,Z3683,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1854,Z3786,(R (R u65 Z34 65) u66 66)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2252,(R Z3929 u76 76),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z2753,Z4042,(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R Z1498 u125 125),(R u63 Z3265 63),Z4150,(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1979 u55 55),Z3835,(R u65 Z237 65)⟩,⟨Z917,(R (R Z2326 u111 111) u125 125),(R Z3950 u78 78),Z917⟩,⟨Z1282,(R (R Z2959 u123 123) u125 125),Z4063,Z1282⟩,⟨(R (R Z1552 u78 78) u96 96),Z3495,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z452 65),Z2102,Z3879,(R u65 Z452 65)⟩,⟨(R u82 Z997 82),(R u63 Z2396 63),(R Z3993 u103 103),(R u82 Z997 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3004,Z4099,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u34 Z1714 34),Z3596,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩,⟨⟨(R Z590 u16 16),(R Z2191 u59 59),(R Z3907 u72 72),(R Z590 u16 16)⟩,⟨(R u18 Z1089 18),(R u98 (R u82 Z2586 82) 98),(R (R Z4022 u87 87) u103 103),(R u18 Z1089 18)⟩,⟨(R u32 Z1407 32),(R (R Z3120 u123 123) u128 128),(R Z4119 u117 117),(R u32 Z1407 32)⟩,⟨Z1764,Z3716,Z1764,Z1764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u34 Z1802 34),Z3724,(R u1 Z14 1)⟩,⟨(R u79 Z656 79),Z2200,(R (R Z3913 u72 72) u117 117),(R u79 Z656 79)⟩,⟨(R u82 Z1115 82),(R (R Z2619 u55 55) u59 59),(R (R Z4028 u87 87) u115 115),(R u82 Z1115 82)⟩,⟨(R (R Z1446 u76 76) u96 96),(R Z3200 u61 61),Z4126,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1901 u103 103) u117 117),Z3799,(R u65 Z128 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2266 112),(R (R Z3935 u76 76) u117 117),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1247,Z2799,Z4049,Z1247⟩,⟨(R u32 Z1503 32),Z3324,(R Z4157 u115 115),(R u32 Z1503 32)⟩⟩,⟨⟨(R u7 Z319 7),Z2065,Z3849,(R u7 Z319 7)⟩,⟨Z936,Z2348,(R (R Z3956 u78 78) u117 117),Z936⟩,⟨(R u18 Z1306 18),Z2965,Z4082,(R u18 Z1306 18)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3553,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩⟩,⟨⟨Z528,Z2115,Z3884,Z528⟩,⟨Z1021,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z4005 u115 115),Z1021⟩,⟨(R (R Z1389 u95 95) u123 123),Z3071,(R Z4106 u103 103),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z3619,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1828 98),Z3738,(R u65 Z26 65)⟩,⟨(R u79 Z660 79),(R Z2220 u123 123),(R (R Z3918 u76 76) u78 78),(R u79 Z660 79)⟩,⟨(R u7 Z1141 7),(R u120 Z2690 120),(R Z4033 u87 87),(R u7 Z1141 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3224 u125 125) u128 128),Z4131,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z158,(R u98 Z1932 98),Z3806,Z158⟩,⟨(R u82 Z906 82),(R Z2299 u61 61),(R Z3941 u78 78),(R u82 Z906 82)⟩,⟨Z1260,(R (R u120 Z2911 120) u128 128),Z4054,Z1260⟩,⟨(R u32 Z1512 32),Z3335,Z4167,(R u32 Z1512 32)⟩⟩,⟨⟨(R u1 Z424 1),Z2077,Z3861,(R u1 Z424 1)⟩,⟨Z970,(R u112 Z2358 112),(R Z3981 u87 87),Z970⟩,⟨(R u82 Z1325 82),Z2991,Z4088,(R u82 Z1325 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3575,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z555 79),(R u98 Z2151 98),(R (R Z3896 u72 72) u78 78),(R u79 Z555 79)⟩,⟨Z1038,Z2541,Z4013,Z1038⟩,⟨Z1394,(R Z3094 u59 59),(R Z4111 u103 103),Z1394⟩,⟨(R u98 Z1740 98),Z3637,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1840 98),Z3763,(R u65 Z30 65)⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z2233,(R Z3924 u76 76),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨(R u32 Z1187 32),(R (R Z2722 u55 55) u61 61),(R Z4038 u103 103),(R u32 Z1187 32)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3229 u128 128),Z4147,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z194,(R u98 Z1943 98),Z3823,Z194⟩,⟨(R u82 Z912 82),(R (R Z2323 u111 111) u125 125),(R Z3945 u78 78),(R u82 Z912 82)⟩,⟨Z1273,(R (R Z2935 u59 59) u61 61),(R Z4059 u115 115),Z1273⟩,⟨Z1533,Z3434,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z447 65),Z2093,Z3874,(R u65 Z447 65)⟩,⟨(R u18 Z981 18),(R u112 Z2369 112),Z3985,(R u18 Z981 18)⟩,⟨Z1343,Z2997,(R Z4093 u117 117),Z1343⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3591,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R Z562 u76 76),Z2170,(R Z3902 u72 72),(R Z562 u76 76)⟩,⟨Z1076,(R u34 (R u18 Z2561 18) 34),(R Z4018 u87 87),Z1076⟩,⟨(R u32 Z1400 32),Z3113,Z4116,(R u32 Z1400 32)⟩,⟨Z1751,Z3684,Z1751,Z1751⟩⟩⟩,⟨⟨⟨Z88,Z1866,Z3787,Z88⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2254 112),(R Z3930 u76 76),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1235,Z2762,Z4043,Z1235⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 (R u32 Z3268 32) 63),Z4152,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),Z2011,Z3837,(R u65 Z238 65)⟩,⟨Z922,(R (R Z2328 u111 111) u125 125),(R Z3951 u78 78),Z922⟩,⟨Z1285,(R (R Z2960 u123 123) u125 125),Z4064,Z1285⟩,⟨(R u32 Z1617 32),Z3496,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨Z471,Z2106,Z3880,Z471⟩,⟨(R u82 Z998 82),(R u63 Z2399 63),(R Z3994 u103 103),(R u82 Z998 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3013,Z4100,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u34 Z1715 34),Z3602,(R u34 Z1715 34),(R u34 Z1715 34)⟩⟩,⟨⟨Z618,(R Z2193 u59 59),(R Z3908 u72 72),Z618⟩,⟨(R u82 Z1103 82),(R u98 (R u82 Z2587 82) 98),(R Z4023 u87 87),(R u82 Z1103 82)⟩,⟨(R u32 Z1413 32),(R (R Z3122 u123 123) u128 128),Z4121,(R u32 Z1413 32)⟩,⟨Z1781,Z3718,Z1781,Z1781⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z1811 34),Z3733,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z657 79),Z2211,(R Z3915 u72 72),(R u79 Z657 79)⟩,⟨(R u82 Z1120 82),(R (R Z2620 u55 55) u59 59),(R (R Z4029 u87 87) u117 117),(R u82 Z1120 82)⟩,⟨Z1447,(R Z3201 u61 61),(R Z4127 u115 115),Z1447⟩⟩,⟨⟨(R u65 Z129 65),Z1905,Z3800,(R u65 Z129 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2273 u76 76),(R Z3937 u76 76),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1248,(R u120 (R u119 Z2888 119) 120),Z4051,Z1248⟩,⟨(R u32 Z1504 32),Z3325,(R Z4160 u117 117),(R u32 Z1504 32)⟩⟩,⟨⟨(R u7 Z363 7),Z2070,Z3854,(R u7 Z363 7)⟩,⟨Z937,Z2349,(R Z3958 u78 78),Z937⟩,⟨(R u82 Z1316 82),Z2966,Z4083,(R u82 Z1316 82)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z3559,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩⟩,⟨⟨(R u79 Z550 79),(R u34 Z2125 34),Z3885,(R u79 Z550 79)⟩,⟨Z1023,Z2499,(R Z4006 u115 115),Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),Z3085,(R Z4107 u103 103),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z3620,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1836 98),Z3739,(R u65 Z27 65)⟩,⟨Z664,(R (R Z2221 u111 111) u123 123),(R Z3920 u76 76),Z664⟩,⟨(R (R Z1151 u31 31) u55 55),(R u120 Z2691 120),Z4034,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3225 u125 125) u128 128),Z4132,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z159,(R u98 Z1936 98),Z3810,Z159⟩,⟨(R u82 Z907 82),(R Z2300 u61 61),(R Z3942 u78 78),(R u82 Z907 82)⟩,⟨Z1262,Z2912,Z4055,Z1262⟩,⟨(R u32 Z1513 32),Z3337,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u1 Z426 1),Z2083,Z3864,(R u1 Z426 1)⟩,⟨(R u18 Z971 18),Z2361,(R Z3982 u87 87),(R u18 Z971 18)⟩,⟨(R u82 Z1329 82),Z2992,Z4090,(R u82 Z1329 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3577,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u79 Z556 79),(R u98 Z2154 98),(R Z3899 u72 72),(R u79 Z556 79)⟩,⟨Z1039,(R u34 (R u18 Z2551 18) 34),Z4014,Z1039⟩,⟨(R u32 Z1395 32),(R Z3096 u59 59),(R Z4112 u103 103),(R u32 Z1395 32)⟩,⟨(R u98 Z1742 98),Z3639,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1850,Z3773,(R u65 Z31 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2243,(R Z3927 u76 76),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u32 Z1190 32),(R (R Z2724 u55 55) u61 61),Z4039,(R u32 Z1190 32)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3235 63),Z4148,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u98 Z1948 98),Z3830,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z914 82),(R Z2324 u111 111),(R Z3948 u78 78),(R u82 Z914 82)⟩,⟨Z1274,(R (R Z2938 u59 59) u61 61),(R Z4060 u117 117),Z1274⟩,⟨Z1535,Z3488,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z449 65),Z2096,Z3875,(R u65 Z449 65)⟩,⟨(R u18 Z983 18),(R Z2380 u78 78),Z3989,(R u18 Z983 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2998,(R Z4094 u117 117),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3594,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z575,Z2174,(R Z3905 u72 72),Z575⟩,⟨(R u18 Z1083 18),(R u98 (R u82 Z2577 82) 98),(R Z4020 u87 87),(R u18 Z1083 18)⟩,⟨(R u32 Z1401 32),(R (R Z3118 u123 123) u128 128),Z4117,(R u32 Z1401 32)⟩,⟨Z1754,Z3686,Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1867,Z3789,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2255 112),(R Z3932 u76 76),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1236,(R Z2779 u56 56),(R Z4044 u115 115),Z1236⟩,⟨Z1500,(R u63 (R u32 Z3271 32) 63),(R (R Z4153 u115 115) u117 117),Z1500⟩⟩,⟨⟨(R u65 Z239 65),(R u120 (R u112 Z2051 112) 120),Z3839,(R u65 Z239 65)⟩,⟨Z924,Z2329,(R Z3953 u78 78),Z924⟩,⟨Z1286,(R (R Z2961 u123 123) u125 125),(R Z4079 u103 103),Z1286⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),Z3536,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩⟩,⟨⟨Z512,Z2109,Z3881,Z512⟩,⟨(R u82 Z1007 82),(R u112 (R u80 Z2474 80) 112),Z3995,(R u82 Z1007 82)⟩,⟨Z1370,Z3015,Z4102,Z1370⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3614,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z624,(R Z2194 u59 59),(R Z3910 u72 72),Z624⟩,⟨(R u82 Z1107 82),Z2610,(R Z4024 u87 87),(R u82 Z1107 82)⟩,⟨Z1424,Z3177,Z4122,Z1424⟩,⟨(R (R Z1795 u103 103) u115 115),Z3719,(R (R Z1795 u103 103) u115 115),(R (R Z1795 u103 103) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1826 98),Z3735,(R u65 Z24 65)⟩,⟨(R u79 Z658 79),(R (R Z2217 u111 111) u123 123),(R Z3916 u72 72),(R u79 Z658 79)⟩,⟨Z1130,Z2647,(R Z4031 u87 87),Z1130⟩,⟨Z1452,Z3220,(R Z4128 u117 117),Z1452⟩⟩,⟨⟨(R u65 Z130 65),(R u34 Z1911 34),Z3801,(R u65 Z130 65)⟩,⟨(R u82 Z901 82),Z2276,(R Z3938 u76 76),(R u82 Z901 82)⟩,⟨Z1251,(R u120 (R u119 Z2891 119) 120),Z4052,Z1251⟩,⟨Z1507,Z3328,(R Z4161 u117 117),Z1507⟩⟩,⟨⟨(R u1 Z420 1),Z2074,Z3858,(R u1 Z420 1)⟩,⟨Z951,(R u112 Z2356 112),(R Z3959 u78 78),Z951⟩,⟨(R u82 Z1319 82),Z2978,Z4084,(R u82 Z1319 82)⟩,⟨Z1659,Z3572,Z1659,Z1659⟩⟩,⟨⟨(R u79 Z551 79),(R u98 Z2145 98),Z3886,(R u79 Z551 79)⟩,⟨Z1025,Z2512,(R Z4008 u117 117),Z1025⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3092 u59 59),(R (R Z4108 u103 103) u115 115),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1737 98),Z3632,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1837 98),Z3741,(R u65 Z28 65)⟩,⟨(R Z669 u78 78),(R (R Z2222 u111 111) u123 123),(R (R Z3922 u76 76) u87 87),(R Z669 u78 78)⟩,⟨Z1182,(R Z2697 u115 115),Z4036,Z1182⟩,⟨Z1478,(R (R Z3226 u125 125) u128 128),(R Z4142 u115 115),Z1478⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u98 Z1937 98),Z3813,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z909 82),(R Z2302 u61 61),(R (R Z3943 u78 78) u87 87),(R u82 Z909 82)⟩,⟨Z1265,(R (R Z2933 u59 59) u61 61),Z4057,Z1265⟩,⟨(R u32 Z1516 32),Z3339,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u65 Z443 65),Z2086,Z3866,(R u65 Z443 65)⟩,⟨(R u18 Z972 18),Z2363,Z3983,(R u18 Z972 18)⟩,⟨(R u82 Z1332 82),Z2994,(R Z4091 u115 115),(R u82 Z1332 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3579,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z557 79),(R u98 Z2157 98),(R (R Z3900 u72 72) u87 87),(R u79 Z557 79)⟩,⟨Z1057,(R u34 (R u18 Z2557 18) 34),Z4016,Z1057⟩,⟨Z1397,Z3111,(R Z4113 u103 103),Z1397⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3682,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1852,Z3784,(R u65 Z32 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 Z2250 112),(R (R Z3928 u76 76) u103 103),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u32 Z1196 32),(R (R Z2726 u55 55) u61 61),Z4040,(R u32 Z1196 32)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4149,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u7 Z1962 7),Z3833,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2325 u111 111) u125 125),(R (R Z3949 u78 78) u103 103),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1277,Z2948,Z4062,Z1277⟩,⟨(R (R Z1547 u78 78) u96 96),Z3493,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z450 65),Z2097,Z3876,(R u65 Z450 65)⟩,⟨(R u18 Z985 18),(R u63 Z2394 63),Z3992,(R u18 Z985 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3003,Z4098,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3595,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z588 u16 16),Z2185,(R (R Z3906 u72 72) u103 103),(R Z588 u16 16)⟩,⟨(R u18 Z1087 18),(R u98 (R u82 Z2583 82) 98),(R Z4021 u87 87),(R u18 Z1087 18)⟩,⟨Z1404,(R (R Z3119 u123 123) u128 128),(R Z4118 u115 115),Z1404⟩,⟨Z1763,Z3703,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1872,Z3791,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2257,(R Z3933 u76 76),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1239,(R u120 Z2793 120),(R Z4045 u117 117),Z1239⟩,⟨(R u32 Z1501 32),Z3317,(R Z4155 u115 115),(R u32 Z1501 32)⟩⟩,⟨⟨(R u7 Z310 7),(R u120 (R u112 Z2054 112) 120),Z3840,(R u7 Z310 7)⟩,⟨Z934,Z2336,(R Z3954 u78 78),Z934⟩,⟨(R u18 Z1290 18),(R Z2962 u123 123),(R Z4080 u103 103),(R u18 Z1290 18)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z3540,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩⟩,⟨⟨Z516,Z2112,Z3882,Z516⟩,⟨(R u82 Z1010 82),(R u112 (R u80 Z2476 80) 112),Z3996,(R u82 Z1010 82)⟩,⟨Z1381,Z3016,(R Z4103 u103 103),Z1381⟩,⟨(R u98 Z1731 98),Z3615,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z627,(R Z2195 u59 59),(R Z3911 u72 72),Z627⟩,⟨(R u82 Z1109 82),(R (R Z2615 u55 55) u59 59),(R Z4026 u87 87),(R u82 Z1109 82)⟩,⟨Z1429,Z3194,Z4123,Z1429⟩,⟨(R (R Z1798 u103 103) u115 115),Z3721,(R (R Z1798 u103 103) u115 115),(R (R Z1798 u103 103) u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
