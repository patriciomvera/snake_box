import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2400813 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136902151184565) (lf 123709823844560) (lf 9664225296)) (node (lf 117659959230598) (lf 1876173) (lf 1080994217999302828) (lf 15033720928)) (node (lf 6715398561535624495238) (lf 53331750412365) (lf 1056831) (lf 15436636262)) (node (lf 106114751766673) (lf 136903762043093) (lf 3408207) (lf 106114751766673))) (node (node (lf 40133852274697) (lf 499765) (lf 958565) (lf 95667712540696)) (node (lf 14832607389) (lf 5436416071) (lf 1990771) (lf 13087653934)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 3482023) (lf 136353267253326)) (node (lf 100067639189666) (lf 52233044189267) (lf 3440993) (lf 100067639189666))) (node (node (lf 918828891648401546) (lf 1581121) (lf 15504007367) (lf 10469269532)) (node (lf 319523) (lf 50033081278475) (lf 2007157) (lf 117659958689846)) (node (lf 3288703019) (lf 5973385237) (lf 3309861) (lf 133055537627226)) (node (lf 11437260579666835947558) (lf 6510321749) (lf 3285391) (lf 11437260579666835947558))) (node (node (lf 114361021636748) (lf 581699) (lf 1925227) (lf 136349911810076)) (node (lf 1876141) (lf 7315496973) (lf 136905641238745) (lf 126456722931776)) (node (lf 3154468903) (lf 119311441748167) (lf 3391803) (lf 16242221170)) (node (lf 66524816023605) (lf 6510338139) (lf 3391869) (lf 66524816023605)))) (node (node (node (lf 1335435) (lf 136901614182553) (lf 1859683) (lf 119856431841296)) (node (lf 12416393353) (lf 47834058006599) (lf 1974447) (lf 15436374118)) (node (lf 3288670247) (lf 114912858316945) (lf 1056865) (lf 16241279043)) (node (lf 132504104607913) (lf 136903762043081) (lf 3408215) (lf 132504104607913))) (node (node (lf 900812294115631238) (lf 4362575917) (lf 2007269) (lf 13087473688)) (node (lf 18143888220177) (lf 14564270279) (lf 1666395641519816754) (lf 123156980039726)) (node (lf 1400875) (lf 63228026216531) (lf 3211535) (lf 15369683030)) (node (lf 7852171315) (lf 1558297154224275530) (lf 3162467) (lf 7852171315))) (node (node (lf 3154255879) (lf 96718788228421268288241712) (lf 66527500755017) (lf 105563585773596)) (node (lf 1368227) (lf 129207314784459) (lf 8121131061) (lf 15369420854)) (node (lf 7315365933) (lf 14832836821) (lf 3440943) (lf 126458870415456)) (node (lf 12416639155) (lf 6510321693) (lf 3424627) (lf 12416639155))) (node (node (lf 15944596496403) (lf 1630403) (lf 1630362445917470794) (lf 12215148598)) (node (lf 30239724216359) (lf 13758980237) (lf 136905573990584) (lf 136352327729216)) (node (lf 96768768688294) (lf 118761685926086) (lf 3522875) (lf 16108011622)) (node (lf 66524816023577) (lf 6376087631) (lf 3383707) (lf 66524816023577)))) (node (node (node (lf 581639) (lf 4094058539) (lf 106994141370980030466244642) (lf 126453501706256)) (node (lf 1286283) (lf 98531217785703672605851654) (lf 1892559) (lf 1966243)) (node (lf 7046832169) (lf 123709085573265) (lf 8657838145) (lf 119860592590926)) (node (lf 1466419) (lf 136903762026649) (lf 3539287) (lf 1466419))) (node (node (lf 614411) (lf 105565801316524) (lf 1612345848116297798) (lf 123155503644696)) (node (lf 53328528777233) (lf 15638077641) (lf 134706483716275) (lf 128654538260526)) (node (lf 3154468875) (lf 133605361361107) (lf 3424537) (lf 133055269191766)) (node (lf 16443154611) (lf 14698569931) (lf 3424615) (lf 16443154611))) (node (node (lf 1216014781417340934) (lf 106115557171377) (lf 136904835915977) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 1103514964915290292) (lf 133053121708086)) (node (lf 12685025453) (lf 14832803989) (lf 3359031) (lf 136354475212896)) (node (lf 35737953558581) (lf 123709890977949) (lf 3252619) (lf 35737953558581))) (node (node (lf 99516339658901) (lf 11953940565911115726914) (lf 15772442827) (lf 1335363)) (node (lf 56628003266567) (lf 15906611405) (lf 8657936477) (lf 14362894422)) (node (lf 35737416622097) (lf 66526963769431) (lf 3440961) (lf 133056611369066)) (node (lf 106115288719541) (lf 53332555800609) (lf 3506559) (lf 106115288719541)))) (node (node (node (lf 1368199) (lf 172627486720042) (lf 8929278099347788546210) (lf 136349106503696)) (node (lf 1286173) (lf 7896134315035445444742) (lf 16175145169) (lf 16644333688)) (node (lf 11342766217) (lf 132506252353737) (lf 3293443) (lf 126457662455886)) (node (lf 7717969971) (lf 8265118743802991411352) (lf 3539291) (lf 7717969971))) (node (node (lf 95117487743115) (lf 4362592303) (lf 15638257891) (lf 128653061865496)) (node (lf 53330676293657) (lf 15638012041) (lf 134156727763122) (lf 105565330604086)) (node (lf 783720904639398026) (lf 1089990970819895490) (lf 3178785) (lf 15369715802)) (node (lf 12685058197) (lf 53332555817037) (lf 3391851) (lf 12685058197))) (node (node (lf 114910844559501) (lf 12953551024) (lf 136904835670185) (lf 126454307012636)) (node (lf 1417385) (lf 5436448843) (lf 13872528070710125199448) (lf 117660629778496)) (node (lf 15906349229) (lf 12617996333166656897094) (lf 3506487) (lf 15705350250)) (node (lf 66524816023607) (lf 1008927827197329564) (lf 3506553) (lf 66524816023607))) (node (node (lf 1761433) (lf 1679561) (lf 7315742765) (lf 14362001443)) (node (lf 127005875314855) (lf 14027448523) (lf 1711438234930479164) (lf 15033983072)) (node (lf 106114751783081) (lf 66526963769417) (lf 3178821) (lf 136355683172466)) (node (lf 136902151184567) (lf 106390194929471084095537184) (lf 10939924496) (lf 136902151184567))))) (node (node (node (node (lf 1138823) (lf 106115288604825) (lf 15101296856) (lf 13087408144)) (node (lf 1253401) (lf 1876181) (lf 1974507) (lf 1335397)) (node (lf 8486285992611741450374) (lf 53331750412361) (lf 778303) (lf 15705071722)) (node (lf 132504104607917) (lf 123709622509769) (lf 3440975) (lf 132504104607917))) (node (node (lf 84122371432583) (lf 499757) (lf 1876195) (lf 100065759117336)) (node (lf 121508719730837) (lf 7047028807) (lf 64329148424243) (lf 113261375242286)) (node (lf 12416524425) (lf 1728595) (lf 3514795) (lf 119861129461846)) (node (lf 133052988022946) (lf 12765570287955625001034) (lf 3490145) (lf 133052988022946))) (node (node (lf 918828892453707914) (lf 35738222010401) (lf 15504007335) (lf 10940022812)) (node (lf 352291) (lf 58829174300683) (lf 8121131123) (lf 119858981978166)) (node (lf 7315234859) (lf 14564368595) (lf 3326245) (lf 136354072559706)) (node (lf 1396149973103861810) (lf 53332555767837) (lf 3482023) (lf 1396149973103861810))) (node (node (lf 114361021636744) (lf 614467) (lf 59930565173323) (lf 11677319203)) (node (lf 1876149) (lf 14027432139) (lf 136905641107641) (lf 128655746220096)) (node (lf 11142112670088899674150) (lf 14564384979) (lf 3440955) (lf 16643981413)) (node (lf 66524279119897) (lf 6510338135) (lf 3416479) (lf 66524279119897)))) (node (node (node (lf 1597579) (lf 7084382990303170461848) (lf 63229100089443) (lf 123154966773776)) (node (lf 14563877001) (lf 56630687948871) (lf 1925351) (lf 15704342563)) (node (lf 3825541159) (lf 123709085573321) (lf 1056833) (lf 16241942642)) (node (lf 132503030800529) (lf 136903762043033) (lf 3424599) (lf 132503030800529))) (node (node (lf 900812294652502150) (lf 4362575901) (lf 1892455) (lf 113259898847256)) (node (lf 35736342732825) (lf 15638012103) (lf 1666395641519685682) (lf 11677769774)) (node (lf 3154485291) (lf 50033618214931) (lf 3178773) (lf 126458199326806)) (node (lf 3825639445) (lf 121510733439179) (lf 3260771) (lf 3825639445))) (node (node (lf 5301985297) (lf 96718788228421268288241696) (lf 66527500754985) (lf 10469531676)) (node (lf 1400995) (lf 129207314800843) (lf 112434528969722038816768052) (lf 126456051843126)) (node (lf 11879686315) (lf 16443449557) (lf 3457327) (lf 128657893703776)) (node (lf 12416639143) (lf 6241755165) (lf 3506547) (lf 12416639143))) (node (node (lf 29139004497941) (lf 1663171) (lf 1630362445917470762) (lf 12885426211)) (node (lf 56628003282983) (lf 14832771277) (lf 136904768684216) (lf 13825065027)) (node (lf 1450033) (lf 1777753) (lf 3350935) (lf 133056342933606)) (node (lf 66524279021593) (lf 6376054863) (lf 3408255) (lf 66524279021593)))) (node (node (node (lf 1122439) (lf 1414164371881738282) (lf 133606435250403) (lf 128652524994576)) (node (lf 1794205) (lf 118211393167559) (lf 1892527) (lf 16241279011)) (node (lf 7046897705) (lf 132506252353741) (lf 3162371) (lf 123159127523406)) (node (lf 3691421747) (lf 136904298930377) (lf 3359067) (lf 3691421747))) (node (node (lf 1155211) (lf 103915929829532) (lf 1612345848116297766) (lf 10201374744)) (node (lf 53330676293661) (lf 14027399305) (lf 134706483585203) (lf 16107552814)) (node (lf 7181033515) (lf 133605361377491) (lf 3490073) (lf 136353804124246)) (node (lf 12685090997) (lf 120960977617098) (lf 3457383) (lf 12685090997))) (node (node (lf 1187857) (lf 106115490054320) (lf 136904835915945) (lf 119857237147676)) (node (lf 1384611) (lf 8634004080183119200394) (lf 1117027413064843444) (lf 136351656640566)) (node (lf 11879686285) (lf 1761367) (lf 3408183) (lf 15435874405)) (node (lf 66524279136309) (lf 123709890928797) (lf 3375481) (lf 66524279136309))) (node (node (lf 116560313417877) (lf 1646787) (lf 1062978719843958954) (lf 1597603)) (node (lf 56628540137479) (lf 14832738445) (lf 7852630077) (lf 14630469699)) (node (lf 35737416605713) (lf 53332287348761) (lf 3506497) (lf 136355146301546)) (node (lf 136901614297269) (lf 53332555735073) (lf 3539327) (lf 136901614297269)))) (node (node (node (lf 1630343) (lf 1548349) (lf 827491) (lf 85772107743256)) (node (lf 10478164998020239958036) (lf 8486430125394151096454) (lf 16175145137) (lf 100067235512366)) (node (lf 15637749927) (lf 123709085524113) (lf 3326211) (lf 128656685744206)) (node (lf 7717937171) (lf 9150562459341049888920) (lf 3318163) (lf 7717937171))) (node (node (lf 112709673787531) (lf 516151) (lf 128108608643239) (lf 16107372568)) (node (lf 53330676293649) (lf 1663051) (lf 1099011914909499570) (lf 12214362166)) (node (lf 1053936882281627786) (lf 1089990970954113218) (lf 3178789) (lf 126458467762266)) (node (lf 16443220149) (lf 6510321755) (lf 3457387) (lf 16443220149))) (node (node (lf 114910844559497) (lf 12953518256) (lf 8855486620552901755048) (lf 128653330300956)) (node (lf 1482921) (lf 7315529805) (lf 13872528070710125199416) (lf 119859653066816)) (node (lf 15906218125) (lf 1540282755513507922) (lf 3522871) (lf 1966181)) (node (lf 66524279136297) (lf 1008927827197264028) (lf 3187075) (lf 66524279136297))) (node (node (lf 1499271) (lf 1745097) (lf 13429720636300764741676) (lf 14362632278)) (node (lf 100617059360903) (lf 14027448519) (lf 1711438234930348092) (lf 1597541)) (node (lf 106114751783057) (lf 53332287234073) (lf 3293509) (lf 106114751783057)) (node (lf 136901614297257) (lf 106390194929471084095471648) (lf 95667175669776) (lf 136901614297257))))) (node (node (node (node (lf 1335431) (lf 136902151184553) (lf 15101296848) (lf 113259361976336)) (node (lf 10330573028833030774804) (lf 1026937276964864194) (lf 1974503) (lf 1876131)) (node (lf 8486322021408760414342) (lf 53331750412305) (lf 210015311609918) (lf 1966147)) (node (lf 132503030833297) (lf 136904298930391) (lf 3457359) (lf 132503030833297))) (node (node (lf 92919001391241) (lf 499741) (lf 1908965) (lf 105563317338136)) (node (lf 121508719730829) (lf 5973352521) (lf 63228563054643) (lf 117659421818926)) (node (lf 15637881001) (lf 50033618231379) (lf 3547567) (lf 123159664394326)) (node (lf 1482805) (lf 1558297154291458130) (lf 3514795) (lf 1482805))) (node (node (lf 3154255883) (lf 35738221944865) (lf 1044962122311188646) (lf 95667980976156)) (node (lf 417827) (lf 120410416455883) (lf 7852679221) (lf 123157516910646)) (node (lf 3288702989) (lf 14832804051) (lf 3359023) (lf 15033213024)) (node (lf 1396149973103861798) (lf 6510321741) (lf 3359091) (lf 1396149973103861798))) (node (node (lf 936845489248239752) (lf 680003) (lf 59930565173291) (lf 11678277678)) (node (lf 1026919682631073954) (lf 14832738507) (lf 136905574121688) (lf 16107700288)) (node (lf 11879702699) (lf 14564384967) (lf 3473723) (lf 16644874360)) (node (lf 35737953443865) (lf 6510338127) (lf 3506557) (lf 35737953443865)))) (node (node (node (lf 106663500660870) (lf 9150418326558640242840) (lf 106993846205060452603936802) (lf 9664503824)) (node (lf 119309428007049) (lf 47834057990151) (lf 1925327) (lf 15704809578)) (node (lf 7046766631) (lf 114912858284177) (lf 8658034785) (lf 16644595832)) (node (lf 132504104607889) (lf 136904298930389) (lf 3473751) (lf 132504104607889))) (node (node (lf 1138699) (lf 106115557138589) (lf 57731273482279) (lf 117657945423896)) (node (lf 53328528777241) (lf 13490512009) (lf 1666395090623021106) (lf 15369355310)) (node (lf 3020251147) (lf 63227757748243) (lf 3293461) (lf 128657222615126)) (node (lf 12416622771) (lf 14832853203) (lf 3309923) (lf 12416622771))) (node (node (lf 5301985291) (lf 96718788228421268288176160) (lf 13282128667113555558440) (lf 13087506460)) (node (lf 1466531) (lf 120410416439435) (lf 136905641320661) (lf 128655075131446)) (node (lf 12684992683) (lf 14564368533) (lf 3522863) (lf 16107962464)) (node (lf 101167352135846) (lf 123709890978005) (lf 3277173) (lf 101167352135846))) (node (node (lf 46731190542357) (lf 1728707) (lf 1630362445917274154) (lf 12886237248)) (node (lf 30239724199943) (lf 15906513101) (lf 1121530463204868280) (lf 13826023502)) (node (lf 35737416622125) (lf 53332287348821) (lf 3375425) (lf 136354877866086)) (node (lf 94298575369917379513745432) (lf 1843297) (lf 3441023) (lf 94298575369917379513745432)))) (node (node (node (lf 11208302727) (lf 172627486801970) (lf 8634112179769926238370) (lf 16107307024)) (node (lf 1794187) (lf 127008023060679) (lf 1695919) (lf 16241680498)) (node (lf 11879653543) (lf 123709085556881) (lf 3187075) (lf 13825253454)) (node (lf 7717953587) (lf 123709622395033) (lf 3391835) (lf 7717953587))) (node (node (lf 1400971) (lf 532543) (lf 1612345848116068390) (lf 15369175064)) (node (lf 35736342700049) (lf 15638143177) (lf 134156727894226) (lf 133052584837166)) (node (lf 7181000715) (lf 981902380739748034) (lf 3490077) (lf 123159932829786)) (node (lf 12416622741) (lf 1810525) (lf 3506535) (lf 12416622741))) (node (node (lf 3288473609) (lf 106115490054320) (lf 136905372803273) (lf 123155772080156)) (node (lf 1417379) (lf 8634058123378647646346) (lf 2039929) (lf 13087801408)) (node (lf 15906250925) (lf 52232775721043) (lf 3424567) (lf 15436914790)) (node (lf 35737953558569) (lf 123709890863261) (lf 3424633) (lf 35737953558569))) (node (node (lf 1253511) (lf 1679555) (lf 1941613) (lf 13825064995)) (node (lf 100617059377319) (lf 1695823) (lf 7852499005) (lf 14631329882)) (node (lf 106114751783085) (lf 66526426882073) (lf 3522881) (lf 16242311282)) (node (lf 106115288719529) (lf 53332287299617) (lf 83572547584016) (lf 106115288719529)))) (node (node (node (lf 13745036271623) (lf 4362575901) (lf 860261) (lf 10200834072)) (node (lf 10478164998020239958028) (lf 8486466154191170060422) (lf 16174948529) (lf 105564793733166)) (node (lf 12416589993) (lf 132505178546321) (lf 3350935) (lf 16107814990)) (node (lf 92487031301390908245950482) (lf 9150593986187708924056) (lf 3375457) (lf 92487031301390908245950482))) (node (node (lf 95118293082253) (lf 516143) (lf 15638257863) (lf 133051108442136)) (node (lf 10625756967207516176400) (lf 50033081294923) (lf 1099011914909499570) (lf 13087719478)) (node (lf 1053937981793255562) (lf 1744981) (lf 3195173) (lf 128657491050586)) (node (lf 1499191) (lf 53332555816989) (lf 3244397) (lf 1499191))) (node (node (lf 96766755176584) (lf 106115490054320) (lf 9150634525732254580904) (lf 16107405340)) (node (lf 1876137) (lf 5436448781) (lf 13872528070710125068344) (lf 123158187999296)) (node (lf 1433647) (lf 1540282755513507910) (lf 3211577) (lf 1966309)) (node (lf 66524279136281) (lf 995415378645057692) (lf 3219847) (lf 66524279136281))) (node (node (lf 1761415) (lf 1876169) (lf 132507057627309) (lf 14630469667)) (node (lf 127005875364007) (lf 114363102478534) (lf 1711438234393477180) (lf 1876163)) (node (lf 132504104607919) (lf 66526963769369) (lf 3342661) (lf 132504104607919)) (node (lf 136901614297241) (lf 106390194929471083827036192) (lf 100065222246416) (lf 136901614297241))))) (node (node (node (node (lf 1597575) (lf 136902151184537) (lf 15101264080) (lf 117657408552976)) (node (lf 10330573028833030774792) (lf 1630279) (lf 1974479) (lf 15435874339)) (node (lf 1384489) (lf 123709085573325) (lf 1056889) (lf 1966275)) (node (lf 106114751733905) (lf 123709622509721) (lf 3490127) (lf 106114751733905))) (node (node (lf 110512261177481) (lf 4362575925) (lf 1941733) (lf 10201096216)) (node (lf 990895282651824268) (lf 14027399367) (lf 1666395641519816786) (lf 119858445107246)) (node (lf 15637749897) (lf 63227757764691) (lf 3383707) (lf 14362124374)) (node (lf 4094074931) (lf 1558297154291458122) (lf 3539297) (lf 4094074931))) (node (node (lf 5301739531) (lf 35737953509409) (lf 1908841) (lf 100066027552796)) (node (lf 811043) (lf 113813212455051) (lf 8121131093) (lf 12214640694)) (node (lf 7315267629) (lf 16443416787) (lf 3408175) (lf 15369764960)) (node (lf 1396149973036711974) (lf 53332555702301) (lf 3391859) (lf 1396149973036711974))) (node (node (lf 5570453523) (lf 811075) (lf 59930564976683) (lf 12214255651)) (node (lf 1368103) (lf 15906480331) (lf 136905574121656) (lf 133053792796736)) (node (lf 11879702695) (lf 14430134471) (lf 3506491) (lf 128658296356966)) (node (lf 66524816023593) (lf 6376087639) (lf 3359103) (lf 66524816023593)))) (node (node (node (lf 1105927) (lf 9150449853405299277976) (lf 106994141352965631956762658) (lf 15369109520)) (node (lf 972878684850651272) (lf 56630687883271) (lf 1925295) (lf 1966115)) (node (lf 3825606697) (lf 132506252353743) (lf 8658034753) (lf 117661569302606)) (node (lf 8855234388183685070992) (lf 123709622493337) (lf 3490135) (lf 8855234388183685070992))) (node (node (lf 352267) (lf 106115557073053) (lf 57731273252903) (lf 119856968712216)) (node (lf 35736342732817) (lf 14564335817) (lf 134706483716307) (lf 126455514972206)) (node (lf 7181017131) (lf 133605092925651) (lf 3375385) (lf 16107880534)) (node (lf 12685058227) (lf 14832853195) (lf 3342691) (lf 12685058227))) (node (node (lf 5301985287) (lf 96718788228421268019740704) (lf 136905372803303) (lf 113260167282716)) (node (lf 1859747) (lf 129206509461643) (lf 136905641320629) (lf 16107618358)) (node (lf 11611234445) (lf 16443482325) (lf 3162419) (lf 133055940280416)) (node (lf 1515577) (lf 123709890977997) (lf 3309941) (lf 1515577))) (node (node (lf 10182981059645553156114) (lf 1859779) (lf 1630361895557480490) (lf 1597475)) (node (lf 56628540203047) (lf 14027432077) (lf 8658002029) (lf 14362001475)) (node (lf 35737416622121) (lf 53332287348809) (lf 3408193) (lf 16108044394)) (node (lf 94300641436780481642561560) (lf 53332555800657) (lf 3473791) (lf 94300641436780481642561560)))) (node (node (node (lf 13355786375) (lf 172627486801962) (lf 8929260084949279064226) (lf 133050571571216)) (node (lf 14631010442) (lf 127008023109831) (lf 1080992568866095278) (lf 16643981347)) (node (lf 12416524455) (lf 132505178579089) (lf 3195139) (lf 15369617486)) (node (lf 3691405331) (lf 136904298930329) (lf 3490139) (lf 3691405331))) (node (node (lf 1663115) (lf 4362592311) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 53328528744465) (lf 14564270217) (lf 134156727894194) (lf 136351119769646)) (node (lf 96218878664843) (lf 1089988771796639938) (lf 3522845) (lf 14630559834)) (node (lf 16443187381) (lf 53332555817045) (lf 3211625) (lf 16443187381))) (node (node (lf 5436088337) (lf 12953551032) (lf 136905372803241) (lf 15369207836)) (node (lf 1482915) (lf 1679437) (lf 66527500640313) (lf 113262583201856)) (node (lf 12684992653) (lf 48934106587207) (lf 3473719) (lf 15704342629)) (node (lf 35737953558553) (lf 1008927827197329612) (lf 3449251) (lf 35737953558553))) (node (node (lf 1499289) (lf 1745091) (lf 7315742797) (lf 13825761358)) (node (lf 100616656707719) (lf 12322848423588720623686) (lf 1711438234930479196) (lf 15033172035)) (node (lf 97318524526737) (lf 53332287332377) (lf 3547567) (lf 16644964472)) (node (lf 106115288719513) (lf 106390194929471084095537232) (lf 85771570872336) (lf 106115288719513)))) (node (node (node (lf 22541666230281) (lf 532541) (lf 893029) (lf 10939990040)) (node (lf 12684861581) (lf 1646665) (lf 1085497268139327664) (lf 11677491246)) (node (lf 11879653513) (lf 132506252353681) (lf 3449251) (lf 133054732320846)) (node (lf 133602945179827) (lf 1794139) (lf 3408225) (lf 133602945179827))) (node (node (lf 112711552868493) (lf 4228309039) (lf 15638257831) (lf 136349643374616)) (node (lf 1335331) (lf 58829979639883) (lf 133605831098546) (lf 113261912113206)) (node (lf 1417261) (lf 6241820755) (lf 3227941) (lf 16107913306)) (node (lf 31339772796967) (lf 6241869853) (lf 3309933) (lf 31339772796967))) (node (node (lf 114358941221000) (lf 1597507) (lf 9150666052578913616040) (lf 133051376877596)) (node (lf 1482925) (lf 7315628109) (lf 13872528070709319761976) (lf 15369502784)) (node (lf 3288719403) (lf 1540282755446358086) (lf 3359035) (lf 16241279077)) (node (lf 35737953542169) (lf 1008927826794610844) (lf 3375485) (lf 35737953542169))) (node (node (lf 1761463) (lf 1745101) (lf 1067481769849749676) (lf 14631067738)) (node (lf 127005875298439) (lf 1712209) (lf 1056863) (lf 15435874371)) (node (lf 132503030849681) (lf 123709622509781) (lf 3293511) (lf 132503030849681)) (node (lf 106115288703129) (lf 123709890961617) (lf 105562780467216) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa123bdc33306d1 0x175c2a4477d855e 0x1e062f4856c8eff 0x1ddc3a6837d0c75) (w 0x15d629285748f07 0x15c43c2c5d70ba9 0x17542eb85a08f0f 0x14122eac4dd07fa)) (q (w 0x174a3c4c5270bce 0x17a42f3478b8bd2 0x1e3e282859d0f1b 0x17a42af479187fa) (w 0x15ec2cd85408f27 0x1e5e138879581a2 0x10dc3ccc5210b65 0x1e363c685d28f37))) (q (q (w 0x1e042a2479d8a0a 0x1e2e3c585508a8b 0xa123cfc2e30ef9 0x58a184c309061a) (w 0xef432e47a181de 0x17c428247a38e7e 0x141429285f28f4b 0x1ea610e865c8f4f)) (q (w 0x1c8a3d5c23d0d39 0x1cd23d6c3e107c6 0x1eb63d6872507ce 0x153a3d7c0cd0019) (w 0x67429d854f8bb6 0x87c12447b181a2 0x1ed60db84d28f67 0x68200ac0150055)))) (q (q (q (w 0x1e4c2b647b7835a 0x1eee1cb808e8f73 0x167a3dec395080d 0x101a2cfc5e10bc6) (w 0x19ec00647bf861e 0x8d412647c18de2 0x1f162d285a28f87 0x16122b9c3fb0ae6)) (q (w 0xe5c27645858b86 0x10942148765040e 0x1f260c4825a8f8f 0x161a3e5c319080d) (w 0x147c2aa45878b4a 0x15ba3e6c1c50a3f 0x164a3e7c5e10bc6 0x1f462ce85938bd2))) (q (q (w 0x15822b3c5230acd 0x159c2cb47d38bc6 0x1bd433f800c8acf 0x1f562c985de8cff) (w 0x1f5e36a866d0019 0x1a0634086f90019 0x95c12d81510465 0xf3c18582848fb3)) (q (w 0x17b62f685048fb7 0x9623d3c7a70ab5 0xfac39147dd82aa 0x14842a547df87d2) (w 0xf941f587248a97 0x1f8e0e781c48fc3 0x1f9636e83e30db1 0x1f9e36b84950d39))))) (q (q (q (q (w 0x323f4c3070509 0x1fb614287eb8d0a 0x1c8c3f7c0950019 0xfa41f586f10cf6) (w 0x9ac13683b28fe3 0x1fd62f485508fe7 0x15b23c3c78709b9 0x1fe60e287f78fea)) (q (w 0x162a3fdc5230ab1 0x19a400647fd8bae 0x14942a646698d7a 0x1ffe0ba82588a9b) (w 0x1b6436081d90e65 0x1b041b886d29003 0x178c2f048038d8a 0x15742ee853c900b))) (q (q (w 0x5d4072480781a2 0x1ca433d80e49013 0x20362bc82709017 0x1476068851d0a85) (w 0x6ae13881ab0f29 0x12da2a1c1791011 0x154a3cac4230852 0x71c10a88098fa6)) (q (w 0x16562f18594901f 0x204628585070dd1 0x1d423ddc2070f75 0x1552409c5090a0e) (w 0x73c27445558efe 0x6ec09080e48eff 0x20560a884e909d6 0x73240bc18304b1)))) (q (q (q (w 0x205440cc0c9019a 0x96c26a83970f8e 0x1ca3e3c1f704ae 0x1ce0dc83510146) (w 0x732051c2690539 0x20642a18167035e 0x150e194873a853b 0x141412687810bcd)) (q (w 0x19123c0c22b0bcf 0x1a8400648158456 0x19dc00648198cca 0x102c3a5481b8dda) (w 0x108c21484b4903b 0x40e0648102903f 0x139a2f8c5a50be1 0x1ada410c4250852))) (q (q (w 0x1cd2411c6a506e2 0x1202412c655077e 0x85a413c42705da 0x85a414c5270abe) (w 0x20b6112882b8266 0x20be06c80df0419 0x158c2e4c5d70b91 0x17162f485c49063)) (q (w 0x17a627d87cf0495 0x1f3e36180ef0e75 0x20ce2e385e30aa5 0x174a41ac1b30465) (w 0x1f400648378f26 0x20ee213847e9073 0x20f638983e90e69 0x14ec41fc5db0a25)))))) (q (q (q (q (q (w 0x171a420c0d10002 0x20cc0e148438bc6 0x211628184a91067 0x1372419c5031065) (w 0x12ac1aa81c30f16 0xd5628184ff1066 0x95c06a80d70465 0x144c0004833801a)) (q (w 0x7741aa45138a2a 0x12aa28ac1990986 0x71a423c1990986 0x15404348499012) (w 0x7142a885270a5e 0x15628181dd06ea 0x1e2e0e2878b09bd 0x151a425c14b0275))) (q (q (w 0x15862b0884d8bc6 0x213e0eb81d90c7d 0x92c3dcc7b9042d 0x140c27f821f10a3) (w 0x2156119825490a7 0x36406d88578312 0x216e09986b690b3 0x20f41f083e50e21)) (q (w 0x140c0cc8218907b 0x1496292856890bb 0x18b22b4c4c309f5 0x10da3f2c7e503ae) (w 0x108c20b485f81de 0x87c36b4417819e 0x1486290855690c3 0x1c3a1aac4c306a9)))) (q (q (q (w 0x18b2431c71307c6 0x1f84431486583ba 0x92c3fb81c28fc3 0x171e42685c690c7) (w 0x16ca2ddc5c30b75 0x66410a45218a42 0x170e099846c8b67 0x206a2dcc5e30b71)) (q (w 0x172426c68107ca 0x14941094867830e 0x1d241f0873a90d3 0x21b6386800c90d7) (w 0x101c3edc3cd0fb5 0x1852438c40310df 0x21d6359887382e2 0x1ba243bc0950fad))) (q (q (w 0x175c2d8487983ba 0x21ee1e782848b63 0x100a43ec2250c91 0xd24142487f86fe) (w 0x220e02586d69103 0x22161bf83830509 0x15560e2855502c5 0x15628181dd00aa)) (q (w 0x1342443c3930509 0x222627284eb036e 0x1372445c3cd10f5 0x5340b4488d86ea) (w 0x1b5404a8838911f 0xeac17e48918cda 0x1b8a149c29306d2 0x70a449c6e10816))))) (q (q (q (q (w 0x1b5441c48099012 0x14840e248958cda 0xf8420386dc8a43 0xbf244bc8910db6) (w 0x225c1b28885058e 0xf8436e86d70dbe 0xfa433686d51072 0x116a163c8910db6)) (q (w 0x19b627284e9024a 0x1b5c163830f0dc9 0x1b6c1f086dd07d2 0x48427542c79122) (w 0x22461a784029073 0xbe4202489789ca 0x11b62dd846c9133 0xfac36b84870dc9))) (q (q (w 0xbf2163c2c70db2 0xa1244dc7ef0036 0x226c185830f0eba 0x1fb244dc3b3079e) (w 0xecc1e782fd0616 0x1fa618587e8913b 0xf3c3f682a91139 0x1a143f48405080e)) (q (w 0x226e44d80050012 0x9a417e830f0e0d 0x226c1e683b2913b 0xc4417e489b913a) (w 0x1f760ac87dc913b 0x121c3834827904e 0x18a430f800c913f 0x22860b5825a8c3f)))) (q (q (q (w 0x227c348c6910019 0xfa440d88a3890e 0x68425b48a58cfe 0xce407184230852) (w 0xc2c1838345050a 0xd9c1b182fd0806 0x101c17d8368914f 0x22ae3ae87e89153)) (q (w 0x22a41b2837f05fa 0x1fc2438037114e 0x1ce2453c00b0012 0x1cfa456c71707d2) (w 0x66440448af87d2 0x962458c50310ba 0x63c459c25b0366 0x1c7245ac0db01be))) (q (q (w 0xa1418988af915e 0x2c1bf88a7115a 0x17a45bc383114a 0x1840c388b98056) (w 0x122402586a69177 0x15e245ec3e90e7e 0x15e61388001107e 0x1b40348021003a)) (q (w 0x182200ec085010e 0x72034c3e9117a 0x12e438f401d8152 0x13740c884c10986) (w 0x148c2a885d90386 0x7429785330a4e 0x1814390864f03ba 0x1bac38a86bf0c56))))))) (q (q (q (q (q (q (w 0xbcc45d80690cea 0xb5c45b840507aa 0xe141bf8383050a 0x1fc28184ff06d6) (w 0x22b4016800b00f2 0x22c2034c8a5114e 0x17660ee85238266 0x1c8438d86a30e3e)) (q (w 0x1d0241fc6bf0c56 0x1d0c39e86a70bb2 0x20fc1f486c30c5e 0x10f41a784b509ca) (w 0xa1424584930882 0xda415382eb0536 0x1fc03484070806 0x229c456800b00f2))) (q (q (w 0x6bc12b4069914a 0x1052220c7b70342 0x21022ecc493091e 0x134a453c193032e) (w 0x47407248b18376 0x96412b882f036e 0x2441ee48b19162 0x1c841f48742916f)) (q (w 0x6bc2ec84b6917b 0xbac45b48bf916a 0xd8c2038403068a 0x100a034c8a500d2) (w 0x34c00648a5868a 0x19fc1f4881a81a7 0xeb41b18402916f 0x95c08e820c9183)))) (q (q (q (w 0x54412d48c384b2 0x23164618233105e 0x2222463c3190509 0x1a2464c4e50852) (w 0x10a427248c19182 0x9a414d8285087a 0x22a415383cd079e 0xe14203840306d2)) (q (w 0xa9c04a87ec887b 0xf3c1e6840706d2 0x221434287ee9197 0x852342c3cf1196) (w 0x130c0cc84dd106e 0x77425c82250e16 0x1af431488b10882 0xda403f807906d6))) (q (q (w 0x9a437e870d0c9a 0xf341e886850ce6 0x230421e850309fe 0xdfc3f6443d80d2) (w 0x100c1718037055e 0x10f43f983b3080a 0x1afa034c0691182 0x18ba21ec6c307d2)) (q (w 0x1a2342c62b07d2 0xbac201406980fa 0x9fc1cd8837880e 0xf9c38748c184f2) (w 0x1cba3efc7df0e22 0x1a43ef88cb890e 0xf9c243873e919b 0x233603487df119a))))) (q (q (q (q (w 0x233e39483eb0e2d 0x2346202879f0805 0x234e40d83eb0f81 0x1c6246ac1f504ad) (w 0x54412b48d78916 0xabc20148d984b6 0xd0c1d948db880a 0xc4c241828505a6)) (q (w 0xfac37648dd8fe6 0xeb444d48df8de2 0xd0c45548e1875e 0x101420182f91136) (w 0x233424388e10fe6 0x181c1f586049137 0x1a8c1f586a49157 0x1cbc1f5871c91c3))) (q (q (w 0x100c15788dd11c7 0x25444d88cf080a 0x203a46ec069119a 0x894360819901de) (w 0x1944395873100f6 0x239628183eb0fe2 0x20fc1c984511191 0x203c07787190916)) (q (w 0xa1411286bf0332 0x193c38f807b00ea 0x254281881b0dda 0x1a444d88cf0126) (w 0x233446e83cf079a 0xac4203483f82ba 0xa1420c8445056a 0x1bc400c801b0916)))) (q (q (q (w 0xfac3f888e50cf6 0x226c4678093107e 0x23741e783cd00d2 0x12c4554419919a) (w 0x22c41c984070636 0x1d414284410972 0x1fc433d86f100f6 0x1a444d88cf07d6)) (q (w 0x23741d683cf079a 0x235a33dc419119a 0x4cc0e2871b01de 0x157c2758217039e) (w 0x101c29382b10aa2 0x22c427d83930bbe 0x1afc22084b90982 0x1ec03a8285044a))) (q (q (w 0x206c33b86ed0c9e 0x140c27f84190cf6 0x226c4678093012a 0xf3c1e683b500d2) (w 0x106646688dd075a 0x1064470848911c5 0x2382034c0691136 0x21d424388ab02e2)) (q (w 0x5c43514419858e 0x149e43a84870c0a 0x154635283e70d4d 0x157e31683e70c5d) (w 0x19de39783e70e7d 0xa1220ac4230829 0xa62013c0dd004e 0x9fc1ed467b8552)))))) (q (q (q (q (q (w 0xd3c25a43d987b2 0x70c3fb824e87b7 0x1fde18a84048fe3 0x1e36282878d09b9) (w 0x1e3c1fc483f8986 0x226e2ca85ea90eb 0xeec458c5050746 0x21a466c3e10a12)) (q (w 0x15e20f5c01f03d6 0xb4a46bc2bd0582 0x92a169c3b3006e 0x239628588dd8456) (w 0x1e1e28787870495 0xaa23fc2f108fd 0x15e200bc017055a 0xa12156c32b064a))) (q (q (w 0x221a1cac395071e 0xc4c4634887871a 0x239e1dd83a6918f 0x165c25385a50b95) (w 0x1e9e3d381c28b97 0x1fee0e187fb0b1d 0x40a474c30307f9 0x17c42c748eb822a)) (q (w 0x17ac28245f18a0a 0x23b61e488748bd7 0x17862f085e30bd5 0x9c22f1c3bb10e9) (w 0x48c12d457d8afa 0x22402e412380c6 0x163e2d2858e91df 0x17ca448c34b1121)))) (q (q (q (w 0x141410c88f18a4a 0x199435087ee91e7 0x156e2bb855a8ccb 0x19123f7c1dd0f4d) (w 0x6c1b448f5844a 0x8d405c887491ef 0x23ee112821491f3 0x96a47ec1cf04b5)) (q (w 0x179427e48ff824a 0x100a2d1c5a30b4a 0x156c0e345e586d6 0x23dc14d83689203) (w 0x240e0fd84ea8537 0x40a482c3850cd9 0x2292483c1cd0032 0x7d40e648a58686))) (q (q (w 0x242e03c86209213 0x2436267819f096d 0x1392487c44f09c9 0x8ec34d4911868e) (w 0xf3c1d9491380fe 0x46c22d49158592 0xd7248bc4eb0237 0x13ea2c5c5d70b16)) (q (w 0x15ec13849198982 0x12fc0d884d284e3 0x1e41ce457b896a 0x17be2f78504873b) (w 0x1aca48dc3850535 0xe44274491d8906 0x165e2d285968723 0x23c610a88f10a09))))) (q (q (q (q (w 0xe923c7c78f07f5 0x101a44dc5051136 0x2486202891f8692 0xda2491c28b05ed) (w 0xd8c2034297852e 0x249e0f48786924b 0x20da494c8370509 0x7e4274492b86c6)) (q (w 0x105e1378416925b 0x105200ac1190029 0x3340d14119819e 0x40606481008347) (w 0x134219ac26d0669 0x9a414c44158852 0xce613683388533 0x4ea09cc0cb0271))) (q (q (w 0x9b419b413b8196 0xcee136833a866f 0x682082c0c90209 0x10a43da41a1819a) (w 0x134e21484d289a3 0xb5209ec0cb0279 0x9ac3cf42d584d6 0x116e212845a8f3f)) (q (w 0x120222fc42508bd 0x109422e4481884e 0x1ed606687b688bb 0x17623dbc0cb1095) (w 0x9a433d45d9819e 0x113620e844c8cf7 0x672265c4210995 0x107c23d419d818a)))) (q (q (q (w 0xa46130829088f7 0x1032207c0c7081d 0x31c208440d818e 0x212e1f088e68823) (w 0x21b23d9c2350f65 0x33422046998d32 0x110613588d0819b 0x203a3d8c0c50f61)) (q (w 0x98c46b480f8476 0x178e1f085e284c7 0x22fa156c2650559 0x1464000486d81ae) (w 0x146e28d80008a33 0x342000c5170001 0x14f406845178a76 0x14f629f80d08a77))) (q (q (w 0x1412068c54101a1 0x175c29845058be6 0x14ce2d285328a63 0x14da29ac5a50a69) (w 0x176c2d445378aee 0x62ee80008a7f 0x14f229dc5dd0a75 0x17042d5453d8ba2)) (q (w 0x14b62cd852c8a83 0x14622bbc59b0afd 0x166c13845198b36 0x146e2b5851a84e3) (w 0x32064c0c90019 0x33c00640d781ae 0x2fe05f800c819f 0x32065c0cb0019)))))))) (q (q (q (q (q (q (q (w 0x19c400640d581aa 0x15fe341800c8ad7 0x322cdc6890019 0x190c00645a58d2a) (w 0x16ae346800c8b53 0x392006c5f90019 0x240724005800a 0x39633980e48013)) (q (w 0x1032207c267081d 0x99c208440d84ce 0x103e20d840e8823 0x1042206c41b0819) (w 0x1bf43f544118836 0x174613781188b83 0x33a2ebc4230bb1 0x19bc05f40cf84de))) (q (q (w 0x97e12f856a817f 0x3922b5c6fb0afd 0x1c042cd40e58dfa 0x166e38585a48aff) (w 0x16a22d2c7070d21 0x1c0c2d545a98c9a 0x36301800c8b57 0xa722ecc50b0f65)) (q (w 0x8f4416429d84a2 0x177628485e28bb7 0x10022f1c1bb10d9 0xafc49145f385ca) (w 0x12d2321c6a30bf3 0x247435081191122 0x1a843568285114a 0x16062ca85808cdf)))) (q (q (q (w 0x19c617f830f0c85 0x1ed2339c1c90f69 0x1eba341c4e903f2 0x12d2344c009000a) (w 0x1a3648e86a10232 0xcd2348c3b50809 0x1a34337827f1256 0x1a561da83a48d1b)) (q (w 0x101417f83070c85 0x1f4c47d864507aa 0x15442f785eb0b0a 0x22c22c2c3850d4a) (w 0x20dc3374643857e 0x1bf61c283348df7 0x10141898307092d 0x1fae18986b28f67))) (q (q (w 0x1a8408c86ad0af5 0x20b648e866f04fe 0x21b6224844b0f2d 0x138c34e83d50fb1) (w 0x133c41b82350f66 0x22442c286fa9123 0x1a8408c84bf0322 0x1ac4353866f0d5e)) (q (w 0x1616346882d123a 0x20b60e6807b11d5 0x8ec34e869b04b6 0x23d427d4891846a) (w 0x22fe1da83d51163 0x1bec37e84d11121 0x1614259866f04fe 0x1e242b644b38d1a))))) (q (q (q (q (w 0x17ac2ca83a88dfb 0x1e241b185509123 0x1fac20288bf0bbe 0x1a342c284c10cde) (w 0x1ada259c6fb0966 0x138c3ec45858a0e 0x142c34e83d5106e 0x133c3598313080a)) (q (w 0x1a34259866f0b0a 0xf3c48e87b28967 0xf6a259c4b30cde 0xd1c25f43db868a) (w 0x165c1d34585896e 0x1a3624286b28cdf 0xafc337c66f0f49 0x12ce34684b28df7))) (q (q (w 0x14723d9c2bf1121 0x133448742298452 0x22fe11782589123 0x12d2468c2bf074d) (w 0x1dc34d48d7866a 0x23d61ea87f691cf 0x2062491c6fd049d 0x12e2495c009000a)) (q (w 0x24c60c8892f8646 0x2302499c2890559 0x8ec34d807f00ee 0x1e942c7835a926b) (w 0x24e6191835a926f 0xeca49dc0930c89 0xe34448493d85c6 0x129c2e485829123)))) (q (q (q (w 0x1ac420586710b07 0xa6c35283290906 0x1abc25986b50d42 0x24fe18786a307d2) (w 0x24fa2c0c5810745 0x1ad426183450692 0x1a9c35b86b30966 0x1a843568285079a)) (q (w 0x1ab448f8284927f 0x1f541d2491f8d42 0x247e49f891e8fab 0x13ea49fc5930749) (w 0x73c12b49418bc2 0x247e346891e9287 0x10c41d185970b69 0x102c2dac2bf0516))) (q (q (w 0x120c24386b10d46 0x121c48d49458652 0x111c4a286a51237 0xed425986b509ca) (w 0x1abc1e686a7068a 0xd3c1a486b3121e 0x247c35086ad050a 0x804102892a928b)) (q (w 0x246c2a849478d5a 0x247c359890f128a 0xf341a783450692 0x246e35086ad050a) (w 0x13ea47ec16b11f9 0x25023eac2250faa 0x128c1d2491f844a 0x1654251c4fb11f6)))))) (q (q (q (q (q (w 0x1e242f585df0fa6 0x1ec40c4941844a 0x252648d8402928b 0x1a941b58329126d) (w 0x102c2618582926f 0x121435886af0ce2 0x1a9419484050906 0x25241bf84b30d6a)) (q (w 0x246c35086ad050a 0x16fa338c6b30d6e 0x5242dfc47b04e2 0x14ec2db844c9297) (w 0x11a42dd858c889b 0xafc145840b06b2 0xdc4a2458d8652 0xd0c11d869b0766))) (q (q (w 0x1a8435682851292 0x16de33886a71236 0xdc4a6c8f71031 0x6643f7494f8766) (w 0xdc40c807b0d36 0xe3c31089518766 0x1a9c2db89490686 0x1a8435682850ce2)) (q (w 0x12cc35a86b71236 0xecc44c88e08b6f 0x100c1bf83430aa2 0x1a8435682850b6e) (w 0xefc3ea45519236 0x95c10d84fa8b6f 0x1f56194835a8ce3 0x96c12b8151031d)))) (q (q (q (w 0x246e10d82569133 0x254e0f4821f0f0d 0xa142a8838d1291 0xeca4a4c6a10d5a) (w 0xd7c17b83230576 0x17b43d287fd0b0e 0x255e26084e892ab 0x23944acc4fb039e)) (q (w 0x257610f85e692b7 0x100a251c3bf0945 0x7e4275495f871a 0x258e41b894892c3) (w 0x95a2e5c5cb0745 0xca42db496583ee 0x1ad426186a512cf 0x24d649a894892d3))) (q (q (w 0x1a724b5c3b51135 0x73c0f484fb1236 0x130c2f5883f100a 0x25be3f5894892db) (w 0x10141ea89690c89 0x25a6259894912de 0x10124b6c3b512d9 0xe1c310896d0fd6)) (q (w 0x1ad435b894912d2 0x1a9c49a836b0966 0xa342bc47eb92c6 0x24ae356892a926b) (w 0x242a4b4c4850d5d 0x24aa411c82306fa 0xc8c44d490b830a 0x25be19c836892db))))) (q (q (q (q (w 0xe9223dc5bd08f5 0x63412c45bd8646 0x247437d86b092e3 0xa2c2c585ec92e7) (w 0x25d6146835c8b17 0xd724b9c3bb12e5 0x63412d49778516 0x25ee1e4893a92f3)) (q (w 0x25fe4b9897d8d4e 0x9724a7c333129d 0x90c10d869d031a 0x20143c684fb039e) (w 0x25a4359425d8bd6 0x1a942f687fd12ee 0x121424181189303 0x130c35a8333096a))) (q (q (w 0x21d4350825d0982 0x260e14a836884bb 0xfdc182825d0bf5 0x1adc35987a50f8a) (w 0x25cc353898112fe 0x13ec2cf83f884bb 0x1adc411825c8b3f 0x208e0dd84d284bb)) (q (w 0x24524bfc56d049d 0x100a4c2c27f066e 0x25443108987872a 0x97435486ad0d42) (w 0x247c32249518d6e 0x1adc26183b507a2 0x25424c4c25d0d52 0x154413d8989066e)))) (q (q (q (w 0x1ad412e86a9130a 0x9743f586a88aa3 0x2626463840492a3 0x97435488db12a1) (w 0x1544353832912d6 0xeca2a8c6b50d4a 0xb8c13f8337866e 0x1aa446d84051292)) (q (w 0xf44458495184ba 0x9743548951076a 0x201435b86b50986 0xca43d948b18bd6) (w 0x154435888b10d4e 0x26222a8c6b50d4a 0x97435486ad0d42 0x236c25947b384f6))) (q (q (w 0x84a458c25d0d52 0x12dc218819108ca 0x1abc08c828b0896 0x131c2be851d090a) (w 0x11e423b84c10992 0x16c440284fd09f6 0x14142f685eb0a4a 0x1aac35084830d62)) (q (w 0x1a9435b86630d3e 0x8941da84b3053e 0x154445883d10c8a 0xa7e359825d0d52) (w 0xc8c24281190af5 0x1a9c3d983b50c86 0x9ec35686a1053e 0x97435485510966))))))) (q (q (q (q (q (q (w 0xa7e35984830d62 0x23a232c475093d 0x2622039c25700e6 0xc4c4a4455190fe) (w 0x25ba3d9c4010632 0x1f2a43fc27b054e 0x1fae3f588b18706 0x15424a8c7cb0d65)) (q (w 0x1aa414f86ad0d42 0xf3c3f5496b84ba 0x1aa414f894912d6 0x1aa414f88b104ba) (w 0x226a12ec6b304ba 0xa2c4aa429f8652 0x81c4bc47eb8d5e 0x2b434e85fb0c42))) (q (q (w 0x22c649d80b30162 0x256a49dc1f904a9 0x15d42f58805102a 0x1822bac6450a0a) (w 0x9644a3881582ae 0x15d434e818d04b6 0x25f443a836b0126 0x1a9c17f83050bf6)) (q (w 0x25ec1fd86b304ba 0x1aa435387a50f8a 0x97445886b28aeb 0x15d635486a70aea) (w 0xa12458c36b09d1 0x4e21c0c3890702 0x81c12d4389806a 0x25561a78888928f)))) (q (q (q (w 0x1df2487c44f121e 0x22223bec34905d6 0x92a4adc27b08aa 0x87c3e1496b843e) (w 0x45c0e581008f87 0x105a080c4450032 0xac4444497d8916 0x100c2ba498b84f6)) (q (w 0x1ab44c58406931b 0x1a9c4c683cf1292 0x129a4c6c25d0aea 0x1012253c5ed0b92) (w 0xf3c1c683370f3e 0x1a9c35086ad110e 0x15d412e898d070a 0x15d41dd829e8aeb))) (q (q (w 0x253214fc6a90d6a 0x191404883a50646 0xeec3d289410b2e 0xa7c2ba86b50d4a) (w 0x16f414d429f8d52 0x165c34a87b29283 0x1ad4194829f0f4a 0x9fc4a446958aea)) (q (w 0x1a5435947b384f6 0x222415589628d2b 0x1ecc1cf896f0d5a 0xa7c12e86950d4a) (w 0x165c425429f8aea 0x15d435882bf0f4a 0x1a5622786b2873f 0xe7e354891d073d))))) (q (q (q (q (w 0x1a742fd818d093d 0x24da444c0b705fe 0xa7c12e839f070a 0x127a14fc5750d6a) (w 0x4620c2c47d030a 0x138425a86b3089e 0xb9c1d9439f8d42 0x2e41fe42e785e2)) (q (w 0xccc173838088fb 0xaac34a829a85cf 0xe061b482f50d42 0x188434e837308f9) (w 0x1aa223ec1fd03f2 0x2224359457592e6 0x21d41cf83f711f2 0x18843c4859d12f6))) (q (q (w 0xccc1c582e7123a 0x1aa412e86ad0d42 0xa7c2ba86a706d6 0xe7e4bb896885cf) (w 0xb9e1b582e71301 0x212a34ac3430669 0x1e9c34d4889857e 0x1a7247cc1910392)) (q (w 0x4744854937843e 0xbfc182849f0bf6 0xe0619983809217 0x121408c88f9097d) (w 0x13ac0e7891d0d66 0x97435083330702 0xa7c2ba86a705ce 0x12d4191835e8703)))) (q (q (q (w 0x18247cc28b053e 0xc142fd849b007e 0x24ac23182f705fe 0x133426784f7050a) (w 0xa2c21888f90982 0x115c22a86af0232 0x247435886b3089e 0x97435686a1088e)) (q (w 0x1e242ef86a9053e 0x16c43d2858f0b0e 0xfe1c086a50bda 0xdcc3108207126d) (w 0x13ec23a890b07ee 0x13ac26084cf09ee 0x1a9401f86b309ca 0x1e242ce85df0702))) (q (q (w 0xb9c354825d053e 0x1a9422787ea807f 0x1a9c01f83b5129e 0x1acc14f82e70aea) (w 0xfbc1ae411984ba 0x113c357828b0232 0x1aa43d2858f0d66 0xfc1da894f0d4a)) (q (w 0xa7c2ba86a704ba 0x4240e2411985ce 0x93c12582270a3a 0x81c495869d027e) (w 0xfc42be86210412 0x1a6c1cf836f06e6 0x198c34f86ab08fa 0x147c3c4859d0ada)))))) (q (q (q (q (q (w 0x73c27284cf0bda 0x1a9408c86b309d6 0xf041e283b5129e 0x1a9c01f87a50b1e) (w 0x1aa42ba825d05ce 0xfbc1cf4109853e 0x253c35286b30212 0x1e9401f858f076a)) (q (w 0xb9c2ba86a70d52 0x16f41b4403f853e 0x12cc1c989508213 0xfe12e803f053e) (w 0xcda08cc2250945 0xdcc1ad4209858a 0x97615884e4849f 0x132a14fc1f904ad))) (q (q (w 0x95a173c2710b9e 0xb944404381840e 0x11560e781c0873f 0x1acc01f84870d45) (w 0x118e0d781a0807f 0x134c26881bb04ad 0x11f61b883fc88eb 0xb52251c13508dd)) (q (w 0x1e7426f4575806e 0x173e26187868b7b 0x1aca2b3c567042d 0xf3c19b46ab890e) (w 0x7323cec887070a 0xd8417e47eb8322 0xa12440c3b306c3 0x142435448f9869e)))) (q (q (q (w 0x225e1c688969217 0x160615f85810bf1 0x102c27784f10b95 0x1a9435a83290b1a) (w 0xdac1c983850966 0x101c15f85070d6e 0x121424186af0d62 0xfc485803f0d66)) (q (w 0x225a278c6a70d46 0x1acc35b88c70932 0xfc35686a10a0e 0x172e29282168b1b) (w 0x13c2357c55b0389 0x13c601f890b0b1a 0x13c22c6c509007d 0xf3c4c444f18d56))) (q (q (w 0x1acc35b8887071a 0x1aa435686a10a0e 0x1636278803f0b1a 0x1aa2355c307110d) (w 0x163401f8509080e 0x231c1e684028d63 0x1a8428486a90d66 0x1634278803f0d5a)) (q (w 0x814275403f8d62 0xf242d183f889e3 0x139c1a584148b1b 0x1ac60dd84e68b47) (w 0x6aa44bc1a30399 0x43c0a282dd0682 0x1b4a04dc09d0136 0x1e4311414583d2))))) (q (q (q (q (w 0xb76025869a8357 0xd061dd85730f85 0x1b4c401837d0355 0x89427e457387da) (w 0x247604886689217 0x24de0f082270495 0x25260b6816f0a2d 0x1ee610f87b90f85)) (q (w 0x1f0e1ea83d30509 0x25360b6816f01a1 0x1436480090cd1 0xd2c1a184b4929f) (w 0x21ee1a4887a92a3 0x258e154801b0145 0x10124a7c6c9129d 0x80c12d496f8622))) (q (q (w 0x95a4bdc18712e7 0x22fa4c0c22d03fe 0x8b412b48bf8302 0x18408f8016931b) (w 0x8b44a7401780be 0x80c4a7498f845e 0x86c10b499183fe 0x25564aa84e49327)) (q (w 0x218a4cac1990951 0x218e28184ff03ae 0x1f8404a807d1099 0x874431484d907a) (w 0x218e0c88862932f 0x1a023f8c1d70fe1 0x254340499980fa 0x12d40d881a09337)))) (q (q (q (w 0x11e427c499d897e 0x75c3fc824a933f 0x1fe628184ff043a 0x12fa4d0c16b02d1) (w 0x6c425f49a38666 0x12fa4d2c333096a 0x269619989a50342 0x1fc24d3c4951099)) (q (w 0x19fa3f8c50309fe 0x124441e49a980fa 0x2443fc86529357 0x26b603c89a90c5e) (w 0x26b44d7c0b90c5d 0x1cd43d680ef00f2 0x26ac43589a70d4e 0x26c603f87ac935b))) (q (q (w 0x5ac0af899304b1 0x4cc0b149938a06 0x140c24689930e7a 0x155c2a9854b0fa6) (w 0x3bc28181cf038a 0x158410b49b38d4e 0x4cc4dac1630ac3 0x86c246873d136f)) (q (w 0x26cc12d825702d6 0x1b0c07789ad058e 0x1a9c4d5886b1362 0x1a9e41e89a70a06) (w 0x86c24689b70e95 0x140c12d825702d6 0xf844d386a9107a 0x264c0b149ad8d4e))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c246874b0266 0x7142ab85530a96 0x20f428189ad039e 0x1a9c1f086a901de) (w 0x21ac4d886c5134e 0x20f635383e11356 0x3bc32a80ab0ff1 0x1a0431886c50122)) (q (w 0x1eb403e807900fe 0x269c35383e10d52 0x26ac435883d058e 0x155628185548d4f) (w 0x1eb60cc884910b9 0x1fe642684870e99 0x21423f8c1710fe1 0x140c27f8133043a))) (q (q (w 0x15543e98992907b 0xb1c0e281330aa6 0x1cb4395883d01de 0x1f84281848d0922) (w 0x2b41f189a70d4a 0x3bc4da45558ff2 0x1244396872b0266 0x96c10d816b091a)) (q (w 0x140c0e787e504ae 0xf8c4d386a50fc2 0x24c32847e18ff2 0x1d431687e10aaa) (w 0x1b043fc83e30d4e 0x1a9c04a87c100f6 0x203a2aac7f907c6 0x1eb42cd47e1844a)))) (q (q (q (w 0x15fc07789a50266 0x33c24684910b56 0x140c04a88190cd2 0x1554426807d00fe) (w 0x21022aac6a7134e 0x12aa075c0f101d6 0xbfc17e40f18332 0x1eb641087648d4f)) (q (w 0x58a3f2c8430955 0x6640e047f98a9a 0x15162a281629033 0x20f6133841b1081) (w 0x214a420c04b0c15 0x87c12648498252 0x1ec3e0424d82e2 0x21460018080909b))) (q (q (w 0x1faa1aac19906a9 0x14940b1821301ce 0x1ec3d747eb8a9a 0x3bc3a4485d839a) (w 0x36408a885490d7 0x73403d810301b6 0x64c110821290ab 0xf4c3f449938476)) (q (w 0x19da4d3c403080e 0x26b63ef89ab890e 0x10124d8c4c30e81 0x26ce2aa84030d56) (w 0x22724dac199132d 0xaa4051489d802e 0x26e620584a8936f 0x1c744ddc04b0c29))))) (q (q (q (q (w 0x21ae43586c4937b 0x116c25b80db0341 0x1ed427349bf856a 0x120c24584b7137e) (w 0x270603e87ae937f 0x12dc4df87b509d1 0x21a643485048f6b 0x142cd49bf843e)) (q (w 0x124e1c7610012 0x1a224e2c17902ea 0x4ea4e3c17902ea 0x8ec33449c9829a) (w 0x8ec11e869a9397 0x124c08249cd83ee 0x53403a810582d2 0x9644e681f70406))) (q (q (w 0x273611d81f71322 0x8f44c881750d35 0x27364e681f70476 0xce61d683450671) (w 0x1f5a4e7c53f0821 0x274636f80050012 0x274e25b858509a1 0x1dc4eac23b0d71)) (q (w 0xa2c36c49cd939a 0xd1419a49d78dc2 0x47408b816893b3 0x273611a89cc822f) (w 0x18824edc3050e39 0x12da4eec645015a 0xdf430d49df8bae 0xdf431749e18cc2)))) (q (q (q (w 0x8d43d549e38e86 0x275611a89d48f57 0x1b3a4f2c27b07b9 0xd408b810502fa) (w 0x1a6c4ea807d1396 0x272e11d807f047a 0x279e28e85af081d 0x29a4f4c2bf05ed)) (q (w 0xbbe1ea840505de 0x4ee08b80350275 0x124f5c1170209 0x12aa4f6c201040a) (w 0x12c2fe45c58b8a 0xeec1e4865293df 0x1824025871093e3 0x27d6261871e93e7))) (q (q (w 0x17424fbc4c30c2d 0xf724fcc483090a 0x27f620189fb906e 0xab24ffc40b0d95) (w 0x392500c2c1057a 0xdac2034a0382f2 0x24be260892e940b 0x1b6c37383290b01)) (q (w 0x27922c0c5030db2 0x27c441249e584f2 0x281e4f288da904b 0x1792504c20504b5) (w 0xeb44ec45e5876a 0xc5418d82849417 0x13a415a811a941b 0x9ec48b4a0f89ce)))))) (q (q (q (q (q (w 0x105650784150696 0x117624f848508b9 0x100248bc5c90959 0xc741424a11918e) (w 0x284e15a845e863b 0x11aa414c1331051 0x11441424a158266 0x8400f8796942f)) (q (w 0x142428586dc803f 0x28660fc81cc8043 0x2e428881d71245 0x102c3cd85ee9247) (w 0x19be11e866e8f37 0x286e36983750c45 0x287620383190d9d 0x139424c84930cd9))) (q (q (w 0x100c50e8285069e 0x1af43648837080e 0x4840a8894e943b 0x13ac12b825b0376) (w 0xdcc36089cb09d2 0x1ae41b58a1d0d8a 0x8ec11e869b046a 0x117e158845e943b)) (q (w 0x279450fc3ad06d1 0x12541904a21854e 0x5ec4c78a211447 0x95c12d817902fa) (w 0x272c41b84070806 0x286c1be86c10d8a 0x1a6c3118a1d0da6 0x8f411a836b0d72)))) (q (q (q (w 0x72c0b44a1d8476 0x5ec1904a2184b6 0xd601a8a2102fa 0x289603f884d092a) (w 0x1a640fc829d04b5 0xd430f85c106ea 0x20dc203807b092a 0xdd434c403586d6)) (q (w 0x5ec5114a278c3e 0x289401a825902fa 0xdac41b8407143a 0x288609b8a20806b) (w 0x9f40f8829d04ad 0x24513880a9447 0x96c0a88a23138a 0x2882511c27d04ae))) (q (q (w 0x1f02510c00902ea 0x7c403d8a21144e 0xac403f89611446 0xdac203803504fa) (w 0x32442e4035943a 0x271407280091443 0x95c12d81bb02a2 0x288e0fc882109d2)) (q (w 0x28961b883750c61 0x289431f83730ea1 0x28a603f8732944f 0x28ae392837d0c59) (w 0x28a65138a2900fe 0x28741b580351446 0x288e0fa825a806b 0x287401a8a2d82f2))))) (q (q (q (q (w 0x133422c8928806b 0x1ba436e84e91206 0x68c36c837506e6 0x1b7c1b581cd00fe) (w 0x1ba222cc0db0daa 0x272c0fd86d906ea 0x12fa0fdc0f508b2 0x72404a8581066a)) (q (w 0x1f5c24786e30ba2 0xc8413d86e11396 0x12543f3849302ee 0x1ec3eb813702d2) (w 0xed40e582ff0912 0x274420388370806 0xdcc37486dd03e6 0xdac4e586d906ea))) (q (q (w 0x100c15888f8826f 0x13ac22cc407106e 0xdcc37486dd09d2 0x4dc03f86d906ea) (w 0x1b7c36a862503f6 0x8f411a836b006a 0x28ac3994035943a 0xdcc3874137944e)) (q (w 0x6c40e641fb8c56 0x3d40bc81688b03 0xda4155829a8fcf 0x1d2c1b986388557) (w 0x272e03f86a491f3 0xac44b086b706ea 0x1ecc41b8407050a 0x1a8635686a106d6)))) (q (q (q (w 0x1a8435483731395 0x287401a87ab0c42 0x275201ac23d0a02 0x13a42b946a180ee) (w 0x1dc362894f0376 0x5d40bc825706d6 0x239c35089cd04b6 0x15ce01a823b047a)) (q (w 0x5ec4e5c2b30051 0x100c12d807302f2 0x273403a86a1080e 0x8f41b5857311ce) (w 0x1f2a01ac0350476 0x253a2b9c279072a 0x253a350c1890306 0x1fa2473c181030e))) (q (q (w 0x101a4eac40506fe 0x28340c74a1d910a 0xe0c43d4a27918e 0xfac21e86c1145f) (w 0x155436486bd05ea 0x28ce03a86689463 0x26b22ebc26f0bad 0x1a42aa4a3586a6)) (q (w 0x28de1b1869480d3 0x46a23fc42708fd 0x1fc426411b884a 0x26460fb8990909b) (w 0xe7a512ca251455 0x1dc519439f84d6 0x61618b81849457 0x1f522b4c5070ad1))))))) (q (q (q (q (q (q (w 0xfa42fc43e787ce 0x1f56157887e8bf3 0x24da43fc27d12b5 0x31c41e49378a0e) (w 0x256e3f982d2907b 0xb9a2bdc81f0af5 0x8d43dc42e78842 0x93611c824c8f73)) (q (w 0x265a4dac0ab1369 0x2d43f849978156 0x116621284588fe3 0x178a507c821141d) (w 0xc45d45e381c6 0x20fe283883e9177 0x17a24bac3eb12e9 0xf841a045e98a16))) (q (q (w 0x257611a895c8683 0x3aa4dfc235137d 0x107443640eb8182 0x8de11b892290db) (w 0x16d23cec38d0f39 0x8f43f545b587d6 0x1a2607286888fd7 0x1ee2127c3e3049d)) (q (w 0x142c12647b98a16 0x190e1f48642849b 0x25721a0c5110681 0x142c4df49238a16) (w 0x1b2c4bb86be92bb 0xb524dfc493092a 0x12da519c037075e 0x17a2269c58509a6)))) (q (q (q (w 0x27240b44a398456 0x1a6c24486ce9393 0x41211dc23b047a 0x25a082c1690032) (w 0xc143544a3b8006 0x18415a85fb080e 0x55c0ac849f08ba 0x1224243892b0d46)) (q (w 0x96445981f503f2 0xbfc11d823d04b6 0x140c280858c8bf7 0x17dc182864e8b1b) (w 0xd4112858c8d47 0x28f6443892c8b1b 0x17ec3d5c4890f55 0x10d614584348bf7))) (q (q (w 0x28fe0fa81f11255 0x137c170886d12d1 0x132429b8785013a 0x16842c683c9098e) (w 0x4fc1fe85d50b4e 0x28fc10d89dd0d6e 0x9640e789cd03f2 0xd4281850104b6)) (q (w 0x198c3d585fb0476 0x1aa411e86450d3e 0x8bc51f4035847a 0x262204ec25b04b2) (w 0x199400588c107ba 0x244c03d894503f2 0xd43d9825b00ee 0x140424486ad013a))))) (q (q (q (q (w 0xd63d5823b047a 0x283a04ec1f904b5 0x39406442e181fa 0x1ec3eb45378012) (w 0x2b4324458d812a 0xd411a86e48b43 0x169444780088bab 0x96445981f500f6)) (q (w 0x175411d875d04b6 0x15740f645fb806a 0x96c2ea41ed8a76 0x72e11d85fb0396) (w 0x8f40e580350d65 0x72e0e7891a806b 0x225a221c443096d 0x8f4346453b822a))) (q (q (w 0x95c0d788548abb 0x624495898d0aba 0x8ec01a8183147e 0x157611e82350d3a) (w 0x1aca2eac09110b9 0x32211ec23d0aba 0x15a207dc85d01f6 0x2434c455d844a)) (q (w 0x1cc22fdc765000a 0xafc23746458986 0x240f882568cc7 0x5943f3807b0b4a) (w 0x5d411d875d053a 0x122401a82350dca 0xae40154035847a 0x8d61ea888482cb)))) (q (q (q (w 0x8ee3b284c30ec1 0x2434c84c31385 0x33a11ec23b000a 0xae621180050012) (w 0x1d0a332c4c30ee9 0x1b4a346c661077e 0x286c36046a98986 0x1eae19984b48d6f)) (q (w 0x11ca3f3c33311ed 0xdd41f3488f92fa 0xac415784ea9227 0x16d619485b49237) (w 0x24ae28385e10ad1 0x177c1d2892f09f5 0x24be3d287890b2e 0x1ca2d1c5a312c1))) (q (q (w 0x251612d8403023e 0x1e2e0ee83750f15 0x18ea4b4c1990385 0x2736342897d890e) (w 0xfac4bec97d0c55 0x101c2aa49dd8c5a 0x277444282929437 0x18d41e683cf050a)) (q (w 0x101a149c5550c52 0xa4c4e649dd870a 0xd14454855e8527 0xa4c3f487db0efa) (w 0xa4e2aa86290c6a 0x157e03e80950c3d 0x18ac1f586850c5a 0x1f430f42938526)))))) (q (q (q (q (q (w 0x22a603d861e8d0b 0x1431a80090c3d 0x142d549cd8c6a 0x32a51fc7590012) (w 0xae42694a41800a 0x206a521c1f903ea 0x291638b8009000a 0x291e38c80ef0d7d)) (q (w 0xfa524c04b1035 0x171c0b14a4b806a 0x12c00645c78952 0x240028a45149b) (w 0x29460c48a08949f 0x294e30b804b0e3d 0x1a0252ac1330d99 0x3252bc009000a))) (q (q (w 0x17d252cc5a90162 0x10252dc0b1015a 0x2062020c0a70066 0x1d1c52b4819806a) (w 0x2976025860e94af 0x1d5400480050afd 0x29860c8890694bf 0x1db23fcc7f90a09)) (q (w 0x1dea531c6d301de 0x23c23bdc2a7055e 0x210438948f1806a 0xd2e1a584d094cb) (w 0x3c2268c197038d 0x10b440c40f18652 0x14142e9855b09b6 0x13aa216c0350f12)))) (q (q (q (w 0x136e1cb84e908b2 0x1392458c4c11161 0x1b92533c429084a 0x3bc3b3487390e6) (w 0x29ae0bd825894d3 0x9bc13682770af5 0x29be0c0825894db 0x9c22b3c567074d)) (q (w 0x89c11442718782 0x8a604887c0844f 0xf061e283c10af9 0x9c21bcc37911d1) (w 0x13244f34271878a 0x74c28e48e98986 0x19144ca41d383b6 0x1dc31649958e62))) (q (q (w 0x29ce01a878894e3 0x11ea53ac39709d1 0x172c282447b8a7a 0x172e18884068a7b) (w 0x29de20183d31419 0x23d41ca8a79880e 0x29f6244872e94f7 0xcd253fc0750c59)) (q (w 0x1e3a540c4bf0b0a 0x2a0e32883c9060a 0x119e27e8467074d 0x2a1628483bb125d) (w 0x2824543c22f1015 0x822544c2591166 0x2a1a104c27f079e 0x8042744a87845a))))) (q (q (q (q (w 0x8044c64a8b899e 0x2a3e09b8874951b 0x23c2548ca0d080d 0x4dc3c64a938322) (w 0x2a5e1de83a4952b 0x2a5254cc95f1311 0x10142aa4a958aaa 0x16ce01a85b29537)) (q (w 0x100c202838f1419 0x2a7e0cc88f0953b 0x1e22550c851012d 0x2a7c3984aa38fbe) (w 0x2a9e1008256954b 0x12143974aa99016 0x3bc0e24aab8e56 0x1cb2557c035155b))) (q (q (w 0x120c397482b9056 0x149410f882b1563 0x155401a850b0a0a 0x20ae36c8a7d0d4a) (w 0x151601a85450bb1 0x137c27e847710d9 0x174c2ef8193098e 0xd43c4895d0f1a)) (q (w 0x11fa559c21f0a16 0xadc24f806502b6 0x1f7c0adc87b056a 0xed41b58ab3090e) (w 0xc7c4908989080e 0x5ac0b8816d0c0e 0x1bbc077872f0a8a 0x4cc37886790e52)))) (q (q (q (w 0x103c50a45458e5a 0x1764414856c9567 0x2aaa414c21f006a 0x1ccc4008ab10a8a) (w 0x1b6441586a50d82 0xd410b454594fa 0x18b255ac21f1003 0x2ade0e781d709b6)) (q (w 0x101444382f300c1 0x1cbc303831f080e 0x1bc4394816b02e2 0x2ae455b88289573) (w 0x20ac2a28ab10e5a 0x1a9436086f10db2 0x3a40e0454594fa 0x3a4453482983b6))) (q (q (w 0x2ade095813101da 0x3a44258031114d 0x24c0b1872301da 0x88c12c865102d6) (w 0x86410b821b044a 0x165c33c87270dde 0x15342f587d30f4a 0x1c9428485550a0a)) (q (w 0x77453f484b806a 0x1f0604a81c50f82 0xd447881911509 0x115412b4a7f8a12) (w 0x1c8c53f821b0422 0x156c42581610f82 0x1a9436080350a0a 0x14242aa854514fa)))))))) (q (q (q (q (q (q (q (w 0x103222ac7330e4a 0x145c0e7853f085a 0x4ac10d822104ae 0x20a447985b30266) (w 0x1f4c421855b132a 0x19140cc85eb0a0a 0x1c9c39984550e62 0x1a9436080350cf2)) (q (w 0x14242aa854514fa 0x2a1c554442d8e4a 0x115654481890306 0x60445380450c0d) (w 0x58c40580ed01d2 0x95c0b58201040a 0x89411186511512 0x1bbc47982170436))) (q (q (w 0x17ac3e986790e4e 0x1f0601a85050a9a 0x1f040998ab10e59 0x1c9428485550d82) (w 0x29f43528545085a 0xd40998868885b 0x4420884368f83 0x76c0e988a70b5e)) (q (w 0x122c3958035038a 0x4c40958ab70e5a 0x156c2d882170266 0x14142f688f10fa6) (w 0x19e439386ef0bd6 0x1ccc28384a1006a 0x74e3608a7d0d4a 0x58c0b587e304b5)))) (q (q (q (w 0x151403481d283b7 0x15263e6854883a7 0x7042ad80690a09 0x3bc2a481630422) (w 0x1a9401a848b0e56 0x9640b586c11286 0xc423745498436 0x14fc0e1840f114e)) (q (w 0x3bc07680e90a2e 0x16e42a6855b02c6 0x4cc01a85eb0a0a 0x5ac2a4872d00d2) (w 0x88c110894304b2 0x1ccc28381d30436 0x1b0433c87270dde 0x29f435285450942))) (q (q (w 0x74e3e982168063 0x154a10bc0350ac1 0x4cc01a81db03a6 0x2ac43968133042e) (w 0x101a0e9caab01de 0x115439741db910e 0x74c10bc2250ca2 0x101c1ea888683a7)) (q (w 0x74c018440f880a 0x151453e86a50d82 0x664077880e8063 0x2a920e9c6c10e62) (w 0x219426e44558a0e 0x100c4c2836b072a 0x15a41d083b50e46 0x1e142e485df0956))))) (q (q (q (q (w 0x1cb42d985630f26 0x1cc40cc86f10e52 0xe3c43243a18a0e 0x1cbc1b588c709ba) (w 0x15a41da8403080a 0x158c3c987850bbe 0x1bc439481330426 0x12ae2838199006a)) (q (w 0x1cc425583a108a9 0xe8639986450d82 0x1f7c1b587bf0e5d 0x174c282809309ba) (w 0x3bc40c87f50ab6 0x231c3974455806a 0xdac201840707a6 0x20643fa85d309ba))) (q (q (w 0x89432886f10e52 0x141c322821b1286 0xd43d344ab8e62 0x152628387310332) (w 0x152442285230819 0x12ac074851d0b5e 0x8844a1865108aa 0xe8410d82250446)) (q (w 0x1c9c39985070c8a 0x1b0439881990cf2 0x103618f84068743 0x29f4352803103a5) (w 0xc41d082171556 0x29f43528545085a 0x74e09581628063 0x101210bc03511e5)))) (q (q (q (w 0x202410a43a1863e 0x11561038a74885b 0xc72255c0770061 0x4cc1094317862e) (w 0x148e0cf8906863b 0x14f22a2ca610f81 0x10522a4c72d0266 0x12b22b0ca0f0362)) (q (w 0xd429e46798816 0x1c9e0f48a708a7b 0x1e160d781b30399 0x1ee2393c7270495) (w 0x21323f1c1331572 0xd439347f5812a 0x170a287c50f0062 0x3d444b45c3857e))) (q (q (w 0x2a8c2b6850e8e4f 0x87c28580351196 0x2002287c7330db2 0x20a609988098a4a) (w 0x122424185490d49 0x1cbc10f850b006a 0x56c20345498db2 0x5ac20c831f080a)) (q (w 0x1a9439681330f72 0x1bc439484890906 0x143c2a4872f0db2 0x1f8c396415b9056) (w 0x106624484830d4a 0x23d4207888714ed 0xc5444384028a1f 0x20ac20c872e8a93)))))) (q (q (q (q (q (w 0x10120adc15b0db2 0x231c20744198a92 0x22c02f454987a6 0x1ee618d87bc8d4b) (w 0x2ac32880911099 0x1b6401884ab0c5a 0x5f4483415b82b6 0x1d0a255c1f9089e)) (q (w 0xc1439047e38776 0x20ae1fc83fb06e2 0x2116130826506bd 0x1862425c28b10bd) (w 0x20ae41583f906e2 0xf2433086a308f9 0x276c30a447d9056 0x21961458a449057))) (q (q (w 0xff41dd83050e21 0xc140fd486987f2 0x188a465c78f10ea 0x18920a2c84f028a) (w 0x17fa427c84f10f2 0x12c30b48799106 0x3940048a409107 0x2406481cc91e7)) (q (w 0xeec30440c9800a 0xf1c1e1857c9287 0xf1e025864e8787 0x13624cac2a106b9) (w 0x13aa4edc421083a 0xb6c4a5444f889e 0x322275c4f709f6 0x216c3b940c98d12)))) (q (q (q (w 0x10d6077843489ef 0x13a242dc28b086d 0x7642fd494b8376 0x142d44a41929e) (w 0x2cc3c04a618012 0x2400285a48f03 0x1e06288878094e3 0x1cdc33e86f30f2d)) (q (w 0x29f604885aa8f2f 0x7ba53fc3bb0e79 0x133c27341ef900e 0x15e61938578900f) (w 0x181a542c14b11e5 0x1a245404a839506 0x2a8e02586109513 0x2a963b985db0cc1))) (q (q (w 0x1c3a554c1330edd 0x3940644a839506 0x36c06f818e8193 0x18ec05c86e49557) (w 0x2ae615c8a889563 0x2aee00480050cfd 0x1da255ec75d14e1 0xdf43904abf8516)) (q (w 0x1ce455d4ac18c56 0x18641be85f49577 0xfe41fd8ac1060a 0x186c05b85f69587) (w 0x2b45304a5b94b6 0xf243304ac5939a 0x2b261e4864e958f 0x2b0a565c3c90cb9))))) (q (q (q (q (w 0x63455e4acd8776 0x61c5044acf8302 0x2a3e4128a8e95a3 0x193a3e4c1f50f91) (w 0x18ba569c62b015a 0x250c05b8ad58776 0x2b6641f89c295af 0x2b6e31d80ad0cb9)) (q (w 0x2b144e680ad0cad 0x2b763c28896958b 0x1916399864509f5 0x21a256fc7ad0d11) (w 0x2b0c566894313c6 0x95c116853690d3 0x7c4521453791b2 0x278e56c85fa9287))) (q (q (w 0x290e38f83050c2d 0x1dd2566c1330ff1 0x2af256cc777107e 0x19ea570c981045e) (w 0x197a33dc01b06ca 0xa7a571c6611256 0x6ec49d4ae58376 0x105444b4ae79556)) (q (w 0x14ec12d4ae99042 0x148c119453b9132 0x95c12d88d9030e 0x68e0d189068a47) (w 0x2af2575c7c10c25 0x2bb60ae8907033e 0x1dd43b786651371 0x2bbe0c080609373)))) (q (q (q (w 0x1e242ce847d1505 0x298632b8a609507 0x1cba565cacb10e9 0x172578cacb06e2) (w 0xfb45474af38066 0x6242a28a3e951f 0x95c12d821b045e 0x1c622a2c15d131a)) (q (w 0x2bde3088af58096 0x2bac465804b1591 0x64452d848700fe 0x2b7c0c1893b0436) (w 0x151442a819f09aa 0x232e242815d0906 0x232c243807f1505 0x120c242854514b6))) (q (q (w 0x215e06c88569197 0x67c42b80351195 0x120c242854510aa 0x6240d1454582ba) (w 0x1a8a42bc98d04b6 0x21d43c886a38792 0x6c424d84e69197 0x21640d181af04aa)) (q (w 0x126e0ae885710aa 0x232c56183c913c1 0x121c3c4859d14b6 0x57442b849b006a) (w 0x175224dc4850a8a 0xdcc397454594da 0x23e439648578c76 0xe6413985d490b3))))))) (q (q (q (q (q (q (w 0x1fc2738961099a 0x4841f681150a8a 0x57424d889904b6 0xfbc48f865c8733) (w 0x186c1b9865087df 0xfbc3c783c90a8b 0x2b2c1b584e90982 0xe6424d807f14b6)) (q (w 0xfb409b8aca87df 0x232e03f85d594b6 0xd41cc849b07de 0x5744c6853a8733) (w 0x9521f7c3990936 0x2ba442a8aab035e 0x14ec3c18aca8a77 0x168c57384e68a77))) (q (q (w 0x2b9c21f88968f07 0x1e0c565836b09d2 0xfbc01a8a5b02ba 0x2b2a3c1c3990936) (w 0xfb43c18a2914b6 0x14ec24d83ef006a 0xe641f78a5b006a 0xe661f6815d0936)) (q (w 0x3921f7c07b1441 0xfbc12d898d030e 0x2a3a24dc8d90122 0x215229dc03515b6) (w 0x67c3c281bb0886 0x95c12d81810466 0x1e0e1cc849b02ba 0x139a47cc49b0731)))) (q (q (q (w 0x1e140dd8855087e 0x96c0c08233035e 0xf244954855853e 0x166c2d48699006a) (w 0x21d40568ae2923f 0xfb441281370c76 0x1fc48f8095006a 0x95c12d821b031a)) (q (w 0x1e0c47c885500f6 0x247a1ccc15d0732 0x21d23c1c5a9044a 0x1dc1cc485595b6) (w 0x23e60e489d28733 0xe6448fc1f9019e 0x193a4b0c09100f6 0x2a3e329865b0b86))) (q (q (w 0x296c24380351505 0x7e40fb807f1507 0x232a561c39912c2 0x7dc4b08ac3006a) (w 0x247a465c39903f2 0x247a4b0c07b0122 0xaa48fc07b012a 0x17602e80610566)) (q (w 0x258448f81f70a75 0x1fc1cc81f9090a 0x120c2e888f88a77 0x14ee1cc853b03f2) (w 0x2aec2eec0350bb9 0x1740c08ac511f3 0x14ec2d280910066 0x1ec48f807f026e))))) (q (q (q (q (w 0x7dc0f883ed1196 0x14ee1cc81f503f2 0x166c34c8035107d 0x247e11788169197) (w 0x1e32465c0911195 0x17ec11e803506fa 0x7c40e7891f139a 0x7e429d81f503ee)) (q (w 0x7dc0fc8a830732 0x1ec46549618732 0x4dc4b080350baa 0x7dc0e783ed00fe) (w 0x175629d839903f2 0x232a4b0c15700b9 0x278a465c07b1452 0x1e0c019805d0302))) (q (q (w 0x232c01a807b026e 0xfb40f881f50baa 0x73c0fb81f90a76 0x1c821ccc07f0732) (w 0x28ca29dc6190096 0x49c0b242e585ca 0x59603c8684824f 0x2b3a2eac0771151)) (q (w 0xd410a4685830e 0x86601a8218842b 0x23ea109c0350425 0x2c4264783806a) (w 0x232e1f489e89153 0x15ca1f0c3e1152d 0x80c4a2457384e6 0xde61f2837891f7)))) (q (q (q (w 0x262a1f2c4570955 0x107c2df44ab84fa 0x23a606388e88b7f 0x11ea2b3c0350acd) (w 0x31455b447b883e 0x229e06288a6928b 0x4622d1c1f90b45 0x36409d4119806a)) (q (w 0x105641084148277 0x21d22b0c8210ac1 0xf8c23e498b8a12 0x11f620984b487c7) (w 0x25a22b9c27d0ae5 0x14341bc4969806a 0x23461f488d086f3 0x12aa18ec0350639))) (q (q (w 0x108447442af855e 0x23a61f589768957 0x25de3bb89b90ed1 0x1ddc39786651119) (w 0x2b430f49b98c76 0x12c38d49e38b52 0x61c51149e98c26 0x28a629285da9447)) (q (w 0x12d24b3c9670c5d 0x2443404a3384da 0xca42db86551507 0x130c03d899b0e6a) (w 0xe643a887250e9e 0x101c490839a952f 0x2b0e01a892a956f 0xe6c13b809101a5)))))) (q (q (q (q (q (w 0x17c2562c40311b6 0x2b122f8c913006a 0x2aac119807b0142 0x95c12d889902a2) (w 0x244e0ae8a9700ee 0x179649585e5107d 0x73c4dc8a730ba5 0x186a489c0771226)) (q (w 0x226a4b3c37512ce 0x1d0c3468329006a 0x259e26189668d1b 0x194401a83bf1255) (w 0x1ccc3918a871373 0x40c3c281a2950f 0x95c511807b02ba 0x2aa429e41039226))) (q (q (w 0x95c081821b0916 0x2b1604a85a48207 0x202c01a83750f19 0x8f64e6823d0bf6) (w 0x258411e4acb94de 0x7c4565825100f6 0x1dc5118103039e 0x60c11e41039226)) (q (w 0x95c12c81cf03e2 0x244e08180770f92 0x17ec55d85f11015 0x54403b87c9139a) (w 0xcb449a45f184b6 0xa8c16f867d0e22 0x21141ad835d005a 0x13644ed84f907ce)))) (q (q (q (w 0x174c2ef87fd01ae 0x1e242f68277067a 0xed420180350736 0x281c4b384c31586) (w 0x1c8a016c68d0436 0xc3c01687331372 0x17c44c68a07156e 0x244c03d821b00ee)) (q (w 0x294a016ca970206 0x26345038ab7061e 0x96c0a8802d1386 0x2a5c08180770f92) (w 0xd43c6402d9226 0x247c34684c312ce 0xb7e10d8a87047a 0x4cc15d888f0ee1))) (q (q (w 0x197c1df853d0cde 0x1d0448f814d02b2 0x73c0f882df1386 0x86c08180770f92) (w 0x63401642df9226 0xb608182df04b6 0x9cc16fc09501ad 0x9dc16f4273956e)) (q (w 0x1c2a19ec4030736 0xf34463870d1256 0xc6401a833d076a 0x24c11980e304e6) (w 0x96c03d821b02a2 0x2ada139c07704ae 0x17c6203849f056a 0xc3c01a85e50a75))))) (q (q (q (q (w 0x17c41878a530be2 0x86c0ac85f1063e 0x7c411e818304b2 0x1dc0168273039e) (w 0xb654b81030f92 0x40e0e781f50479 0x2622139c395080d 0x168a1c7c403071e)) (q (w 0x14da2d1c0db0242 0x17961198897000a 0x6ec273843f0f09 0x5442f281af120e) (w 0x96c2d1829f1042 0xb6016815d03f2 0x6bc0dd83e509cd 0x2c2d243e583f2))) (q (q (w 0xf9c145873a887f 0x1c21f45e586ba 0x1c8e0f88abc887f 0x15dc21782a30521) (w 0x12408680d106ba 0x1fe42de84c90096 0x18545548375111a 0x1cbc347875b0c76)) (q (w 0x17b42e987fd0eee 0x12344de42918f12 0x4fc0c080350522 0x73c0fb816b0e46) (w 0xa4646a825904ae 0x724217c9390975 0x1e342f684c10ffa 0xae44058375006a)))) (q (q (q (w 0x7dc0c189cd0bf6 0x95c12c81cf03e2 0x72601688d50522 0x1dba148c7c10e95) (w 0x45448481910f82 0x1e122bbc1c90436 0x28fc0cf81bb0886 0x141457687eb0266)) (q (w 0x15dc0b5821b006a 0xb40e4815104a2 0x242410d8a928aef 0x148a391c1c9022a) (w 0x122c39188990936 0xb40ae82510aee 0x2aa4400449b8392 0xd42f587d30436))) (q (q (w 0xf2c48545238392 0xd41ba858a8aef 0x1cbc31d87690e3a 0x148c245848d0eee) (w 0x126e24d825b03ee 0x17444a883db0805 0x1e1422189068a47 0x4cc51f819f0376)) (q (w 0xb40ae85050fd6 0x5440b580350436 0x1f2424181c904b6 0x130421744438936) (w 0x28941488a950322 0x17b43fe87510e4a 0x6444a14291806a 0x10be0f88a3f0f82)))))))))) (q (q (w 0x17c42918a6d118d 0x86c21780e102b2 0x126c3e4802d0906 0x724221825103ee) (w 0x86c1cc85d10522 0xb424d84830392 0x121422181f7039e 0xdd431b402d8936)) (q (w 0x157431e41598e56 0x2bc43a641c98c36 0x7c411e4291806a 0x8f60ba8179039e) (w 0x1ddc1488a5b0e99 0x2b62148c07702f6 0x73c0fb8137006a 0x148c29104b6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(10,109962371203209),(11,936858134101762188),(14,381132868086438622484051445136945460682762),(15,16617053857904990317674203731435069449),(16,15033958529),(19,7822338328240803946633),(22,74961296891865898507026479),(24,14362787926),(26,63),(31,95663820357678),(32,66498447197157976588845200),(42,20106500480577390786219340765128237073),(46,6494010602255776055430),(52,1581151),(57,8154433764214355206280),(77,25942769225122153660684405521167855167062856171549),(78,136902151168176),(81,1035945575462789254),(95,9262120995),(100,8412544060560386654376),(101,106664104640646),(102,12953501875),(103,15234842758),(104,14905419600110310195234),(105,106663970422918),(106,106664238858374),(107,106664775729286),(114,107214464712872),(117,2089335797133173826439968242941962),(120,13651113095329869389879),(125,873799495061987466),(128,8560329705973257543854),(129,337600321473357005417016054496788537671774),(130,819751900950118568),(132,104580053358488043983175771),(139,101716571013289),(140,940939013525417476617075908637),(141,1080992019110232231),(145,936854837177688209),(147,128103306305670),(155,1117015867252736089),(156,95669055742090),(157,128655277023401),(158,128654538793098),(162,1116992773347090489),(172,8486466127797655748697),(173,14362869846),(178,14429536280),(194,1085495067303846033),(206,11289920813158069854226),(208,12215287987),(209,73148498417721920294600872),(213,118209714241560),(228,114856881790166559894503448),(229,12952510521),(233,11142112670088899698726),(237,9187505493131415617730),(245,84629271881429189285584913),(246,2028399433919380983149711151349784),(247,2434136759790973803798492227059736),(253,7896134288640320413774),(260,8929237562002467578061),(265,172627352502314),(266,21072674866),(267,70375052820522),(268,21072592938),(275,15089887047995372142626),(276,117658281361494),(282,68917073748281861346967709),(283,3579091724402445123609),(285,136355684065397),(286,337600321473357005417016040987638923001950),(294,1441187618040840209),(295,1540284404713799705),(302,1121530462131069129),(303,9262121027),(305,2028466290842674116885172300431366),(312,14942313113000029519938),(313,8412728721890614984857),(328,337600322000776416159476319696444942450782),(329,121506236194840),(331,1040450275608510671),(332,963883583378350214),(333,69521204589670402503540930),(334,8412584596255769239727),(335,136902151209143),(341,70428415467721786926940354),(342,2028466291749516060052333485178886),(343,136905439715529),(348,124806650757288),(355,12885680192),(361,70730278001252019864174786),(362,1053962173263995018),(366,819750794995089425),(367,120409543843974),(368,75264635363083714307678375),(370,15705284811),(371,297140974714950986839901093940),(375,1013422628717961364),(388,8412670175645416308881),(395,8892357580805304238225),(398,1414189110893363247),(410,119861130461395),(411,8929215044004330766538),(412,16242155731),(413,133055538446547),(414,5030594721222293402851795885293702),(416,3579078221850571309088),(421,136355885293753),(426,4464630032027500347447),(432,8006855317922267128010),(444,12987052816778052313120),(448,136902151209113),(452,11678351531),(455,8892357587952868016281),(456,1121530461929537689),(458,8412728726838417309849),(460,7121267441558950232111),(462,9150593986187910349000),(463,1026942225639629000),(464,132506252443793),(480,15052993577442286829634),(481,123314123386407213708361757),(483,927827288299634705),(492,123160135155868),(493,133605831188693),(496,1558298803491717149),(497,7140022261010309280738903891566624),(498,75264524470952838343073969),(499,1540294300586934359),(503,106664977424522),(518,132506252411025),(519,9187505493131415535773),(520,194621209395299),(522,75264561576132708304060583),(523,16242229475),(524,9187505493132220842129),(534,279256166004351026),(538,108202698242195238399959087),(542,981897980679020598),(543,1966275),(544,1026944424864284875),(550,259998239548003133278107533346),(551,1121528813870317752),(554,1121530462734917785),(556,1103510016911671490),(557,1080992019110232232),(558,74962293209714411527602344),(559,1117024664621293736),(561,12685066419),(562,1085495067505197165),(563,7708172342584394498539041732395051),(566,1914089222441615402),(570,136355885252801),(573,32947139636544433371283490),(574,1099011915513651410),(575,130307833176236),(576,131957301805228),(593,1630361895557480459),(595,38689906390261073732845630),(597,4464639043075850993704),(601,1094498417932353582),(613,13724918087124272185396),(616,1396149973036613651),(617,1117026313418735794),(621,1121520015294005401),(629,63140926235446900714936304153760694338),(632,1121523865061171369),(635,1117021362126258219),(642,237503102304318),(647,9187505493130475708561),(649,14351864145614343323654),(650,4464630032027500339225),(651,14315123789751604543522),(652,14942159955973048975366),(653,15089733908562725388294),(654,15089887040847405711394),(655,3449143),(656,1616826354845016102),(658,3547451),(659,783705505234690097),(662,3318037),(664,3449113),(665,3514649),(666,3514653),(667,68915892990001016466546822),(669,1117005966950203439),(670,70375052902442),(671,3187043),(672,3285347),(673,8486484121853924925523),(674,7895909108658951888924),(676,75264524628598619060584605),(677,3481903),(678,3547439),(679,3186995),(680,8892357587952868188354),(682,1835103),(685,3547447),(686,1711434386572541981),(687,120410952892440),(688,75264561576132708304052391),(691,3468402267055859400746),(692,1711434386572542012),(693,9262121061),(697,132506252288153),(698,128657491853515),(699,1711438234393354269),(700,156546505898354161178027518096747805097990),(701,1117026313418997970),(702,15052993570294320398402),(703,126453099315302),(704,1103483076057931942),(705,1508769654561849426),(706,133605831123122),(707,3514703),(710,120409409642560),(711,3514711),(713,3383643),(714,3416411),(715,3514715),(717,133050169081970),(719,316947712484917913868309069856),(720,7084252339176946802713),(721,9187568525932334817449),(722,16107257990),(724,85771169087516),(725,128652122570858),(728,3449191),(729,172631043571767),(730,2332742055024220950795652145274959),(731,4722888952109574275101),(732,3416427),(733,3481963),(734,38690090808160015501213752),(735,32947139672586426409041964),(736,15369060486),(737,13355929156955451023407),(738,1860050425496617010),(739,2353044269853599608671035514503206),(740,3449203),(741,123709555335313),(743,299616249371295672151908483104),(744,15705358563),(746,12282052632),(747,1859759),(748,175926222979120),(749,172630506594333),(750,53332421574688),(752,209465555796030),(753,73451098852548546215190672),(754,846820508149126330986011484239),(755,38689094508322055652769824),(756,35062243262501873290510368),(757,228707009282110),(758,230906032537662),(759,233105055793214),(761,1013428677374484683),(764,100949254004974105169363023),(765,1116991675178483832),(783,83572145831960),(801,38689574245281106435366974),(802,940909392186893088302765359164),(817,13355924648408021327914),(818,133057014079605),(820,100064820248630),(822,75264635363109006095352008),(823,4722789871818260430895),(824,14020394791911002374236),(825,1515699),(827,131956026818655),(828,13651108587333000773682),(829,14564311239),(831,119856029548634),(832,123154564431968),(833,1121530462130938035),(834,106114953126033),(836,1026919683100868776),(838,614084151698678291368086585431),(840,15101198429),(842,119861331804371),(844,136348703965304),(848,8892199938323725557814),(849,7600761199081552584785),(850,977395478617530508),(851,113813011087441),(852,1116992770998689846),(853,75264044999737504878420162),(855,1950092727270432806),(856,1121523863249158325),(859,9150548930945954291766),(893,38689574254288856049901630),(894,176480206962750),(915,8929052894624254124201),(957,1094495120404390089),(958,1026942225639678146),(959,136905573990457),(960,3579091724402914885661),(961,21072592925),(962,103916131229862),(963,299616551602750575809202159648),(964,227057741840446),(965,316949223900415307494430392345),(966,38690090862203211029659704),(967,38689205319407381120532512),(968,38689205319405182097276960),(969,3383611),(970,16309330098),(971,539769061058762446553242501160),(972,3481959),(973,316947410622438425180156444710),(974,616567287988934789903635005634),(975,1026940026280878283),(976,91277699689437103546294314),(977,1080983767806124125),(978,235304079048766),(979,4722789855323237048370),(980,131951864848445),(981,1099011914909573335),(982,15369437304),(983,106664641511558),(984,282280554095039643588122443794),(985,1013427025824710702),(986,9187577560622870315190),(987,128654740119690),(988,123708548259985),(989,9187491964736656015496),(990,123709018415257),(991,132506252411087),(992,4722848419710847303727),(993,8412728729037172129949),(994,3514721),(995,1121520015226888345),(996,132504104657065),(997,132506252411081),(998,1896049531741986854),(999,8486484158686758821927),(1000,2892123),(1001,3416379),(1002,1089990971021205705),(1003,105562378387520),(1004,106115221586076),(1005,68917073748282960456048834),(1006,15906381997),(1007,119861130412127),(1008,30239925518365),(1009,1117012562409168989),(1010,1878064824006098994),(1011,1094495120471548039),(1012,8412728724089973891266),(1014,7822338331541016494214),(1015,38690090763106424826773529),(1016,28714386540302495591374865),(1017,14765744323),(1018,14698340438),(1019,123709823754385),(1020,38689094494803559316799526),(1021,1544768760807088178),(1022,3449175),(1023,106115489980589),(1024,21072674858),(1025,9150593984536427307062),(1026,3416445),(1027,1121529913448792245),(1028,29058629674),(1029,963869287847886934),(1030,14315123807345938333762),(1031,32989040230438),(1032,16644571265),(1033,16644833409),(1034,936852638154465425),(1035,132504104698029),(1036,1396179110161997862),(1037,113258959781966),(1038,8634085096041432768608),(1039,16309330130),(1040,16711983288),(1041,136355885252797),(1042,123159933321309),(1043,131957301846209),(1044,238051448553519),(1045,1080977169931051089),(1046,8486331036855090684078),(1047,1116994424628682904),(1048,3039547),(1049,7158205996492928401542),(1050,103916265373852),(1051,15101264077),(1052,1121515066820534441),(1053,130307833036972),(1054,29922832695026112912244742),(1055,4464630031477811691576),(1056,1008885487811289135),(1057,3416435),(1059,1666398390298755127),(1060,770167767445209120),(1061,108202661326189092844003375),(1062,12282052694),(1063,1116998270905163831),(1064,117659959230603),(1065,427877702486540320),(1066,4868164588112561889132734195630142),(1067,1080981568514433113),(1068,8634085150470546735193),(1069,13208332681419566997542),(1070,873799495061913738),(1071,13208332681418425950255),(1072,113262583201853),(1073,54102935601895625202073625),(1074,62266321312731439733334087),(1075,869287646546985096),(1076,58491062391922126438627389958469173280),(1077,8486511180284925698087),(1078,2454431560583041301546289728946210),(1079,68917073748282960925810882),(1080,8412728727938734350530),(1081,1080969473349263407),(1082,38689205319407381657403424),(1083,120409409241152),(1084,927847086018789423),(1085,68917073748282960992862402),(1086,105563585773629),(1087,1121529364297220297),(1088,66499000730108219992170698),(1089,1089950282311917615),(1090,8412728726839155589314),(1091,9187505493132019597506),(1092,1558304301452582991),(1093,8412728729038447247554),(1094,113643749955257344492765209),(1095,1090000867967975594),(1096,9187573055923462873301),(1097,8634112159971199967296),(1098,118210386018368),(1100,8855306451275415355536),(1101,4722789871818260496446),(1102,68009752131213737992528012),(1103,1695939),(1104,12953518129),(1105,13892665478),(1106,15101239507),(1107,247607957162471252242194317318),(1108,13087727702),(1109,963883579619401744),(1110,125908712800351),(1111,131956026753119),(1112,136901546647641),(1113,12953493680),(1114,1080970025589129360),(1115,981897977726550111),(1116,62871522074278510919254150),(1117,62871522186868501603516555),(1118,1117012568180719711),(1119,106114483200145),(1120,1117016417008984216),(1121,9150454358654328406168),(1122,9150454355355659108504),(1123,8892357587952331268290),(1124,1121529363693240532),(1125,12322906976431257542726),(1126,436899197137535038),(1127,125908444364895),(1128,1558304301117038671),(1129,963883579217068127),(1131,9003105606939157643476),(1132,12953518253),(1133,15101296841),(1134,96718788228421268019609629),(1135,117661570195551),(1136,963883581632667694),(1137,131955758317663),(1138,11806208975238510936093),(1139,7121262966551994310710),(1140,1540287703315832911),(1141,1035925232752582790),(1142,38689205319405180889071645),(1143,833262698355630220),(1144,70375052902450),(1145,1026919682631098536),(1146,123708816728209),(1147,118761685926023),(1148,65893098771575326854807584),(1149,1013428676367556761),(1150,12952477745),(1151,128106058088617),(1152,1950092727203282982),(1153,1121523865061089449),(1154,616567892894588977933727752392),(1155,8486331036855090659496),(1157,1711438234393477149),(1158,1121529913046130869),(1159,75264561580636860640370904),(1160,1121523865061335251),(1162,1058469622188753101),(1163,1896078671618916402),(1164,1711502557165879356),(1165,136903225057464),(1166,100066095317046),(1167,132504104575133),(1168,15101239504),(1169,51681408974880),(1170,123709488259280),(1171,299616551602750575809201963033),(1172,8412728726289198416066),(1173,4464630031478080127036),(1174,1121530462130938039),(1175,601692661014457536417509130300),(1176,134156726722611),(1177,16617195862012035674647215093927985158),(1179,11806461178467313950752),(1181,1121502422705299632),(1182,990912328639324365),(1183,1860038329325281362),(1184,57493776306761535722335113252229054555),(1186,30225580708309479234822183),(1187,136902151110809),(1188,117269494144196338226946082),(1189,1121515067156136117),(1190,122105197422654854925770786),(1191,819754099772031030),(1193,36574286084320138648354841),(1194,9187568547375831818456),(1195,136903694680181),(1196,114857140314786373384503353),(1197,8634067138824709456076),(1198,51681408991274),(1199,136904298954965),(1200,57128239009920278980599942),(1201,126458401571015),(1202,106115490046105),(1204,170432020283447),(1205,11806492703664705568800),(1206,7785102511540955471934),(1207,123709823770769),(1208,132504104698001),(1209,106114684625049),(1210,1540279456911450119),(1211,111834788989416825522274354),(1212,132504104665233),(1213,106114214731921),(1214,10201186328),(1215,124524082079557739037982752),(1216,106115020071065),(1217,1040450275608510665),(1218,8929282601297611768013),(1219,8412728728487684751513),(1220,8892357587952868163778),(1221,3579091739248066805792),(1222,106115221594269),(1223,7121294492848293650486),(1224,869296444452053046),(1225,172627016982570),(1226,12617996333166656888905),(1227,3505174138220519333913),(1228,123159731847264),(1229,123160000249952),(1230,133605831098550),(1231,14020102020550418202669),(1232,96218677297201),(1233,1094498968963571890),(1234,1094498968963571894),(1235,8412728726288862822557),(1236,119861196963930),(1237,119861130420319),(1238,14631485535),(1239,8043465016613079097377),(1240,1089990964712218714),(1241,9187505490382569357407),(1242,4243179014655616196633),(1243,1035947225669755014),(1245,131951059656751),(1246,131955220938799),(1247,103369872980075242456801334),(1248,118210520572042),(1249,1089970077414260850),(1250,8412584591307564245127),(1251,68915929924028158407221423),(1252,8633927503594411835530),(1253,941344690761965702),(1254,810742502202212376),(1255,213862662881379),(1256,864790096045736000),(1257,1117026313418776754),(1258,68917073743778261719703746),(1259,8486466149785069477952),(1260,121510666354899),(1261,1693423836756484184),(1262,136904298914000),(1263,1099011912761753775),(1264,9150287705671201398812),(1265,5756068774016036118561),(1266,121510666248348),(1267,282281160255261575416230772770),(1268,1053955572166901807),(1269,6826115059173484216454),(1270,9187505475537685807239),(1271,819734302320672815),(1272,119857237205085),(1273,981897978128842799),(1274,1089984367642452046),(1275,1089950282781990928),(1276,1974499),(1277,8302030248548211785884),(1278,1013429777423040668),(1279,8486321992267675230262),(1280,2028466291749516073564784185065478),(1281,7195099482442733838508),(1282,15101198425),(1283,123709689503900),(1284,136902151110825),(1285,14832812243),(1286,8412728724089973784721),(1287,9187577558973266985127),(1288,72846193360509896266252482),(1289,1117024664621359272),(1290,1630362445917470767),(1291,75264229494205887253414082),(1292,1121502422369714342),(1293,14497218655),(1294,8412728725739174199490),(1295,995415928669397190),(1296,873799495061684358),(1297,106115154387089),(1298,1008923974476701785),(1299,4624946526731039330177480918401192),(1300,238051448447005),(1301,10268786742),(1302,106115154436265),(1303,68917073748282960992985282),(1304,8154438261760695328822),(1305,134156727894211),(1306,14630510679),(1307,14631510227),(1308,35062243262501873021878301),(1309,14631010439),(1310,616567892451844588970341572791),(1311,1053941280395296874),(1312,74960116241692341310070841),(1313,8929151952371149709393),(1314,927840490828922958),(1315,8486430115490425069607),(1316,927817398533611537),(1317,11677712430),(1318,648594221636902959),(1319,68916372587334733495664687),(1320,136905372475561),(1321,1089984369185931311),(1322,1053942371987087403),(1323,1008905284121591904),(1324,5756032745219017154593),(1325,702645114417979425),(1326,125903745703983),(1327,1035926881885814886),(1328,810742502202245148),(1329,9150620988537844391975),(1330,1008919575893114927),(1331,16711983320),(1332,8634112112688173015079),(1333,106115489980561),(1334,16644989123),(1335,106115489964177),(1336,1080989266975490216),(1337,27717009502),(1338,1121530462734844057),(1339,68917073725759463754014865),(1340,8412728726287990104209),(1341,8412728714190879137937),(1342,128653397639274),(1343,1053962166686457949),(1344,1094498968896454834),(1345,123155839500384),(1346,1026919682966642856),(1348,601707776203323071159241900200),(1349,1121529912375124149),(1350,136902151151773),(1351,896339318646771018263444185116),(1352,8412728726289198366865),(1353,98414881390652),(1356,9187564041576979857602),(1357,14765654111),(1358,8412728728487013326993),(1359,576523980530745399),(1360,981902378726031512),(1361,1035907085978165295),(1362,11585672299650516713519),(1363,136902151209141),(1364,131957099192363),(1365,1080963428250927248),(1366,11437445230550160171055),(1367,1396172513092231215),(1368,1080969473886527521),(1369,109420847483397865003073583),(1370,21072715818),(1371,9150598488137800417432),(1372,73450656238788712510881960),(1373,981883686357368922),(1374,131953476337832),(1375,1080990360245231687),(1376,9150512885652569923662),(1378,16107921542),(1379,1116978477548707933),(1380,927827291655610446),(1382,38689574254272360489541670),(1384,136902151053457),(1385,7600761203479598972961),(1386,981868288160800792),(1387,8043465042452072341537),(1388,74962330121154277776277560),(1389,1080949682677227553),(1390,1089975026022015142),(1391,6789212565475876470904),(1392,8855306454023791681689),(1394,1121531010343166133),(1396,75264561576132708304085172),(1399,936854836976165004),(1401,96766755168392),(1402,1035941170838364177),(1403,1035941173657387055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400813,get4 s2400813 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400813 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c217c22d1579 0x5d40bc8291047a 0x110c57089648887 0x40a221c29102f2) (w 0x96c117810383ee 0xa4422188b304b2 0xcf2148c02d0d66 0x4641da873f11b6)) (q (w 0x16543ba865d0ad2 0x1e242f585df0fa6 0x86c01a81750466 0x292c11e825700f6) (w 0x1a6219ec291005a 0x1a34221c07b012a 0x10bc19e87790e66 0x5d40bc823d04ae))) (q (q (w 0x23a11ec02d1496 0x8f219ec4071396 0xdd40e4423d80ee 0x100c1da85e10c8a) (w 0x86c01a8ad906d6 0xa44081822f0eee 0x7dc0e782591166 0x292a081c23d04b6)) (q (w 0xb408181c98912 0x10fc2f182328207 0x96c12b817b02ea 0x40e081802d1496) (w 0x4fc43684770aed 0x29c426f84c9098e 0x73c0f881f5111a 0x177c2e9865d0206)))) (q (q (q (w 0x1c1434780350f12 0x123c3b787690eba 0x18ec1ba802d1496 0x10ba081c72f0eee) (w 0x96c12b817902ea 0xa4611787fe847b 0x8f40f881f514e2 0xb4525875d0206)) (q (w 0x95c071829c8207 0x5d455e81f704b6 0x40c0fb825b02f2 0x40e0168a4b0926) (w 0x1fc081802d0391 0x85449883a4805b 0x101a081c7930b26 0x7de1c18a070ef6))) (q (q (w 0xccc48a88850535 0xa7606d8726847b 0x956117817504a9 0xa12217c3330765) (w 0x7c44c644779306 0x148e1df855c8937 0x295a14ec1f50539 0x157640585fb06e2)) (q (w 0x20922bbc7d111a1 0x27c442a458b8122 0x2541f681370122 0x1dc03f80350b4a) (w 0x17c6048865c8bc3 0x9c4113894d0bcd 0x2002113c8750782 0x2b431241438286))))) (q (q (q (q (w 0x1916048864900ee 0x1a3604880770c35 0x1c8e05c80770c3d 0x24405980b90c35) (w 0x12ea322c0770c8a 0x24434c434b8696 0x1c9e145871e8e4b 0x1daa33cc3290cf1)) (q (w 0x1c9e1f3835d0e4e 0x1cae06180c5042d 0x33c06b87af09a5 0x5bc4ca82268fa3) (w 0xdc43c88923126e 0x1e942c787890ada 0x1cdc3798227806a 0x1b6c0ad81c90cfa))) (q (q (w 0x1bce4eb86d68cfb 0x1fd239bc3c90c91 0xdc42ee47eb86a6 0x1784016867d02b6) (w 0x97c113467d80fe 0x25439587d70ad6 0x292c0ad802d0cfa 0x122433e87eb005a)) (q (w 0x1c8c3eb42278bc2 0x89e01682270c8a 0x97e36b840b0cc5 0x15522bcc32d0af1) (w 0x64418e464590e2 0x1c8e16288868cfb 0x1cae307804b0e2d 0x26c23f5c3e90c11)))) (q (q (q (w 0x17023fac9f507d2 0x87c2f445c1812a 0xdfc51b857a8fff 0xe145334845870a) (w 0x140c0f487fe90e3 0x9b413483688fff 0x223604a88d284d3 0x225e39983eb0e41)) (q (w 0x83a446c07b1119 0x35c0698a2100ee 0x235603d8ac4841f 0x26b2484c2af0641) (w 0x244e243807f11aa 0x2236489888d0fbd 0x2232489c22b0f0d 0x9ac391488d80fe))) (q (q (w 0x1fae3f586048e47 0x24c632783e90ca5 0x155249ac50312a5 0xc8c2e249398806) (w 0x221426e89150ba6 0x17162aa84ff06d6 0x16ca169c93d05a5 0x73c4b448319062)) (q (w 0x9ac1628884927b 0x1d9438682849287 0x324a8c3850706 0x1fd448949539492) (w 0x2c45b49138a06 0x2bc2fa48b7800e 0x244e055891292cb 0x259e4468a310d7d)))))) (q (q (q (q (q (w 0x1e1e11580ab0f0d 0x260e281823b0cae 0x1c2c2d484c30f0d 0x260c43d80070016) (w 0x15541e8836b0a06 0x29b440f887a8f0f 0x1a416349958666 0x7744ca87871363)) (q (w 0xf3c4a883870526 0x21123c3c55506fe 0x24c448988af13f2 0x1a4163888507aa) (w 0x7741b588ad116e 0xe1c1498787117a 0x286c54d89670aaa 0x9fc198895a9227))) (q (q (w 0x2656445840492cf 0x15544dcc8cf11be 0x193a489c9130fbe 0x2d42fb49cb8126) (w 0xd842bd49d78156 0x248417284910ba2 0x10144898555080e 0x1ea42f443618aaa)) (q (w 0x1552332c5030cca 0x275c332489d913a 0xed41ee82f3113a 0x26c444681450526) (w 0xe1c243839f0f86 0x15542038921080a 0xd861b08913113e 0x244c1b084870eed)))) (q (q (q (w 0xe7e243875c86c3 0x19921b0c91306c2 0x2bc32e873f077e 0x186a332c65d0c2a) (w 0x2d431d489d92ca 0x12341b049658c2a 0x21ec44043619226 0x244c44f85551286)) (q (w 0x1012440ca1b06c2 0x286c44086c90f0e 0xd861b0888d0aaa 0x1e1e1b089ab1225) (w 0x1e1c2aa8a6d1329 0x2adc21f83949103 0x155424388810412 0x1e1c50d83611226))) (q (q (w 0xe6c03a85c08413 0x286c3c382090506 0xcc44ce420986c2 0xfa43a04283911a) (w 0xe0c20343618e3e 0x155410487df07d3 0x8241f48554887f 0xfa621f84870cee)) (q (w 0x10fe32883eb0c9d 0x17c03181530085 0x1cc41f5871e8087 0x27e41d6857a82a7) (w 0x8ac2e7815311c6 0xa4c44b843f0156 0x236c1b5838307a2 0x1ef41638145080e))))) (q (q (q (q (w 0x22342aa850300d2 0x15ee1f4820904f6 0x15ec1f483af05f9 0x155420382a911b6) (w 0x13042f442098412 0x21c035801e8553 0xfac35f401f810a 0x18b2035c88d0d82)) (q (w 0x2082043c62b07d6 0x82e07180dd0416 0xebe36685db0c8d 0x26b21f4c9b500d5) (w 0x8242aa8407070a 0xe4c1c289b88af7 0x17062aa8209080e 0x223444580690415))) (q (q (w 0x101c1cb8393080a 0x227c2bd82090aaa 0x28e2104c57b0b82 0x1214457457b8a06) (w 0x1f7c14283450536 0x15541ff88b7115a 0x22ba2e0c20905d6 0x8242aa85c10632)) (q (w 0x1f7c2a885548b83 0x173e45788b7115a 0xe1c20145c18b82 0xe1420146778aaa) (w 0x1ecc3f886ce8d83 0xd3c25d8191092a 0x223427f87e9068a 0x8242aa889f061e)))) (q (q (q (w 0xc3c3ae84910ba2 0x218a3c3c2090aaa 0x275c2fb84bb0456 0x1fa43e18345069e) (w 0xc4444685fd0c1e 0x227c10485550616 0x1e1e24885d10f0e 0x12ee1a2834f0975)) (q (w 0x12ec1ee80910fd9 0x17443c382c7019a 0xc2c183888d0922 0x8242aa807d113e) (w 0x19943bb47878b82 0x15542e08311061e 0x20c44681450412 0x1e1c3ae87c31362))) (q (q (w 0x155444f830b061e 0xa4a332c5c10412 0x24e2332c66500f2 0x15541048307110a) (w 0x1d742e08665113e 0x8242aa85c1061e 0x199651a888d0062 0xd141a782971209)) (q (w 0x1fa4201838514ce 0xc3c185889f14ce 0x19941c285c10412 0xb4a14bc9ad0aaa) (w 0x1dec1998a6d1116 0xb4e14b82090aaa 0x155418c888b0aa1 0x2bc2bd46658412))))))) (q (q (q (q (q (q (w 0x1ece03e85a48f0f 0x199633287ed812a 0x343f8c0b51269 0xdac0b284c3063e) (w 0x9a4386870b0e0e 0xb4c33280070016 0xb4e14b82090aaa 0xed41e887870cad)) (q (w 0x1fc431a46658aaa 0x1994201867706d6 0x1eac18f823b0c1e 0x3843b2875d1482) (w 0x38c21180dd0852 0x824446855505a6 0x16aa169c9b1052e 0x1f434c460f812a))) (q (q (w 0x96441788348ccb 0x2214322467784b6 0x8242aa8307113e 0xc3c3ae82d3052e) (w 0xb4e104855505a6 0x824445877b055d 0x15541c2826914ce 0xb4c1c284030c8b)) (q (w 0x238a169c2970aaa 0xf3446f88cf118e 0x82414b855505a6 0x1d7438382848f0f) (w 0x1e1c187830b0fe3 0xbac2aa8297079a 0xd5401847878412 0x100c1ca808703ba)))) (q (q (q (w 0xc4c44b806b111a 0x1554463896702a6 0x1e1c10488cf11be 0xb4c47182d3052e) (w 0x4cc24a84b2905f 0x218e10485550616 0x16ec23784090505 0x89443188010aca)) (q (w 0xecc15d80930cba 0xc2c3f8876f0662 0xc3c14b8787060e 0xa0e1048555105e) (w 0xc3c36781d91361 0xd5444682090aaa 0xb4c39782830eea 0xc3c44686cf0eee))) (q (q (w 0xa0e2aa8209105e 0xc64463888b12cd 0x237c14b82090aaa 0xb4c47182d3119e) (w 0x54c1f489ca86ab 0xfac14b808706aa 0xb4e44682d30062 0xd56137826d1339)) (q (w 0x1d7438387db1365 0x15541878283052e 0x1f6214bc2d30412 0xa5c4d842d38126) (w 0xe5c3c38402852f 0xa0e2aa82970506 0x1fd414bc47d0535 0x275c1a2834f0ffe))))) (q (q (q (q (w 0xc6418f88c70f86 0x15541ff83b50506 0x22dc45687df0412 0xd141a7829688fb) (w 0xffc1418a0707ba 0x22dc10482eb0aaa 0x11f445742978fbe 0x238a23ec8bd1362)) (q (w 0x82444588c70ef6 0x237a3c3c555079a 0x1fd6446826f134a 0x108c21487ab119d) (w 0x287a3c3c7f50f0e 0x82444582a707fe 0xfa40a947f58aaa 0x2ac3ff43e9887e))) (q (q (w 0x8ee3b2823b0cae 0x16a426180ab0af5 0x1c005870d0e16 0x1e1c1f4823b0fea) (w 0xf441da888d028a 0x8ee2aa829308fa 0xc444b851502a5 0x26c20a9c88d00d6)) (q (w 0x2d4154423b8476 0x75c10f87eb09ca 0x1f0c163831b0562 0xed4281829700d2) (w 0x22b42aa820907fe 0xa5e446843d116e 0x1dfc49882250859 0x1f540cc84590f86)))) (q (q (q (w 0x10f414b836112aa 0x140c3ef88ad116e 0x8242aa83ff111a 0x73c260857a852f) (w 0x1a448d84e5058e 0x22ac05482090562 0x233c21f888b141a 0xf341e8864511be)) (q (w 0xffc149823b052e 0x8ee1048555076a 0x1f9c3e842938b9e 0xb24168881f110a) (w 0x1fcc2aa842f0666 0x11c425e42978506 0x236c14283310766 0xa0c3f985551182))) (q (q (w 0x24d40c884c1119e 0xdd403580ab132e 0x4ac45342a9912e 0x154407844b0262) (w 0x23840548a470f16 0x13fc18f817d1156 0x82444685550a06 0x1c6403586eb0e2a)) (q (w 0x234c00788e307d6 0xb1c33b848b012a 0x89444b82830552 0xa5c0188093087e) (w 0x21c446823b0526 0x156149823b052e 0xbb444789d71091 0xdfc442879f141a)))))) (q (q (q (q (q (w 0x8242aa84030126 0x8ec14982830fe6 0x22340a2805502a6 0xdac049898282a7) (w 0x5140a987650806 0xa4c02a888d0aaa 0x100a0a9c9b10476 0x1fcc2aa81450b8a)) (q (w 0x18fc26186350506 0x26c444686230332 0x1540a980870c7a 0x155202ac23b0526) (w 0x4b400f41538d82 0x214c03688ab003a 0x221c0428a0d05ae 0x14c4201836b071a))) (q (q (w 0x75c05588e50ae2 0x15543f982090a06 0x1c540358069058e 0x10fc1f586750dd6) (w 0xc404381530126 0x2234034820b02a6 0x7602a82930476 0xa0a00fc3450535)) (q (w 0x1e400ec01d091a 0x1a604a85c080ab 0x206a00ec0750039 0xc41f5801d00d2) (w 0xa0c246888d00aa 0x1564eb889c803b 0x1ae2034c01d0f11 0x142c125406b909e)))) (q (q (q (w 0x20043c9856d00db 0x4b60ee8638810f 0x190a0a9c5070eed 0xd432142098646) (w 0x184c18283408417 0x8ee105874b0dc6 0x18ac56080b710e9 0xa0e00e87130c0a)) (q (w 0x18e418280b70f1d 0xa4e00e874b0c26 0xa0c149820b13e5 0x291c5664283806a) (w 0xa4e00e80350e36 0x25aa14bc0910fad 0x24440d42a9806a 0x201423342c780fa))) (q (q (w 0xaa42b6856f0b26 0x1c8431581e9010e 0xe141c3821f0a16 0x1c4c38d87110dae) (w 0x21e00e8035076a 0xaa2164c01d1245 0x2ac32742ed8dfa 0xe1c1c187c30c56)) (q (w 0xcc638987170dae 0xd0631780ab0ca5 0xd8600e82250acd 0x186c32381dd0b79) (w 0xd821f4c01d0cc2 0x165c46843eb857e 0x10f64d786da885b 0x10fe37180b90c71))))) (q (q (q (q (w 0xfe222cc5cd0995 0x262a238c01d0aee 0x25b414d447d803a 0x13fe3e587c28997) (w 0x20dc242801f07b9 0x2a4c497401f93ca 0x7a281c01d006a 0x27f200fc71709fe)) (q (w 0x297228ac9f907b6 0x145427f8407063e 0x742448a4b003e 0x15b42608102803f) (w 0x89401a82a90bd2 0x149a081c01d0a16 0xf5c17582f300c2 0x14560b589f907b6))) (q (q (w 0x149e13c827b07ad 0x1fc24285150525 0x7c01084891496 0x184a149c01d0dae) (w 0xd411d81710c86 0x5ac030801d1496 0x26a211dc4890592 0xbac179823b0122)) (q (w 0xf6c14d83d70646 0xf641da89f9090a 0xa4c00f80210a4e 0x18e403a85aa8477) (w 0x82c3a580b90122 0xed4242829b0646 0x7c010852707b2 0x10f2105c23b0526)))) (q (q (q (w 0x8ec105873500f2 0x8244ce420b803e 0xd41da807f13f2 0x82c36d86e30042) (w 0x8262418293003e 0x7452588130505 0x2a345288a4e8417 0x292c48f80790416)) (q (w 0x82e00e84830912 0x82c11dc18d00c1 0xf5c14082eb05e6 0x174414d83db0646) (w 0xed410484850906 0x7e00f852707b2 0x294448f8a8d14ad 0xbcc175823a8413))) (q (q (w 0x8ee22b89028417 0xd141a786830971 0x234410f86e28507 0xd42f585950a06) (w 0xc6c3f84293803a 0x11de40f8476887b 0xa4e281829310c1 0xa9c0844515876a)) (q (w 0x8942814109880e 0xc8c3218a7c8a63 0xc84153807d06d2 0x54c41b8407087a) (w 0x14c432e83d3006a 0x7c0a983b50e3a 0xd40a986fa887b 0xf64163876f003a)))))))) (q (q (q (q (q (q (q (w 0x1cfc00f83b5087a 0xc6c20342c7803e 0x140c10f86e4887b 0x140e00f83b502a6) (w 0x122c14d834513f5 0x134a2aac2c713ca 0x6842b7c0e30846 0x165408487c301c6)) (q (w 0xed401685eb0aaa 0x140c00f8153006a 0x54c2654503803a 0x149c1da801d006a) (w 0x7c16385030916 0xb1c00f873e858f 0x299c50b84e4858f 0x1452265c3d307aa))) (q (q (w 0x97420745038916 0x87c48c425d920a 0xed44f286490cda 0x1654084451594ce) (w 0x1f0c00e80350bd6 0xed42988a670a2a 0x7401a85eb100a 0x16541da89408213)) (q (w 0x42429380350bd6 0x7400f82c70a06 0x197455483ea8213 0x5341c445038ede) (w 0x1556533866c8a2b 0x4242b8c50b0dc9 0x10e42724109803e 0x40221cc34f07b6)))) (q (q (q (w 0x114414a891b095e 0xf7414284770996 0x40653384930872 0x24fa141c28313f9) (w 0xa5600e8323076a 0x81424b82911579 0x289c04880d48873 0x86c12c8439091e)) (q (w 0x1f414a85df09f6 0xa9c260820506d2 0x2a343e1825d1236 0x101c080828307a6) (w 0x299c00f83b5106e 0x1eca080c2c70212 0xa561ec825d8122 0xa52153c01d14e5))) (q (q (w 0x2822080c01f0202 0xa0a14ac2051072 0x404284874d04ba 0x1cfc163801f0212) (w 0xd14494401f803e 0x743c741018536 0x21e19880868213 0x124c52584850a05)) (q (w 0xfb42458087076a 0x1cfa043c01d003e 0x21e0438283890a 0x8d4163c4850eb9) (w 0x2112043c01f010e 0x40a198c4830ba2 0x18ec32e81e90156 0xe141c386e50eee))))) (q (q (q (q (w 0x2ac17641038662 0x18bc36d865303d2 0xd41da81030e86 0x7c1c28811070e) (w 0x1d72043c01d010e 0xc8c32187590906 0x8d439c8717103e 0xd41da8811010e)) (q (w 0x1972043c01f070a 0xa0c24281530a62 0x40e00f8385076a 0x15bc283802d0341) (w 0xa0e00e80e30eca 0x1c8432785070a61 0x11e454742ed8e22 0x120c4368a4b0cb6))) (q (q (w 0x197426484c70912 0x16e42e981dd09ba 0x192c30d864707d2 0x1e2433086590c82) (w 0xd401685310bd6 0xfac3b94331803a 0x122424184f70cc2 0xbb419881530a0e)) (q (w 0x120c23c873c85db 0x112c224873f0f2e 0x13ec26f84c9098e 0x20142e981dd1216) (w 0xb42f587890d86 0x194c39d8507044a 0xb5c17687430c5e 0xa0c11a88850206)))) (q (q (q (w 0xed41c28387010e 0x7400f836b006a 0xd24293839c810f 0x11c2081c087003e) (w 0x1cfc3a6876f1562 0x40c1c584850e3a 0x7c1b583b50916 0x19f2141c0870042)) (q (w 0x169c52584b70a4a 0x167c1fc84890982 0xa4a176c21f0172 0xa4e1da80870042) (w 0x1cd439e82ed0e7d 0xed4149862f0db6 0xe2c043802106d6 0xa0c2e8801f0206))) (q (q (w 0x120c3a64283803a 0x17742418ab08527 0xa0c149838b06d6 0xa4e00f80870206) (w 0xa0c14984830e7d 0xa4e104874c8507 0xe72176c1791411 0x149c1ec83490526)) (q (w 0x117401280648527 0xcc645f8a44804b 0x11f405b860515a2 0x29321ceca8d0c56) (w 0x247c0048a4b000a 0xa041058a510912 0x1a140304009803a 0x1e943e283f71056)))))) (q (q (q (q (q (w 0x2a341ce8009003a 0xbcc1758035076a 0xf5c1ec836b0a12 0x40c1c582930692) (w 0x26141801f010e 0x2a3456888bf14bd 0x21e00e83a4803f 0x1b92081c43f0e95)) (q (w 0x22a41aa420b8f52 0x179a004c3530012 0x23fc24f4283803a 0x774556429388ba) (w 0xe7628586da86a7 0xe9630880ef0bf9 0x226a1ebc387080d 0x24430f43e9803a))) (q (q (w 0xd141a4829a8873 0x1da407786ce887f 0x1146284874c8897 0x17b222ec34f0aa9) (w 0x2cc3a64471803a 0x22d446144778cba 0x12be00e87a6892f 0xff21acc01d06b1)) (q (w 0x741fc43fd803a 0xe9e00e83a687f3 0xfea1d1c01d0745 0x741fb43fb803a) (w 0xd7600e835c87ef 0xd6a1afc01d06bd 0x741d4435b803a 0xbde00e82f68753)))) (q (q (q (w 0x20fa263c01d10e9 0x743f744cb803a 0x137e00e85b689bb 0x1412281c01d0f19) (w 0x742f54505803a 0x15be00e87a48a4f 0x85a2bbc01d0bdd 0x7408c4217803a)) (q (w 0xfe00e803e8233 0x25722bdc01d0f21 0x743374593803a 0x169e00e879a8b3f) (w 0x8da253c01d094d 0x744df4237803a 0x170600e8a4a8b6f 0x23c22e2c01d1255))) (q (q (w 0x742b345cd803a 0x173e00e892e8acf 0x1f02233c01d08cd 0x743fc45e7803a) (w 0x14f600e853c8bd3 0x2a7a2f5c01d0f01 0x741cc45ed803a 0x17be00e8ad88733)) (q (w 0x21a22f2c01d0bc9 0x740e44641803a 0x16f600e85bc8393 0x2152321c01d11d9) (w 0x740164645803a 0x89e00e8226805b 0x1782325c01d0e4d 0x294c35a401d803a))))) (q (q (q (q (w 0x247c54689c28bc3 0x115c278465394a2 0xe4c009802a88af 0x29444a3840700c6) (w 0x1ad4529818d063e 0x1b9a278c4870912 0x28ca278c4f10a16 0x163c1ae465784de)) (q (w 0x19be28586d88cdb 0x101418f872b118d 0x1fec1ad467d890e 0x142c37046838a02) (w 0x122433e84b28d83 0x2b7a259c3930cae 0x142c36f467d833e 0x1bee28586d48dbf))) (q (q (w 0x96a1b0c3bf06c1 0x262437d8405093a 0x127625984e30852 0x12ce46b84cf1511) (w 0x1b5a24ec49d0805 0x257c24e46fd8a16 0x89418e449d89e2 0x2a22386c6e30c92)) (q (w 0x142c43c81850316 0xfc26784e1093e 0x121c4fc848911ae 0x13c41c686df0a02) (w 0x1b7c37d888705e2 0x6164ee8407093a 0x120c2e886730975 0x231c266889109d2)))) (q (q (q (w 0x1274278818507fe 0x127a0c2c6df0df6 0x62e06c811d08fe 0x1f2a23fc28b06bd) (w 0x61425dc88b0726 0x61624e86fb0dbe 0x3940c1809d06a9 0x2a2c22b8a671116)) (q (w 0x12cc48f89fa89c3 0x27e41ed84e10012 0x299c22b87cb090e 0xf6e278849d030a) (w 0x133c27188d91511 0x27e452888d70852 0xe141c684f1030a 0x236434444b387b6))) (q (q (w 0x195c25f84cf09c6 0x13861c9887b04da 0xc8c0c886830d41 0x12dc24f81cf03f2) (w 0x109c410881f0e52 0x13840718429084a 0xffc25989f914a2 0x6141ed836b070a)) (q (w 0x256a1edc4f1093a 0x100413f84991222 0x120c2438a671422 0x14943c144258fe6) (w 0x80455e44278b32 0xdec2be449d840a 0x1604274437b86ee 0xee41fd41f383e6))))))) (q (q (q (q (q (q (w 0x2442cd44b38602 0x18f4270c65f00ea 0xfda278c0b90166 0x14341b8856f0f8a) (w 0x166603a859a8b03 0x270a32bc9710ee9 0x8bc116809f10ce 0x166e2cd80130cae)) (q (w 0x2dc30b84f10dce 0x195e04885990c7a 0x1c9e0c688ef12f1 0x185c2cc80330eea) (w 0x197c05680b10c7a 0x13c627886e70cae 0x29a2ccc0910b35 0x25140e2405980b2))) (q (q (w 0x1374282853d0ab6 0x122401f459b806a 0x1b440e7859b0caf 0x6243e4850704b6) (w 0x86c11680351386 0x2624460834d0082 0x1d7c38587610aa2 0x194c3bc891f0e12)) (q (w 0x1664278874f0eea 0x120c0c545998c7a 0x192a2cdc18904b6 0x1214243856f0b1e) (w 0x22cc0be86b5047e 0xb4368859b1386 0x1cc415a87410a0e 0xffc11a87c307a2)))) (q (q (q (w 0x194c48f87790b32 0x1c2c3b0836b0eea 0x1dd211ac4f10e9e 0x1d8411a840309fe) (w 0x8d6278874f0e16 0x166612d81250b35 0x16642cdc8151385 0xc7c1d089711166)) (q (w 0x2a430b8775031a 0x1d3c31e82350cbe 0x121c529423589e2 0xa4c0c6817d0d6a) (w 0x10141cb839505e2 0x15cc3858761080e 0x8d611a84f10e9e 0x1782149c0750679))) (q (q (w 0x8d418f830f0912 0x8d63ba84f10e9e 0x1dd219ec0690bbd 0x2bc32f87c30ae6) (w 0x13c43a7870b0ec2 0x166630b82350dce 0x1de40ec80770da1 0x1dd418f8407072e)) (q (w 0x8d437384f10e9e 0x1a42b645e18b32 0x1ad411c82490c97 0x1784012816b02fe) (w 0xe5411582f105e6 0x29ec203865f072e 0x16643ba8573063e 0x1d3c38587610a16))))) (q (q (q (q (w 0x9611a86e709e2 0x1d3c38587611539 0x1382012c02509e2 0x1b9c0128617015e) (w 0xf441d4025846a 0xad4032849f0906 0xe8427f87c3056e 0x1d840b58775063e)) (q (w 0x13c43a788f50e16 0x2ac32f80b50c2e 0x8d437380250c7a 0x8e62b685d882ff) (w 0x1b9c285803500d2 0xbc63bc81e9046a 0x1d841e98a0d081e 0x185c278874f0e16))) (q (q (w 0x18f4055865f016a 0x138611a86e7004a 0x1384201888705e1 0x1d3c47a870b0ec2) (w 0x197c05a861709e2 0x1b9c012863d0156 0x182012c17f046a 0x4cc10b417f941a)) (q (w 0xbf424682e4846b 0xbc607389a085cb 0xea2270c32907d1 0x20c407843a98652) (w 0x13c6241857081e3 0xd6424384850de5 0x19bc194850b06d6 0x20442b88185070a)))) (q (q (q (w 0x121c36b44ff8042 0x16541d182bf0b33 0xc4c34884ff0b12 0x1b8c36f86fb110e) (w 0x19bc19484f10a16 0x20442b88185070a 0x26541ce43a38042 0x221c18983930746)) (q (w 0x20442b886df0df6 0x121c2b843138042 0x13c628586e28747 0xbfc19485831195) (w 0x109420084c1073a 0x128436f895509ca 0xe8c37e828b0626 0x1214360840b0cde))) (q (q (w 0x15c40c2848309e2 0xe72212c0211022 0x10041da888b0b6a 0x102c21284470932) (w 0x120c43f86c109e2 0x19bc1d186fd090a 0x61425086df0df6 0xc4c01088110ae2)) (q (w 0x1544487843e873b 0x1b7c37d830f118e 0x614250839d10fe 0x15c440883130042) (w 0x861898021080e 0x140407781990b8d 0xc3e0cc8682830b 0x1aa0a1c1490285)))))) (q (q (q (q (q (w 0x2834202406b828a 0x526034897e828b 0x92a189c329010d 0x1724238424b8c96) (w 0xefc298439d8952 0x10962c7835e8747 0xb224cc7e50a4d 0x96c0fc87330a0e)) (q (w 0x1cbc0ad8031031a 0x11b6236857689e3 0xc2114c2290ca1 0x8a227fc003109a) (w 0x181c03b862d0152 0x8a601884ff09e2 0x13c62b987c3071d 0x1ac227fc3bb07f1))) (q (q (w 0x80440345318366 0x160e2dd85768ae3 0x16260e786af0a09 0x1fdc4b388db0509) (w 0x44422645b592de 0x171e2c3856e889b 0x11b22f0c1dd0a05 0xeec084446d857e)) (q (w 0xdb41b7857c8c0f 0x17e62e385f88c7b 0x96412b811d1509 0x14241e48108823b) (w 0x194610e853c8c97 0x2bc10e80210505 0x19b42b746538482 0x15ea337c28b0cdb)))) (q (q (q (w 0xc644454683806a 0x1a4615683588633 0x258c357c2e50809 0x1aba358c491080e) (w 0x1abe20386b106ca 0x1d74383840f02a5 0x1b0646c80208d63 0x11ba36fc1bb05c1)) (q (w 0x240428245838b06 0x1bf60cc82168df7 0x1de2394c2b508b5 0x1cae283877507b6) (w 0x1d221cec40b0739 0xdcc2fa4731903a 0x8401a856e8e67 0x1de642b874c8e73))) (q (q (w 0x4222f2c5e50e21 0x20ac3a6477f877a 0xc01c805c8f03 0x1e1e0bd825a8073) (w 0x13540fc87ad0191 0x1e265338a908193 0x1af435f87e9081d 0x1e361b9835c8f17)) (q (w 0x116a1b2c365136d 0x125438e478f8926 0x1244475825a8f23 0x1e4e00c802d03f2) (w 0x60414f867d15b9 0x7e426a825b030e 0x1e6e01687979432 0x1aaa3d2c3990e99))))) (q (q (q (q (w 0x13ec1da84050e0e 0x139c26087a5067a 0x226414a821b0242 0x1e4c3cd829f04b6) (w 0xfc01681f91042 0x1e4e0a88ade867b 0x1e6e12d81151131 0x96c51181af0f25)) (q (w 0x6be0fc84d5053e 0xb414f821b0b99 0x1e6c50c47938322 0x1e4401681f90f26) (w 0xf3c27087108f27 0x1fdc38f870f076a 0x28f421d890d070a 0x29140dd8531125a))) (q (q (w 0x288c0d78151105a 0x1e4c14f825b0f2e 0xe6419e86ed0e26 0x7e44108791007e) (w 0x20b219ec035005a 0x7e43c3825b0922 0xcf40a981af0e3a 0x1c1c3f486b0835f)) (q (w 0xa543ec838d0e3a 0x37406d833d08a2 0x7d619e815303ea 0x1b02358c1530679) (w 0x1b7c3c246ed83f2 0x1bb455e829f1132 0x7d40d7833d03f2 0xad408d41af8d62)))) (q (q (q (w 0x67c54585711432 0x7c43c282568237 0x7c628385fa833f 0xb20fac487035d) (w 0x141c390433d9026 0x291236fc02d0d63 0xa7c12d83e50306 0x6bc36f81f90f92)) (q (w 0xe7437341af83ea 0x7d601086e30dc2 0x34a1cec37107f1 0x80c12946df80ea) (w 0xdfc4a84253830e 0x175634685d48ddb 0x82154c50b0551 0x8fc3d0449d893a))) (q (q (w 0x13fe28484fe8a17 0xfaa113c50d044d 0xd446e43eb877e 0xe606c80388a1b) (w 0xaaa14dc2690535 0xd42f542ab84d2 0x10fe13d843e8bd7 0x194a092c1250315)) (q (w 0x1074226418b806a 0x113601a8504883b 0x15e2321c5090c85 0x1b243c5457984ca) (w 0x7d601a81f48ca7 0x172a080c2690201 0xbf4248801b06ca 0x19ec48143118622))))))))) (q (q (q (q (q (q (q (q (w 0x114c07c8491088a 0xd9600d836488a7 0x89a24ec49d02a5 0x9dc21f422789aa) (w 0x17be26a85ee887f 0x1610181ff0009 0x186233dc223133d 0x55c0f846198a0e)) (q (w 0x6344b880611166 0xcf40a98a23063e 0x7240258618867b 0xb40a9833d035e) (w 0x512064c0c9005b 0x289c00a805f05e6 0xb8415a838d1132 0x6ec298892d147a))) (q (q (w 0x1f643e380db033e 0xa7c12d86c108a2 0x13543d680990e0e 0x197200ac02d03f2) (w 0x1b0408a80c90936 0x5401681f904b6 0x28b44dd803e867b 0xcf43cb8501035e)) (q (w 0x1b04064433d805a 0x5432e849b067a 0xd6a00ac02d03f2 0xa242c781310af2) (w 0x19b42b785e9051a 0x1dd43f8872f05ae 0x243401a875b0d1e 0xe141c6843b0b82)))) (q (q (q (w 0x283c17082b506d6 0x6ec29880e7125a 0x540d780c9033e 0x7e412d815102d6) (w 0xfba170c02d053e 0xb40fc833d8122 0xdac3378aa287df 0x1bc41f7443b835e)) (q (w 0x17043ec8a230876 0x12c422980db145a 0x168c50c812109ce 0xe140fc825b022a) (w 0x5401682e1052a 0x2740164115806a 0xb40fc88d8813b 0x241c33e85608243))) (q (q (w 0xb8601681f909aa 0x48417080f70d01 0x5408a86b30732 0x1be401681f910ba) (w 0x45400a86b30732 0xb40fc885c81ef 0x5435983990df2 0x3fc3404121822a)) (q (w 0x1acc1cc80f70242 0x123c07bc115002a 0x7cc39484e681ff 0x7e4574829d0362) (w 0xb450c80f70926 0x7ce4e4893a8243 0x13543d680ff138a 0x124c090811b03f2))))) (q (q (q (q (w 0xb207fc02d01ee 0x5d450141f383e6 0x3fc2478a2103e6 0xb40fc81210236) (w 0x1f6207fc0f70926 0x7e408d80c904aa 0x124c07f80f5005a 0x2b9420a40f581ee)) (q (w 0x124c0fc8a0f01ea 0x3d607b80ff005a 0x3de39a83a30ca9 0x3fe2bd864b0a89) (w 0x46e001816711d5 0x271c35983991081 0x46c50c8797033e 0x13543d681af04b6))) (q (q (w 0x45400a802d03f2 0xb208dc0f50016 0x21040d741218f2e 0x5435983990242) (w 0x48608d8493022a 0x176a0b3c48b0235 0x22840b1419f8fa6 0x1d2c099819f0a8e)) (q (w 0xd429b865502ce 0xb40fc84d50f5a 0x3e407380f50006 0x48407e86b30732) (w 0x5608a80150236 0x62406483e5053d 0x54016809d0306 0x15ec35184c6802b)))) (q (q (q (w 0xfec1b98ad4805b 0x7643bb409d87fa 0xaa2064c6cf0dca 0x2afc38e40f583b2) (w 0x56c00a803081f3 0x4561a4845c81fb 0x46e267890d0f69 0xb443d780cf097d)) (q (w 0x486217833311ee 0xf020adc07505bd 0x59e1fc83fd0606 0x23a04dc2a50135) (w 0x221453b419f86a2 0x4020d7c8f5143a 0x18a0f9c3850f7e 0x1b5a013c187004e))) (q (q (w 0x1c6a0fcc64f043a 0xe5c22742558266 0xa7e099853c853b 0x1cfc3b786790ed1) (w 0x101a168c72f0eea 0x192216fca1308be 0x7740f48647002a 0x145a1a4c61b05c3)) (q (w 0x7440ea894903a6 0xb6416d846883a7 0x44c085843285b3 0x15b40df85d88217) (w 0x4cc03485e70bd2 0x2cc31241bf843e 0x195216dc61b0c62 0x27fc36643998156)))))) (q (q (q (q (q (w 0xfbe099850a87cb 0x14f220ac7b91115 0x1842217c5cd128a 0x21ba219c04b087a) (w 0x1d5438083cf110e 0x10ec21987188877 0x1c0444583cf110e 0xeec2c044338eaa)) (q (w 0x113e2c7835a8877 0xe52229ca25124d 0x17c2038a9d05e6 0x117e05c85d488bb) (w 0xc3a234c0950b51 0x5ac1f7430f8652 0x59405b800c8937 0x205412c44b180fa))) (q (q (w 0x14de331871c8a63 0x151603e8095019d 0xd42b0c5090c0d 0x154418c8a1c8b03) (w 0x168e553811c8633 0x127e24f84831075 0x23ea2eac18d14a5 0x1cac3a74607872e)) (q (w 0x16b455946798a12 0x65c45385190286 0x3b40748045042e 0x1c2434985e907de) (w 0x4cc00a86d10ebe 0x16ec22685250a9a 0xa7a28cc0350aee 0x5ac2d6c2590436)))) (q (q (q (w 0x50c41e45198a32 0x1c7c2368663009a 0x69410b81970922 0x270c07680e90ed6) (w 0x61c0c085e907de 0x146430b85ad02d6 0x4cc3a080150da2 0x16ec22685250a9a)) (q (w 0x7120d2c0350aee 0x96c10d81cf085e 0x1234529421784b2 0x1ad433c81a50ee2) (w 0x14142ad8216834b 0x85c0c68774842f 0x54368875f0e12 0x19e435a81a5006a))) (q (q (w 0x24c325865e834b 0x9601a81a5004a 0x22cc2cd818d0245 0x290c3ba818d12e2) (w 0x9617a802505fe 0x48e2b9888b071d 0x14663b0870b0eea 0x541e885d50ced)) (q (w 0x15cc1d08a528ae7 0x943a785190eea 0x146635a81a505ea 0x294a25dc4bb1531) (w 0xf3c4458887087a 0x220a2b9c7610e16 0x1d8428c85730832 0x943a782f50e16))))) (q (q (q (q (w 0x1dd2012c6b5034a 0x96012871f090e 0x1dc437381331569 0x94010844d0a4a) (w 0x963ba84830d6a 0x15ec1db83030af9 0x1f14259837b098e 0x7940a441a58ade)) (q (w 0xdc41ae414982de 0x7740e241e58516 0x12ce1ba835c889b 0x1dfa263c2590041) (w 0x122401245198166 0x5433b40258eea 0x54249869c8ae7 0x166e241863a8af7))) (q (q (w 0x17122d6c4850c75 0xcfc27d45d5844a 0x6540f6886d043e 0x19ec08584a90332) (w 0x177c2d885c909b2 0x1a423884a70ba6 0x102c28384cb0986 0x18cc313861d004a)) (q (w 0xd431f863705ae 0x2004099865683db 0x154219fc035043e 0x185e3148635076a) (w 0x185c31f85070ce1 0x140c0e7833f0c4a 0x1414292836b0c76 0xd428380690bbe)))) (q (q (q (w 0xe1431f859b0c72 0x1eac0048550867f 0x174417a833f0982 0x25f42d6863b03da) (w 0x18a4442859b0c72 0x7b61b583850c6a 0x40219fc1710be9 0x7b420145ad8f96)) (q (w 0x16b60f686350b5a 0xd161a783450971 0x7b60f687bf0b59 0x7b21a7c5c71195) (w 0x1dec44541ed890a 0x9401083a28b5b 0x18bc30d821d0bda 0x8431180950122))) (q (q (w 0x171e0b2807f0c4a 0x185e10f89590551 0x24222d6c5ad0011 0x7b431d462785d6) (w 0xfd450082f68c53 0xa2c337835f06de 0x197e2b7858f0b0e 0xede1db83b91019)) (q (w 0x187c01a800f0cbd 0x1444319861d0122 0x197e318824105b6 0x18b421cc07d0871) (w 0x197e12082db0cbe 0x19c6120843905b5 0xee61dc830107ed 0xab402684930c41))))))) (q (q (q (q (q (q (w 0xa2414683570772 0xa3628886330c3a 0xb0417b83f3074d 0xfd44ba8690855b) (w 0xb0617b83030602 0xb0415f848b0c71 0x163c2cb828d055a 0x1a42b7859d0b0e)) (q (w 0x1444319861d006a 0x18b432f86370c62 0xd6c316428d8ce2 0xfa42c783f10872) (w 0xa3401a85110ade 0x25f4318824105b6 0x90404982da851b 0x92156c28d0c5e))) (q (q (w 0x109c46842c19346 0x6641de859b0c72 0x944be80150c46 0x18bc28483a30c62) (w 0xab4312861b0c62 0x5424b42db8abe 0x15243f0865a85ef 0x12143b380ef1532)) (q (w 0x5436683db0332 0x1d2c3ac87030042 0x13da1abc76f0a12 0x4cc0ae83570a0e) (w 0xee600a8aa0874f 0x1fc21f8c04b0e39 0xe4c38e8405060e 0x12c3584307871a)))) (q (q (q (w 0x3bc290884a87e7 0x8044a78a5f0816 0x8400a8501039e 0x109e00a86ce87eb) (w 0x142452b44978042 0x1446284874889ef 0x8400a85090d89 0x148628386d28a13)) (q (w 0x157e010867304ad 0x161e010801508c5 0x148601080150a41 0x204a2afc5870abd) (w 0x20622c3c02114a2 0x152c28f850b11fa 0x66410985650ac6 0x158a28fc0ef0042))) (q (q (w 0x73c40085010f9a 0x8410d80ef04b6 0x12da2a5c3a70a12 0x152c0a884f70376) (w 0x157c1d3851f004a 0x10ac2e8821b0a12 0x121428845098b0e 0x2a9c40945098a12)) (q (w 0x13da288c5090042 0x14240108587102e 0x274c01244f78a22 0xe9c290851f0a13) (w 0x144621585d10abe 0xfac290c4870d7d 0x12ec32386c30a97 0x147c36486bd131e))))) (q (q (q (q (w 0x14441ed820506ae 0x86c27b83a7002a 0x8412d85118042 0x18442438af48a3f) (w 0xc228fc51f090a 0x96c52283f513ba 0x28fc1ed8487090a 0xc7c010801503e2)) (q (w 0x22cc01041f189ee 0xc7c40a81f087eb 0x7c627b851f07ea 0x96c52885110ed9) (w 0x840f884850a0e 0x121c38c41f1898e 0x95c116865907d6 0x62452f82010ece))) (q (q (w 0x12141d381f10306 0x12ec3e783f58042 0x13dc24287010eaa 0x191a283c021002a) (w 0x1f3c12b822d0a96 0x1b3435084bb0402 0x141c07786c90d7a 0x13dc24283a703e2)) (q (w 0x1482283c021002a 0x12ec23786c3057e 0x1b2435e86cd07ca 0x11be1ed8021002a) (w 0x102c23584ef0309 0x58c2a385b907b6 0xfd439d41858a02 0x61438087550976)))) (q (q (q (w 0x151c2dc846f06ae 0x1404242850702c6 0xe9c0f884f702d6 0x61625f802482c7) (w 0x63430c848707e5 0x58e0b1802103e2 0xc8c20484a50309 0xd5e0b1815283e3)) (q (w 0x12c38e86ab0d5d 0xe1404080070c2a 0x540c38295072e 0xd5c01080dd02c6) (w 0xd5c010820504b6 0x2044458a3a874f 0x29d427483850726 0x226454681bb0832))) (q (q (w 0x127455e882104ae 0xe9c01080150e0e 0xe9e1ab816302ba 0x1fa435581150805) (w 0xf6e24886af0616 0x55c04b83cd02fd 0x143c53781810072 0x1c7402586150832)) (q (w 0x2364103870707b6 0x3841ab81630042 0x55e0b18451074e 0x2af20b1c7e907e1) (w 0xd5e07180dd01c2 0xe9e0ab84830e0d 0xf6e0c0896104b1 0x95c292821b0429)))))) (q (q (q (q (q (w 0xc3c1f381cf0b22 0x3c2187c1990042 0x8412b821b12ae 0x3c624b830f06d6) (w 0x4a412c8155111d 0xea410c821b0576 0x66425080210b66 0x15642a985970fa6)) (q (w 0x3c40e7849d0386 0x125c0ab85010332 0x212c0f8835e81e3 0x15640c887990b1e) (w 0xa2c0e2880f0aae 0x86c245876901de 0x12744de818104b2 0x125c0108501039e))) (q (q (w 0x5560ab848d0e3a 0x46c1c9841308b5 0x8406d85711516 0x2af40c389ba8237) (w 0x554360825b0236 0x3c4012848d0e3a 0x3c639f81570042 0x4042d682b11191)) (q (w 0x100c203848d087e 0xc208dc3850916 0x541ab811b01e2 0x3c61d381570042) (w 0x100c18384191375 0x76c0b186148237 0xf3c1e68393087a 0x3c41ab811b1116)))) (q (q (q (w 0x3c60ab8483074e 0x3c40ab848302a5 0x46e241815681e3 0x11420aac18912e5) (w 0x54a078c11b01e2 0x1404078803f0912 0x54e01089470237 0xe5c1c081b90525)) (q (w 0x5d40bd8451157a 0x81c0a9817d02f2 0x8428080f1007e 0x13a408d41538236) (w 0x55e01082570376 0x222c2f184410f39 0xe341c980811476 0x263412b8157070a))) (q (q (w 0x1c1c1ab8abd093a 0x5e40ba817b08a2 0x3c401f801502fa 0x54c08d80210a02) (w 0x282400a810482a7 0x8428080f1007e 0x2a12082c1530236 0xfc12d81791296)) (q (w 0x46c010850101e2 0x4140a6849d06ae 0x4141ab85a282a7 0x54e010811b02a6) (w 0x55e28080f10cad 0x53424e415382a6 0x840ab84c704b6 0x8b45504157820a))))) (q (q (q (q (w 0x11441cb8021002a 0x15c20b1c11b02a6 0xd5c47983930f1e 0x5f40bc817508a2) (w 0x8428080f1007e 0x55c0a981050236 0x261404a87b6830f 0x23cc0c3825702c6)) (q (w 0x5d424e810502f2 0xe141ab8707110e 0x5f408d815308a2 0x1404078803f02ae) (w 0x239c4f740218042 0x1412078c0150d7e 0xab431241058042 0x54e0bd89468237))) (q (q (w 0x98a0abc82304ad 0x12ba0b1c6870ea6 0x58437d41758042 0x8411f86fd0332) (w 0xe940258a4682f3 0x3a44538234830f 0x184c0c4c1330bd2 0x134027860d0c02)) (q (w 0x60409f816b0096 0x8406f80f1047e 0x1bac11f81888373 0x114024871b0e2a) (w 0x5ac0dc80210c0a 0x37c0788181027e 0x61c2c48256808b 0x11411f81510916)))) (q (q (q (w 0x540c080df01e2 0x2a3456940458042 0x3c619980248093 0x920c4c4cf0049) (w 0x12d401241b9896e 0x98e25c80248433 0x922149c4bd0049 0x841fe42498042)) (q (w 0xac601083f8855b 0x92183c02109b1 0x128419d430f865e 0xcce01084fc865f) (w 0xfea19dc02109f1 0x841fb43578042 0xe0601084fa86bf 0x105a1d3c4cd0049))) (q (q (w 0x8426e43a98942 0x1a6010806887e3 0x140a1f9c02109bd 0x8423843f58042) (w 0xfe6010852687ef 0x15da1fdc0210add 0x161401243fd8042 0x46601081188827)) (q (w 0xaba19bc4a1066d 0x12843ea42af8942 0x10fe46b8024882f 0xa9a220c4a11309) (w 0x269401242a78042 0xce6250833888a3 0x169a237c0210b3d 0x8425344718042)))))))) (q (q (q (q (q (q (q (w 0x12764ef8024892f 0x92252c4a113ed 0x8408444a789a6 0x12be4ce80248213) (w 0x9225ac0210b99 0x119a25bc0210b9e 0x842f344678042 0xa0e01082828973)) (q (w 0x17a225eca810049 0x844ed44bf8042 0x133601084ea898f 0xf8a267c0210a79) (w 0x842f643e38042 0x136625085ee89a7 0x920d1c4a10345 0x7dc012423d847a))) (q (q (w 0x1376010864083ef 0x16f226fc4a112ed 0x8448544eb8042 0x13de010864489df) (w 0x9200ec0210039 0x24012434b8696 0xfa601083e88013 0xe8a1aac3550049)) (q (w 0x13821d1c0250042 0x2ae401244e18042 0x13ee545802489f3 0x1bf227ec5b50049) (w 0x8428645018042 0x1416010866e8a07 0x160a283c5710049 0x84236450d8042)))) (q (q (q (w 0x1446010868288db 0xe7228fc0210bf1 0x84336439d8042 0x276010809c8a43) (w 0x3fa0fac4a103e9 0x3dc01240ff8042 0x8401640f78042 0x12660108498805b)) (q (w 0x19ea293c7950049 0x1284168453d8042 0x486090802485a3 0x92a2a3c0210ca1) (w 0x8411a424b8042 0x152e01085e0846b 0x5220b3c02102cd 0x8410b41498042))) (q (q (w 0xa7e010829e842f 0x692217c021085d 0x840df41a58042 0x14660108518837f) (w 0xd3a1a2c3450049 0x8430b434f8042 0x962d680248043 0x2a72250c4a10c4d)) (q (w 0x97c36d4415882a 0x10b41fd425f8dc2 0x92a216c035077e 0x119c400455383ae) (w 0x171a233c3bf044a 0x6640ba455780f2 0x1b0c08c86468ab3 0x1d0a2afc0950122))))) (q (q (q (q (w 0x19222b1c73506e2 0xfae37186d707d6 0x19622b2c0690ad9 0x19822b7c65b08e2) (w 0xfea1f0c75107c2 0x15c6194844f889e 0xa32227c36b089d 0x6640fa428d8172)) (q (w 0x1f454145778d72 0x16160cc82348b07 0x161e048807d0cd1 0x162613184c107e9) (w 0xb96172849106c9 0xed436985d50c8d 0x2b423e4591806a 0xe2c1c286230d8a))) (q (q (w 0xd41b583b50b22 0x2b4321438b8c8e 0x166e4c486ce8b23 0x1af4364838b06fe) (w 0xd41b585908717 0xe2e323838b0d8a 0x6aa2cfc3c90ba9 0x25433441ab8716)) (q (w 0x168e31180750717 0xd0c19b45a7815a 0xa2435f43378766 0x4d400784950af2) (w 0xebc4008669007e 0x1b3433386c70abe 0xb5c2208647044a 0x177c35e86c9110e)))) (q (q (q (w 0x414292859700d2 0x163c1f386c306b6 0xd41b5852107f6 0x168a09ac1ab0062) (w 0x1b0c09a86c50b22 0x163c323836b07ce 0xd40d5803107f6 0x1b0c09186ce826b)) (q (w 0x1af43648569077e 0xd42cf86468687 0xd0a1d9c1350da6 0x191c11280690bbe) (w 0xd436983b30d8a 0x50c28e4343826a 0x15f41a1862303c6 0x8942b4833b0796))) (q (q (w 0x191c35d86670d8e 0x44c08285250bbe 0xc1c29082a30996 0x1aa403485d30da6) (w 0x163c1ad8327026a 0xc41b5803507f6 0x24c36141138356 0x1f42b88030826b)) (q (w 0xd404986c3123a 0x962089c36b0226 0x2e435c8ad1131e 0x78e03c80308357) (w 0x9fc35e86c90b35 0xc1e08c83a28547 0xfec2cb80690bbe 0x1b0c01a81050a4a)))))) (q (q (q (q (q (w 0x188c193c0750716 0x191c15186c5015a 0xc9e19386468547 0x2b436283a10d9d) (w 0xc9e32383270c46 0x2c431189870d89 0x1b2419385fd0152 0xa8e15186470d7a)) (q (w 0xa8c36285a707b1 0x16c3dd43278c8e 0x26440474343928e 0x67202dc18100b6) (w 0x12d404384c900ce 0x96410d83810b8a 0x165c1a186d300b6 0xd4403483fb0bbe))) (q (q (w 0xd41398395050a 0x105436187b9076a 0x14e42a786c90d7a 0xfb40298083017a) (w 0x23403240538482 0x634367405b84b6 0xbcc41b805b0107 0xc9c151805305d6)) (q (w 0xbcc041817e80a7 0xa8c35e86c904fe 0xe404b405b864e 0x282418d894f1116) (w 0xa8c35e86c903b6 0x22cc02d8053064e 0x23618f86ce8073 0xa8c1ee80bd9242)))) (q (q (q (w 0x9a0bfc05b064e 0x5fc44583cd0636 0x96c4598039041a 0xc9c15186bd0d92) (w 0x9e041805b00a6 0x1cc15980750051 0x181c1cb8207080e 0xe635086ce8053)) (q (w 0x1afc21684830d99 0x1b243be86cf0f7e 0x28ac04a86c30d7a 0x9c2fe80a90c46) (w 0x14e32382a3064e 0x10b4365848b0d99 0xb941b586bf0a0a 0x2543618053080e))) (q (q (w 0xd403c80311456 0x9c2fe80a90c46 0x9e32382a3064e 0x5ac029c5650491) (w 0x1ae411581cf006a 0x28aa02dc647004e 0x17f4055862315e6 0x191c01386b9015e)) (q (w 0x2ac311808900b6 0x16e32380270d72 0x17f405980bd0d89 0x191c01386b9015e) (w 0x1cc04589fc80e7 0x1af405986c5082a 0x188c36480af0bfa 0x191c01386b90156))))) (q (q (q (q (w 0x1df40cf8a0c80e7 0x2a7402d807308ba 0x2bc36286230bfa 0x9c35c80b30156) (w 0x9e35e86c90c8e 0x98a02dca2b0122 0x4c48e40738322 0x2340314089804e)) (q (w 0x54411840638112 0x514202834d00b2 0x1af4364806311ce 0x11943674059804e) (w 0x17640b582450666 0x18e02d86b900d6 0x239c03280a51185 0x1a42b685df00c6))) (q (q (w 0x1df415a8393056e 0x1b2402c83b50f86 0x16c01380350d7a 0x1afc24482dc80b3) (w 0x16436785fd090e 0x100c2a486ce80b3 0x9c031c6bd0d92 0x284461406580b2)) (q (w 0x100c2fe80b50d72 0x1af4364806514f2 0x16402d8623004e 0xd6c191821880b3) (w 0x1b2a032c4850ba2 0x1304032848b11d2 0xd41fd83f50b1e 0x1b4c2c381370062)))) (q (q (q (w 0x1b3c24386bf039e 0x17f447381ab04b6 0x2e435c8027016e 0x16c31180590d8a) (w 0x4dc36981cf0996 0x239c2c381ab04b6 0x2e405b86b90bfa 0x9c01a80590d8a)) (q (w 0x1ae202cc05b0c46 0x16c31180b91166 0x44c53c406580b2 0x2d405c85fd0d8a) (w 0x188c01386bd0d92 0x1adc265408980b6 0x101c3e183d1082e 0xd435e86c90806))) (q (q (w 0x80436981cf00b6 0x1ae4013822d04ae 0x22e08980590112 0x22c362837d0995) (w 0x95c0e782010da6 0xd404486b9045a 0x16402d8623004e 0x2dc04185fc8113)) (q (w 0x16c31180b90d72 0x1272032c6c500ca 0x6dc0d680890d7a 0x22e02c8027131a) (w 0x289c50e89d904c5 0x20c02083d30116 0x6b40db81b505de 0x1af4364822d131a))))))) (q (q (q (w 0x16406f80db004e 0x8e2020c0650112 0x17f4287806b00d2 0x5ac02086b9016a) (w 0x9c01a86bd0d92 0x106032805b0c46 0x111c367831f093d 0x1adc369806b09d6)) (q (w 0x17f40d7850f11ea 0x1af436486b9016a 0x16c3118027006a 0x104032805901be) (w 0x24c02c80411166 0xd42824027804e 0x1afa02cc6cb0083 0x1adc2458059091a))) (q (w 0x1214367405b8062 0xb5418886bf00b2 0x16c01886b710a2 0x23d4046840507a2) (w 0x1af453d81af0a1e 0x598d92 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(2,8412584594056007590023),(4,995415378846400626),(6,79174099320848),(10,1581239),(11,936858134101762188),(14,1117024661265236065),(15,9187514482735061278822),(16,114859759901112006355722272),(18,564568668145915997657375457394),(19,12214255649),(20,9187491980132503199888),(22,62265435742876078438858784),(24,14362787926),(26,63),(28,869294795721678902),(31,11677450286),(32,56630755123279),(33,7674764354758795935880),(34,927847637990088751),(36,616556406365087977856096124961),(41,292768064666533936),(42,702645114417717281),(44,1013409982253768758),(46,6494010602255776055430),(49,9187491977382985965622),(52,3383358),(53,1116998272919207993),(54,11806208975238779568160),(57,134154512384051),(67,190221686366290),(77,3166841946426044148030950735741819418986151965),(78,106393515591103980252037152),(81,1035945575462789254),(95,9262120995),(100,1117024661869609017),(101,106664104640646),(102,12953501875),(103,15234842758),(104,14905419600110310195234),(105,106663970422918),(106,106664238858374),(107,106664775729286),(114,107214464712872),(117,2089335797133173826439968242941962),(120,120410953375858),(122,1441218405574565920),(123,1008926173768335456),(124,1080990368231252039),(125,873799495061987466),(126,1753174),(127,64683287418134133270364192),(128,569521335145023207765188395208),(129,8634085138375918829601),(130,3539006),(132,436899746759032864),(133,1612345298024603689),(137,119309226369078),(138,9187559539076595622088),(139,101716571013289),(140,14021083914121373245469),(141,1008911879848075288),(142,1026926830530494635),(144,71032509456158976296632434),(145,8892357587952800907417),(146,8892384607350803603625),(147,128103306305670),(150,8633760840166997958711),(154,100066094956598),(155,1117015867252736089),(156,95669055742090),(157,128655277023401),(158,128654538793098),(161,21073076269),(162,8412728728488221622417),(164,2398355978600413659161),(169,1121502421832638609),(170,132504104542361),(171,1117027411990945976),(172,8486466127797655748697),(173,120409543843993),(177,4665206776114060220146751226658822),(178,14429536280),(179,1010265461218782103974638534688),(186,34088619008050),(188,7717969967),(194,124258908258418),(195,8486430115494854254631),(196,136905640812658),(197,35737349365777),(206,11289920813158069854226),(208,12215287987),(209,69520023853918002194219123),(210,8275470735617547397922289581555737),(215,8412728725738234290321),(220,134155586650226),(223,3947895999838174969903),(228,1974318),(229,12952510521),(233,64473683330876377829600467755867619362),(237,9187505493131415617730),(241,12215066710),(242,12618117938603604238415),(245,84629271881429189285584913),(246,1085491219684065304),(247,2434136759790973803798492227059736),(248,97863179329587),(249,616566985831280376638865072328),(250,70730646814484620961644594),(251,1013428127148507250),(252,927847086824210493),(253,7896134288640320413774),(260,9187564039375808602208),(261,131954281513021),(263,9150458864453045796998),(265,172627352502314),(266,21072674866),(267,58337164500716054223708207),(275,100614307520609),(276,14362001441),(282,7181058095),(283,436884901674221593),(285,1121528812863414441),(286,39050737894959411722875859976398061682),(292,11806208975238779568176),(293,292768064666533920),(294,1441187618040840209),(295,1540284404713799705),(297,869298093518168209),(298,1053955567737233451),(302,16107888797),(303,7342801794834034060705374474338346),(308,14497276099),(312,14942313113000029519938),(321,292768064666468384),(326,8264825945497660825633),(328,106114617548957),(329,1099002567986659442),(330,136903694753961),(331,105563653455936),(332,963883583378350214),(333,8486475169637500305608),(334,9187564043226247004313),(335,7181140015),(339,413),(340,175926222979104),(341,8597218685024632193230),(342,1585320401054597152),(343,136903225057395),(344,1585320401323098144),(348,124806650757288),(352,1017933926738837618),(355,1892581),(356,4362469408),(360,916148173254470455447329333298),(361,120409476759732),(362,1053962173263995018),(364,1630361895557537869),(365,8265109704713871564824),(367,1117024664621424808),(368,702628066148712473),(370,121510599196879),(371,297140974714950986839901093940),(374,136902151102633),(376,96218676338727),(379,74962256122560483270262928),(387,1711558094985322525),(388,8412670175645416308881),(391,118211795902578),(392,123708951314577),(393,1558308699163549783),(395,8892357580805304238225),(396,72846193360509346443264194),(398,1414189110893363247),(407,119861130453107),(408,62266800964106156824993870),(409,208914457788476),(410,119861130461395),(411,8117553800061971415155),(412,14832787571),(413,208914994790460),(414,106664977424541),(415,5608458752491461664792),(416,8043483061248158343201),(418,121510330515570),(420,702645112874147868),(421,74961739721824905826025586),(423,3948013103325702045758),(425,93696215596104448922214425),(426,13087719538),(427,1585320401323032608),(428,1540279456911474758),(429,188022394642514),(430,188022394642502),(431,1585320401323098192),(432,50032745463837),(434,15436816583),(444,12987052816778052313120),(445,123314123386405014953541657),(448,208914994659388),(452,11678351531),(455,8892357587952868016281),(456,1121530461929537689),(460,8264843959344669401113),(462,12987052816778924843040),(463,1876175),(464,132506252443793),(465,7651155997),(466,8486322008206566809616),(467,136905641074802),(468,15436898419),(471,11585609220668430663727),(475,117269494288334069109948482),(476,981902379464229016),(480,15052993577442286829634),(481,123314123386407213708361757),(483,927827288299634705),(491,123709488234649),(493,7121222427556600488070),(496,104581233990618070041452626),(497,871584748658485019619367772192),(498,8634112154473641828406),(500,50583642456126),(501,70729761370791071525109802),(503,11142315362309238030383),(504,544969643463688217),(505,63777781989405),(506,544999332492329016),(507,3440702),(508,3407934),(509,3506238),(510,3473470),(518,132506252411025),(519,9187505493131415535773),(520,194621209395299),(521,124259109585010),(522,8412728727937257513105),(523,981902930294153331),(524,9187505493132220842129),(526,31738066224962816346259490),(530,235851083300934),(531,16107708470),(535,3689646085306356981799),(537,75264118786715999410110511),(538,108202698242195238399959087),(540,118208037322776),(541,4464548965035184619582),(542,123709555286161),(543,9003029041347177382002),(545,136354140184696),(549,1080990366620311591),(550,11437526295343385591833),(551,119302850756670),(552,1017933926738870386),(553,37222724694003172127513661666775793689),(554,1121530462734917785),(555,1121528812863496361),(556,14757935755252007075892),(557,1080992019110232232),(559,824212062485094428),(561,12685066419),(563,14021083914120836374557),(564,120406993322012),(566,3984978655114472964138),(567,50583642390575),(568,4243233078742872473638),(570,136355885252801),(571,1080987066340745249),(573,32947139636544433371283490),(574,436899747295903776),(575,1540287703248683087),(576,131957301805228),(587,522480785270915134),(588,522480784197009458),(589,11142630616485398503471),(592,75264487703576477149823091),(593,1630361895557480459),(594,648584874647511056),(595,1117016964482875506),(597,4464639043075850993704),(599,124258908291186),(600,968353093983674401),(601,1540297598853234713),(602,491570),(603,6567554351181762904124),(604,58827899027503),(605,9187564041576979849410),(606,1017933376915914866),(607,279249568330498086),(611,206716307021912),(613,544998782736515128),(614,7707602883516972952303497768403010),(615,491562),(616,1396149973036613651),(617,7718010935),(620,8854982154163321290808),(621,1121520015294005401),(622,871584749101432061770966245408),(623,111834788980406327463272498),(624,517964540790104126),(629,544992735422562360),(631,208914457788445),(632,8892357587951122882713),(635,72541305245629223711473726),(636,68916815462319288170643570),(637,1121515067424546930),(638,579424855459301748012611674226),(639,1585320401255989280),(640,7717969962),(641,1441187618644819997),(642,463919145969901630),(643,1121523863517569138),(644,1117016964818419826),(645,11142297321521979711530),(646,481939041164967978),(647,9187505493130475708561),(648,53332220182560),(649,14351864145614343323654),(650,12685000875),(651,14315123789751604543522),(652,3579078221850571423773),(653,15089733908562725388294),(654,15089887040847405711394),(655,32342566113845914806902846),(656,48384350666814),(657,1711434386572533789),(658,3547451),(659,15369388146),(662,3318037),(664,936854837177720977),(665,3514649),(666,3514653),(667,109416642040079674583506986),(669,1117005966950203439),(670,208914994782253),(671,3187043),(672,3285347),(673,8486484121853924925523),(674,15235506391),(675,4362420253),(676,75264524628598619060584605),(677,4464634531777159290905),(678,3547439),(679,3186995),(680,8892357587952868188354),(681,2398355985748178763801),(682,9187577558973267247304),(683,14429978648),(684,63226079805495),(685,3547447),(686,74961665921321318558793817),(688,436899197003218976),(689,9150593986729276547159),(691,414381198463696938),(692,1711434386572542012),(693,9262121061),(695,579425457376087913271931486236),(696,517963990832963646),(697,1116998822272401560),(698,128657491853515),(699,70730646814520904912887872),(701,127005874454574),(703,126453099315302),(704,53332421509152),(705,123159732002912),(706,63229099696175),(708,63475173115656505253150776),(709,123159933182045),(710,120409409642560),(711,3514711),(713,4362485802),(714,3416411),(715,3514715),(716,132504036687936),(719,544998783340494877),(720,7084252339176946802713),(722,16107257990),(724,85771169087516),(725,128652122570858),(728,3449191),(731,12618392697762688458806),(732,3416427),(733,3481963),(735,32947139672586426409041964),(736,1425454),(737,13355929156955451023407),(738,544998783004950588),(740,3449203),(741,123709555335313),(744,15705358563),(746,544998783004950557),(747,1859759),(748,175926222979120),(749,172630506594333),(750,53332421574688),(754,846820508149536170097108516951),(757,53330676416541),(760,16107266076),(761,1013428677374484683),(765,1116991675178483832),(775,128657558388842),(783,83572145831960),(788,123709487775768),(798,123314123386405015691821122),(801,436897546527571997),(805,436893148481060893),(809,75263934260707022521090102),(817,13355924648408021327914),(818,136353871380600),(820,100064820248630),(831,119856029548634),(832,123154564431968),(834,106114953126033),(836,1026919683100868776),(842,119861331804371),(844,136348703965304),(848,8892199938323725557814),(850,977395478617530508),(851,113813011087441),(853,75264044999737504878420162),(859,9150548930945954291766),(879,106663970545802),(886,1013429227600052344),(889,8486466157489234174016),(902,94909310780751780942069807),(913,75264044999738604926918859),(914,136349979033720),(915,1085473623337214092),(920,8634112177563386011744),(921,5608458770086332391440),(923,864776896872423488),(924,3506368),(956,1080987070233772121),(958,1026942225639678146),(960,1080987069696835665),(961,21072592925),(963,106115221545105),(964,9187491977384999534737),(966,1540284404713701401),(972,3481959),(975,1026940026280878283),(977,1080983767806124125),(982,15369437304),(983,106664641511558),(984,282280554095039643588122443794),(985,16107888778),(990,123709018415257),(993,8412728729037172129949),(994,3514721),(999,8486484158686758821927),(1001,3416379),(1003,105562378387520),(1004,106115221586076),(1005,68917073748282960456048834),(1006,15906381997),(1009,1117012562409168989),(1012,8412728724089973891266),(1014,16107921623),(1016,131955624083656),(1019,123709823754385),(1022,3449175),(1025,9150593984536427307062),(1026,3416445),(1028,29058629674),(1029,963869287847886934),(1034,936852638154465425),(1036,1396179110161997862),(1037,113258959781966),(1040,16711983288),(1042,123159933321309),(1043,131957301846209),(1044,238051448553519),(1049,7158205996492928401542),(1050,103916265373852),(1051,15101264077),(1054,29922832695026112912244742),(1057,3416435),(1059,1666398390298755127),(1061,108202661326189092844003375),(1064,117659959230603),(1068,8634085150470546735193),(1069,13208332681419566997542),(1071,13208332681418425950255),(1074,62266321312731439733334087),(1077,8486511180284925698087),(1080,136904567431383),(1081,1080969473349263407),(1083,120409409241152),(1084,927847086018789423),(1086,105563585773629),(1090,8412728726839155589314),(1091,9187505493132019597506),(1092,1558304301452582991),(1093,8412728729038447247554),(1097,8634112159971199967296),(1098,118210386018368),(1100,8855306451275415355536),(1105,13892665478),(1106,15101239507),(1107,247607957162471252242194317318),(1112,136901546647641),(1113,12953493680),(1114,1080970025589129360),(1116,62871522074278510919254150),(1117,62871522186868501603516555),(1119,106114483200145),(1121,9150454358654328406168),(1122,9150454355355659108504),(1123,8892357587952331268290),(1126,436899197137535038),(1128,1558304301117038671),(1130,16107921591),(1132,12953518253),(1133,15101296841),(1145,1026919682631098536),(1146,123708816728209),(1148,65893098771575326854807584),(1155,8486331036855090659496),(1162,1058469622188753101),(1163,1896078671618916402),(1165,136903225057464),(1166,100066095317046),(1167,132504104575133),(1168,15101239504),(1170,123709488259280),(1177,16617195862012035674647215093927985158),(1179,11806461178467313950752),(1182,170436718387255),(1186,30225580708309479234822183),(1187,136902151110809),(1188,117269494144196338226946082),(1190,122105197422654854925770786),(1193,927820697337643055),(1195,136903694680181),(1197,8634067138824709456076),(1202,1080947483116838945),(1204,170432020283447),(1208,132504104698001),(1212,132504104665233),(1213,106114214731921),(1216,106115020071065),(1220,8892357587952868163778),(1222,106115221594269),(1225,172627016982570),(1228,123159731847264),(1229,123160000249952),(1235,8412728726288862822557),(1236,119861196963930),(1246,131955220938799),(1248,118210520572042),(1253,120410348306460),(1254,810742502202212376),(1255,213862662881379),(1256,864790096045736000),(1258,68917073743778261719703746),(1262,136904298914000),(1264,9150287705671201398812),(1265,5756068774016036118561),(1266,121510666248348),(1267,282281160255261575416230772770),(1268,1053955572166901807),(1269,6826115059173484216454),(1270,9187505475537685807239),(1272,119857237205085),(1273,981897978128842799),(1276,1974499),(1282,15101198425),(1283,123709689503900),(1285,14832812243),(1286,8412728724089973784721),(1290,1630362445917470767),(1294,8412728725739174199490),(1296,873799495061684358),(1300,238051448447005),(1303,68917073748282960992985282),(1307,14631510227),(1311,1053941280395296874),(1314,927840490828922958),(1315,8486430115490425069607),(1320,136905372475561),(1322,1053942371987087403),(1324,5756032745219017154593),(1325,702645114417979425),(1326,125903745703983),(1327,1035926881885814886),(1328,810742502202245148),(1329,9150620988537844391975),(1330,1008919575893114927),(1332,8634112112688173015079),(1333,106115489980561),(1335,106115489964177),(1340,8412728726287990104209),(1341,8412728714190879137937),(1342,128653397639274),(1343,1053962166686457949),(1345,123155839500384),(1350,136902151151773),(1356,9187564041576979857602),(1362,11585672299650516713519),(1364,131957099192363),(1365,1080963428250927248),(1367,1396172513092231215),(1371,9150598488137800417432),(1373,981883686357368922),(1374,131953476337832),(1378,16107921542),(1379,1116978477548707933),(1380,927827291655610446),(1384,136902151053457),(1385,7600761203479598972961),(1387,8043465042452072341537),(1389,1080949682677227553),(1399,936854836976165004),(1403,1035941173657387055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400813 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae4035821f00d9 0x67425a405b804e 0x1324037852b0a9e 0x14bc01383f5010a) (w 0x263401c406580d2 0x26403281cf04b6 0x14b403780848073 0x88c12b80d1039e)) (q (w 0xcac01c821b0442 0x15c40f5835b064a 0x26401386670d8e 0xfec2c780690a5e) (w 0xc431186d300b6 0xd4034856d0d6e 0xe609a80590bfa 0x287202dc9d50805))) (q (q (w 0x16c3e183d50616 0x1af4364803900b7 0xc42c785b68073 0xd448e807d07f6) (w 0x17f41b5804b0d36 0xe601c86bf00b2 0x100c1e988c70d9d 0x19620386c90d7a)) (q (w 0x19401c80751239 0xd6c499835c8073 0x1b1c1fd858f008e 0x247400780350cce) (w 0xe3416b86530062 0x17f41b58385110e 0x24c361803900b2 0xe403186c90d7a)))) (q (q (q (w 0x103c35589a68073 0x1661e88008808f 0x1d0a031c79907f9 0x8c047406587c2) (w 0x24444a4005800a 0x5c15b83688047 0x2e41cc401780be 0x1a42d086dc80d3)) (q (w 0x1f44cd40698236 0x18c405486548107 0x1ce26080728113 0x22e22889f90d9d) (w 0x236459818d15b5 0x182a047c1fb0e25 0x5c40c540a18e66 0x2f63f18750814b))) (q (q (w 0xfea036c1d900d9 0x124c2e040d1884a 0x95c0dd87d881b7 0x5fe10f887c826b) (w 0x12620c5c3bf0625 0xca426984e109ea 0x1dc1cd419d8332 0x6ae10f84d2833f)) (q (w 0x108c07181a10525 0x87c12541b58852 0x64429341b7806a 0x149c0c8817483d7) (w 0x68429342198d92 0xa7c3ac41a181c6 0x87c244803f0906 0x38407180dd13a2))))) (q (q (q (q (w 0xa7c01f422b806a 0x134c3644231806a 0x8ae115875c8473 0x9060cc821b0969) (w 0x98e11582071041 0xa6c2058323092d 0x130c265836b0aba 0x120c3ac83ed04fa)) (q (w 0x3843ae848514be 0x9ce26a80e301ba 0x156c13981eb0381 0x121452f80ef020a) (w 0x1b2407180dd01c2 0x122401f822b002a 0x297435641eb8eba 0x7aa139c75d0912))) (q (q (w 0x98c4bc8765039e 0xbd424486ad047e 0x8ac00a86c90eba 0x20640dc426384e6) (w 0x108c0e781c10322 0x4142ad80ef0852 0x374070848514be 0x1224356823f01c6)) (q (w 0x8ac00a86c90eba 0x1eb40ee81ea84e7 0x8fc131863504e6 0x1b2417a84890d5a) (w 0x7ae115875d002a 0x7ae0f5839f0e2d 0x5436481790341 0x68601a803f0456)))) (q (q (q (w 0x134c0da42638912 0x86c190840706c6 0x1e410688c30f0e 0xa0406e827d01c6) (w 0x8ac0d080150d92 0x7ac3a3826310e2 0x73c10c4273873e 0x68400a80350f0e)) (q (w 0x282c0da42198456 0x9f410c8321080a 0x7ac3a380150502 0x98c139822b073e) (w 0x101c1b58504836b 0xd4140827d0642 0xe7c38b81eb0e8e 0xb1c52f82731016))) (q (q (w 0x98c07180dd01c2 0x6d400a823881bb 0x68406e8a6b0436 0xc2417e40dd8456) (w 0xd406840e181ba 0x298c1b8886a81c7 0x156c1ad8803038e 0xfec08281910b1e)) (q (w 0x155401f85d10826 0xd424a8491091a 0x245a0d0c27b0062 0x15fc20583f70332) (w 0x17cc16a41b58b56 0x22943f441eb85fa 0x8ae06e826d0433 0x101c202888b0d29)))))) (q (q (q (q (q (w 0x37413680810f7a 0x98e11589248473 0xbf420083ab03d5 0x8e4001801b089e) (w 0xc8c01a82630062 0x83a0f5c48d0456 0x37400a82cd0e46 0x1a54248836505fa)) (q (w 0x1fc03d826d080e 0x374136821903d6 0x155400e874c83d7 0x28dc19a827b068e) (w 0x1ec0f58491012a 0xd1c2aa401d80fe 0x1ec00e85a48433 0x8ae19180e2803b))) (q (q (w 0xb5200ec4870039 0x23344d442398762 0x9fc162833484c7 0x9cc246823884e7) (w 0x266211cc01d10a2 0x7ac191803504c6 0x8e401b83b10576 0x34c06b84f88473)) (q (w 0xb2c167832f01aa 0x8e403c807504da 0x9cc2ba426381ba 0xec4131823900f2) (w 0x266c32585a88473 0x25401a809303d6 0x98e11c82fd05fe 0xfec2c7877906b5)))) (q (q (q (w 0x1d40188323006a 0x7ac243826300fa 0x3440184263803a 0x98c13ec28706ce) (w 0x98e00e8323006a 0xd9c01882870455 0x162c084422b803a 0xbfc140c74d006a)) (q (w 0x8e4115848705fa 0x682142c1eb04c6 0x121c0d0c335068e 0xc8c14288a300fa) (w 0x98c51b801d03d6 0x26642b089a8850b 0xcbc0f580350502 0x1a9c1318285090e))) (q (q (w 0x22e2115c2390456 0x1f44cc84b101a6 0x9e4174827300f2 0x7ac136803705aa) (w 0xcd211cc48d0456 0xd9c00d80a304f6 0x6e248823905fa 0xc8c01a827d05f9)) (q (w 0x6e00d83b1003a 0x6d4209830914b1 0x9b401a87af0d02 0x174401381eb0646) (w 0x123404980950922 0x37400e822b0036 0xc3410c83088147 0x28210cc0dd04da))))) (q (q (q (q (w 0x4dc10c8a5b0112 0xc8c018835b06d6 0x163c051807500fa 0x7ac01a809307f6) (w 0x6c2438491003a 0x126c10b40898456 0x1bdc3a2874b0e92 0x1362051c1050a9a)) (q (w 0xc3c032837d05c2 0x165c191826d01c2 0xb6c056803507f6 0xd40518a5b0432) (w 0x9c0f5807900d2 0x121c2468491003a 0xbe401a8495007e 0x28dc115801b05f6))) (q (q (w 0xcbc0d040658112 0x129a051c4870646 0x12c406b81b50432 0x19404889c11332) (w 0x22451b80a300fa 0x123424385d10036 0x7411580270922 0xd4136832303d6)) (q (w 0x7606e81ae8037 0x1e7a032c187097d 0x3743f4408981ba 0x38606e88848147) (w 0x15420c3c0dd118d 0x3744c441a181ba 0x6d606e877c835f 0x1a220f5c0dd0d55)))) (q (q (q (w 0x374506421981ba 0x8e606e87da8457 0x103a131c0dd13d9 0x37453d427381ba) (w 0x9f606e88f284f7 0x222a11ec0dd0479 0x3743e1428181ba 0xa1e06e8316850b)) (q (w 0x29e214dc0dd09f1 0x3740a242a381ba 0x40606e8100828b 0x13f2159c0dd09e1) (w 0x37408e42b581ba 0x7ce06e81f2823b 0x48a15dc0dd0a1d 0x37425d412381ba))) (q (q (w 0xb1e06e8318858b 0x2a62165c0dd0831 0x3741c742cd81ba 0xb5606e8414859f) (w 0x920edc0dd03b5 0x3742a4402581ba 0x16e06e805a85af 0x12023c0dd008d)) (q (w 0x374517400581ba 0x27e40d6850881bb 0xa140d741ad84ae 0x6be13a827f04f2) (w 0x4cc25f848510d5 0x1d2c0b5817d007e 0x1d2a0bec015006a 0x86c14f42798bb6))))))) (q (q (q (q (q (q (w 0x149413c803e84ff 0x142213cc035020a 0x12e40c8819913f2 0x964104825b0436) (w 0x1d2c01f82790caa 0x122400a86c5006a 0x5f63a6803f82fa 0x10da036c21f00d9)) (q (w 0x1a7c11f80ef00c6 0x98424286ff0912 0xd41fd406384ce 0x18e03187048413) (w 0x18e031807f0d75 0x1bba11fc36b0041 0x994130806301a2 0xf7c4ad4063806a))) (q (q (w 0x98603d829681a3 0x4cc23082f507d6 0x99e088883c84cb 0x8c36c843509a2) (w 0x13423083eb1326 0x13c17a82bf0a1a 0x16c408285250ab6 0x12fc236814707ee)) (q (w 0x99435c813301de 0xfaa0a3c0350dc2 0x99617a84610266 0x10a0b4c17702d1) (w 0x1f43924043856e 0x9e61be847c82ef 0x147213ec14d04f9 0x92c0a4816d034e)))) (q (q (q (w 0x75c11b81a502ea 0x3820d2c0630172 0x245407041a78fee 0x140a078c0f10242) (w 0x1b43bb41218156 0x144a036c6e50d9e 0xa5e031804f009a 0x304063885b0d0d)) (q (w 0xb418280a0856f 0x412016c03501fe 0x82c1254105806a 0x2af216ec0350dca) (w 0xd40ba42e1917e 0xbae01a855282eb 0x1382177c03508f9 0x2b6c15842f5806a))) (q (q (w 0x75c09042f98f46 0x1d343bc82f885f7 0xbf601a835285f3 0xe9c11580a30641) (w 0x115420388371236 0x922184c397040e 0xd40e14249806a 0x71601a81c48387)) (q (w 0x71a0e0c0350381 0xd426541c7806a 0xc3601a83f08617 0xfda187c03507e9) (w 0xd41fc4313806a 0xc6601a83fc862f 0x144a193c0630a35 0x18c000432f80c6))))) (q (q (q (q (w 0xb9e03182e68003 0x3aa19ac035126d 0xd423840eb80c6 0x42601a81088687) (w 0x9c21a3c0630b7d 0xd42e2427180c6 0xd4601a84b6869b 0xa0a1a9c0630781)) (q (w 0x18c4534283806a 0xd96031894486c7 0xf0a1b3c035097d 0x18c266436980c6) (w 0xe3e01a84ea8717 0x13da1cac0350c85 0xd41f44399806a 0xdee031837a8737))) (q (q (w 0x14321cfc0630c79 0xd428f43ab806a 0xece01a85208763 0x92a07fc03501fd) (w 0x18c04d424b806a 0xf0601a854a8137 0x59a1e1c03509a1 0xd40e9416780c6)) (q (w 0x52601a814883a7 0x85e0318035042d 0x10ea1e6c063085d 0xd422943d5806a) (w 0x6fe01a81be87b3 0xeda1efc0350a31 0xd41a7406380c6 0xede01a856e869f)))) (q (q (q (w 0x167a032c03500c9 0xd42ea43e1806a 0xfa601a855887cf 0x16221f5c0350ae1) (w 0xd402943f1806a 0x67601a819c80a7 0x9e21fac0350899 0xd40d24279806a)) (q (w 0xd601a806c834b 0x1b6082855b0389 0x19721fbc0090805 0x1cc0ba43f9815e) (w 0x543504073861e 0xa361f6828c861f 0x982066c0150199 0x5446143fb802a))) (q (q (w 0xb5e16b82cc87fb 0x2312107c015041d 0x66c11a4401802a 0x103e26986b88337) (w 0x1b3437180f50ee5 0x100c11c840681eb 0x105616184a28473 0xcca20cc0750b49)) (q (w 0x1b8a199c2230286 0x2dc31b44238266 0xcbc28b44258c22 0x10a624485a4865f) (w 0x540c885930fad 0x9b40678355030a 0x180c03b805c885b 0x19a202ec81b0096)))))) (q (q (q (q (q (w 0x52c216805d0a02 0x4e424680d9029e 0x4a421485c1027a 0x87c404405d8196) (w 0x36610f84ce8197 0x3e631d80f90965 0x129a094c1990d9d 0x54116846313f2)) (q (w 0x4f60c685728273 0x6b41fe414b94b6 0xe6209cc14b0272 0x52e1f689e1104a) (w 0x24403e83bb0cfd 0x4e412e814a829f 0x1f42344139815a 0x4e605681390126))) (q (q (w 0xdf40a5c4c30781 0x4e400a802702ee 0x27840a5866082ef 0x9c056813902ee) (w 0x156c5574139802a 0x5de0cc81c68297 0x5d20d6c7870b81 0x72e0cc84d30396)) (q (w 0x97652d80910961 0xe6c19181cb0309 0x19fc0a78015004e 0x24410c82b90126) (w 0x2b4403e8a8d117e 0xf6c53042198272 0x4e4568807d011a 0x23612e8219015a)))) (q (q (q (w 0x156c09cc0ef02ed 0x10e41f682da8433 0x18a4318408d811a 0xb6e046858284bb) (w 0x8941df84d306a1 0x5401387350caa 0xb6c04180cd011a 0x86408242db811a)) (q (w 0x16ac245857f0433 0x9c06784510b0a 0xdac1e086ec86a3 0x16414984030982) (w 0x9b413583110396 0x7447a80cf019a 0x540138351012e 0x1f416d808d04ba))) (q (q (w 0x100c0e5800886a3 0x281c45d831501c2 0x24404a83110066 0x9c1a8800b006e) (w 0x19721a8c2db002a 0xe662fb83c7090e 0x85c1288aab0fb1 0x100c0d0838505ee)) (q (w 0x101a128c60d02ba 0x241a280a305ca 0x72c1cc80a904a2 0x540138091012a) (w 0x2c1a8808d04ba 0x1972128c2db019a 0x25a172c6150152 0xb1c04b40dd81ba))))) (q (q (q (q (w 0xb940d080dd106e 0xd4416d808d04ba 0x2a432640dd84a2 0x23412e80dd0c06) (w 0x55c14940dd86a2 0x1bb40ee830b0696 0x9d4134836b070a 0x9c137826d04ee)) (q (w 0x334046825d002a 0x1f4069415785b6 0xd8a149c15d1132 0x854267812b0262) (w 0x3c095c1050a4a 0xa4c106810701a6 0xbdc10d8015098e 0xa4e15385d302ba))) (q (q (w 0x3e00781070255 0xa4c34c87630bf6 0xbdc10d822d045e 0xdac1c280e1035e) (w 0xd34332410782ba 0x61c25082f70436 0x101c1da83d300b2 0x55c02d81070806)) (q (w 0x54013825101ba 0x3761a8815d05b6 0x24407081af0f65 0xa141e88416820f) (w 0x41c201840700b2 0x1224172405b80b6 0x55c046825d00b6 0x16e16d80dd0b82)))) (q (q (q (w 0x7441a814d13d5 0x1f43c38a6b02f6 0x3742e0815700b6 0x40202dc01505b6) (w 0xb2c2e5843d0926 0x740bd8573070a 0x2360d38402803b 0x9405180cd0689)) (q (w 0x961c384070806 0x33c1cd83230309 0x33c3d784a68147 0x40628a811c81bb) (w 0x192202dc07900b5 0x2a602a85ff0152 0x75c12482110381 0x9c032887902c2))) (q (q (w 0x4142ad82a70ada 0x16a40558164820f 0x16c04a809310ee 0x994371411d80fa) (w 0x55e0bf84d28257 0x61e02d807900d1 0xa3444a41a78b06 0x47402d80791352)) (q (w 0x4760c38091034e 0x17c030811f0055 0x16c05486288057 0x2d42ab406180f2) (w 0x1f402d87d7001a 0x3608e80610122 0x16a418580590809 0x2254332806b0156)))))))) (q (q (q (q (q (q (q (w 0x18a403e805b00fe 0x1e4203838506d6 0x19241f386e880b3 0x384174802a80c3) (w 0x101c135807d0706 0x16603c80590622 0x34c05582a314c1 0x16c3eb80d701aa)) (q (w 0x2d6314826900fa 0xc6c05a837f0fe1 0x1e402c831f062a 0x197202cc00d023a) (w 0xc7c37280b58156 0x16402d80910c52 0x16e03c811d001a 0xe0c070803b0055))) (q (q (w 0x2c03e83d7080e 0x474006805900b6 0x134c12183e8801b 0x38403f83548077) (w 0x1662028403062a 0x24c33f80cd0145 0x72c0a7807d0122 0x24403e807f0cd2)) (q (w 0x35c06e405b8126 0x3bc0eb806c8147 0x12442e0857f02ca 0x34e03e8669092a) (w 0x24c0b281a50cfd 0x34c40d80bf0ad6 0x1fc334805b0046 0x2fe2e0807d0122)))) (q (q (q (w 0x8dc2ad82f10389 0x1e421c810503ae 0x17402d8023017e 0x1f42c180910cd2) (w 0x5c015402380fe 0x196c03a8a7c802f 0xfb437181030166 0x8bc4bd8a3e8167)) (q (w 0x28fa05fc0b3045a 0x2fc129803d1302 0x1453e403d8166 0x6d4352400591b2) (w 0x28fc03880a7000a 0x2fc129870311b2 0x28fa002c03d0166 0x94c00281ff117e))) (q (q (w 0xd7a002c0b3017e 0x4c02f82ff14fe 0x8243e280910b56 0xfb400688590126) (w 0x25c43b74005800a 0x1600280b3013e 0x1dba009c2570165 0x8b41178a3f02aa)) (q (w 0x2cc05b86390026 0x1dba009c0050c26 0x80c0ff8a3f123e 0x184c05b86390026) (w 0x1dba002c0b3000a 0x184c05980330e4e 0x196c05686390162 0x18e403a85ab000a))))) (q (q (q (q (w 0x16002865b015a 0x4e39e83bd0212 0xbbc03a860f14fd 0x6ec51f403d800a) (w 0x54412b84e9052a 0x1dcc103894704ae 0xdac03c872d06e2 0x54c2e0403d807a)) (q (w 0xd7415082ac80e3 0x27e1e28353073e 0x29e04a807d0b55 0x1dba059c0050bb9) (w 0x12143b740b7890e 0x1cb442c80410ece 0x2dc38d803d07da 0x1dba053c0a7017f))) (q (q (w 0x14177836b08ae 0xddc4ab838a81a7 0x4c17782a506d6 0x804546865b077a) (w 0x1cf415385df0eae 0x1401e8639014e 0x184c0c1853081af 0xbfc182876f147e)) (q (w 0x1cf41de801301a6 0x35c05b871b014e 0x4c011865a8027 0x2ca009c3ed017e) (w 0x18e4009877306fa 0x24c39e40a7807a 0x1dca053c65b014e 0xf431c801304f2)))) (q (q (q (w 0x4e05383c9000a 0xbaa01ec04b0b81 0x6440f840a7843e 0x2ce077884b038e) (w 0x179205bc48f0b81 0x2fe18987fd07d6 0xc5c421812905a1 0x35e19483f281a7)) (q (w 0xa7a06ec21d0495 0xc9c2d740e1843e 0x131c3b141038822 0x4760f481208213) (w 0x47e0e7817f0495 0x4862a3815f0505 0xd5a06ec0dd0c8d 0x59a094c301078a))) (q (q (w 0x4a40ef851d06f6 0x54e1ce8776829f 0x57e173853d0a39 0x130423584090371) (w 0x596097853d08f2 0x59e0828aa90195 0x60e1de821d0acd 0x4be097847908d5)) (q (w 0x61e32c82b30c6d 0xa2c21884d70081 0x61c3a441a58816 0x18ec0f482dc830f) (w 0x6be0f28768834f 0x6d6210841f0675 0x28fc55d834f1489 0x15b411f82ee8377)))))) (q (q (q (q (q (w 0x13920e0c2a70bbe 0x10f414041df8556 0x119c32741f18806 0x13fc39f41ff8e36) (w 0x80e1d383908403 0x846103829d0611 0x7fa096c12d0ee5 0x7fe40285950fa6)) (q (w 0x8e414081eb0809 0xb2c1c9828083d7 0x236c190422d83e2 0x143a54237880a) (w 0x1ce1918072800b 0x40a009c0130e95 0x88425c40c7818e 0x247c52f4103832a))) (q (q (w 0xf3c0218280832b 0x7fe0ff87108087 0x96409281b30419 0xc7c0c683a104b6) (w 0x49616b82b3002a 0x602880010a51 0x4a028c4950b81 0x123424a85c10b0a)) (q (w 0x33400d81848443 0x1234248801b8ba2 0x1f3c0e342218442 0x3f20e3c199002a) (w 0x13ec0ca4243833a 0x1da41b5865914a2 0x65639d84ff08ce 0x962124c1cf0389)))) (q (q (q (w 0x4cc1b3816b04fe 0x884243842684a3 0x3ae0cd80ea84a7 0x15fa0cdc0750afd) (w 0x156c03e825d8272 0x37c1c44265820a 0x9942e040df8202 0x4142ad81c68203)) (q (w 0x63403a8572838f 0x802132c09307c6 0x2f60a980bd06e2 0x6ba0a9c2530e39) (w 0x19720d7c2090b1e 0x9a639f83a300b6 0x72c0d780fd0fda 0x54e3a6877702a6))) (q (q (w 0x6be228807d019d 0x2b2213cc0751035 0x9e40fd82ef0126 0x6be00a8095035e) (w 0x193c27d82950661 0x16041d1836b0f02 0x1f140d787110402 0x141c16941af8412)) (q (w 0x1da41038435088e 0xa2c3c6863a83f7 0x7ec3b482090b1e 0xc4c2d887ed01fa) (w 0x54c0d7848f0b82 0x38a0fdc2530396 0x4142ad828b0166 0x1da4059c3130b62))))) (q (q (q (q (w 0x6bc0fd826901fa 0x54c24785c104a6 0x20c07b40e38396 0x1c4c05980fd0b06) (w 0x123c2e080e30e92 0x120c24581cb04a6 0x38e2a284508107 0x38a07bc0751589)) (q (w 0xe5432e40e3802a 0x38c04980f70ef2 0x16c0ff40e38396 0x222439f4153862e) (w 0x1f1405e80fd02a6 0x2f600982090b2e 0x1cfc0a9c4670cb9 0x41429282090b2e))) (q (q (w 0x251a0d7c2a70bbe 0xa5455e41fb8d0a 0x7ec3c0851106d6 0x81c4a3825702a2) (w 0x2b441704151951a 0x3f40a8809d0f02 0x1f140d78a8d00b6 0x38c05e80130412)) (q (w 0x195204ec08304a6 0x2f604981051452 0x94204ec09d0e99 0x291c12840e381de) (w 0x3541194151802a 0x63404a825b0366 0x99404983e312e2 0x205206ac0fd04a6)))) (q (q (q (w 0x27344b8818d050e 0x24c09a8207005a 0x17040c4824f02a2 0x122420981b90646) (w 0x3f406a8a51030a 0x824160858f0f8a 0x4c24280cd0ba2 0x72c041809d007e)) (q (w 0x4f426e402d84a6 0x8243e2805b00f2 0x26042ae88f880b7 0x8c20a8c91f02aa) (w 0x13744b8821b0912 0x4c10487c502a2 0x119c3304151807e 0x14942ef83710ac6))) (q (q (w 0x41415382ef0b2e 0x5444f880fd0412 0x16e01f801300b6 0x5462ed801f0cb1) (w 0x177c12880ef0329 0x165c3e285c10a4a 0x8242448105054e 0xfc016805b090a)) (q (w 0x94c0418013013a 0xfe213802d8396 0x40c07540838906 0x1704097841504a2) (w 0x121424486cb07ca 0xc5c2dc80150d8e 0x3ae44486c2813b 0x4c35f809d007d))))))) (q (q (q (q (q (q (w 0x54129802d0106 0xc3c4a38622807f 0x6e41d9818906e6 0x35436585d10516) (w 0x22c07e8485019a 0xfc21386bf0d8a 0xb404182090f8a 0x165c075801504a6)) (q (w 0x4c35f86c50412 0x5401682530106 0x121c01fc707005b 0x27604980d08107) (w 0x193448f8a8d01c9 0x1bd402d846714a2 0x165c29285df013a 0x4c1048105054e))) (q (q (w 0x9d401f80830906 0xfe016826d04ee 0x8941ca88b10701 0x16e15385df0792) (w 0x20e2fb84670c11 0x41204ec1330391 0x13c06340d18296 0x212c02683c3018f)) (q (w 0x1c7424785c101de 0x414189855b0b62 0x5da06ac0fd08c2 0x4142ad858514d2) (w 0x3ae468876681cb 0xdac20183b505e9 0x52e12889e88207 0x102075c0eb0e75)))) (q (q (q (w 0xa4201415586d6 0xdac05f4029872e 0x8f41e881f6817f 0x1d412e40f181e2) (w 0x3bc531830d0c6e 0x123c2e0819902ee 0x4142ad8015012a 0x7c40aa871c8313)) (q (w 0x3f424785c1137a 0x1da4246818901e2 0x6e20aac03f01e3 0x9bc13b8475019a) (w 0x1d0a0aac18902aa 0x209c23941898232 0xdc19c8033002e 0xe03c8003011a))) (q (q (w 0x1e4001824105ed 0xea4247810101be 0x1db42a188468007 0x123c09c85c0802f) (w 0xc07e8017006f 0xc4c2e481050ab6 0xae400780ce8007 0x424239822f0122)) (q (w 0x209c17184010436 0x9417b823706d6 0x101445a85c101be 0x2424780590806) (w 0x3e00182a70ba6 0x9ec39f83a30cb9 0x962e08003137a 0x9202cc3a30cb1))))) (q (q (q (q (w 0xfc0aa8025891e 0xa5c29540cf891a 0xa240b1836100de 0x13241b2808501da) (w 0xfd4259832b064a 0xd6c1e0830d03ba 0x1db439d81590c6e 0x1c7415b80d50ea6)) (q (w 0x3f424785c1019e 0x156c2d88003001e 0x41418985330b1e 0x55401f848d0412) (w 0x11cc3ee8480801f 0x2c135827500ba 0x3c003c26f000e 0x3bc128876e8017))) (q (q (w 0x17606684bc801f 0x12542e0800f0ed1 0x1be077814a801f 0x1744228819909bd) (w 0x21600a83130b92 0x1702067c0f90eed 0x33c07e40d582f6 0x3c104858f010a)) (q (w 0x119c2f8408581ee 0x1dbc06fc73f0b4a 0x8242cb807501f3 0xa9c2ef81050a4a) (w 0x1f407c4101810a 0x41429282090b2e 0x1f604282a70bbe 0x3f4080800f019d)))) (q (q (q (w 0x3e104858f00fa 0x3bc124400b8016 0x123c45a85c10fb2 0x8b4082855b0126) (w 0x1844247803c80fb 0x8b403e8719010b 0xaec04b407d891a 0x27742508402819f)) (q (w 0x4d427640f9870a 0xda080c397040e 0xa6a01bc1050ab6 0xf7428382f315de) (w 0x2408a845b0456 0xaec1658ad1140e 0x5561c283f6822b 0x55407e80b30e39))) (q (q (w 0x123401b848f0b82 0x3e4121403780fa 0x165c08c86590576 0x177c08285250412) (w 0x1f439d848d054e 0x4540424119806e 0x1f401b87190232 0x7aa003c007091a)) (q (w 0xcda01bc2390726 0x100c202838d0112 0xf3c15781da80fb 0xdc07c807d0502) (w 0x282c2014037845a 0x12bc0dc813509c6 0x174400a8451019a 0xde0038093006e)))))) (q (q (q (q (q (w 0x4142ad81770035 0x1d9c23386588037 0x170400d80ef0f9e 0x165c00a8047092a) (w 0x177c08285250412 0x6e01b8007054e 0x54067801d10a1 0x28fc0c08216803b)) (q (w 0x39412885070eae 0x40400e85c101de 0xaec5688a0708b6 0x6ea00ec037000e) (w 0x2a34139829105fe 0x1e0c32d404785da 0x5407c80d280fb 0x1c01b801b003a))) (q (q (w 0xa444328046810b 0x17041dc8a8d05da 0x2140aa80fd00de 0xdc003801d0052) (w 0x1c1c00dc7690036 0x18e2005c03f0016 0x2a00ec77305fa 0x27409640298906)) (q (w 0x5ac0328161038a 0x24c2e08573027a 0x4142ad81230912 0xd1a01bc015090e) (w 0x13bc19982bd064a 0x196c39e846f010e 0x3f421a844904a2 0x170455280ef00f2)))) (q (q (q (w 0xacc1da848903fe 0x8242cb8317059e 0xa9c2ef81050a4a 0xdc24383130b62) (w 0x3bc128801c808f 0x11c0e481050ab6 0x1844244803c803b 0x1cec2338659024a)) (q (w 0xdc00e87190ece 0xa9c2cb85250bbe 0xa42438209020a 0x1c0a014c00b007e) (w 0x12242e080e30906 0x2c014803d8e02 0xe0419284588053 0x89404381930a82))) (q (q (w 0x196c39e807d0822 0x3ac07180e51096 0x14942ef85b103fe 0xc5c2cb85c101fa) (w 0x7cc08282a70626 0xed44f282090912 0xb5c1668487058a 0xf4023c4d50906)) (q (w 0x2e01f800b0052 0x63a014c04b01b5 0x57445a403d82ba 0x1be2eb85c080cb) (w 0x170203ec13b0b81 0x45c2e0408593d6 0x22607d85c0810f 0x68a04ec15d120d))))) (q (q (q (q (w 0xa442e040cf82ba 0x39653585c081a7 0x1702075c15d05ed 0xbb42e040f982d2) (w 0x406006822881f7 0x5e0bb80ef002d 0x272a08ac0410e39 0x66a08bc6050162)) (q (w 0x4dc08a4119812a 0xfc080800d01ee 0x212a08ac769091a 0xc4c2d8804d018e) (w 0x4142ad80ef0786 0x4142ad8017018f 0x2dc00bc3130b92 0x40408a84610e3a))) (q (q (w 0x120c3b4848d007e 0x4960cd8424822b 0xfc08080c70e25 0x15e02b83d4825b) (w 0x46432c80ad0c6d 0x2b4a056c749003e 0x31c13c80490662 0x4142ad8177025a)) (q (w 0xfc56880950202 0x2b4246846101de 0x12601f8115016e 0x299410c80c7022d) (w 0x40424680b708c2 0x12457b8049007e 0x71a024c48d016e 0x2a3419840ad833a)))) (q (q (q (w 0x31e38883a30c9e 0x2cc39d801f00b1 0x7e56880ad018e 0x123400f84831379) (w 0x40408a8049016e 0x1d4106401f807e 0x3540d68085010e 0x3dc1064049802a)) (q (w 0x3540d688b300fa 0x296a042c1c9002a 0x72404280f70126 0x21601f801f02fa) (w 0x21e52d807514b1 0x278c0a6801901f1 0x3940d68093106a 0x21a00cc09500e2))) (q (q (w 0x25404280190126 0x6600f803f02fa 0x22cc03e827d0091 0x12606a80e5035a) (w 0x1243c083d50e7d 0x14400c817d0eee 0xfc00f81c90202 0x25c45f82628093)) (q (w 0x1c40d688510102 0x37a038c00d002a 0x34c55e407d80ea 0x1c403e8a5b151a) (w 0x4c0e4804901f6 0x149415385df02fa 0x6418b8595020a 0x94200cc03f003e))))))))) (q (q (q (q (q (q (q (q (w 0x4c00c80150896 0x3342844049803e 0x1240c6825b0b0a 0x7c00980190ba2) (w 0x4c07180188093 0x38c0924071803e 0xfc024817d012a 0x1f600f80130032)) (q (w 0x1db439d80570c21 0x1f4024817d01c6 0x4c00c803f0202 0x1c40a84049803e) (w 0x6402481050a4a 0x15fa024c01f0026 0x2c403a86590122 0x94407183a5084a))) (q (q (w 0xfc00a804902fa 0x6600f80130032 0x64425c401f81b6 0x84a024c22302ca) (w 0x24f412b821b02c2 0x156c0bb81990a4a 0x6202bc01f020a 0x25436f40718916)) (q (w 0x2b6a03ec045007a 0xd5404a80a300ea 0x642428093002a 0x12143a6803f00ae) (w 0xd8c11a40818032 0x1c7420a841f0286 0x16e40828525142a 0x102402e4085862e)))) (q (q (q (w 0x15c0068221010a 0x94407480ed0102 0x7c01f80710026 0x20ca02bc019090a) (w 0x98a040c20700ea 0xa7c10d825714de 0x20604a808113c6 0x20452d807d128d)) (q (w 0x8842c28355017a 0x121400980150126 0x7c03880570032 0x22fc14d4081807e) (w 0x9fc12b408595a2 0x12c0504087840e 0x21c56b835f011e 0x16143a680850f02))) (q (q (w 0x4c0068a8d0442 0xa9c2ce8019090a 0x40400f807100ae 0xbe2042c081007e) (w 0x16740408085010e 0x4c02b8485054e 0xfc006801f00e2 0x9c01640138032)) (q (w 0x4e00a80130d7a 0x1a00cc27f01d5 0x6c0074007808e 0x12342488013090e) (w 0x38c2488700803f 0x123400f870300a2 0xb60788012803f 0x7c01680250025))))) (q (q (q (q (w 0xd6c0ee8072804b 0x5c3b681590c6e 0xc012871d016e 0x7c104858f005a) (w 0x404006801308c2 0xe24584830016 0xee2003c0070025 0x122c00340178576)) (q (w 0xe24187070006 0x11e41ba84ab0781 0x170c33180e9030e 0x1cec099825108ce) (w 0x7243b687670e32 0xfb40078037003a 0x165c15385df003e 0x16e408285250412))) (q (q (w 0x4040098003062e 0x72438340078016 0x1c381870101c6 0x2e06d80078006) (w 0xc3b7400f82f2 0x107c1618362803b 0xeac38e84b9027e 0x102410d8233142a)) (q (w 0x19403e84a704b2 0x24c18b85b905aa 0x3b4099801f019a 0x36c00e825101d2) (w 0x960078013000e 0xad404a83ff0085 0x94200806503e2 0xc003809301b6)))) (q (q (q (w 0x14da012c00f0026 0x9ec02e89f30812 0xb600980790266 0x111420486630e7d) (w 0x1d44bd829905be 0x7fc50380790266 0x7412880e7005a 0x16e4003800f0016)) (q (w 0x9400f8013062e 0x12c04140378006 0x7c01681ff006e 0x8242cb82a70bbe) (w 0xc5c2dc81050a4a 0xc00e8025001e 0x11e44f3402d8016 0x264c39f85c30cc6))) (q (q (w 0xa8c1b581090e3a 0x41429282a70ba6 0x6409983170b72 0x6612880e90182) (w 0xee404180090119 0xb400c81ff0096 0x3c012800b003a 0xa9c2ef8317003e)) (q (w 0x41429282090b2e 0x1c21580130006 0x3e00481a08017 0x2e00384850015) (w 0x1c00584850e0d 0x36c1e6814a800f 0x7c3ab865b044a 0x8b4049801b0006)))))) (q (q (q (q (q (w 0xf2005c013000e 0x86c12c8019808a 0x4cc3ec8205099e 0x24c00580db00ca) (w 0x1c00d801f045a 0x5e406d400b8026 0x7600980070036 0x55400d8211002d)) (q (w 0x2c00f8007003a 0xa4309400b8026 0xc00f871b0016 0x5e00980070036) (w 0x96412b82050031 0x36c09984cf0436 0x7c00d80170016 0x11a005c0070026))) (q (q (w 0x1c009800b090a 0x722005c707000f 0x2c242870101c6 0xe00180070e06) (w 0x120c003c0150d9e 0x1c1d781c88017 0xe400581050a4a 0xe00a80030026)) (q (w 0x104442f40078dca 0x4e0ec80d08017 0x120c3b480b7000e 0x1b8200ac4830eee) (w 0x4142ad80030272 0x108420d84a8802f 0x1b8405986d68033 0x2ec000401b8006)))) (q (q (q (w 0x19d4147802f0786 0x212c42f850b0e26 0x4142ad854d01de 0x7608083130b62) (w 0x5e0d58017016d 0x1c7431d80b303c5 0x123400380a70ed2 0x1a200fc0b7037a)) (q (w 0x273c00e40258126 0x1b433a824703a6 0x153423080ef0166 0x6c10f81b5020a) (w 0x7c08080b7091a 0x1da415385df002e 0x14fc008800a803b 0x30c09881d30002))) (q (q (w 0xf0c03682470a16 0x4142ad854d01de 0x118405983130b62 0x6c05b40018202) (w 0x2e246801f0202 0x2cc00080af0c9d 0xe5c31b40018202 0x10cc32c84030156)) (q (w 0x4605b80930002 0xe5c31580b30c6d 0x73c48d82850806 0x9cc43981070bb2) (w 0xa9c2b680030576 0xd54246800b016e 0x7c080801d037a 0x1cea00dc015002e))))) (q (q (q (q (w 0x4400d800100b2 0x2c05b821f036a 0x5c15385df091a 0x600a801d003e) (w 0x15b41dd823f0bb9 0x1b6a005c2a70bbe 0x120c0004011833a 0x5610f82148003)) (q (w 0x55a000c48b0001 0x196a00bc0030126 0x77a00dc63905f6 0x6ac372401d870a) (w 0x3cc197401f8006 0xd0c218832d021a 0x4bc20a84ad098a 0x1b8c44985770de6))) (q (q (w 0x6f433586e10dae 0x6418b85b90b62 0xa618985c90332 0xc01d80170021) (w 0x24420c40118202 0xc8c1448358802f 0x6440c983f1083a 0x404122816d063a)) (q (w 0xb60828525071e 0x6f4153856d0069 0x56c012402f8006 0x6442538355097a) (w 0x6f42e880c90386 0x4142ad800d003e 0x36c0008003005e 0x1407086e4804b)))) (q (q (q (w 0x940018001005e 0xdbc1b6815e804b 0x3dc1004035873e 0x4a403c8031006a) (w 0x1dbc31d80510e3a 0x7440ea81b50d1e 0x29c125859d0bbe 0x400f81bd054e)) (q (w 0x1c10f802509aa 0x59c00340258e9a 0x960008025006b 0x2e408d801708ed) (w 0x9400180070e9a 0xde053863a804b 0xe5c20183b50041 0xdc15385df0ada))) (q (q (w 0x860178007004a 0x1e22017c17f053d 0xe5c0e780378406 0x184c057865a8077) (w 0x12f41d68144807b 0x6440378413030a 0x34012801f02ea 0x5c1fc403f8042)) (q (w 0xfc00bc9650c2a 0xc00380c90e0e 0xda021c021037a 0x75c31d8037872e) (w 0x1c1c00b803f039e 0x10c0108025003e 0x2d431d4017800e 0x5c0008166803f))))))) (q (q (q (q (q (q (w 0x65c14b4007800e 0x74414184b91292 0x4c0168718802f 0x12e406281d900a6) (w 0x1ba426181f48043 0xc0cc81ab004b 0x6f4207402d8002 0xb641bd403f8006)) (q (w 0xfc27a82ef06ae 0x25a408581ef0a3a 0x1b8444984c5025e 0x19ac37186dd03ea) (w 0x4142ad82a70b3a 0x135418b85b90b62 0xc4c2e481990032 0x6ac0018001005a))) (q (q (w 0x12e42798a14805b 0x16e437181f51126 0xb201fc199062e 0xa401840118022) (w 0x6f42bb84c1003a 0x12b4012832300a2 0x4400188930332 0x6ac00083130b92)) (q (w 0x1c0c16b803c8023 0x66400a803e803b 0xc08285250022 0xdd402040118002) (w 0x960e48006802b 0x10d4425804f04cd 0xf0c24386d7009a 0x6f422880490062)))) (q (q (q (w 0x156c15385df0ba2 0xc5c2dc83130b62 0x264c077854d07de 0x1b8c09981050a4a) (w 0x9400080030dc2 0x1662014c011000e 0x1c01486db028e 0x401280030dc6)) (q (w 0x15b407a80e10053 0x6f40008003054e 0x27c0e0402d804a 0x1674345874b0a3a) (w 0x87c0da82090b1e 0xb240b7816d0bbe 0xa9c2b682a903a2 0x130404f8380807b))) (q (q (w 0x147400b81b90e26 0xf425c80c50322 0x6f42288031090e 0x8242c7859d0ba2) (w 0x6d4008802d000e 0x5bc0b685df043e 0xaa40e880250592 0xa400082a70ada)) (q (w 0x1d2c005873c8063 0x1c4c0058710807b 0xf425c80c5002e 0x6d41548031090e) (w 0x15b4003802d043e 0x9400082a70bbe 0xdc31c400b8052 0x73c14f87030c26))))) (q (q (q (q (w 0x87c05382a9049a 0x94014800b005a 0x4153856d0022 0x444024883c8017) (w 0x13421a884b009e 0x264c1e184870dae 0x9409983ef01de 0x4400380030dc2)) (q (w 0x156c2a682a70bbe 0xc4c2d881050a4a 0x1408083170b72 0x1b200bc00b0002) (w 0xc6077802d848e 0x1400b80e10049 0x1dca002c00b0002 0xb41f740138026))) (q (q (w 0x82009c0ef0026 0x1844243831f140a 0x1db40df821f02e2 0x4142a680130ece) (w 0x1c01482090b1e 0x1400580110002 0xb5c0174013804a 0x1c00186d50dc6)) (q (w 0xec06840178002 0xb5c3b3801d0036 0xc16b817f053e 0xa9c2b68011000e) (w 0x9400980170002 0x6fa008c00b000a 0x4438187010062 0x140128013002e)))) (q (q (q (w 0x1c24280010016 0x83a002c6cf0003 0x1ec10740078122 0x4600184228017) (w 0x4e028848d0069 0xef41ef809b0561 0x14d410e85eb0a06 0xa9c2b682090f8a)) (q (w 0x1d0c3928661002f 0x6e11387630d2e 0x1a0200ec1330195 0x121c009402180f6) (w 0x1ec04a820e8027 0xa603b8068804b 0x7401e402d87f6 0x117c010401d820a))) (q (q (w 0xa401680990122 0xb60fe84da8043 0xbe03b87790081 0x18c2018c01304a9) (w 0xbc07e403580ee 0x1b3c38e876900fe 0x36c017c0130002 0x446a86ce806f)) (q (w 0x1cfc15f81828077 0x2aa4048865d0076 0x1ec2d2848b0ede 0x1b9438e8037005e) (w 0x4c00080030d9e 0x254044402f8e9a 0x1c1c04982dd039e 0xde00080030d9e)))))) (q (q (q (q (q (w 0x2ada005c0910015 0x1ec2d2403d80ee 0x54c3b7403f8122 0xdc05b803f0e7e) (w 0x177c0828525000a 0xde1048597054e 0x206c2bf83b101f9 0x1ec2d5807f0cfe)) (q (w 0x4c048827305fe 0x10e1838648807f 0x165c3e9880507f6 0xc36d8209062e) (w 0x1dc0d38776808b 0xc03d820f0122 0x16002803b008a 0x165c00180430db5))) (q (q (w 0xc5c40287d30412 0x82c090865c8087 0xbc00182bb0086 0x16002803b006e) (w 0xbe009800310f1 0xdc00980051379 0x148c36d40058e0e 0x1dc01340378c92)) (q (w 0x11603b80548077 0x1c014c0030051 0x18ea023c02700f6 0x1c32e80770156) (w 0x9c00186e500f6 0x82024c001000a 0x8600080270006 0x1361a0810307d5)))) (q (q (q (w 0x17a00fc01f0dc9 0x13a4093838d0456 0x281c015404f89ce 0xcc02783a70456) (w 0x1dc15d822d1442 0x138c3c4402b80f6 0x1dc00f4033874e 0x401380030576)) (q (w 0x7e00280490042 0x401380b7007d 0x1764017403f8042 0xcf40e7800310e6) (w 0x15b400f8001004e 0x24c01f8005054e 0x254a017c049000a 0xbc06d809100f6))) (q (q (w 0x7c00080270026 0x2a4312402f800a 0xb4017803f80aa 0xc0248021003e) (w 0x1c1c0008005004e 0x15a4138894c800b 0x7e1648335043e 0x53a017c51d06d1)) (q (w 0x12616482a902da 0x4001857b0d71 0x1462428004809f 0xf62029c1c90009) (w 0x1d44318821f0986 0x7a02ac0030dba 0x29432d401f86f2 0x4c29d40578c26))))) (q (q (q (q (w 0x6e03d801a80b3 0x15b439c87c5003d 0x4c35f82a70bbe 0xc35c86c500a6) (w 0x436986670d8e 0x1b7439b8060803f 0xd24125405d8006 0x1541778ac707c2)) (q (w 0x17403b807f026e 0x7c03d800702fe 0x7e426740078006 0x7e00980030062) (w 0xed4001817f0ad1 0xe84153800b0bbe 0x1418f84070226 0x1982018c0070002))) (q (q (w 0x165c00580310312 0x41410485df0a4a 0x101c0898025054e 0x1c0028001063e) (w 0xe403580dc8063 0x15600080030d72 0x1fc370801501f9 0x189400986d7009e)) (q (w 0xc37480050246 0xc36b85ff0096 0x48c02a80310026 0x11ea00ac007000a) (w 0xf9c19d83cb034a 0x17d407e81730986 0x1fc31b861d0c56 0x7840f381e90692)))) (q (q (q (w 0x5fc125828301b6 0xa9c18c85df0f32 0x5401880130006 0x1409180550016) (w 0x7a419f404f800e 0xc0bf824b0506 0x13c04980150062 0x5600380050246)) (q (w 0x14091844300a9 0x148a00ac015000e 0x1b0c15386470bbe 0x13e00080390da6) (w 0x17da01bc003006d 0x5c430484a501ae 0x156001817f0506 0x1c00a800b009d))) (q (q (w 0x12c2a385f680bb 0x7a403b81ec8097 0xdc02a81b701fa 0x1415385df00ba) (w 0x5402780530062 0xc402c4007800e 0x9a003c053000e 0x400380158016)) (q (w 0x401480268063 0x1a014c031000e 0xd3201bc0010076 0xc1d083b502fe) (w 0xc01b803f000a 0xde0148031000e 0x149431f81230311 0x41405585df0b2e)))))))) (q (q (q (q (q (q (w 0x1ba433082a70e72 0x1c0188029006e 0x2472003c0050006 0x122014c0750002) (w 0xa9c0a4856d0b3a 0x1b1435f80290c46 0xc35c86670d8e 0xb5c01080130002)) (q (w 0xa60298007000a 0x187c2bf83730081 0x3f400980911036 0x1dc242807f1506) (w 0xa4003800505ae 0x16a014c02900f6 0xb140024031839e 0x62c36d4037800e))) (q (q (w 0x92a01dc0030c92 0xa4323821d0062 0xc35c8027000e 0x103436240318002) (w 0xa0c0b885fd0062 0x9c0898647043a 0x1400080030d72 0x33a018c0530052)) (q (w 0x8ec274809d0362 0x120c002403f800a 0x1b8c2c6825e8093 0xc642dd80030022) (w 0x1fc01840118026 0x1d24398885a809f 0x1c4c1ca864e80ab 0x640a7874880b3)))) (q (q (q (w 0x1dc0c880410c6e 0xeda00cc1cf039a 0x15202ec6590516 0x64073805d072a) (w 0xfc1b58059056e 0x92c0b7816d039e 0x13c07e817f0506 0x1e64153859d0006)) (q (w 0x4c18985c90632 0x14c01880490022 0xfa008c0070052 0x6608f8013017e) (w 0x3f2008c0370021 0x3f400c80378076 0x8242cb801100fe 0x1c02980290006))) (q (q (w 0x13401b40118062 0xb416282090b2e 0x4400681010042 0xa400280070062) (w 0xa5a003c005090a 0xe741ac80630656 0x8c07e88030516 0x8242ce858f06f2)) (q (w 0x1b1c33386c3054e 0x1b1436980130d7e 0x200c02040118002 0x1c008808b01fa) (w 0x402980130d7e 0x5b40f0802e8023 0x17ac12582ef02de 0x14441818019843a))))) (q (q (q (q (w 0x1b1c333808b1006 0x1b1402980130d7e 0x1ae400886470da6 0x8e00380010006) (w 0xc35c80170d85 0x8c00086c70cce 0x436280110c8e 0x48c035824a8023)) (q (w 0xe4323821d000a 0xc35c86cb0022 0x11fc07e40178002 0x7843d8800f00ce) (w 0x12d42c78141021e 0x151c10482830496 0xe4323821d002e 0x1afc36986cb0022))) (q (q (w 0x400186b90d8e 0x3e00380050026 0x794370401180fe 0xc36b86e90dba) (w 0x8242c780fd0026 0x2b1c00c8348802f 0x4241778303056e 0x1dc09b80ff00b2)) (q (w 0xa9c2e980fd0026 0x5fc12583190f32 0x47401a40198006 0x643a880238caa) (w 0xa9c2b68053002e 0x660088093001e 0x6a008c011002d 0x5e008800f0032)))) (q (q (q (w 0x8c005c00b001d 0x15b400880170ea2 0x3a008c00f054e 0x4cc0254017804a) (w 0x67a00cc01f00ae 0x24203892113ca 0x14c00c83a1063e 0x4c00b800b0086)) (q (w 0x1c00780110906 0x9a004c051000a 0x2e0008009004a 0x3e00480010029) (w 0x4600080470011 0xc36b812b0db5 0xc7c01e40158026 0x281c0008027001a))) (q (q (w 0x440058009001e 0x14c00a8045000a 0x9c0058483001e 0x2600280010012) (w 0x1ae42418a5501b1 0x140e480010006 0x2e00182610003 0xdbc1b681a905cd)) (q (w 0x1c341ca81290702 0x2c324873702fe 0x4142ce85df0a4a 0x120c36b84d5054e) (w 0x8400186dd00a6 0x4002807f01fa 0x2e00980070012 0x4cc3a5805b0cb5)))))) (q (q (q (w 0x5fc12581cf01b2 0x8424180030126 0x1400481c90016 0x120c00e8052801f) (w 0x2c0048021000a 0x20a402b400b801e 0xb14005400f820a 0xaa008c0050012)) (q (w 0x3e125800f039e 0xac4908033087d 0x3c0068045063e 0x424180150ba2) (w 0x440bf800700a6 0x14004800b05ae 0x600284850006 0x14c24180e10e05))) (w 0x400186d5000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h7 h29 h55 h56 h59 h61 h62 h79 h80 h95 h111 h119 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2400813 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1433,(R (R Z2482 u111 111) u128 128),Z3904⟩,⟨(R u75 (R Z562 u73 73) 75),(R u98 Z1740 98),(R Z2805 u126 126),Z4000⟩,⟨Z964,Z2013,(R u63 Z3236 63),Z4092⟩,⟨Z1222,Z2252,Z3682,Z1222⟩⟩,⟨⟨Z159,(R u62 (R u29 Z1507 29) 62),(R u34 (R u18 Z2561 18) 34),Z3922⟩,⟨(R u77 Z707 77),(R u34 Z1800 34),Z2912,Z4021⟩,⟨(R u82 Z1009 82),Z2060,Z3335,Z4112⟩,⟨(R (R Z1282 u73 73) u93 93),Z2277,Z3760,(R (R Z1282 u73 73) u93 93)⟩⟩,⟨⟨(R Z296 u66 66),Z1606,(R u119 Z2632 119),Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,Z2965,Z4039⟩,⟨(R u18 Z1077 18),(R u34 Z2132 34),Z3495,Z4130⟩,⟨(R Z1363 u59 59),(R u62 Z2341 62),Z3823,(R Z1363 u59 59)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u34 (R u1 Z1663 1) 34),Z2700,Z3959⟩,⟨(R u82 Z912 82),(R u34 Z1924 34),Z3111,Z4073⟩,⟨(R u7 Z1141 7),Z2198,Z3591,Z4148⟩,⟨Z1407,(R u63 Z2385 63),Z3874,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1440,Z2488,Z3908⟩,⟨(R u75 Z599 75),Z1751,(R u127 (R u119 Z2841 119) 127),Z4006⟩,⟨(R u18 Z971 18),Z2041,(R u63 (R u62 Z3267 62) 63),Z4097⟩,⟨Z1226,Z2257,Z3718,Z1226⟩⟩,⟨⟨(R Z190 u66 66),(R u62 Z1515 62),(R u98 (R u82 Z2587 82) 98),Z3927⟩,⟨Z788,(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),Z4025⟩,⟨Z1023,Z2076,Z3384,Z4117⟩,⟨(R u18 Z1297 18),(R (R Z2302 u13 13) u61 61),Z3765,(R u18 Z1297 18)⟩⟩,⟨⟨(R u7 Z306 7),Z1628,Z2655,Z3946⟩,⟨(R u82 (R u65 Z859 65) 82),Z1886,(R u62 Z2978 62),Z4043⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3539,Z4135⟩,⟨(R u75 Z1370 75),(R u62 Z2345 62),Z3837,(R u75 Z1370 75)⟩⟩,⟨⟨Z460,(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u61 61),Z3984⟩,⟨Z922,(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128),Z4077⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2217 u111 111) u123 123),Z3596,(R Z4154 u56 56)⟩,⟨Z1413,(R u63 Z2396 63),Z3881,Z1413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u29 Z1452 29),Z2513,Z3912⟩,⟨(R u79 (R u77 Z646 77) 79),Z1769,(R u127 (R u119 Z2849 119) 127),(R Z4010 u56 56)⟩,⟨(R u18 Z983 18),Z2046,(R u63 Z3274 63),Z4104⟩,⟨Z1235,Z2265,Z3724,Z1235⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1548 u93 93) u126 126),(R (R Z2615 u55 55) u59 59),Z3931⟩,⟨Z792,(R u98 Z1837 98),Z2947,Z4029⟩,⟨(R u29 Z1037 29),Z2096,Z3434,Z4121⟩,⟨(R u82 Z1323 82),(R u77 Z2320 77),Z3787,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1643,Z2681,Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,(R Z3016 u126 126),Z4047⟩,⟨(R u82 Z1113 82),(R u98 Z2161 98),Z3572,Z4139⟩,⟨Z1395,Z2359,Z3854,Z1395⟩⟩,⟨⟨Z497,(R u34 (R Z1729 u2 2) 34),(R u119 Z2738 119),Z3991⟩,⟨Z936,(R u98 Z1948 98),(R u62 Z3191 62),Z4082⟩,⟨Z1190,Z2229,Z3616,Z4159⟩,⟨Z1421,Z2448,Z3885,Z1421⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R u29 (R Z1473 u13 13) 29) u61 61),Z2539,Z3916⟩,⟨Z671,Z1794,(R u119 Z2891 119),Z4014⟩,⟨(R u82 Z999 82),Z2054,Z3325,Z4108⟩,⟨(R u29 Z1248 29),Z2271,Z3741,(R u29 Z1248 29)⟩⟩,⟨⟨Z276,(R u63 Z1562 63),(R u119 Z2621 119),Z3935⟩,⟨Z796,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z4035⟩,⟨(R Z1070 u93 93),(R Z2115 u73 73),Z3469,Z4126⟩,⟨(R u82 Z1331 82),Z2331,Z3803,(R u82 Z1331 82)⟩⟩,⟨⟨Z395,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2693,Z3955⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R Z3092 u59 59),Z4068⟩,⟨(R u82 Z1120 82),(R Z2191 u59 59),Z3578,Z4144⟩,⟨Z1401,(R Z2378 u126 126),Z3863,Z1401⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R u98 Z1735 98),(R u62 Z2762 62),Z3995⟩,⟨Z952,(R u119 Z1987 119),(R u62 (R Z3199 u61 61) 62),Z4086⟩,⟨Z1213,Z2240,Z3632,Z4165⟩,⟨Z1427,Z2458,Z3899,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1437,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3905⟩,⟨Z565,(R u98 Z1742 98),(R u127 (R u119 Z2834 119) 127),Z4003⟩,⟨Z966,Z2016,(R u63 Z3246 63),Z4094⟩,⟨Z1223,Z2254,Z3683,Z1223⟩⟩,⟨⟨Z172,(R u62 (R u29 Z1509 29) 62),(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨Z716,(R u34 Z1802 34),Z2922,Z4022⟩,⟨(R u82 Z1010 82),Z2064,Z3337,Z4114⟩,⟨(R (R Z1286 u73 73) u93 93),(R Z2297 u61 61),Z3762,(R (R Z1286 u73 73) u93 93)⟩⟩,⟨⟨(R Z298 u66 66),Z1618,(R u119 Z2633 119),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,(R u62 Z2966 62),Z4040⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),Z3496,Z4131⟩,⟨(R (R Z1364 u11 11) u59 59),Z2342,Z3830,(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u34 (R u1 Z1666 1) 34),Z2706,Z3981⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z3113,Z4074⟩,⟨(R Z1151 u55 55),(R u75 Z2200 75),Z3593,Z4149⟩,⟨Z1410,(R u63 Z2388 63),Z3875,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1441,Z2499,Z3909⟩,⟨(R u75 Z600 75),Z1763,(R u127 (R u119 Z2843 119) 127),Z4007⟩,⟨(R u18 Z972 18),Z2042,(R u63 (R u62 Z3268 62) 63),Z4098⟩,⟨Z1227,Z2259,Z3719,Z1227⟩⟩,⟨⟨(R Z191 u66 66),(R u62 Z1516 62),Z2594,Z3928⟩,⟨Z789,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z4026⟩,⟨(R u29 Z1025 29),Z2077,Z3412,Z4118⟩,⟨(R u18 Z1302 18),Z2307,Z3771,(R u18 Z1302 18)⟩⟩,⟨⟨(R u7 Z310 7),Z1629,Z2656,Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,Z2989,Z4044⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3540,Z4136⟩,⟨(R u75 Z1375 75),(R u62 Z2349 62),Z3840,(R u75 Z1375 75)⟩⟩,⟨⟨Z471,(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u61 61),Z3987⟩,⟨Z924,(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128),Z4079⟩,⟨Z1182,Z2223,Z3613,Z4155⟩,⟨Z1414,(R u63 Z2399 63),Z3882,Z1414⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R u29 Z1469 29) u61 61),Z2525,Z3913⟩,⟨(R u79 (R u77 Z648 77) 79),Z1777,(R u127 (R u119 Z2850 119) 127),Z4011⟩,⟨(R u18 Z985 18),Z2051,Z3317,Z4105⟩,⟨(R u29 Z1236 29),Z2266,Z3733,(R u29 Z1236 29)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R (R Z1551 u93 93) u126 126),(R (R Z2616 u55 55) u59 59),Z3932⟩,⟨Z793,(R u98 Z1838 98),Z2948,(R Z4030 u56 56)⟩,⟨(R u29 Z1038 29),Z2102,Z3437,Z4122⟩,⟨(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3789,(R u82 Z1325 82)⟩⟩,⟨⟨Z353,(R (R Z1653 u80 80) u95 95),Z2682,Z3951⟩,⟨(R u82 Z901 82),Z1901,(R Z3017 u126 126),Z4048⟩,⟨(R u82 Z1114 82),Z2170,Z3574,Z4141⟩,⟨Z1398,Z2368,Z3858,Z1398⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1730 98),(R Z2751 u125 125),Z3992⟩,⟨Z937,(R u98 Z1949 98),(R u62 Z3195 62),Z4083⟩,⟨Z1196,Z2230,Z3618,Z4160⟩,⟨Z1424,Z2450,Z3886,Z1424⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1500,(R u34 (R u18 Z2551 18) 34),Z3918⟩,⟨(R Z694 u13 13),Z1795,(R u119 Z2892 119),Z4017⟩,⟨(R u82 Z1000 82),Z2055,Z3327,Z4109⟩,⟨(R u29 Z1254 29),Z2273,Z3756,(R u29 Z1254 29)⟩⟩,⟨⟨Z277,(R u63 (R u29 Z1566 29) 63),Z2624,(R Z3936 u56 56)⟩,⟨Z797,Z1852,(R Z2962 u123 123),Z4036⟩,⟨(R Z1074 u93 93),(R Z2116 u73 73),Z3488,Z4127⟩,⟨(R u82 Z1332 82),(R u62 Z2332 62),Z3806,(R u82 Z1332 82)⟩⟩,⟨⟨Z398,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2696,Z3956⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),(R Z3093 u59 59),Z4069⟩,⟨(R u82 Z1121 82),(R (R Z2193 u11 11) u59 59),Z3579,(R Z4145 u56 56)⟩,⟨Z1403,(R Z2379 u126 126),Z3866,Z1403⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),(R u98 Z1736 98),(R Z2776 u56 56),Z3996⟩,⟨Z960,(R u119 Z1990 119),(R u62 (R Z3200 u61 61) 62),Z4089⟩,⟨Z1216,Z2241,Z3639,Z1216⟩,⟨Z1429,Z2459,Z3900,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1438,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3906⟩,⟨(R Z588 u11 11),(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2837 119) 127),Z4004⟩,⟨Z967,Z2020,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4095 u56 56)⟩,⟨Z1224,Z2255,Z3684,Z1224⟩⟩,⟨⟨Z184,(R u62 (R u29 Z1510 29) 62),(R u98 (R u82 Z2583 82) 98),Z3925⟩,⟨Z717,(R u34 Z1810 34),Z2932,Z4023⟩,⟨(R u82 Z1011 82),Z2065,Z3339,Z4115⟩,⟨Z1288,(R (R Z2299 u13 13) u61 61),Z3763,Z1288⟩⟩,⟨⟨(R u7 Z303 7),Z1620,(R Z2644 u123 123),Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R u62 Z2972 62),Z4041⟩,⟨(R u18 Z1088 18),(R u98 Z2148 98),Z3536,Z4133⟩,⟨(R (R Z1366 u11 11) u59 59),(R u62 Z2343 62),Z3833,(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨(R Z405 u80 80),(R u34 (R u1 Z1668 1) 34),Z2707,Z3982⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),(R Z4075 u56 56)⟩,⟨(R u119 Z1159 119),(R u75 Z2205 75),Z3594,Z4150⟩,⟨Z1411,(R u63 Z2390 63),Z3878,Z1411⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z1444,Z2511,Z3910⟩,⟨Z611,Z1764,(R u127 (R u119 Z2846 119) 127),Z4008⟩,⟨(R u18 Z974 18),Z2044,(R u63 Z3270 63),Z4100⟩,⟨Z1228,Z2261,Z3721,Z1228⟩⟩,⟨⟨Z194,Z1538,Z2598,Z3929⟩,⟨Z790,(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z4027⟩,⟨(R u29 Z1031 29),Z2080,Z3418,Z4119⟩,⟨(R u82 Z1316 82),(R u77 Z2309 77),Z3773,(R u82 Z1316 82)⟩⟩,⟨⟨(R u7 Z316 7),Z1630,(R Z2670 u56 56),Z3948⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,Z2994,Z4045⟩,⟨(R u82 Z1107 82),(R u98 Z2158 98),Z3543,(R Z4137 u56 56)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2356,Z3847,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z472,(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u55 55) u61 61),Z3988⟩,⟨Z934,(R u98 Z1943 98),(R Z3123 u128 128),Z4080⟩,⟨Z1184,Z2224,Z3614,Z4156⟩,⟨Z1415,Z2435,Z3883,Z1415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u29 (R Z1470 u13 13) 29) u61 61),Z2537,(R Z3914 u56 56)⟩,⟨(R u79 (R u77 Z659 77) 79),Z1780,(R u127 (R u119 Z2852 119) 127),Z4012⟩,⟨(R u82 Z997 82),Z2052,Z3318,Z4106⟩,⟨(R u29 Z1242 29),Z2267,Z3735,(R u29 Z1242 29)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u63 (R u29 Z1557 29) 63),(R (R Z2619 u55 55) u59 59),Z3933⟩,⟨Z794,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z4031⟩,⟨(R u29 Z1043 29),(R Z2112 u73 73),Z3456,Z4124⟩,⟨(R u82 Z1328 82),Z2329,Z3791,(R u82 Z1328 82)⟩⟩,⟨⟨(R u7 Z359 7),(R (R Z1654 u95 95) u128 128),Z2690,Z3952⟩,⟨(R u82 Z902 82),Z1903,Z3071,Z4066⟩,⟨(R u82 Z1115 82),Z2171,Z3575,Z4142⟩,⟨Z1399,Z2370,Z3860,Z1399⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R u98 Z1731 98),Z2753,Z3993⟩,⟨Z948,Z1958,(R u62 Z3196 62),Z4084⟩,⟨Z1210,Z2233,Z3619,(R Z4162 u56 56)⟩,⟨Z1425,Z2453,Z3895,Z1425⟩⟩⟩,⟨⟨⟨Z146,(R u29 Z1503 29),(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨(R Z695 u13 13),Z1796,(R u119 Z2895 119),Z4019⟩,⟨(R u82 Z1007 82),Z2056,Z3328,(R Z4110 u56 56)⟩,⟨Z1259,Z2275,Z3758,Z1259⟩⟩,⟨⟨Z287,(R u63 (R u29 Z1568 29) 63),(R u119 Z2626 119),Z3937⟩,⟨(R Z802 u15 15),Z1854,(R Z2963 u125 125),Z4037⟩,⟨(R Z1075 u93 93),Z2117,Z3489,Z4128⟩,⟨Z1341,Z2333,Z3813,Z1341⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R (R Z1658 u80 80) u128 128),Z2697,(R Z3957 u56 56)⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),(R Z3094 u59 59),Z4070⟩,⟨Z1129,(R (R Z2195 u11 11) u59 59),Z3582,(R Z4146 u56 56)⟩,⟨Z1404,(R Z2380 u126 126),Z3868,Z1404⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R u98 Z1737 98),Z2795,Z3997⟩,⟨Z961,(R (R Z2006 u71 71) u111 111),(R u62 (R Z3201 u61 61) 62),Z4090⟩,⟨Z1217,Z2242,Z3641,Z1217⟩,⟨Z1430,Z2460,Z3901,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1439,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3907⟩,⟨(R Z590 u11 11),Z1746,(R u127 (R u119 Z2840 119) 127),Z4005⟩,⟨Z970,Z2039,(R u63 (R u62 Z3265 62) 63),(R Z4096 u56 56)⟩,⟨Z1225,Z2256,Z3686,Z1225⟩⟩,⟨⟨Z186,(R u62 Z1513 62),(R u98 (R u82 Z2586 82) 98),Z3926⟩,⟨(R Z723 u80 80),(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),Z4024⟩,⟨(R u82 Z1012 82),Z2067,Z3341,Z4116⟩,⟨(R u18 Z1293 18),(R (R Z2300 u13 13) u61 61),Z3764,(R u18 Z1293 18)⟩⟩,⟨⟨(R u7 Z304 7),Z1623,Z2647,Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),Z1882,(R u62 Z2977 62),Z4042⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3538,Z4134⟩,⟨(R (R Z1367 u11 11) u59 59),Z2344,Z3835,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),Z2710,Z3983⟩,⟨Z917,(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),Z4076⟩,⟨(R u119 Z1162 119),(R u75 Z2211 75),Z3595,Z4153⟩,⟨Z1412,(R u63 Z2394 63),Z3880,Z1412⟩⟩⟩,⟨⟨⟨Z88,Z1446,Z2512,Z3911⟩,⟨(R Z617 u80 80),Z1766,(R u127 (R u119 Z2847 119) 127),(R Z4009 u56 56)⟩,⟨(R u18 Z981 18),Z2045,(R u63 Z3271 63),Z4103⟩,⟨Z1231,Z2262,Z3722,Z1231⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1540,Z2604,Z3930⟩,⟨Z791,(R u98 Z1836 98),Z2946,Z4028⟩,⟨(R u29 Z1032 29),Z2093,Z3432,(R Z4120 u56 56)⟩,⟨(R u82 Z1319 82),(R u77 Z2311 77),Z3774,(R u82 Z1319 82)⟩⟩,⟨⟨(R u7 Z319 7),Z1631,Z2678,Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,Z2995,(R Z4046 u56 56)⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3553,Z4138⟩,⟨Z1394,Z2357,Z3848,Z1394⟩⟩,⟨⟨(R Z484 u2 2),(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u55 55) u61 61),Z3990⟩,⟨Z935,(R u98 Z1944 98),(R u62 Z3188 62),Z4081⟩,⟨Z1187,Z2228,Z3615,(R Z4158 u56 56)⟩,⟨Z1420,Z2446,Z3884,Z1420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u29 (R Z1471 u13 13) 29) u61 61),Z2538,Z3915⟩,⟨(R (R u77 (R Z669 u73 73) 77) u93 93),Z1789,(R u119 Z2855 119),Z4013⟩,⟨(R u82 Z998 82),Z2053,Z3319,Z4107⟩,⟨(R u29 Z1247 29),Z2268,Z3739,(R u29 Z1247 29)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u63 Z1560 63),(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨Z795,(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125),Z4032⟩,⟨Z1052,(R Z2114 u73 73),Z3458,Z4125⟩,⟨(R u82 Z1329 82),Z2330,Z3794,(R u82 Z1329 82)⟩⟩,⟨⟨(R u7 Z362 7),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2691,Z3954⟩,⟨(R u82 Z903 82),Z1905,Z3091,Z4067⟩,⟨(R u82 Z1119 82),Z2172,Z3577,Z4143⟩,⟨Z1400,(R Z2376 u126 126),Z3861,Z1400⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u98 Z1732 98),(R u62 Z2761 62),Z3994⟩,⟨Z951,(R Z1979 u55 55),(R u62 (R Z3198 u61 61) 62),Z4085⟩,⟨Z1211,Z2236,Z3620,(R Z4163 u56 56)⟩,⟨Z1426,Z2456,Z3896,Z1426⟩⟩⟩,⟨⟨⟨Z158,(R u62 (R u29 Z1504 29) 62),(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨(R u77 Z705 77),Z1799,(R Z2911 u128 128),Z4020⟩,⟨(R u82 Z1008 82),Z2057,Z3333,Z4111⟩,⟨Z1265,Z2276,Z3759,Z1265⟩⟩,⟨⟨Z289,(R u63 Z1571 63),(R u119 Z2627 119),Z3938⟩,⟨Z830,Z1866,(R (R Z2964 u123 123) u125 125),Z4038⟩,⟨Z1076,(R u34 Z2122 34),Z3491,(R Z4129 u56 56)⟩,⟨Z1343,(R u62 Z2339 62),Z3816,Z1343⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1659,Z2699,Z3958⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R Z3096 u59 59),Z4072⟩,⟨(R u7 Z1132 7),(R (R Z2196 u11 11) u59 59),Z3589,Z4147⟩,⟨Z1406,(R Z2381 u126 126),Z3873,Z1406⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R u98 Z1739 98),(R Z2804 u126 126),Z3998⟩,⟨Z963,Z2011,(R u63 Z3235 63),Z4091⟩,⟨Z1218,Z2250,Z3649,Z1218⟩,⟨Z1432,Z2472,Z3903,Z1432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
