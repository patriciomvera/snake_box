import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2577395 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102265050841116) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 114912858300615) (lf 64329148424243)) (node (node (lf 9961593105864873558022) (lf 15369355310) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 7852236853) (lf 14832836821) (lf 3326211)) (node (node (lf 14563877001) (lf 131955757547606) (lf 14563877001) (lf 14563877001)) (lf 12550824091) (lf 761947) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 62129454243913) (lf 3424633))) (node (node (node (lf 581639) (lf 12214255646) (lf 581639) (lf 581639)) (lf 62125695688749) (lf 5436416017) (lf 8121131123)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828630) (lf 119311441649815) (lf 3244315)) (node (node (lf 102814874558611) (lf 16241279077) (lf 102814874558611) (lf 102814874558611)) (lf 12685058205) (lf 778327) (lf 3342675)) (node (lf 3825606697) (lf 15638143177) (lf 8855486620552901755048) (lf 3441023))) (node (node (node (lf 614411) (lf 12214255651) (lf 614411) (lf 614411)) (lf 132503030833297) (lf 63228026216531) (lf 1693419988130267192)) (node (node (lf 954862087250813074) (lf 13826023502) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524279119897) (lf 5973385241) (lf 3326247)) (node (lf 10537345169) (lf 11953940565911115726914) (lf 63229100089443) (lf 3539297)) (node (lf 58827831894059) (lf 113813212455051) (lf 1062978719843958954) (lf 119856431841296))) (node (node (node (lf 112710479126669) (lf 15704342563) (lf 112710479126669) (lf 112710479126669)) (lf 102816619602099) (lf 8929188018558074372242) (lf 133056612221114)) (node (node (lf 118207768879251) (lf 16643981379) (lf 118207768879251) (lf 118207768879251)) (lf 16711622825) (lf 1117012018828214424) (lf 3473719)) (node (lf 1482915) (lf 56630151012359) (lf 1892455) (lf 3309933)) (node (lf 1417261) (lf 7315496973) (lf 1974385) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 3288719403) (lf 13960339654) (lf 1666395641519685682)) (node (node (lf 936845489248239752) (lf 133052584837166) (lf 936845489248239752) (lf 936845489248239752)) (lf 16443154611) (lf 16443416725) (lf 3514795)) (node (node (lf 17044376608779) (lf 15369715802) (lf 17044376608779) (lf 17044376608779)) (lf 33539064504349) (lf 6241869853) (lf 3293509)) (node (lf 127005875314855) (lf 5973352521) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 11208302727) (lf 13825064990) (lf 11208302727) (lf 11208302727)) (lf 11215841098488869093392) (lf 132505178595529) (lf 7852679221)) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (lf 101717107957911) (lf 118761685926038) (lf 3359007)) (node (node (lf 120409073868947) (lf 128658296356966) (lf 120409073868947) (lf 120409073868947)) (lf 1548465) (lf 6376087631) (lf 3211609)) (node (lf 12416524455) (lf 50033081294923) (lf 59930565173323) (lf 83572547584016))) (node (node (node (lf 11476770955) (lf 1597475) (lf 11476770955) (lf 11476770955)) (lf 16174686353) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 17044108140551) (lf 14631329882) (lf 17044108140551) (lf 17044108140551)) (lf 12416639157) (lf 103972048106303450790821912) (lf 3326251)) (node (lf 10470228112) (lf 1679561) (lf 133606435250403) (lf 3359079)) (node (lf 90068884478223274941366282) (lf 129206509461643) (lf 62129722712109) (lf 128652524994576))) (node (node (node (lf 2080514059) (lf 16241279011) (lf 2080514059) (lf 2080514059)) (lf 102816619585683) (lf 5973385299) (lf 7315628093)) (node (node (lf 118209782145171) (lf 13825253454) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 12765570287955625001034) (lf 3211577)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 1612345848116068390) (lf 3441009)) (node (lf 4094042157) (lf 14832771277) (lf 1657386792527724592) (lf 10201374744)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 5436465225) (lf 16443662515)) (node (node (lf 3422724115) (lf 13087719478) (lf 3422724115) (lf 3422724115)) (lf 12685058197) (lf 48934106587159) (lf 3244303)) (node (node (lf 32437673615379) (lf 133055537627226) (lf 32437673615379) (lf 32437673615379)) (lf 4094124061) (lf 6241755165) (lf 3342663)) (node (lf 127005875298439) (lf 7047028745) (lf 108807751488355205353373736) (lf 3416479))) (node (node (node (lf 13356032135) (lf 1875998) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 132505178546321) (lf 136905641320661)) (node (node (lf 1220629) (lf 12483076154) (lf 1220629) (lf 1220629)) (lf 101167352135830) (lf 5973401685) (lf 3522847)) (node (node (lf 1286173) (lf 131957099724906) (lf 1286173) (lf 1286173)) (lf 581699) (lf 6376071249) (lf 3490139)) (node (lf 15637815465) (lf 50033081278475) (lf 1630362445917274154) (lf 10939924496))) (node (node (node (lf 909820593553113227) (lf 14362001443) (lf 909820593553113227) (lf 909820593553113227)) (lf 63225610018867) (lf 133605092925651) (lf 136904768684216)) (node (node (lf 30238650327059) (lf 15435874371) (lf 30238650327059) (lf 30238650327059)) (lf 12416639129) (lf 119311441666201) (lf 3211569)) (node (lf 417827) (lf 1876181) (lf 827491) (lf 3178857)) (node (lf 129204227498123) (lf 1679437) (lf 7584194605) (lf 85772107743256))) (node (node (node (lf 5301854225) (lf 100067235512366) (lf 5301854225) (lf 5301854225)) (lf 8929043885775664726162) (lf 7852466261) (lf 208914457788476)) (node (node (lf 963870386017198226) (lf 131955220676686) (lf 963870386017198226) (lf 963870386017198226)) (lf 1414163272303001642) (lf 14832853203) (lf 3391803)) (node (lf 1368103) (lf 118210990497927) (lf 128108608413863) (lf 3359091)) (node (lf 11879686315) (lf 15906480269) (lf 132506789224625) (lf 131951596797976)))) (node (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (lf 11812593834) (lf 7583965261) (lf 16309313715)) (node (node (lf 5570256915) (lf 12214640694) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 12617996333166656798742) (lf 3211543)) (node (node (lf 50031738740763) (lf 15704342629) (lf 50031738740763) (lf 50031738740763)) (lf 12685107373) (lf 121510666338508) (lf 3342667)) (node (lf 8486322024707295297670) (lf 13490512009) (lf 136904835915977) (lf 3539325))) (node (node (node (lf 106507) (lf 16241279006) (lf 106507) (lf 106507)) (lf 16174686383) (lf 1728595) (lf 1117027413064843444)) (node (node (lf 99516339626131) (lf 131953878499386) (lf 99516339626131) (lf 99516339626131)) (lf 31339772813337) (lf 5973401625) (lf 3309861)) (node (node (lf 12684861581) (lf 136355548954736) (lf 12684861581) (lf 12684861581)) (lf 1630403) (lf 193520355475536) (lf 3440993)) (node (lf 32438747504683) (lf 99740291179273090748661770) (lf 130307900137643) (lf 9664225296))) (node (node (node (lf 112709673787531) (lf 1876003) (lf 112709673787531) (lf 112709673787531)) (lf 63225610002451) (lf 120410953375891) (lf 1990843)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 12416622745) (lf 1117012018962530504) (lf 3309875)) (node (lf 1466531) (lf 56630151028807) (lf 1876195) (lf 3359083)) (node (lf 8633913991695816810658) (lf 6241787981) (lf 132507057873069) (lf 95667712540696))) (node (node (node (lf 3154370567) (lf 113261375242286) (lf 3154370567) (lf 3154370567)) (lf 4094074931) (lf 14564368595) (lf 3195139)) (node (node (lf 10330573028832560988180) (lf 14362124374) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103916399648939) (lf 990912328639266970) (lf 3244349)) (node (lf 56628540203047) (lf 127008023044231) (lf 127558852591782) (lf 3539315)) (node (lf 12685025453) (lf 5436465227) (lf 132506722107568) (lf 10469269532))))) (node (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 114363102478534) (lf 63228563054643)) (node (node (lf 1187857) (lf 126455514972206) (lf 1187857) (lf 1187857)) (lf 12416622771) (lf 16443449557) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 133055269191766) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550758555) (lf 6241869853) (lf 3195205)) (node (lf 100617059377319) (lf 5436416071) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 2617434119) (lf 12482723870) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 7583965201) (lf 66528306159701)) (node (node (lf 10403111059) (lf 133053121708086) (lf 10403111059) (lf 10403111059)) (lf 1396146674501730326) (lf 118211661586583) (lf 3391773)) (node (node (lf 120407060603027) (lf 16242221170) (lf 120407060603027) (lf 120407060603027)) (lf 12684992669) (lf 778319) (lf 3359063)) (node (lf 7046832169) (lf 14564270217) (lf 9150634525732254580904) (lf 3473791))) (node (node (node (lf 2885902347) (lf 12215148598) (lf 2885902347) (lf 2885902347)) (lf 11879653521) (lf 50033618214931) (lf 1693419988130136120)) (node (node (lf 954862087519248530) (lf 14362001475) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279021593) (lf 8120901705) (lf 3162411)) (node (lf 1286297) (lf 1646787) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 58827026554891) (lf 129207314784459) (lf 1941613) (lf 9664503824))) (node (node (node (lf 112711552966797) (lf 15704809578) (lf 112711552966797) (lf 112711552966797)) (lf 100617462112403) (lf 8929206032956583854226) (lf 7852630109)) (node (node (lf 100615582834823) (lf 16644595832) (lf 100615582834823) (lf 100615582834823)) (lf 16711622809) (lf 1794139) (lf 3506487)) (node (lf 1417385) (lf 56630687883271) (lf 57731273482311) (lf 3285391)) (node (lf 3288703019) (lf 14027432139) (lf 62129722695761) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 119857237147676) (lf 1204363) (lf 1204363)) (lf 3288719399) (lf 13893189830) (lf 1666395090623021106)) (node (node (lf 1204243) (lf 136351119769646) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 9003002018649834406036) (lf 3547567)) (node (node (lf 32437673631771) (lf 126458467762266) (lf 32437673631771) (lf 32437673631771)) (lf 4094124085) (lf 761941) (lf 3342661)) (node (lf 100617059360903) (lf 7047094345) (lf 66528037642281) (lf 3219847))) (node (node (node (lf 13355786375) (lf 14362001438) (lf 13355786375) (lf 13355786375)) (lf 11216124826914660876304) (lf 114912858284177) (lf 8121131093)) (node (node (lf 14161240211) (lf 113262180548666) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 118761685827734) (lf 3408159)) (node (node (lf 120409073868939) (lf 131956831289446) (lf 120409073868939) (lf 120409073868939)) (lf 1515697) (lf 6376087583) (lf 3359067)) (node (lf 11342766217) (lf 58829174317131) (lf 59930564976683) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 1597603) (lf 11476885643) (lf 11476885643)) (lf 8855234388183685070992) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 30238650343447) (lf 1876035) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 136903762043093) (lf 3506479)) (node (lf 1335331) (lf 1745097) (lf 8634112179769926238370) (lf 3408231)) (node (lf 102816082665643) (lf 8043708269824413548682) (lf 7315742797) (lf 131951059927056))) (node (node (node (lf 3154255883) (lf 16241680498) (lf 3154255883) (lf 3154255883)) (lf 133603213631667) (lf 6241820755) (lf 208914994790492)) (node (node (lf 118209782145159) (lf 15369617486) (lf 118209782145159) (lf 118209782145159)) (lf 33539064487979) (lf 12765570287955625000986) (lf 3277113)) (node (lf 1876141) (lf 118211393167559) (lf 1612345298024710182) (lf 3457393)) (node (lf 7315267629) (lf 15906513101) (lf 1657386792259289136) (lf 15369175064)))) (node (node (node (node (lf 1597587) (lf 128653330300956) (lf 1597587) (lf 1597587)) (lf 96768768688294) (lf 7583965263) (lf 134706483716307)) (node (node (lf 3422740499) (lf 113261912113206) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 48934106488855) (lf 3326223)) (node (node (lf 50029859659795) (lf 136354072559706) (lf 50029859659795) (lf 50029859659795)) (lf 4094074909) (lf 761885) (lf 3162443)) (node (lf 6715398561535624495238) (lf 14027399367) (lf 136905372803303) (lf 3441021))) (node (node (node (lf 900812294115631238) (lf 15435874334) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702697) (lf 1080978823360118984) (lf 136905641320629)) (node (node (lf 46732801187861) (lf 15369453626) (lf 46732801187861) (lf 46732801187861)) (lf 101167352037526) (lf 66526426882133) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 133056611369066) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 614467) (lf 6241853521) (lf 3318163)) (node (lf 15637881001) (lf 58829174300683) (lf 1630361895557480490) (lf 95667175669776))) (node (node (node (lf 1155085) (lf 14362632278) (lf 1155085) (lf 1155085)) (lf 63225878454323) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 47830836371475) (lf 15436636262) (lf 47830836371475) (lf 47830836371475)) (lf 16711622839) (lf 136903762043033) (lf 3244337)) (node (lf 811043) (lf 1026937276964864194) (lf 860261) (lf 3211625)) (node (lf 102816082649227) (lf 5436448843) (lf 7315497005) (lf 10200793112))) (node (node (node (lf 5301985297) (lf 102266258800686) (lf 5301985297) (lf 5301985297)) (lf 8929061900174174208146) (lf 7852499029) (lf 3129438)) (node (node (lf 963870386017198214) (lf 133054732320846) (lf 963870386017198214) (lf 963870386017198214)) (lf 1414163272303001626) (lf 14832853195) (lf 3473723)) (node (lf 30239724216359) (lf 127008023109831) (lf 127008828350631) (lf 3391859)) (node (lf 12684992683) (lf 8707854109071898132620) (lf 132506990739664) (lf 133051108442136)))) (node (node (node (node (lf 2617319431) (lf 286750) (lf 2617319431) (lf 2617319431)) (lf 11812593830) (lf 5436448785) (lf 16309182643)) (node (node (lf 5570453523) (lf 15369420854) (lf 5570453523) (lf 5570453523)) (lf 31339772698647) (lf 12617996332616565440534) (lf 3375385)) (node (node (lf 50031738707979) (lf 15705350250) (lf 50031738707979) (lf 50031738707979)) (lf 12685107357) (lf 121510666338460) (lf 3490127)) (node (lf 3288670247) (lf 14564335817) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 2885787659) (lf 16643981342) (lf 2885787659) (lf 2885787659)) (lf 132503030849681) (lf 50033618231379) (lf 2039929)) (node (node (lf 117108525670547) (lf 133053390143546) (lf 117108525670547) (lf 117108525670547)) (lf 66524279136309) (lf 66526426882121) (lf 3326245)) (node (node (lf 8117414155484147122316) (lf 136355683172466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1663171) (lf 193520355442768) (lf 3473761)) (node (lf 58827026571307) (lf 99740291233316286277107722) (lf 15772442827) (lf 13087408144))) (node (node (node (lf 95118293049483) (lf 1335397) (lf 95118293049483) (lf 95118293049483)) (lf 92484965266054652776169490) (lf 133605092909203) (lf 1925339)) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (lf 16711622837) (lf 977398781112287384) (lf 3359031)) (node (lf 1859747) (lf 56630687899719) (lf 1908965) (lf 3391851)) (node (lf 8633859947400709554314) (lf 7315529805) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 5301854215) (lf 117659421818926) (lf 5301854215) (lf 5301854215)) (lf 7852171315) (lf 14832804051) (lf 3227907)) (node (node (lf 10330573028832560988168) (lf 15369683030) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12685107379) (lf 1810525) (lf 3326269)) (node (lf 56628003266567) (lf 7896134315035445444742) (lf 127008761233574) (lf 3309941)) (node (lf 11879686285) (lf 5436465223) (lf 1085497268139327664) (lf 10940022812))))) (node (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 114363102478534) (lf 1666395641519816786)) (node (node (lf 5436219409) (lf 128654538260526) (lf 5436219409) (lf 5436219409)) (lf 12685058227) (lf 14564368533) (lf 3449251)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 846779546229620890) (lf 6241869909) (lf 3227973)) (node (lf 127005338443943) (lf 5973286983) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 4764917767) (lf 548894) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 132505178595533) (lf 66528306159669)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 118761685926086) (lf 3490077)) (node (node (lf 102814874558603) (lf 16643981413) (lf 102814874558603) (lf 102814874558603)) (lf 851282596235411612) (lf 778271) (lf 3424599)) (node (lf 7046897705) (lf 15638012041) (lf 9150666052578913616040) (lf 3506559))) (node (node (node (lf 5033385995) (lf 12482723875) (lf 5033385995) (lf 5033385995)) (lf 16174686377) (lf 63227757748243) (lf 1693419987324829752)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 11511025036863824265240) (lf 5973286937) (lf 3244331)) (node (lf 1286289) (lf 1679555) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 58827831861259) (lf 129207314800843) (lf 7584194667) (lf 15369109520))) (node (node (node (lf 774704907479523466) (lf 16107044899) (lf 774704907479523466) (lf 774704907479523466)) (lf 133602945179827) (lf 8929206034056095482002) (lf 7852630077)) (node (node (lf 118207768879239) (lf 117661569302606) (lf 118207768879239) (lf 118207768879239)) (lf 136901614182553) (lf 51133398278171) (lf 3522871)) (node (lf 1482921) (lf 98530627489893313900199942) (lf 1612345848116297798) (lf 3375473)) (node (lf 4094009387) (lf 15906480331) (lf 1657386792527921232) (lf 117657945423896)))) (node (node (node (node (lf 1335435) (lf 10469810204) (lf 1335435) (lf 1335435)) (lf 3154468903) (lf 1712209) (lf 16443662563)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (lf 12416622741) (lf 1761367) (lf 3383707)) (node (node (lf 50029859676187) (lf 128657491050586) (lf 50029859676187) (lf 50029859676187)) (lf 33539064438813) (lf 6241820701) (lf 3162439)) (node (lf 127005875364007) (lf 5436416009) (lf 108807456308923179341512744) (lf 3375485))) (node (node (node (lf 11208417415) (lf 14630469662) (lf 11208417415) (lf 11208417415)) (lf 11879702701) (lf 132505178595473) (lf 8121131061)) (node (node (lf 14161436819) (lf 117660227125306) (lf 14161436819) (lf 14161436819)) (lf 100617327796375) (lf 118211594469526) (lf 3440927)) (node (node (lf 981870491076804746) (lf 133056342933606) (lf 981870491076804746) (lf 981870491076804746)) (lf 12617973936) (lf 6376054815) (lf 3391835)) (node (lf 15637749927) (lf 58829979623499) (lf 1630362445917470794) (lf 9663922192))) (node (node (node (lf 13624369291) (lf 13825064995) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 47830836387863) (lf 1597541) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 119311441764505) (lf 3522863)) (node (lf 319523) (lf 1876169) (lf 8929278099347788546210) (lf 3424615)) (node (lf 96218878664843) (lf 8634004080183119200394) (lf 7315742765) (lf 133050571571216))) (node (node (node (lf 2080514055) (lf 16643981347) (lf 2080514055) (lf 2080514055)) (lf 133602945163411) (lf 7852433491) (lf 208914994790460)) (node (node (lf 819738705199775878) (lf 126457662455886) (lf 819738705199775878) (lf 819738705199775878)) (lf 33539064422427) (lf 12765570287955624935450) (lf 3309881)) (node (lf 1876149) (lf 127007486189767) (lf 128108608643271) (lf 3482023)) (node (lf 7315365933) (lf 14027432077) (lf 132507057856721) (lf 126454038577176)))) (node (node (node (node (lf 873787397950750854) (lf 131951865233436) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688294) (lf 5436465169) (lf 134706483585203)) (node (node (lf 5570224147) (lf 117659958689846) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 12617996333166656897094) (lf 3178773)) (node (node (lf 32437673615371) (lf 15435874405) (lf 32437673615371) (lf 32437673615371)) (lf 11658617006051033448476) (lf 121510733455517) (lf 3195211)) (node (lf 8486285992611741450374) (lf 14564270279) (lf 132506789404873) (lf 3473789))) (node (node (node (lf 900812294652502150) (lf 15704342558) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849705) (lf 941365585509941392) (lf 136905641074869)) (node (node (lf 10182981059645553156114) (lf 126456320278586) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 100617260679318) (lf 5973401673) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 136355146301546) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 680003) (lf 1585318752055656528) (lf 3375457)) (node (lf 15637749897) (lf 58829979607051) (lf 15906726115) (lf 100065222246416))) (node (node (node (lf 9887797121270329483274) (lf 14630469667) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 32439284424723) (lf 120410819158163) (lf 1990891)) (node (node (lf 30238650327047) (lf 15704342595) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297257) (lf 136903762026649) (lf 3162419)) (node (lf 1368227) (lf 1630279) (lf 893029) (lf 3309929)) (node (lf 129205167055019) (lf 6241755211) (lf 110016382146554406048989228) (lf 10200834072))) (node (node (node (lf 3154370571) (lf 11677491246) (lf 3154370571) (lf 3154370571)) (lf 1482805) (lf 6241820693) (lf 3162371)) (node (node (lf 963870385950048390) (lf 136353267253326) (lf 963870385950048390) (lf 963870385950048390)) (lf 1414163272302936090) (lf 14698569931) (lf 3506491)) (node (lf 56628540153895) (lf 118211393151111) (lf 127558852821190) (lf 3424627)) (node (lf 11611234445) (lf 1695823) (lf 132506990739632) (lf 136349643374616)))) (node (node (node (node (lf 188423) (lf 1335326) (lf 188423) (lf 188423)) (lf 11745444006) (lf 62127843418129) (lf 1099011914909499570)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 119311441748167) (lf 3490073)) (node (node (lf 85231410240267290920763402) (lf 16107044965) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 103916399665309) (lf 121510666272924) (lf 3162451)) (node (lf 3825541159) (lf 15638077641) (lf 136905372803273) (lf 3383707))) (node (node (node (lf 221195) (lf 11677319203) (lf 221195) (lf 221195)) (lf 11879686289) (lf 63227757764691) (lf 66528306077785)) (node (node (lf 117110136316053) (lf 136351925076026) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136297) (lf 66526426882073) (lf 3211559)) (node (lf 2080595991) (lf 1728707) (lf 193520221225040) (lf 3490145)) (node (lf 58827831877675) (lf 120410416455883) (lf 15772442795) (lf 113259361976336))) (node (node (node (lf 112710479093899) (lf 15435874339) (lf 112710479093899) (lf 112710479093899)) (lf 92487031301390908245950482) (lf 8929206034056162730178) (lf 1925307)) (node (node (lf 84023517546404981246148614) (lf 16241279043) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136901614280857) (lf 1117012018962530456) (lf 3408183)) (node (lf 10773348927599370633250) (lf 56630687948871) (lf 1941733) (lf 3441003)) (node (lf 8633913990596238000266) (lf 5436448781) (lf 1080994218402152620) (lf 102264782405656))) (node (node (node (lf 5301985311) (lf 119858445107246) (lf 5301985311) (lf 5301985311)) (lf 4094107701) (lf 16443416787) (lf 3260675)) (node (node (lf 10268893333) (lf 126458199326806) (lf 10268893333) (lf 10268893333)) (lf 12685107371) (lf 6241869909) (lf 3350935)) (node (lf 56628540137479) (lf 8486430125394151096454) (lf 1908841) (lf 3252619)) (node (lf 15906250925) (lf 5302214727) (lf 1990771) (lf 95667980976156))))) (node (node (node (node (node (lf 1335431) (lf 113260167282716) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 13960339658) (lf 1666395641519816754)) (node (node (lf 14027202705) (lf 131953073193006) (lf 14027202705) (lf 14027202705)) (lf 12148170901) (lf 16443482325) (lf 3482023)) (node (node (lf 17044376608787) (lf 14630559834) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 6241869901) (lf 3260741)) (node (lf 100616656707719) (lf 7047028807) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 4765048839) (lf 1597470) (lf 4765048839) (lf 4765048839)) (lf 62125695672337) (lf 114912858316945) (lf 7852679253)) (node (node (lf 14161207443) (lf 12482797626) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 972895731106496662) (lf 3522845)) (node (node (lf 120407060603019) (lf 16644874360) (lf 120407060603019) (lf 120407060603019)) (lf 1548473) (lf 6376087639) (lf 3490135)) (node (lf 11879653543) (lf 1663051) (lf 1925227) (lf 3539327))) (node (node (node (lf 5033517067) (lf 12483584058) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 17044108140563) (lf 14630469699) (lf 17044108140563) (lf 17044108140563)) (lf 11511308765289616048152) (lf 8120901657) (lf 3309867)) (node (lf 1253521) (lf 1745091) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 90067113590792198824411146) (lf 120410416439435) (lf 62129722712141) (lf 126453501706256))) (node (node (node (lf 918828891648401546) (lf 16107462768) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816485367955) (lf 1744981) (lf 7852499005)) (node (node (lf 118209782161559) (lf 119860592590926) (lf 118209782161559) (lf 118209782161559)) (lf 9150418326558640242840) (lf 51133398212635) (lf 3178809)) (node (lf 1876137) (lf 98531217785703672605851654) (lf 1612345848116297766) (lf 3408241)) (node (lf 7315234859) (lf 13758980237) (lf 1657386792527921200) (lf 119856968712216)))) (node (node (node (node (lf 1597579) (lf 15369207836) (lf 1597579) (lf 1597579)) (lf 1360113478899417126) (lf 5436465229) (lf 16443662547)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 16443187381) (lf 48934106587207) (lf 3244301)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (lf 4094124077) (lf 761933) (lf 3211591)) (node (lf 127005338427527) (lf 7047159881) (lf 108807751456828358694338600) (lf 3391869))) (node (node (node (lf 13355901063) (lf 827422) (lf 13355901063) (lf 13355901063)) (lf 97318524526737) (lf 132505178579089) (lf 112434528969722038816768052)) (node (node (lf 7748434236364146507923) (lf 119859250413626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167352135846) (lf 1777753) (lf 3490079)) (node (node (lf 981886983751221386) (lf 136354877866086) (lf 981886983751221386) (lf 981886983751221386)) (lf 1597507) (lf 6375989279) (lf 3440987)) (node (lf 12416589993) (lf 58829979639883) (lf 1630362445917470762) (lf 9663963152))) (node (node (node (lf 13624500363) (lf 13825761358) (lf 13624500363) (lf 13624500363)) (lf 32439284441139) (lf 120410953392339) (lf 136905573990584)) (node (node (lf 47832447000599) (lf 1876163) (lf 47832447000599) (lf 47832447000599)) (lf 12416639145) (lf 136903762043081) (lf 3178801)) (node (lf 352291) (lf 1745101) (lf 1876069) (lf 3457383)) (node (lf 129204361732267) (lf 8634058123378647646346) (lf 7584194637) (lf 136349106503696))) (node (node (node (lf 3154370577) (lf 16644333688) (lf 3154370577) (lf 3154370577)) (lf 6863008549520194945170) (lf 6241853525) (lf 208914994659388)) (node (node (lf 963853893275631750) (lf 128656685744206) (lf 963853893275631750) (lf 963853893275631750)) (lf 32439015923739) (lf 12765570287405265141786) (lf 3359035)) (node (lf 1026919682631073954) (lf 127008023060679) (lf 128108608643239) (lf 3506545)) (node (lf 7315234829) (lf 15906611405) (lf 132507057856689) (lf 128653061865496)))) (node (node (node (node (lf 1105927) (lf 133051376877596) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 62127843434513) (lf 16309313747)) (node (node (lf 3422773267) (lf 119858981978166) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 12617996333166656897046) (lf 3277077)) (node (node (lf 50029859659787) (lf 15436914790) (lf 50029859659787) (lf 50029859659787)) (lf 12685107381) (lf 121510733389981) (lf 3244363)) (node (lf 8486322021408760414342) (lf 15638012103) (lf 132506789404841) (lf 3506557))) (node (node (node (lf 1138699) (lf 16107044894) (lf 1138699) (lf 1138699)) (lf 11879702673) (lf 1080978823225868432) (lf 1103514964915290292)) (node (node (lf 117108257235091) (lf 128655343566906) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 8120901719) (lf 3227941)) (node (node (lf 12684861595) (lf 133057014022256) (lf 12684861595) (lf 12684861595)) (lf 811075) (lf 193520355475544) (lf 3408225)) (node (lf 1400875) (lf 99739700883462732043010058) (lf 15906726059) (lf 102264245534736))) (node (node (node (lf 95117487743115) (lf 14631067738) (lf 95117487743115) (lf 95117487743115)) (lf 63225878470707) (lf 133605361377491) (lf 1990875)) (node (node (lf 47830836371463) (lf 15705071722) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297241) (lf 136903761928345) (lf 3277107)) (node (lf 1400995) (lf 47834058006599) (lf 958565) (lf 3342697)) (node (lf 129204361715851) (lf 7315497035) (lf 132507057873101) (lf 10939990040))) (node (node (node (lf 5301854219) (lf 13087653934) (lf 5301854219) (lf 5301854219)) (lf 3825639475) (lf 7852433429) (lf 3187075)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 1414162721943142426) (lf 14698504347) (lf 3522875)) (node (lf 30239724199943) (lf 127007486173319) (lf 127558852821158) (lf 3506547)) (node (lf 15906218155) (lf 44535523139655) (lf 132506990543024) (lf 10469228572)))) (node (node (node (node (lf 319495) (lf 11677319198) (lf 319495) (lf 319495)) (lf 1450033) (lf 7583965257) (lf 2007157)) (node (node (lf 12013707411) (lf 128655075131446) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 119311441748119) (lf 3522841)) (node (node (lf 85232590957988797898440714) (lf 16108003440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103916399599773) (lf 778331) (lf 3277139)) (node (lf 7046766631) (lf 14027399305) (lf 136905372803241) (lf 3408255))) (node (node (node (lf 352267) (lf 11678277678) (lf 352267) (lf 352267)) (lf 16174686381) (lf 63228026200147) (lf 1693419988130267224)) (node (node (lf 117110136348821) (lf 13825065027) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 8120901717) (lf 3309863)) (node (lf 1288081172555055126) (lf 1859779) (lf 1859683) (lf 3514795)) (node (lf 32438747488267) (lf 129206509478091) (lf 15772246187) (lf 117657408552976))) (node (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 92487031319405306755432466) (lf 8043744303020015894674) (lf 1794235)) (node (node (lf 100615582834835) (lf 16241942642) (lf 100615582834835) (lf 100615582834835)) (lf 12416524441) (lf 1117012018962432152) (lf 3424567)) (node (lf 1417379) (lf 47834057990151) (lf 2007269) (lf 3457387)) (node (lf 8633913991695749628042) (lf 7315628109) (lf 1067481769849749676) (lf 10201096216))) (node (node (node (lf 9961593105863934033926) (lf 11677769774) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 7852204085) (lf 14295916693) (lf 3293443)) (node (node (lf 14563877015) (lf 128657222615126) (lf 14563877015) (lf 14563877015)) (lf 12550824107) (lf 6241869901) (lf 3547567)) (node (lf 88858040197222780681601030) (lf 8486466154191170060422) (lf 66528037642343) (lf 3375481)) (node (lf 12684992653) (lf 12322848423588720623686) (lf 64329148555347) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24f619883370ac9 0x24fe0a681530acd 0x101a4a0c39b06a5 0xe4c2034943881a) (w 0x1bc3e349458816 0x25263ce8748928f 0x1fb2354c79d0d51 0x131c3f8494b898e)) (q (w 0x109c203494d9272 0x252e4a5892e929f 0x1da24a8c7830f01 0x13823b4c7810f06) (w 0x15242ba49538736 0x1346268835292ab 0x1e044abc7830e71 0x18fa4acc53b0f03))) (q (q (w 0x46445a495b8afe 0x1aa439a495d9216 0x1a343cd867292bf 0x258e3ce877e92c3) (w 0x1e6a4b2c79d0e69 0x19cc39a89678f3a 0x1dfa4b5c53b12d3 0x15fc4ad85651292)) (q (w 0x1bbe3ce86ee92db 0x1f1a4b7c2f50e6a 0x1eb24b8c92b0846 0x1ae24b9c8370846) (w 0xd040ae87090e66 0x25de343874e92eb 0x251c41949798ad6 0x259e4b3877e92f7)))) (q (q (q (w 0x25fe4ad897d8ce6 0x1b6a4c0c77f0c81 0x6b42d246db92c6 0x260e1ba840a92c7) (w 0x10244c2c3e31281 0x26261f18408930f 0x1e6c4c5c79d0ec9 0x263e33985eb131b)) (q (w 0x2646213842b06a5 0x8724c9c68b0d61 0x5e4107499583aa 0x26662068408932f) (w 0x1e9a4cdc7a50ce5 0x1ac44cec6730d16 0x267e1aa84088d63 0x14ea4d0c0c50561))) (q (q (w 0x261c20549a38846 0x26961e3840a930f 0x269e28f85251059 0x168a36ac7890da9) (w 0x18e24d4c3970ae2 0xc2c33649ab851e 0xfac2fa49ad8c5a 0x162c2f349af8bf2)) (q (w 0xa401a49b18446 0xe4c1cd84aa9367 0xc41b78194936b 0x17944c58748936f) (w 0xdf421283528e93 0x8c410c498b8726 0x9ba4ddc1cf1373 0x6342bb49bd8506))))) (q (q (q (q (w 0x27062698650937f 0x270e3c787910e6d 0xb8c19649c58a72 0x23144298014938f) (w 0x1a36346878c9393 0x1c6a4e5c73f0e79 0x1a1436f471b8e7e 0x1b7e4af85388d0b)) (q (w 0x1caa4e6c5271059 0x273e39a872b8f3a 0x1aac378c7910de1 0x232442b801493a3) (w 0x274e395878c90af 0x211e45488470029 0x19ca4eac3730805 0x267437247a18f42))) (q (q (w 0x134626684d0933b 0x1abc15186890dc5 0x27663c1872493af 0x1ab2391c79d0e45) (w 0x210c00a49db8d0a 0x1db43d148439122 0x1b3634586cc93bb 0xad24efc1cd0431)) (q (w 0x12dc45249e1831a 0x1c8c39a49e3912a 0x279e3c8878e93cb 0x193a344c6890d5d) (w 0x6b40b746af89a6 0x1ba43c586b493d3 0x8cc0b746b582ba 0x23ec429887b062e)))) (q (q (q (w 0x5ba374c1f9115a 0xd02429c8fb10a6 0x1a0c35d49eb8e02 0x18cc4f4468382ba) (w 0x55432786510abe 0x5540ac82b48d77 0xce419e84ac93d3 0x27be11c832c93db)) (q (w 0x86a4f8c9c30a79 0x27d611c89f3831a 0x10224fbc7910e59 0xdac20449f986e6) (w 0x27f6301856a93f7 0x27fe480859311f9 0x20aa1bfc33906fd 0x14ac47b49cd939a))) (q (q (w 0x8724e6c9cd0a5a 0x11044854a01831a 0xcfc2bd4a03925a 0x15fc2b44a058672) (w 0x20fc43b8014940f 0x27b44f48014907f 0x2304427801493d3 0x1484292882a909f)) (q (w 0x282e29288329413 0x20e4506c5411069 0x30a508c525141f 0x149441840c3850e) (w 0x2856292881c9427 0x17e250bc1d30431 0x5540ca4a199316 0x17d41ce85a2832b)))))) (q (q (q (q (q (w 0x18441394a1b8bee 0x8cc10d4a1d8512 0x42c4084a1f8306 0x1e92510c8b51066) (w 0x157c32647a58e7e 0xe842fc4a238ab6 0xf8c21b4a258736 0x289e204840b0736)) (q (w 0x222a3b5c6870ed5 0x10da514c87b096e 0x1d62515c34b069e 0x28b63bf87598f3a) (w 0x28be18881c105e9 0x28c60b1816905cd 0x1dc23bac7830ee9 0x170c2fa4a338f3a))) (q (q (w 0x28de1ba8408946b 0x129e19c833d094d 0x28e644b81791215 0x16b451dc7590f19) (w 0x28fe5198764947b 0x1b763b987910db9 0x19bc346c68d0ee1 0x1dc612b83110c0e)) (q (w 0x862520c55d0bbd 0x1e2433a4a438396 0x57400086b3148b 0x29260dd81c3148f) (w 0x190a525c6230c85 0x188441d4a4d898e 0x1dce3c88772949f 0x1b7630386dd0541)))) (q (q (q (w 0x19b2528c1710ad5 0x19d40004a53860e 0xe4c1bf46758cee 0x2956263853c8cef) (w 0x10223b3c9e70ecd 0x18843044a57805e 0x102c33b840694b3 0x296e0f881dc8cef)) (q (w 0x91452ec3250659 0x29860b1816514bf 0x298e45e81c11115 0xd4a36ec2570db9) (w 0x1a2c37b4a658852 0x1bde310866e8d17 0x299e28983110cdd 0x15aa526c2bf1499))) (q (q (w 0x1bbc3c64a6982f2 0x29b6289866a94d7 0x102a343c6870dc1 0x170c33646e18792) (w 0x29c61e2840a94df 0x17aa539c7810c89 0x20a253ac423044a 0xf1453bc5230a4a)) (q (w 0x108c2f54a79934e 0x29f629287d294f7 0x182a53fc5251041 0x14944134a8184ae) (w 0x207a50aca15002a 0x149441a4a838a4a 0x1d7e3b6875e950b 0x7e410c46f38de6))))) (q (q (q (q (w 0x69c10c476d83e6 0x1a1e343874e950f 0x1d6a544c25705e5 0x1bcc2d7475b8f22) (w 0xb3c19646f385ea 0x2a3634582f09517 0x17ca547c5950be5 0x1e2438e4a918b86)) (q (w 0x1c4a549c7010e3b 0xedc38087138f12 0x17143384a958682 0x2a6612682b0952f) (w 0x17a254dc36d0811 0x1e0c3a64a9d8b8a 0x1e0e1b9840a8e9b 0x2a7e01680310959))) (q (q (w 0x26d4254848106a5 0xdac2014aa187d2 0x2a9602582189547 0x2a9e01680310955) (w 0x17cc2fb81b10b45 0x2aae1ba84ac9553 0x192c328828f0c6d 0x2abe1de8404955b)) (q (w 0x101a558c4010949 0x187c3254ab3809a 0x15f43284ab58afa 0x193c0d985a0956f) (w 0x75c10e4ab98c96 0x28f651e867083af 0x65255dc75f0b61 0x2af615a82b10352)))) (q (q (q (w 0x1f5e3f087d70029 0xd040008a450e01 0x93c12a8a46948b 0x192c2af8aac957f) (w 0xadc2be864c9583 0x152a561c2a30ace 0xe541bd454b8ab2 0x146c1a7851c958b)) (q (w 0x1476026840a8a37 0x12a23b7c73f0edd 0x6cc3274ac788ae 0x1bc3da4ac98c96) (w 0x14da566c8711597 0x2b4609f8acf92be 0x2b4e29680cd027d 0x1aaa56ac2630561))) (q (q (w 0x259c3214ad78f22 0x2b6631089678ce6 0x1e7a56dc9690a6d 0x19cc2748add93ee) (w 0x2b8628f850115bf 0xec61d483b11489 0x182a1f7c3ef0bbd 0x122a2efc5b305de)) (q (w 0x16b2571c4a30942 0xe6401a4ae58b8a 0x164c2fc402b8056 0x12644f2853a8733) (w 0x2ba608c813e95cf 0x2ba4396cad70e59 0x17e256bc11909da 0x7f41f74aeb8afa))))))) (q (q (q (q (q (q (w 0xd4a576c5f90be6 0x2bbe51285f50bb6 0x2bc632d865508c5 0x4fa4afc95f0a75) (w 0x25643224af38216 0x12b24acc57f098e 0x14042764af586e6 0x2a1e543821c95ef)) (q (w 0x14da57cc3a7080d 0x1c6257dc4eb139e 0x41dc86810dfa 0x1dbe3b7873c95fb) (w 0x2bfe2c0841f0bc9 0x4fa4cec99d0541 0x276c1504b018d62 0x1c944ab85369607))) (q (q (w 0x255e4af813e8e4b 0x14ea4afc4130bc9 0x131c29b4b058822 0x2c260d38194960f) (w 0x1e9633987a50e4d 0x1ac45744b0b8932 0x2c3e3cf8672961b 0x2c3a588c51315b5)) (q (w 0x19ac589c78f0f22 0x2c5e2808ada962b 0x1e3e3c787910f3d 0xd0205ec0bd0205) (w 0x364585470b8e16 0x19cc4ee874e8f3f 0x1d3e443857f0aca 0x15924eec40d0a71)))) (q (q (q (w 0x259429a47498e92 0x1cfc39349658f36 0x19cc3c786708e4f 0x2c2e20683fe8f1f) (w 0xbdc58cc68b0f4d 0x1da42f24b1b8ce6 0x1b923b4c57f12b6 0xbc25446e58dfe)) (q (w 0x10342014b1d894a 0xc441794b1f86aa 0x2c8e20388789643 0x1cf439f87970ce1) (w 0x2c9637282a48e7b 0x2c9e58e837d0949 0x652594c0cd103d 0x2cae15782b1005a))) (q (q (w 0x19ca596c0d9027d 0x1e24380498d931a 0x1592380c3410e86 0xb3c1574b2f8afe) (w 0x15dc0d486509663 0x6242bb4b338b36 0x1c163828340966b 0x2cde2f287670cd5)) (q (w 0x15d42bb803106f5 0x2cee1bb857a9673 0x258e2ba89630af5 0x2be259ec5930c95) (w 0x1cd429c4b3f881a 0x2d0e08c82f69683 0x1e6e3cd879d1681 0x2d06280879d8ce6))))) (q (q (q (q (w 0x19445a2c1ad0b41 0x2d2608c84ec968f 0x129425680e709c1 0x1c2638483409697) (w 0x19ca5a6c52b0ce5 0x109420347a38f46 0x15ac0cf8590969f 0x3843ec4b518aca)) (q (w 0x2d4e25784c70952 0xd024b2c9650ce5 0x1cfc3984a939526 0x2c6658c86728e63) (w 0x221a5aac0d90541 0x1d3c4414b5792fe 0x2d5e5ab88828e9f 0xbca5acc9990a69))) (q (q (w 0x1e6c5a64b5b9632 0xc1c196479b8a02 0x19cc56e84ea969b 0x2d76206896495bb) (w 0x12925afc35d07fd 0x5c42b34b6186e6 0x2d96169864e96c7 0x30a0d5c1ab1365)) (q (w 0x56c2a540c3813e 0x9ce0ac82728a97 0x6620c9c1550325 0xcf422f419982aa) (w 0x18de2af863688bf 0xdea2a6c15b0a99 0x564138437b8672 0x118e19e846284e3)))) (q (q (q (w 0x7720ecc15703b1 0x55c0ed41dd82ae 0xf2e19d83ca83b7 0x118222ec33d08b9) (w 0xcf42324461867a 0x65e0aa819688cb 0xdf24d4c55b1351 0x564137437d8672)) (q (w 0x26ae2af89aa84df 0x77a31cc55f0c71 0xcec1e741df82ae 0xf3619d83cc879f) (w 0x16824c2c33b1309 0x156c2d245a18ab6 0x17762ae85dc8b4b 0x26f22d1c55b0b45))) (q (q (w 0x56450e49b382b2 0x28760ab8a5a937b 0x2bc252dc3391589 0x53c0e44ac5867a) (w 0x26de0aa89b68393 0xda22c6c5530b19 0xccc1dd43698662 0xee619983b88777)) (q (w 0x163a1dbc333076d 0x154c2c8458f8aa6 0x18be2ab862e8b23 0x97212fc15104bd) (w 0x54412d425d82a2 0x5fe0a6817e84b7 0x11322eac5550ba9 0xcd4224444d866a)))))) (q (q (q (q (q (w 0x112e19a844a8893 0x6020e3c14f038d 0xcc41b34181829a 0xd96198836486cf) (w 0x150a2a2c1530a89 0x54c2a3454382a6 0x2ba62958ae88a8f 0x262a578c51f15ed)) (q (w 0x27b4550498b8672 0x2bde1998afc9543 0x2b9a524c14f1491 0xccc1d84ae78a42) (w 0x2bf628f8b168763 0x2bea4abc52512ad 0xce450c4afb8a3e 0x1e6e292879a9433))) (q (q (w 0x233fc67f0001 0x19e400046818d02 0x19ee33d80008cf3 0x572000c67d0001) (w 0x1adc0ae467d8d66 0x57635c815c8d67 0xd0235bc7030681 0x1e9c33943418e0e)) (q (w 0x1a8e3c886a28ce7 0x1a9234ec73f0d39 0x1bfc34f46a58e7e 0x1a9e37f86a68d3f) (w 0x1c3235cc7890e85 0x1e2436146ff8f12 0x1c0e3c587148d87 0x1ada33cc78b0cf1)))) (q (q (q (w 0x1df433d46b78f16 0x1ace3be86b28cf7 0x2382c77d0e09 0x1d8c1a040018ec6) (w 0x19fe399867e8683 0x1a4a383c7330e11 0x1bf436046938dfa 0x1b2637e86c88d83)) (q (w 0x1a0237dc6fd0df5 0x55400a46818dfa 0x5860b0801482ab 0x520adc15b0029) (w 0x55c00a414b8296 0x5660ac801482af 0x520afc15f0029 0x207400a46fd90b6))) (q (q (w 0x1c3642f80148e13 0x5238ac86b0029 0x1fec00a473390ce 0x1d0e43780148e7f) (w 0x523b1c8630029 0x1c0b740158f62 0x36006816e800f 0x5ba008c01102dd)) (q (w 0xcdc2a2416f9096 0x150e19b85428a8b 0x15122a3c3370a8d 0x15442a145458aa2) (w 0x151e2a885468a87 0x15323bec33f0a95 0x6b44d4454d8ab2 0x56e19f815a8f13))))) (q (q (q (q (w 0x1bf20a5c8490295 0x233c0b746fd919a 0x1c26413870882df 0x1c52386c8d30e19) (w 0x236c399471591be 0x1cfe402873e8e67 0x1d8a3a1c8e30e85 0x1eec00a476391ae)) (q (w 0x1e2e2968b2c802b 0x1e7a3c8c52b15ad 0x12cc383479f8a5a 0x4f424d44b38976) (w 0x1e844fb89d909de 0xebc5af44bb961e 0x1ec62e285e48f4f 0x7f40b185a30bf1))) (q (q (w 0x1fee55487bb9482 0x562402c10f1641 0x101a40ec00d000e 0x27dc587484b8782) (w 0x217e1d78ade90b7 0x218e2c2858712e9 0x16c2433c98d0bd1 0x127c158486b85da)) (q (w 0x233633f86d890df 0x1e2a467c3bd080d 0x7f452048df821a 0x1e8a0fec5f30bf2) (w 0x22144438ae50ebe 0x35c069868091c7 0x2b5e3188b3c9353 0x117a56fc98d0bc9)))) (q (q (q (w 0x1a043904b17814e 0x44003883e9643 0x17143c74b2d801a 0x207a5afc885110e) (w 0x164c5764b678232 0x2dae2e2888696d3 0xeda433c5c510cd 0x39c2544b6d808e)) (q (w 0x2dc60d382ae96df 0xec25b9c65710f9 0x14a427584ed088e 0x2dde4f3874a96eb) (w 0x19ba4e9c9d309d5 0x274c3374b799626 0x10224e9c311021e 0x13aa5bdc00306fe))) (q (q (w 0x201633788050c02 0x125a5bec0c51601 0x7a44ba4b7f819e 0x19b44d685890b16) (w 0x1d943c685e50bd2 0x268612689a09703 0x1d825c1c7070ea9 0x7b45c2c5d50e0e)) (q (w 0x256c5168ae4970f 0x1262516c6210a82 0x274a5c4c9d9133e 0x173c4ba49d38a12) (w 0x1c441b34b8b8ba2 0x10e42544b8d8d02 0x2e4615584a8971f 0x2016284810f1009)))))))) (q (q (q (q (q (q (q (w 0x13aa5c9c2d30ca1 0x1cba5cac10d0a12 0xd54256472f8eea 0x2cb64408b2c972f) (w 0x14d25ccca930895 0x272c24a84e907ee 0x2c3c4cd89d913ee 0x841b44b9b8f42)) (q (w 0x2e7603d8a4486d3 0x16324b2c41312c9 0x259c31f858d834a 0x2e6e2208b9a973f) (w 0x19025d0c2411659 0x2e8e2c585eb0342 0x181c320857f0a85 0x2e8c0ae827904fa))) (q (q (w 0x17442e787070e8a 0x130c25f866b0cde 0x1dd44a889e70ed6 0x1e8458787a312ca) (w 0x19aa5d2c4130c42 0x18845d28ba78b8a 0x222c58789e70a02 0x2e9643f8875107a)) (q (w 0x131c3fe81430fb1 0x2ea629c853b0a06 0x12ac25280a708c5 0x19bc0f685d49757) (w 0x745ba45d58cd6 0x1ff440f810d1602 0x14e420a87b30282 0x15d25bac83d10fe)))) (q (q (q (w 0x1f625d6c36f0b2a 0x130c25f84c716ea 0x222c4cd89cb0e62 0x19ac2be8a9096eb) (w 0x1e844a886210c7e 0x10345d7cb0f13ce 0x2dd44cd89cb0a6a 0x2dd65d288871116)) (q (w 0x2dd25d2c0e70325 0xdbc2ba4b758a02 0x2ece32a88849763 0x207c089871f0895) (w 0x27dc20784ed0682 0xebc42f8b0f0f3a 0x12fc5d9887510fe 0x2ed644484c3096e))) (q (q (w 0x2ed25dbc6551111 0xffa5bac88b16ea 0x9242fc436986d2 0x2dd65ba8ada976b) (w 0x2ee61af801d0931 0x1a025bac50116e9 0x1044207870b00ee 0x50c59487d89777)) (q (w 0x276424c85130ffa 0xffa594c35d0f42 0x1a025dec3d907aa 0x2efe1ff8041003a) (w 0x2ca65148b2910f5 0x125424c80950899 0x2f065b98888889b 0x2e7a5e1c3e50799))))) (q (q (q (q (w 0x1adc3a987a112a2 0x2f163108b05173f 0x21d443f8bc10a1e 0x17845148b751116) (w 0x142c4cd89cb1652 0x1136549844c9653 0x163631f858d0c85 0x19b23a9c6b70ea6)) (q (w 0x5742e885e903d2 0x1d142a1860704ee 0x2e8c31f85890e0e 0x25443ba862115b2) (w 0x1dac58789e70f42 0x198c31f4bc18f46 0x2f045db4bc78bca 0x20f443a887f0b4e))) (q (q (w 0x9f40f48314976f 0x188456c866d1702 0x2f264d681c69703 0x16bc1d981e302ba) (w 0x17a45c0854511c6 0x21fc5db88850b8a 0x1d6c4b0883d10ea 0x1e8c3b58b0f13ce)) (q (w 0x1be42bf8745110e 0x162438287070d8a 0x143c2858bc70b16 0x254443a887f0a26) (w 0x104c3d1876b0f42 0x222c5148b29110e 0x181404d84489653 0x49c41f4bb78c0e)))) (q (q (q (w 0x21d443f8bc4978f 0x15842f0899b1396 0x2f1432b8888978b 0x143c5ba887d1116) (w 0x5143d94bc58a16 0x2f2e28987fd082a 0xeee1ff80410775 0x2f2c5db85630a82)) (q (w 0x1c144f587170e3a 0x21fc310863f0b0a 0x1e844a8877510ea 0x142c287899b0e36) (w 0x10442098b9f0ac7 0x142c287887510fe 0x158c4414b9f8c42 0x2224246888b178a))) (q (q (w 0x2dd443e8b290cae 0x1be45c085e88ac7 0x16245e087050b8a 0x2e7c2b1888712b6) (w 0x195c44486210c7e 0x21fc289850f0a16 0x21f4445883d10ea 0x2584594848d16ea)) (q (w 0x2c3c4f387a112a2 0x20fa2b1c7a30ed6 0x50c3fe46f988b2 0x158c26387d90a26) (w 0xf542d645639116 0x158c56d4b2987be 0x2e7e32d887c9703 0x10543d982490bed)))))) (q (q (q (q (q (w 0x2edc2d48369081a 0x1adc4f5870f0e3a 0x1c6c33585c30b96 0x2c3c4cd877513ce) (w 0x15845cf88850f42 0x12dc261887510fe 0xda64448621097e 0x16a638387610ba9)) (q (w 0x169c2d4840f0a71 0x12fc261887510fe 0x2eda2d4c6210bc2 0x22142a085cb1526) (w 0x279c4e5866b0b52 0x1e84587899b0eea 0x222431083691106 0x12dc261887510fe))) (q (q (w 0x21f42b18657097e 0xda64458b8116ea 0x181c5db809b1641 0xdc31e817d0c0a) (w 0x20fc43885650ad6 0x129458e80e706aa 0x20f443a8b530952 0x1f6425f84b7095e)) (q (w 0x2dd45cf45a9898e 0x1d863108ba68bab 0x279c44485d5110a 0x158c1b48887161e) (w 0x2dd443e86571116 0x30e061810286d3 0x158e2bd83970aed 0x17560628993027d)))) (q (q (q (w 0x9c2549c3790955 0x1b7c09f4b21850a 0x394070883e8dbf 0x21ae43584ec96eb) (w 0x12525c0c0d70761 0x44c5c04bc186ba 0x2e06275849b09d2 0x2f161a5836f1755)) (q (w 0x2f2e1a4859503f9 0x18225c7c0c5171d 0x9ac1574bcd8872 0x2f462898538979f) (w 0x145628b851506a5 0x163a5e9c71313d5 0xe3c285850f1706 0x17a429c853b0346))) (q (q (w 0x266c3b589cb0bca 0xb4c196458f8f46 0x2f5633185ac9707 0x2ab45ebc49d09f1) (w 0x7f459c834f07ca 0x164c2ba8bcb0be6 0x1cf429c4bd98a9a 0x64a39ec5130622)) (q (w 0x2f6e2bb85750062 0xad4159828304e5 0x104c5b4888697bb 0x12aa5b4c881081a) (w 0x193a5efc36f099e 0x11e44c24be1895e 0x6bc5d08434930b 0x126a5f1c5f50be6))))) (q (q (q (q (w 0xd4a5f2c44501a6 0x10f45dd4be78b3a 0x2ee45f2849507fe 0x132c1a94bb986ba) (w 0x16642ba4bbb899e 0x2ec62cc8bb097d3 0x2ce25f5c0eb1525 0xd4a5f6c575072a)) (q (w 0x18da26bc4d709aa 0xb5c32682b10512 0x33406c87d910e2 0x1dc5ce4bef818a) (w 0xd745f28bb90962 0x2b6a5cec40f0822 0x121c5564bb9895e 0x12041f4894097e3))) (q (q (w 0xd2c2ce8aac9283 0x2fd631b864e97e7 0x2e425fbc2e30ca1 0x19442bb8bdb089e) (w 0x2fcc5998aad1672 0x21fc2c74b918b26 0x2fe62b0863b10ea 0xaca37cc6f90949)) (q (w 0x104c5fc4bfb8ae2 0x22041fa8b91110e 0x221c2e2836910ee 0xfd444088771722) (w 0x48c5e34bfd86d2 0x14ec3fe840d17b2 0x258456d87350a26 0x15d41bc83f51102)))) (q (q (q (w 0xda443b854d0b26 0xda41fa859317da 0x21dc2a68bfd095e 0x17142c747fd910a) (w 0x15843fe88870826 0xda431d887510fe 0x1dc33a47fd910a 0x19b25e3cb01012e)) (q (w 0x181c2e185af05d6 0xd3c31a861f17c6 0x2224556864b0ca2 0x177a175c88117e6) (w 0x1dd42a08b0107fa 0x314587875b0f42 0x21ec25284ab0872 0x15f42b2835506ba))) (q (q (w 0xfd432f887305d6 0x25843c6854106d2 0x1d6c3d087750e9a 0x22243fe8883161e) (w 0x94c30342eb910a 0x1b2434181c70c52 0x19aa2efc83d10fe 0x177c385850b0c4e)) (q (w 0x17942f481e30b06 0xecc1d58aff0b5e 0x221c47184130b8a 0x1d942a0887510fe) (w 0x1e843ba89610f1a 0x177e4428b0f0eb6 0xd741fb8bd5176d 0x1d5438e83f796a2))))))) (q (q (q (q (q (q (w 0x103c285870713d6 0x150429d8adb0822 0x1dd43a689610e6a 0x12bc587875b0f42) (w 0x220c2ef85e105d6 0x18ec43a887f0ffa 0x207c43e888906d2 0xffa175cb9f110a)) (q (w 0xd74393871b173a 0x5fc33f86be8ffb 0x12641d9819f0046 0x15942b58be50f3e) (w 0x21d443f835d0ffa 0x5fe3938541107a 0x2e4444385c517f1 0xda41fa888116d2))) (q (q (w 0x2da644288770a9a 0x12c4383875516a1 0x1ff40bf83ab096a 0x20f443a887f06ba) (w 0x3145e3417f8a82 0x27ac1aa83610956 0x15f41e884110aca 0x2ab41a985390c4e)) (q (w 0x10e423d86050c16 0x5fc43d8bf3164e 0x178439a874d0eea 0x177c4b0899b0f42) (w 0x21dc5b488830a82 0x20f443a887f1102 0x22241b4863b07ea 0x13ec5dc84fb110a)))) (q (q (q (w 0x207c43e8b9f05d6 0xd2c1ce8aac82ff 0x19f436181c685d7 0x1e843ba86048757) (w 0x3a413482b48bbf 0x104c5df849a8ffb 0x2cf41d8888706be 0x1814305861f012e)) (q (w 0x110441e85610a86 0xea438387450e16 0x15a21d4c87510fe 0x2e463258b698afa) (w 0x1dac3358ab50bc9 0x2ad639b89e70e76 0x18da5cec2cd0c9d 0x4145804bc78526))) (q (q (w 0x1dd41d484ea97ab 0x2b8438d87270e62 0x12d4258899b0f42 0x22241b484411736) (w 0xea60bf85010b4e 0x16d42ec8b331659 0x194431a834f17c6 0x22042c98b3d155a)) (q (w 0x2f962098b4097b3 0x2f145ec8bf9910e 0xda41fa83a910f6 0x207a1d4c17f09c6) (w 0xd7425a84b11702 0x20f443f84411736 0x5fc4cd87310e4e 0x2fcc5934b819112))))) (q (q (q (q (w 0x13ac2098439110e 0x21ec40f81191682 0x220c4cd87311702 0x140432e88730752) (w 0xda41fa888110ee 0x59431b43a982fe 0x17fc59b4b818b42 0x221c47184130b8a)) (q (w 0x5fc280885f075e 0x29125cdc8851112 0xd841ac80430b96 0x15042b285b30b5a) (w 0x2bc45cd85931106 0x111c398874d0eb6 0x266c3d08b0f087e 0x20f443a887f10be))) (q (q (w 0x22141d7888906d2 0xd662be817f0a02 0x170c2e28be3110d 0xd3c30f86350cd6) (w 0x2ab432586510696 0xfd444089610f1a 0x5fc280888506d2 0x2bf21acc3a906b2)) (q (w 0x5fc1ac83a9895e 0xd665fd84ac82ff 0x1e963d284411781 0x17da5cdc7750f41) (w 0x18cc5ce4bc1881a 0x2cce5998bda973b 0x2cb25e5c39b1795 0x32c09f4b2d8bb6)))) (q (q (q (w 0x1c06380854497b3 0x1ec25f1c65502fd 0xea45b94bfb8826 0x10345484bfd82fe) (w 0x1cd43c685350cd6 0x187c4b08a918a02 0x25944438593167a 0x25962808bfd06d2)) (q (w 0x221c3b28bfb1765 0xda42be859312c2 0xe141ff4bff82fe 0x11a404c8b990822) (w 0xebc42f85cb15e2 0x187c3358655110a 0x1e3438d87310c96 0x21d443f89611336))) (q (q (w 0x2ff41b4817f0bfa 0x25965ff89650a02 0x221442f8439164d 0x21dc5fc859d0caa) (w 0x2ff41b4817f07ea 0x25964b2887b0a02 0xffc23483851731 0x6bc5d04bf98a6a)) (q (w 0x103420a85fb0f66 0x172c578809917f2 0x2f8c44283af10be 0x19ac2e18be5110e) (w 0x192c328861f0c66 0x1e3438d873112ca 0x21fc4b0899b0e6a 0xda40bf85fd10ea)))))) (q (q (q (q (q (w 0x29123d9c50117fa 0x1044207803d003e 0x1e9c578843b0886 0x1c6c28083af10be) (w 0x15a45d9899b0e62 0x1e84441874d06ba 0x21d443f857d17fe 0xda221dc17f107a)) (q (w 0x2c2a1b4cbfd0c96 0x170c54885f3091e 0x221c280878d0cd6 0x22141d7885f0b8a) (w 0xda430f866b17c6 0x25844cd878d0e36 0x2dcc3d9843b0a02 0xc64196417f82fe))) (q (q (w 0x10ee2a48bb086d3 0x20123d3c13d09d5 0xf1420347b38622 0x20162eb8352878b) (w 0x15d24b2c17f1645 0x11c54a4a9186e6 0x220c2a08564952b 0x100c4ea8b0b86aa)) (q (w 0x2d8458584a49647 0xe9c5708b0b8872 0x2d9c5784b739646 0x19744398965074e) (w 0x2d9e442899b0e62 0x15f40bf887916e6 0x2dce44487a10e9a 0x2d9a5d0c6350c9d)))) (q (q (q (w 0x170c2f988870b8a 0x187c4b0878d0cd6 0x13a25b3cb730c96 0x2c2e59183a71616) (w 0x2d025b9c3a70815 0x2d065dc8b67081a 0x2d9e4f587130771 0x187c5d9c2e30c9d)) (q (w 0x2d9c1eb8be38cd6 0x11443a887f0b4e 0x167c2c9819497cb 0x164c3d8888697f3) (w 0xb4c5994bfd8afa 0x15925fecbfd0ca2 0x192c33a857d06c6 0x1814305861f012e))) (q (q (w 0x2ff444143638a82 0x27ac4b2840d06c6 0x2f94442854d075a 0x20f443a887f10ee) (w 0x1d9425884b502fe 0x1dd43a689610f1a 0x2bf425c87d90f42 0x13a42758045074e)) (q (w 0x2224220899b0e62 0x2d065dc8b4110f6 0x2f960bf8a7110f1 0x1d341de89dd1645) (w 0x1e841a9857d0e6a 0x15345d88a9112c2 0xdcc2278be5110a 0x220443b887b16c2))))) (q (q (q (q (w 0x2f960bf88791112 0x2e7a5bfc4b916fd 0x87c4e34b9f9682 0x2d7c2e285e7060e) (w 0x22142be8593110e 0x2cca4e3c9610eca 0x2f8a16bc65105ae 0xb5c2c988870b8a)) (q (w 0x25843c684b90fb2 0x2e7c2a68adb110a 0x21f45dc887717ca 0x7f45b54b339682) (w 0x2ab430f834f0cd6 0x2dae44288810c96 0x15941e383550df1 0x1be651b85411646))) (q (q (w 0x2e7e2be899f0ac9 0x15040bf887916d6 0x1e843a689610f1a 0x220c32d8889110a) (w 0x258439a89dd10fa 0x2cce5dc8b411666 0x17a2329c61f0ca5 0x27e443c4b418ede)) (q (w 0x941b34b6b82fe 0x2bf25f1c497092a 0x2d4c56d4be59452 0xf24274883f0872) (w 0x21e451b8965074e 0xf264cd873102fe 0x272c1e4840d1751 0x2ccc4458be51336)))) (q (q (q (w 0xdac5d543c990fa 0x196c1e44b538696 0x12ac5ba87d88793 0x18fa5bac4af098e) (w 0x14d439c89510c42 0x10342be88891116 0x15345488b6b1666 0x21dc0bf88790792)) (q (w 0x1f640018ba48e73 0x12bc2638b750956 0x15ec0d6873916eb 0x2ccc44583731522) (w 0x21e443b83c90a9a 0x1e343b0473982fe 0x2ebc442888712c2 0x1ce45148b5d1112))) (q (q (w 0x1ce61e48b331116 0x14da5aec39d12c5 0x1c3c1b247818f02 0x188c2b386b7004e) (w 0x2d5c2bf841f0832 0x21d443f88870e9e 0x1e843a6888302fe 0x2e9657c85ac8e9f)) (q (w 0x10241b58aa90b86 0x14d43a78ba99102 0x1cd42a0817f10f2 0x220c587875b12c2) (w 0x2c2a3a7c48d1116 0x5fc43c88870afe 0x1e843a6899b0e62 0x12bc43e88891106))))))))) (q (q (q (q (q (q (q (q (w 0x5fc43c874f1752 0x220c587875b0a82 0x1be23a7c8891116 0x16a421c86050c7a) (w 0x1d3c2718adb095e 0x1d342a0817f10f2 0x222c44187a10eea 0x258439a89dd1112)) (q (w 0x179c0f185ae8b53 0x1c1c0ce815d0b92 0x188c31286450ace 0x2d5c2bf841f0832) (w 0x20f443a887f110e 0x25843bf87650a82 0x2c3c3ad87a10e9a 0x11c52246239106))) (q (q (w 0x170c2d685af07a6 0x8c2be85850be6 0x12642b2843d088a 0x2d641aa856b092a) (w 0x28a429a840d0c46 0x21d443f85a910f6 0x15040bf8879107a 0x266c39389610e6a)) (q (w 0x2c3c3ad87a10e9a 0x2224442888b1106 0x188e35b870e8b53 0x2ccc1e487390b51) (w 0x161c0ba85668793 0x16a632a83c88b0f 0xcb42be821f0bcd 0x10344fc46f98c9a)))) (q (q (q (w 0x1c1c3bd862e8e73 0x1d3e1b589988c5f 0x2daa3bdc02106cd 0x22042a4895516ba) (w 0x15260bf887906e6 0xb5a4aac9dd13f1 0x1f644e3864b0c1a 0x25a44aa887b0972)) (q (w 0x5fc43c84af0caa 0xeb431742d79116 0x2bfc335886b08e2 0x1d943c687310eb6) (w 0x25844cd8b0f0616 0x21f444285c516be 0x196432b865510e6 0x221c2fe887510fe))) (q (q (w 0x18ba16bc2d71106 0x100a238c28108e2 0x3a4254462f872e 0x19aa22dc45b0fb3) (w 0x2b6a238c67108e2 0x179216bc3c905ae 0x258433587650c7a 0x152444285c5138a)) (q (w 0x21e44fc840d110e 0x152631d8a2902fe 0x66c2b4802106c9 0x1c1c35b815d0e1e) (w 0x19ac20c81e90c5a 0x1e343a685e50bce 0x25843d08b5f0eca 0x21fc2d488850b8a))))) (q (q (q (q (w 0x12dc261883d10ea 0x220c2bf817f097e 0x221c1e48adb0a92 0xefc4a7419b85ae) (w 0xefe1f285f285af 0x1526212859313aa 0x29922d4c3e5080d 0x184c5484955884a)) (q (w 0x27162c98b3d16c2 0x12a432782a90c39 0x7f24e3c4510c62 0x27761a984290b3a) (w 0x2a8a532cb4f06a5 0x6bc5964aa38852 0x17cc2fc81fd0c66 0x2c2e2c98b3d0ca2))) (q (q (w 0x101c5bd8657079d 0x2772596c9dd0696 0x116c4e3883f1096 0x271443b854b1102) (w 0x12bc51b888b0caa 0x2e6222dc17f10f2 0x20fc274808b08d2 0xe9c1de83c110fa)) (q (w 0x21fc29c8389080e 0x28dc24685fd10ea 0x266c39889610e6a 0x212e1e8817f10f2) (w 0x187432c80a51365 0x18c44d9c4a90c9e 0x116c42589dd08a2 0x21dc32a854b1102)))) (q (q (q (w 0x21e444584af138a 0x271c4d9445b82fe 0x10944ee84510c62 0x271432a854b08b6) (w 0x5fc43c888110ee 0x1a0222dc4af1116 0x1964439811b003e 0x15f42b4883d10ea)) (q (w 0x13b42f98443091e 0x21f41d383e509d2 0xf4446784070e16 0x12c425a887510fe) (w 0x1d34596888310f6 0x2c2c4cd87a10e62 0x116c44088770caa 0x5fc43c888b095e))) (q (q (w 0x46c206879c8237 0x46e0cd83c915b6 0x116e1a4834f09b1 0x255226cc0d915d1) (w 0x21dc5b089f908a2 0xe9c4b2454b9102 0x2aa42e1867110d6 0x18ec4408539081a)) (q (w 0x1d3c587875b13ee 0x258439a878d0a72 0x1954439887d110a 0x21e42a586590cae) (w 0xf943dd454b82fe 0x1d3e55484070c63 0x1eee31d8a2915b5 0x2aa21dfc3bf03f9)))))) (q (q (q (q (q (w 0xe5c0fe46318c62 0xd2432a884b8812 0x152c3dd486b8852 0x46c0cd83c91772) (w 0x66e206874e8237 0x14ea1e4c6d704b5 0x27e420685e50ede 0x2a522a5ca910afa)) (q (w 0x1d6c3b585af15fe 0x150458787a311c6 0x17140bf887510fe 0x102a3a7c885110e) (w 0x12bc25287bb89ea 0x5fc43c83730a96 0x27643bd84988a97 0x1042d8477b8f42))) (q (q (w 0x26a43bd48e3838a 0x107c38589eb0dfe 0x1dee287850b0a66 0x163c4b2c4b70a75) (w 0x1d6c39a88e30ef6 0x152c43d8b0f12c2 0x221c2e2874f1106 0x5fc41e887510fe)) (q (w 0x197c439850f0a16 0x140443e865b110a 0x164c548454b8236 0x1d3e2be81fc8b1f) (w 0x101c1aa83bd0aca 0x220c2a0877b8812 0x14ec206858f1353 0x1e844b0874d0e6a)))) (q (q (q (w 0x196c2a6854b110a 0x21dc08d850110fa 0x26ce0bf88791112 0x150447183b70b59) (w 0x27ac3a985c30e26 0x15f41c5840d0be6 0x254439a863f0a76 0x2c3c3d089610eb6)) (q (w 0x238e44586210bc2 0x142c43a887f1366 0x221432f88730a1e 0x21f432d854d0a96) (w 0x222443b811b0a02 0x2ac427c49b382fe 0x1dec21289dd089e 0x1e843a68b01020a))) (q (q (w 0x262c2be8b22938b 0x113c27a8375155a 0x271406284a90956 0x1e84441874d0a82) (w 0x153444288810b1e 0x21e444488770cb6 0x165c5ba488182fe 0x27161b98a910af6)) (q (w 0x220c2a08b9b176d 0x130c4f5871d138a 0x12bc440888b0c42 0x21d443f887b1366) (w 0x21e4287850b09f6 0x15342a5888502fe 0x46c280887d0cb6 0x1262440c88910ee))))) (q (q (q (q (w 0x15d41a7835517de 0x21dc2a6859303fa 0x27161c585649367 0x14ec20689b31351) (w 0x25844ec874d0e6a 0x22140bf88790f42 0x21d443f88e31112 0x21cc0bf850f0a16)) (q (w 0x15342a588850cbe 0x46c280887d0cb6 0x5fe444888110ee 0x124c580811506c5) (w 0x220c2a08b51091e 0x1dcc3a6876b17fa 0x21fc58787a10f46 0x12dc257883d10ea))) (q (q (w 0x1d5425a848d1452 0x14cc25a89eb0e0e 0x152c2f0888102fe 0x196c43988850a9a) (w 0x21d443f88770cbe 0x140443e850f0a16 0x16ca0bfc8890236 0x5fc40f4363838a)) (q (w 0x46c280887d0cae 0x5fe1bb84088237 0x118a1bbc47908c5 0xdcc370454b8996) (w 0x12ac0538b60903f 0x28c57a483d86e6 0xe844b148738156 0x1dfc31f48798aea)))) (q (q (q (w 0x1dde393877690fb 0x25aa43fc36d17d1 0x1dbc2f54881881a 0x26a621189a311c7) (w 0x12524d9c441092d 0x25f432249c78882 0x2a5612682ae9453 0xa8a554c68b05e9)) (q (w 0x1a1c2b24ab18dca 0x164c2ba46878542 0x2c8e32b8aac9617 0x18da596c2e10ca1) (w 0x2d3e3268b338906 0x2d062118b411345 0x13aa5abc2930c99 0x29c0aa4b59821e))) (q (q (w 0xc443384b5d805a 0x2dae0db821896bf 0x11e44c34b7585ea 0x2dee55583750956) (w 0x2e6e2c4858b1715 0x1a025d4c07d1125 0x19fa5d7c111022a 0x1ed25f2c113022e)) (q (w 0x344214be980e2 0x18125f7c89b0022 0x1c5f74bfd8c42 0x2ffe038889297df) (w 0x872600c23b0431 0x2bda601ca87032e 0xc410e4c058082 0x86c50e821c980f))))))) (q (q (q (q (q (q (w 0x302e11d821a9813 0x17da606c1850aed 0x170c5e04c0f8b6e 0x2c5e23c8b169783) (w 0x137a608c3e3079d 0x2fba26ec4dd0696 0xc8c19084df9136 0x304e0d6819697df)) (q (w 0x28ba60ac1850429 0xb7c26f4c17821e 0x287410d44df85b2 0x306610e8a82943b) (w 0x306e53b87831411 0x282a550caa1080d 0x2eec41d8963145a 0xe9c20084a5095e))) (q (q (w 0xd4c227883714ee 0x20e45428a091426 0x269c32d86570a9a 0x1da45054a2d904e) (w 0x2eec41d8a4f1836 0x209c5048a13095e 0xb4c53f4769881a 0x49c3fb85130ee2)) (q (w 0x121c27c80a3142a 0x20ec55c86510c3e 0x28443a4857d0afe 0x12a45b083551416) (w 0x28b44c18769094a 0x208c54288390b8a 0x113c32f865b0cae 0x10ac2168353106e)))) (q (q (q (w 0x2824509840d084e 0x10ae41389a714ee 0x1da627c80a31429 0x1d22516c40714ed) (w 0x1504527896d0a62 0x28b2298c83b0afe 0x28ec2d7496d8856 0xc442e281c1152e)) (q (w 0x195c4118a851422 0x28b64d3865f0cb6 0xc445178a6b152d 0x6dc0e08c189477) (w 0x1d6c07485b31826 0x208c265874b0952 0x197c31881fd0ef6 0x282c1a986571422))) (q (q (w 0x284c204837306d6 0x2a141de83a7104e 0x28dc50a845914f2 0x29dc4b683c70856) (w 0x2852535ca09134e 0x306650480e901d6 0x2a0c32f8a1d1805 0x15ac53f817102f2)) (q (w 0x1d74254874d1832 0x28442988ae50996 0xd4c22c86571072 0xdd41b58a0b142a) (w 0x2824509835506e6 0xf1c1de83a7104e 0x20dc2e28a77134e 0x25b453c8a8514d6))))) (q (q (q (q (w 0x25b42048a7692db 0x260c3b4442b8856 0x1da64d38a771412 0x28444118a4f0db9) (w 0xafc32b865f1072 0x3144d38c1914fe 0x29f45dd883b095a 0x284c50484a509a2)) (q (w 0x269c53b89a5104e 0x26944a087688dbb 0x12b436e83bd0806 0x29dc5048a13094a) (w 0x2a5a36ec827134e 0x20dc4b6c73713ce 0x260e20684250a7a 0x27c621189f1152d))) (q (q (w 0x19c402985c307e5 0x1cdc35389e7026a 0x7ec03240538e82 0x1aca032c5f707e6) (w 0x159438280b3033e 0x252438b81330ad6 0x1e643c683b70d4e 0x1bcc33881c5037a)) (q (w 0x108403285c3147a 0xf444c180530a7a 0x20bc412881b07ea 0xc4428989f1106e) (w 0x2942029c7ad0fee 0x29fc3c682b51292 0x2eec527877114ce 0x28443fb851300a6)))) (q (q (q (w 0x2a409188231072 0x13e432f8657020a 0x209c4d384e31426 0x28541aa8a850856) (w 0x12842578a7706ea 0x12845508a090dba 0x29dc50486dd1426 0x15f415b868680a7)) (q (w 0x187c527864b0c9e 0x197c41182570ee2 0x195c3fb88391422 0x1da453f84fb0a2a) (w 0x14c25480c51832 0xd5441389a71426 0x282453b86dd06d6 0xb4c17180ec80a7))) (q (q (w 0x299c30f8a4f0c9e 0x192a032c74b13ce 0x295453e40b397e2 0x2bb407389cb081a) (w 0x299c41b8a7f0f2e 0x20ec527857f0ee2 0x1942b2857d0166 0x13ec1ba83550942)) (q (w 0x29dc1b585150fee 0x209c50989a71412 0x208c5508a111072 0x14c00586570cbe) (w 0x269c5048a770dba 0x187c57140b39426 0x4cc53380b10d0f 0x1bbc4c586a50f1a)))))) (q (q (q (q (q (w 0x28b451788370dea 0x15ac0b8821d1506 0x158450984a100ca 0x29dc504837506aa) (w 0x208c18886571072 0x19628989a70cbe 0x2eec4f38a4f14cd 0x12bc29e89830e6e)) (q (w 0xc4428980650952 0x20e450887f7081a 0x49c559804b1046 0x13e432f8657020a) (w 0x284c029800b0166 0x209c4d38a771412 0x299a029c6dd150a 0x12a44f3809d0d0e))) (q (q (w 0x18c43bd8bbb0e96 0xc4451e85c5106e 0x10041d385610a26 0x209c1b583bd06a6) (w 0x29fc12b860680cb 0x122c3b98c190c3e 0x1dec5dd874b0952 0xf1c2b08a090c62)) (q (w 0x269c53b83bd06a6 0x86c54140b39426 0x2a741958171044a 0x1d343b286510ad6) (w 0x1d743ac857d1776 0x171457287490a62 0x2ec05988370846 0x20e450880650fee)))) (q (q (q (w 0x197c32b84f31046 0xf1c2008353142a 0xdac02983a7077a 0x284c36e835506ea) (w 0x209c4d38a771412 0x14e542842b0f5a 0x1965568b811571 0x15fc3028a3f0bc9)) (q (w 0x261a059c83b149e 0x284c03280bb893a 0x113c2b0882714ee 0x108c54285c50166) (w 0x284441b842b0f5a 0x28244d384571072 0x100a279c0530872 0x13cc1b584cf05d6))) (q (q (w 0x20dc21185c50166 0x10ac3d68a771426 0x284441c8439150a 0x269c27a8a0908ae) (w 0x2a8c53240b380a6 0x29dc50984f50166 0x269c029844f104e 0x14e4d3865b1412)) (q (w 0x21e2059c28904e1 0x15345dd8353175a 0x209c5098a79077a 0x29dc029883306e6) (w 0x269c504844f08ae 0x14c3c1883285d7 0x2d74255442b94ee 0xafc5584457894a))))) (q (q (q (q (w 0x306431f8a7f0f0e 0x20ec5278a7d018a 0xbac5dd84d115ea 0x15f40b88457095e) (w 0x20e42a685750af6 0x20cc1b988271426 0xef453c8a0900a6 0x195c53b89a7078e)) (q (w 0x14e504842b134e 0x286a175c1f70431 0x862215c1630462 0x8e410c44f38be2) (w 0x14e29280528a63 0x56229ec3770955 0x304420445e5814a 0x10244c284aa8d0f))) (q (q (w 0x1bce2e6866c8dbb 0x12b4254839506f9 0x1d2e1e684f88e93 0x8723aec18d0565) (w 0x64a3b4c15702aa 0x1dc62ba857b035a 0xdd455584790955 0x260e1d085788f0f)) (q (w 0x15ea4c2c4230f7d 0xd542b5498b86e6 0x27c61b98770934f 0x5940d482730561) (w 0x28ea504cbdd032a 0x288c4934a0b8a26 0xcc431183649423 0x284e1f484368c47)))) (q (q (q (w 0x83a50ac7730c11 0x95c14f4a1d8d9a 0x156c5488916945b 0x1b7457a4a3d8ab2) (w 0x2ea36ec3730f06 0x154452340bb88f2 0x8fc1b44a47866e 0xe841cb84aa94a3)) (q (w 0x19ec347805494ab 0x7dc101805080ab 0x299621189368d1f 0x2a52533c9b513f5) (w 0x1a2c10782f102e2 0x10a44254a6b8d9a 0x212e2c985768853 0x29de10f8171041d))) (q (q (w 0xbc253cc40d15d5 0x260a53ec24f0616 0x15042d7498386da 0x28944024a7f8382) (w 0x2a0e1cb837e900b 0xdfa542c5c50cd9 0x15043034aa1872a 0x1edc0388822955b)) (q (w 0x2b8e03e87ac9563 0x1bc3de4aeb80e6 0x17aa576caeb1052 0x36424b4b81882e) (w 0x20a4085880697e3 0x42c40a4c119156 0x14da60cc8b9106e 0x2a343394c1b8a26)))))))) (q (q (q (q (q (q (q (w 0x71c33f86c6983b 0x308611b87cc983f 0x248c00680070e29 0x8cc11680069847) (w 0x8cc116881c984b 0x30a60f981dc984f 0x211a615c8310021 0x30b6459800d000e)) (q (w 0x20c400680070e11 0x55410a4c2b9856 0x5bc006800702ae 0x30c625b8afa985f) (w 0x9c2616c0111859 0x30ba619c3050cb2 0x30d63b68c2f8022 0x290261bc18b0439))) (q (q (w 0x30e62fa85f907d6 0x274a61dc2fd0429 0x1e0432149d38c42 0xdee2b1837a8c87) (w 0x117a3c0c4411861 0x6a410d4c318956 0x108c4784c3d835e 0x131c3e84c3f882a)) (q (w 0x131c3f34c419032 0x29542d14c439226 0xf3427c8660988b 0x25662118958879b) (w 0x1512623c5031001 0xffa624c6830e8e 0x146c1f94c4b875e 0x1404289880a8a37)))) (q (q (q (w 0x313e31088f2989b 0x1f32628c6211265 0x19740ed4c538c42 0xc140528c3298ab) (w 0x1c9639289b298af 0x87262cc5411139 0x8cc0b74c5b831e 0x317e2e2883498bb)) (q (w 0x31862548b1d01d9 0x86a631c18f0435 0xe845a24c65805a 0x2d1a633c64d0c9e) (w 0x319c31b84830696 0x31a610882ae968f 0x179a635c4130a71 0x91c6154c6d8afe))) (q (q (w 0x164c2fa4c6f8482 0x31ce0f9821898e3 0x13b263ac2e10c99 0x10c41a94c77875e) (w 0x2eac002837c98f3 0x171456f437d88c6 0x6cc1d085a495bf 0x7042d74c7b8c92)) (q (w 0x31fe280882c98fb 0x4ba640c59b0aed 0x194441d4c83809a 0x20d2642c4af096e) (w 0x32264168c878cb6 0xaba645c2d306d1 0x25e43d14c8d85a6 0x8b410c49798a82))))) (q (q (q (q (w 0x32461ce85a4991f 0x324e0b582011435 0x325625b84b90fe9 0x9ca64bc4c70fc9) (w 0x18561448615015a 0x13ce1ce84f30b41 0x326664a8c971209 0x326e3f184b911c9)) (q (w 0x272264ec289055d 0x1a3433649e993d2 0x1f4c263883a8d1b 0x12941cb8b26993f) (w 0x2dde5bb85669943 0x1fca651c4b90fdd 0x2941394ca58972 0x84a653c2b3055e))) (q (q (w 0x73c10c4ca9836e 0x1fdc2118bd09957 0x2f460a381430f5a 0x32b619183211855) (w 0x32be122823f1855 0x30e432684831009 0xbec15748058ca2 0x6b410d4cb1994e)) (q (w 0x102265ac1b11967 0x10a2279ca8309e6 0xf3c4a244298692 0x167c61c4a838692) (w 0x12941cb8650996f 0x2b9e1ae8ae6872f 0x32e625786511931 0x32ee45084131125)))) (q (q (q (w 0x2c4126861f052d 0x279c09982f30cde 0x2c618886a30de2 0x1a8e38580750d01) (w 0x15325ffcbff0f69 0xcf45ae454d867e 0x2c5e24f8b1696bb 0x2d121f7c55d07dd)) (q (w 0xb4426f4b458ab6 0x325e25b8c9689bf 0x20725a4c52b1691 0x14b45f8481d8022) (w 0x26ce29389b28a5b 0x2fca5cac52b1729 0x14c08d434d869a 0x291e0a98a4697e3))) (q (q (w 0x2e621cbc4cf072d 0xccc5b34b99866a 0x1e9629487a496cf 0x2ea5f9c14f183d) (w 0x288c63340bb867a 0x319e0b18cb6983f 0x2e2a577c16b15dd 0x154c5cd4b8b8aaa)) (q (w 0x2dee0048b7a9737 0x12ea431c55310c5 0x1407944bb8a5e 0x5bc40e40f181e2) (w 0x14be2908b7e81e7 0x2d4a293c527138d 0x148c635481d899e 0x10ae0b5842a938f)))))) (q (q (q (q (q (w 0x13ca42fc52910bd 0x1a4403f44f3950e 0x22cc6164b7f8cf6 0x30a66148212985b) (w 0xcb2635c5410acd 0x15c46094cb79462 0x272c29b4cbd8062 0x33063c28cbf8a26)) (q (w 0x330e3d58415100d 0xcb2662c6571059 0x16dc10c4cc78592 0x332e1a48a409993) (w 0x333610d8183185d 0x86a667c1dd0431 0x16fc10c4cd182e2 0x9cc00281948b7f))) (q (q (w 0x33561428cb119a7 0x335e2ad855d0be9 0x307a665cccb0b45 0x2a0c1bf4cd9831a) (w 0x340b7815499b7 0x337e66c82b299bb 0x158e2bb85630b49 0xac22d2c5930c99)) (q (w 0x1bda670c64d0512 0x75c2a64ce38622 0x339632d891283af 0x339e496857f1275) (w 0x33a6494857f1269 0x33ae00680110ed1 0x8b4119816f184a 0x34008870c99db)))) (q (q (q (w 0x33be119822d184a 0x1c00680110e85 0xb241698cf1924e 0x15ea679c1af045a) (w 0x17145a0437b86f6 0x33de310890299eb 0x26e267cc3af0b65 0xc1c4f749b98396)) (q (w 0x33f61d2803499f7 0x30ba67fc42d0291 0x322a680c319062e 0x120c5e34d03847e) (w 0x167c5c18b930c9a 0x31541824d05848a 0x153262ac00b0146 0x4343c04d078cba))) (q (q (w 0x2a2e1228a8a8f03 0x1812684c0e70561 0x2ddc3364d0b8882 0x248a5bbc5c50a82) (w 0x308a686c9270c42 0x3400887430c42 0x290a687cd0d000e 0x440ad4d11845a)) (q (w 0x344e2ac8007001a 0x3ca68ac18d0ac5 0x440aa4d1784c2 0x346e0b7800d1a33) (w 0x18da68ec22d06d1 0x188449b4d1f88fa 0x206428489129a43 0x34960c18d009a47))))) (q (q (q (q (w 0x179a693c2110659 0x15042bf8607147e 0x140432f882c947f 0x34ae31088a49a53) (w 0x34b617082330659 0x18be2d0839d0c5d 0x1a02697c57f0c81 0x1a02084c109020e)) (q (w 0x1d9c54e4d318192 0x9841824767952e 0x50c3e94d33863a 0x8f41218d169a6b) (w 0x34e60a287ac9a6f 0x2e4a69dc6591071 0x345c1584d3d895e 0x2a7269fc02d030e))) (q (q (w 0x72c10e4d418ede 0x35165a087ac9a87 0x1d826a3c4a101dd 0xe6c3284d498a02) (w 0x1ddc304439b873a 0x9ac13086368eef 0x34ce0928d329a97 0xac26a6ccb11705)) (q (w 0x353e13483050146 0x2dde310857f16ed 0x86a6a8c2250f59 0x332c61c4d538306) (w 0x355607482b09997 0x345a6abc18d055d 0x356615882b30312 0x1bda6adc2f90659)))) (q (q (q (w 0x15fc2b34b139626 0x270c37b4d5d941e 0x2d3c5c949c38a6e 0x357e1198c14969f) (w 0x19426b0c35d1051 0x35963268d639666 0xa826b3c2e10b36 0x1a343034d6984ae)) (q (w 0x31d416d8d128d1b 0x11f458e4c758c9a 0x1f5a599cb330c6e 0x1c3f5800d0022) (w 0x1c3b14d6b8fd6 0x35b648d8011001a 0x35be008800702ad 0x440068007109d))) (q (q (w 0x42c40548eb91d6 0x35ce2c98bda9ae3 0x35c26bac5411215 0x65c10d4d718232) (w 0x32a60b88ca89aef 0x1f926bcc14515d9 0x227a3f2c0d90196 0x2b6a6bdc88d0382)) (q (w 0x35f602987f3098e 0x1fda667c003199d 0x20026bfc10f0232 0x333c0cb4d81821a) (w 0x208c06688ac9b07 0x33444a4d858fba 0x1fb23f2c7e50fb6 0x1c326c3c1790196))))))) (q (q (q (q (q (q (w 0x245c0068011000e 0x308e0088c229b13 0x362e3e4806f1069 0x20b26c6c4a117d9) (w 0x19ca6c7c7c100de 0x1bc41d4a1d943a 0x10b42fc4d918f9e 0x365606c82a29b27)) (q (w 0x5726cbc10b17b1 0x36662ab819d04fe 0x2f822cdc59b1659 0x156c3254be18c3e) (w 0x171463e4d9b8abe 0x105e20b88669b3b 0x367e3df806f1055 0x142c3834da190f6))) (q (q (w 0x36965b582f09b47 0x218a6d3c99f0ad1 0x142c3854da98a1e 0x130c5824dab8a1e) (w 0x368e2878da2960b 0x31226d6c7450a89 0x2cea6d7c6210c5a 0x107c3804b3b831e)) (q (w 0x8e01181808e03 0x36c62bb8cb50ac5 0x36ce15e82bb0d05 0x4fa6daccf70c81) (w 0x19a429c4db7818a 0x1d7c2d74db98bd2 0x36f628085389b77 0x20226dfc6811b55)))) (q (q (q (w 0xc1c18d8a970a26 0x2d761e38b5c9b83 0x112a6e1c3c7080d 0x45433a444b88d2) (w 0x32060c28c809b8b 0x30e26e3c10b1011 0x1e8a6e4cc7103ee 0x19ca6e5c5c51b76)) (q (w 0x8c44294aa99552 0x218c2b34dcd846a 0x28d62be8a349b9f 0x23dc4e6811916b5) (w 0x10543ce4dd19056 0x13b26e9c8090a26 0x1f922d5c6710b56 0xc8c4294dd58286))) (q (q (w 0x37566ea8ae89baf 0x2dd26ecc1850435 0x5c410a4ddb9632 0x1efc21187669bbb) (w 0x87c11c82371202 0x23fc08c85011bb6 0x1d9e32a865711ee 0xc4440486b11ba9)) (q (w 0x195c47b89cd0ece 0x7223b3c82b115a 0xe3c2e8870b0d92 0x17a4178846f0a1e) (w 0x25ac3ce8a9d0bd6 0x108c08a876b0d16 0x14c5ad87a30ce6 0xa92364c8f91186))))) (q (q (q (q (w 0x50c0db87e51bba 0x1b94345880905e2 0x14c5ad86730216 0x273644a890304ae) (w 0x108c3b589cb1b71 0x36e602987a31336 0xadc4cec0531339 0x375e1908dd69bab)) (q (w 0x8dc48086c90f7d 0x95c103821f0472 0x22b448189cd112a 0x24046dc87be8d93) (w 0x273610f8239046e 0x1f944e68dd50659 0xc1c18888090286 0x1d9c48182570d92))) (q (q (w 0x1b2641588ad112a 0x14c21185130f39 0x18cc16d864e8ecf 0x36e62118dbc939b) (w 0x19d26decc9915b5 0xe245224dd581aa 0xe423b808d003a 0x14dc29c866f07ba)) (q (w 0x1e3409a8133027e 0x1bbc35286891396 0x42c28982f30dea 0x1b7a01cc5250622) (w 0x23629281190a02 0x4ce08c865711ed 0xf76142828313dd 0xe7e1d2839f0bf1)))) (q (q (q (w 0x2f321d2c50316b1 0x95c5ad46a58c3e 0x251450984068ddf 0x2f36211879c9427) (w 0x23926edc5030f39 0xe1c2c84ddf80fa 0x364a2c8c5670ad6 0x1bc3df4de18afa)) (q (w 0x379640481451bc7 0x1efa6f0c2491bc1 0x9246c94de78492 0xaf40b9829e9b27) (w 0x70409982f49bd3 0xc446f2413391fe 0x21ec32a81331bd7 0x14c339868b0d92))) (q (q (w 0x4f41524133915a 0x374632d8dd09bdb 0x19f46e2c1111b89 0x37b4187817702e6) (w 0x1b9458d82f114fa 0x23fa6f7c6730d16 0x95c6f781c11ba2 0x230c47c88511056)) (q (w 0x14c09989031bd6 0x22b4364887b112a 0x3446ea41339056 0x5dc0b98abe8d93) (w 0x14d20b9c1b9037e 0x70460e41778986 0x150c3128606983b 0x19fa312c74502ba)))))) (q (q (q (q (q (w 0x20aa6e8c07900ea 0x37440ae4dd58fca 0x37c603987be9bd7 0x132635b87290991) (w 0x17dc2fc85db17cd 0x1ca42178c788e53 0x2f9e0e082f08e53 0x2d1a63cc5411b95)) (q (w 0x182a6f9cc1f0512 0x26845804df58a82 0x2cd60d98b349bef 0x10c62ca84310bf1) (w 0x1504587875b0b65 0xa1414582ae9bf3 0x37f60c18ca69bf7 0x17d257ccaf90b61))) (q (q (w 0x7bc02a4805900a 0x31c06483e10076 0x2bcc09a82f50ce2 0x264c353868b13ce) (w 0x42c18887410e6e 0x15631088168077 0x97a09acafd112d 0x140448941ef919a)) (q (w 0x1a9e0e58c3887c3 0x2d9a466cafd1059 0x7d409d4dff808a 0x12dc20a88f483eb) (w 0x290a700c5370a72 0x1a8408f422f845e 0xcd424d411f8cf6 0x86c08d4e038662)))) (q (q (q (w 0x381610f81710416 0x7be0a8809703dd 0x2c0e06c8b030f15 0x19ba703c0490275) (w 0x1ec08f4e098a02 0x7e46384e0b80ee 0x1f43fb41f98402 0x383e03787ca9c1b)) (q (w 0x1f3a708c06f0f55 0x380429b8e13896e 0x206466189649c03 0x219a4b2ce010a26) (w 0x164c4504cc38846 0x104c3e54e01913a 0x1f3270acc3f0f7a 0x1f3c3d587c10f02))) (q (q (w 0x2b460868ad08f03 0x24e270bcbcd106d 0x14e429b8423096e 0x2f9603c8be49c33) (w 0x352a709c06f1c25 0x1bc3e74e1b890e 0x140420a88e69c3b 0x136a70fc5370a76)) (q (w 0x193c32684810742 0x2de62808b789c43 0x10b42cf82470bf1 0x2ea65d48820848f) (w 0x12343f280cf0fa5 0x19442418d4a9c47 0x35ba712c5930b4a 0x1c2a6b7c16f001a))))) (q (q (q (q (w 0x12442754e278212 0x3409644918e62 0x108c4c7412d8022 0xf4c03c86a2931f) (w 0x13ac276844708d2 0x1e7456d89f70712 0x1a8e0868503161e 0x204c48c88d510c2)) (q (w 0x12445804e299266 0x434248cadb1336 0x2b462818ad09c57 0x2c0439384e5092d) (w 0x308a272c99b15b6 0x104c4b54c239246 0x38be03e88369c5b 0x16e602785b91785))) (q (q (w 0x345e1c155055d 0x1f44274e31800e 0x104c47189c69c67 0x38de28087c09c6b) (w 0x243a1f4c3e90869 0x1c2a71cc815021a 0x1f02286c5110a1a 0x464248451180de)) (q (w 0x38f60378e369c77 0x38fe455807d1045 0x390603e8c111601 0x1242721c06f0f6d) (w 0x2002248c1190a06 0x43c4034e2b9c56 0x279c3d94e4591ce 0x6246534e478e56)))) (q (q (q (w 0x392e0e08aa89c93 0x39362ab85530c7d 0x225a727c5930ca1 0x2912728c8f701b2) (w 0xf6c5c34e538226 0x15d25c3c66b0cde 0x13b272ac33f0672 0x2c3c3ce89f707a6)) (q (w 0x1a8c4044e5789fe 0x230c47c885111ee 0x345c5954e599206 0x397628988169cb7) (w 0x397e0018005025d 0x38c2730c1191119 0x5645e14e3181e6 0x398e53189349787))) (q (q (w 0x37fa732c3b70b61 0x1a6406e4dff87a6 0x1a666a5864e81bb 0x47633d86a10239) (w 0x1a8640383af1025 0x23c20bbc41102ed 0x1cfa733c8ef0b8a 0x39a600680070022)) (q (w 0x39ae25a841112d5 0x3400380110e65 0x247446c89749cdb 0x80461c4e6f90ca) (w 0x14044864e718bea 0x25be4b785369ce7 0x193235ac6b5058d 0x10f45224e758c66)))))))))) (q (q (q (q (w 0x2d0e0e08b429cef 0x13ba73cc2010be9 0x35ba73dc117076a 0x5e463541f183e2) (w 0x38be71788f09cfb 0x39fe477807d1069 0x28b2740c07d1059 0x374c3df4e8382e2)) (q (w 0x270617189c09ba7 0x22f2740ce8111cd 0x3a1645a88b91a5e 0x244a6a8cd51106d) (w 0x22f449a8819182e 0x3a260858a2e9d0f 0x3a2e45e88191076 0x3a3645c81c11261))) (q (q (w 0x38c26e9cdd311c9 0x3422718c16f0022 0x2a32061c0e70186 0x92a546c7410382) (w 0x1eaa747c16502d2 0x306411287b70216 0x3a4e01c88069d23 0x3a4a6e3cdc71159)) (q (w 0x25aa749c8bf11d2 0x383c41b4e958846 0x1eac24887b69c1f 0x38ec715449180de) (w 0x2df60828b7c9c57 0x139274bc0c515e5 0x1ea2272c4b9019a 0x1c42b4e9980de)))) (q (q (q (w 0x52274dc011001a 0x39b274ec32d0492 0x131c47a4e6d923e 0x3a8603e8e9f8fc6) (w 0x3a8e48981191179 0x22f274dc9091d35 0x131c3d44ea5898e 0x14e474f84150f9e)) (q (w 0x313456d4ea78a6e 0x3a9675287dc9d53 0x201a755c5131031 0x144c40a4ead8a26) (w 0x3ac603e8c9a9d5f 0x1f4403884d0075 0x3ad62808ea69d67 0x326e64d8ead0a6d))) (q (q (w 0x17da5dccbb916c9 0x2f3c5a74eb799fe 0xb3c0b281a70362 0x3ae66f982b2979f) (w 0x253275dc07d11cd 0x14dc29c8e9f0826 0x36f66268dbc9d7b 0x329a75fcad91845)) (q (w 0x399c3384ec19bf6 0xac43558db69d87 0x2a3a6dbc10b0162 0x19ac26d85c30736) (w 0x1694328861f0906 0x39b8b26 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,10847144907794660253719),(21,109412682498185),(28,30225580726323327115976733),(29,58654092088313072830302889668746878992),(41,95),(42,1089956879851757596),(50,616567288431679170618536394952),(70,409871550515503126),(88,1032498819066746058076244385818),(89,1103514961828012178),(93,1026940026482221263),(94,65289853400927223210492040),(97,534855084556336815274632355976),(110,118477903405421912725274630),(120,117659959230615),(121,1026919683100868776),(132,123615100178952994481725446),(141,11677712430),(142,1338782645162543749576811622776838),(143,1825580289944514897476308764278790),(150,68916815309192502525001883),(153,117660227911766),(154,119858981961782),(165,80273610948643),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,14905419600110310195234),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(185,2028404386284037923464322595741730),(187,12987052815129657335881),(191,127007553347719),(192,10847144907794660253702),(201,819750800968704134),(202,1035923583082487942),(203,1035927981128999046),(204,1035927981531652230),(205,614091105900292577526325772369),(213,109962371203209),(227,10994520702001000833034),(228,10994736874783114616842),(235,1089995916138823819),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(247,282270278373146871828672757766),(248,1026919682966642856),(250,66497856833793073716871316),(252,1121528813870096557),(254,1085496168627699916),(279,102816082665617),(291,1121528812259319953),(301,11289668611578937106450),(302,11289920813158069854226),(303,11289920815357093109778),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(363,129206509478033),(373,130303940485293),(416,14794739153262386675778),(422,1121529364297220297),(428,70428452356703584194584726),(433,13355924648406880313355),(434,12027664488512367419398),(435,12027736546106405347334),(436,102816686669997),(443,1089990971155439762),(445,8523413693231168536710),(446,4908912642396202648349303235002568),(447,1035945575462789254),(459,1121514518809747640),(460,1121528813870252208),(461,940909694381531112291479781468),(463,132504641470601),(466,12765570287405265018909),(468,1777755),(469,2028384577127457100133599765872650),(472,2028466290842674116885172300431366),(475,12175256455500821782538),(476,12175328513094859710474),(477,6775141880085588885621298107613254),(479,1085496168627699915),(482,129207314809039),(484,14757656497436332810258),(485,981897982156300426),(486,4908922546520758439733136129736842),(487,1053962173263995018),(494,132503299317935),(496,136354072559709),(500,995410430440046736),(503,130307833176236),(507,1247046469598402444110914919839952431605977935049799202810015844524104),(523,4169446097500835807249),(532,132506856317129),(533,9150670557827942441133),(536,1085494517279621265),(541,9187573052624927908041),(548,12470404365078758055954),(549,12470512453119216607250),(550,3813582614325309221811945441273082303073534018),(555,7969961822627082592394),(557,136354006221005),(558,1089990970954121427),(559,981902380739747986),(560,1089988771796639890),(561,1089990970819895442),(562,1089990970954113170),(568,63140763971218915807341201539184787522),(584,460560848034212114427229364255),(595,118761685803158),(601,122408203798455938494070850),(605,27506272499040244306853919),(612,2434136767347830231678982132613144),(616,8412692696941886718105),(619,9187505488733100589209),(620,10551947485560669921311),(622,136354006220952),(623,101716369547318),(626,423388398590615577),(633,70428415458710187276583046),(646,15052993575241854238749),(648,981863889644150815),(650,8412710713539151020189),(653,71334667074540694664347788),(654,113812742299787),(659,12618090910408166268998),(662,12617969311018801094687),(663,1540278906819895321),(664,16174669994),(670,73148055835491134084399250),(673,194620672491619),(674,194621209362531),(675,194621209395299),(676,9187564043225576104141),(677,75264561477046371756957842),(678,16242262243),(689,9150666051479267508390),(707,13208413748962376736809),(710,931039717331005828323848421448),(711,9187564043226314367183),(712,891425031574052344718489354278),(717,136904701575337),(720,1080992019110232232),(721,1117020816129196200),(722,1121530463808970936),(724,130306088231117),(725,7708172336237054321208571025776666),(732,130305953980587),(735,129206240805039),(746,1950141658087809050),(750,131957302050988),(751,522480785271013458),(754,873796744135131270),(778,134704335896755),(785,247614002861602096447494873094),(786,549957784193497929607120731413282958934050),(791,8855486620551492485288),(792,614091105900292577526392905928),(795,134706416484532),(796,136355885252788),(801,4464634535077707710520),(809,1121523865061097589),(825,3539038),(826,14351864145614343323654),(827,1035945575932575878),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,14942159955973048975366),(832,15089733908562725388294),(833,15089887040847405711394),(834,3449143),(835,8634058125027915120778),(836,3514655),(837,3547451),(838,4280162598437968642098),(839,1067464173972308107),(841,3350799),(844,75263602219316446341030067),(846,3514649),(847,3547417),(848,8634004053787322966044),(849,2332724720840913540437530678386717),(850,1666466566462398514),(851,72846414752945833545949355),(852,3383583),(855,1121530462063755417),(856,2351198),(857,14647165183078376472610),(858,297135834677144667480610062360),(859,14499591248083033849922),(860,3187043),(861,9187573042176412975271),(864,3350823),(865,3186987),(868,117570471175457090184601610),(870,3547439),(874,3186995),(877,3088695),(878,1040456872678252694),(879,3468402261005659488278),(880,129206509420683),(882,3547447),(884,7896057741189812011054),(887,4243174508307478405146),(888,3416379),(889,1711431637256339501),(891,1711434386572542012),(892,111230362982076266950041708),(893,3350845),(894,80273610948709),(895,3187015),(896,2312474500096467119162447748497474),(897,3219787),(898,14647165200672710262850),(899,14942313105852063088706),(900,80273610948638),(901,15052993570294320398402),(902,1035908187906162790),(905,3187019),(906,1089951383434608754),(909,3514703),(910,3187027),(913,3383639),(914,34760085716187645571948566),(915,3514711),(916,616566985757421325704538464401),(917,3383643),(918,2842911),(919,3039579),(920,3514715),(921,1080944184179867760),(924,127008023109713),(926,486440442171711517),(927,702641815480746012),(929,1116972981198831736),(932,8486470663288824971398),(933,579422437386256546727319519370),(934,3449191),(935,1085496167017054313),(937,511804786775564539325184919369362346410050),(940,3383659),(941,3416427),(942,1040432681274695830),(943,3481963),(944,14020070494803673833564),(945,1053922586415644778),(947,7583539217),(948,873794544776331398),(949,3481969),(950,12685009069),(951,3023201),(952,8523413684433464967302),(953,3416435),(954,3449203),(955,1544798451580682290),(957,886437914543026687413114953826),(958,15705358563),(960,5030636810576841590909186611601424),(961,127008023109834),(963,968391031765778567),(964,136355079839911),(965,1288077325875011610),(967,59379936886844),(968,3394610777814538117142),(973,6107562015),(974,6308986960),(975,396364600662482975),(976,3440734),(977,3473502),(978,4243215057748501389391),(979,104575551798932480008118295),(984,1657386792460812368),(985,940939013525358918276846411805),(989,120410684907718),(1003,684627416971264024),(1004,972895731106373779),(1010,963870386016215063),(1021,614091105900292577526392914120),(1022,968376736504135827),(1026,616566985905067335888789700780),(1038,9187568539678377894089),(1039,1058472920455176331),(1054,1040450275608486035),(1055,783706608773414958),(1057,819735405792378934),(1059,837749804301860922),(1061,1121528813870399654),(1063,927821796849270862),(1065,963869287847886934),(1067,981864992377716826),(1069,2842718),(1071,481935743771099215),(1073,2454431560583041301546289728946210),(1075,508965588073840688),(1077,133606837706953),(1079,8006855317920656318642),(1081,1040449725315375251),(1084,74962256293719262833090758),(1086,1855549574715605080),(1087,1121523315976560841),(1088,14026522712),(1126,14630453278),(1127,120410483581133),(1135,10551947485560401289245),(1137,1589832797848731696),(1141,927840490828922958),(1182,196819561537603),(1183,196819561537571),(1184,1026942225639678146),(1185,13893189713),(1186,13893189833),(1187,1035907085977903135),(1188,3383655),(1189,1117019161626460249),(1190,1117024659184681049),(1191,113813212446865),(1192,3449209),(1193,1117012018828288152),(1194,8892357580805304344770),(1195,396360749754302486),(1196,36574175471425633317494801),(1197,13872496542763753201752),(1198,8486484160886587252763),(1199,1657386792527921231),(1200,3383390),(1201,74962256293719262832951494),(1202,106394622638975222121480279),(1203,544999332895195192),(1204,2891870),(1205,6308954192),(1206,1589832798050156604),(1207,28413151358203104680296474),(1208,1080990364070625361),(1209,131951059673118),(1210,2028448957264014187371642338213922),(1211,3481959),(1212,4243233078744483151910),(1213,126453501706287),(1214,3088478),(1215,4464634545523806421080),(1216,1855549574715605048),(1217,1040450824827379878),(1218,963849492678492241),(1219,8412692695292820635842),(1220,113813212455110),(1221,1040455773166624934),(1222,3022942),(1223,508963938806136849),(1224,8412670175645416308881),(1225,3547423),(1226,129205167055014),(1227,11142297321521979711530),(1228,13893156945),(1229,3506270),(1230,30790016974870),(1231,13960339527),(1232,101167351095319),(1233,1585329197550338065),(1234,120410416398475),(1235,1612398074918617126),(1236,4169432586702557675537),(1237,136355885252793),(1238,1711434386102509621),(1239,132506722082992),(1240,13577348635934796931113),(1241,12618090910408166268950),(1242,118211527385238),(1243,7933005284633293947047),(1244,132503701938349),(1245,132506923163821),(1246,134702658117778),(1247,1044962122311065775),(1248,136904768675993),(1249,4464630031478080340028),(1250,13208332681419164295238),(1251,193521630543951),(1252,963850593868234838),(1253,3514721),(1254,136905506881717),(1255,2892123),(1256,2580767),(1257,36574249217867883987034141),(1258,1040449725382910154),(1259,1292563883072208918),(1260,3449175),(1261,2547999),(1262,616566985978854322080776290498),(1263,96768768712843),(1264,1040432131183337622),(1265,1117010367546597430),(1266,2892119),(1267,3416445),(1268,6752183951195412414550),(1269,14315123807345938333762),(1270,14430003350),(1271,132503769120943),(1272,69823804979453883109982342),(1273,127005875372207),(1274,132506654793903),(1275,3416411),(1276,127008023118031),(1277,118211460325577),(1278,108203104070562660382826534),(1279,9187528005075795230806),(1280,127005875364010),(1281,8929260079443331440723),(1282,15503745190),(1283,13208413754460270542886),(1284,599232499111764944048062873734),(1285,4169446078257234681882),(1286,1053905541636317214),(1287,1089999759597133854),(1288,15369437304),(1289,1080985420496978064),(1290,1878064824006098994),(1291,102816149790859),(1292,596757225119620152176533700742),(1293,74962293209726508034556072),(1294,423364756406353958),(1295,12282355881),(1296,1035930179346415643),(1297,16711983288),(1298,132505715417264),(1299,1080983221473689744),(1300,544992735825428536),(1301,131955691233424),(1302,11437499272096421175334),(1303,11585037195888474431514),(1304,1116994424628682904),(1305,3383667),(1306,132502963200105),(1307,118211460325511),(1308,8486484158686758821927),(1309,34156102421708652494954522),(1310,125908511481958),(1311,2454458798891753094050231674617904),(1312,130307833036972),(1313,102816149790893),(1314,2028448957264014187361744988487686),(1315,29922832695026112912244742),(1316,2170465435547780508135207559380998),(1317,13872496542212319518776),(1318,1693419988129865753),(1319,136347294523422),(1320,132503702012077),(1321,208919893803116),(1322,128107534688406),(1323,114363102060679),(1324,1666398390298755122),(1325,977398780709625990),(1326,6863017556719248441500),(1327,72844643649338126756028572),(1328,1085469777127088284),(1329,9150422825756194070571),(1330,1090003058870067217),(1331,118211393167510),(1332,13208332681418425950255),(1333,1072111691360620170398830813226),(1334,208914994790429),(1335,208923115028540),(1336,129207314800838),(1337,1589837195895308344),(1338,1657386792259018769),(1339,1360184405452513322),(1340,132502963167313),(1341,1657386792259026961),(1342,1414162722278776874),(1343,109412029912708484048576559),(1344,13651108582383788974135),(1345,1053962173465305226),(1346,1711431637659377724),(1347,11745444009),(1348,11585073225236054728730),(1349,132503769112745),(1350,13023883234188380749871),(1352,1044962122311327951),(1353,1040450275608019079),(1354,101167352037427),(1355,1711429987989159996),(1356,101167351906355),(1357,127007553347785),(1358,1657386792460615728),(1359,118211594215559),(1360,1035947225669755014),(1361,1085485721589465289),(1362,96768768565387),(1363,118761685573767),(1364,423371354281426970),(1365,968389382498336903),(1366,13651113095330943262770),(1367,986402681496641734),(1368,102264245706810),(1369,114363102093451),(1370,106696891032379381192032336),(1371,136903694680169),(1372,75264635363109006095352008),(1373,1914089222441615402),(1374,8486326530506415587462),(1375,16616688732438838669006218255830958086),(1376,1121529363693240532),(1377,7261870236196289693586831184281622),(1378,129206845071506),(1379,1094495120471548054),(1380,136905573990569),(1381,819734300642893855),(1382,819750799357165599),(1383,157786227572824),(1384,3468397761804078653462),(1385,1288077324264357913),(1386,828762948898046099),(1387,9187573055923462799573),(1388,544998783139381304),(1389,6308986968),(1390,423388948615282714),(1391,508965588745044048),(1392,6107578442),(1393,79170139185168),(1394,1630365194696540234),(1395,3800425643785501401110),(1396,1288079525166702614),(1397,9664323631),(1398,13825605679),(1399,72846340898429289400500397),(1400,190221619118106),(1401,10551960980964509982742),(1402,1040449725517127830),(1403,262466865186225991416331452422),(1404,13356379571894910541866),(1405,414381199403401242),(1406,745560),(1407,1657386792527913033),(1408,51679127093270),(1409,3209985700644520189978),(1410,1585333595596775497),(1411,1585333595596881945),(1412,1035925232752582790),(1413,1121528813870399686),(1414,423388396711567382),(1415,3407966),(1416,6308954141),(1417,544998783139414076),(1418,63778922938460),(1419,119861331779735),(1420,2580574),(1421,423370803921633306),(1422,118761685926023),(1423,113813010128967),(1424,1089975025887764626),(1425,9187523509179930837204),(1426,1950088878576943126),(1427,69521204589670402503540930),(1428,1630361895557636173),(1429,8486331036855090659496),(1430,136904768684201),(1431,13208413754460270772294),(1432,100617260703910),(1433,1103514964042612871),(1434,1040455771153162409),(1435,4280153591239116816464),(1436,70126220951341723301773506),(1437,1040455772629491847),(1438,1121530463808970968),(1439,13892198475),(1440,4169450601101067157521),(1441,94904624852840169098043423),(1442,1080992019110232231),(1443,616567288431679170616388649127),(1444,12765561280205473407007),(1445,74961333870937287085834423),(1446,12349472829),(1447,9187568547372878717108),(1448,7302553858654636807934968194465862),(1449,8929206035155875651785),(1450,11437373169657520209951),(1451,1121523863249158325),(1452,104575551798932480008347677),(1453,423371354281492506),(1454,8080624277619236724887),(1455,1711427238203187229),(1456,1040450275608510671),(1457,1612380482799722594),(1458,136905573990583),(1459,262473514573395310948597170186),(1460,1612416766616059942),(1461,11812593707),(1462,12175256455500821782571),(1463,972895731106373785),(1464,828762948696940713),(1465,13893156939),(1466,11585348008035310067738),(1467,36574249303445074409390118),(1468,63777983389756),(1469,1026938926433222791),(1470,85222285361183),(1471,193138595101796551330933850118),(1472,13577312602188029493265),(1473,136901815623856),(1474,2271899778577775247328590166507564),(1475,63140682836628136580608174587552268354),(1476,127247117292271189629788182),(1477,279807395206457740615961870370),(1478,2068998919981883390543564107759622),(1479,118761684885527),(1480,108208048433055081739894822),(1481,136904768684215),(1482,1558295504352436253),(1483,118211594076231),(1484,282280555275775397087943393298),(1485,299615645683329272013247643682),(1486,1121529912375042229),(1487,13208918209852317950050),(1488,1121515068766748853),(1489,113652604392412726822567977),(1490,13356379571894910541922),(1491,1711431637659377756),(1492,113261911916591),(1493,8929206035155875692742),(1494,1085494518957662409),(1495,123615100291544634567647238),(1496,1121523315976626377),(1497,136905573990553),(1498,132506722107537),(1499,916177787583101432530488442964),(1500,1121530459915534428),(1501,9187505488733838868674),(1502,12322848430735546228806),(1503,67963555842068352477073370509482319890),(1504,132502963200081),(1505,7158165463545855164550),(1506,8929264583050610270409),(1507,134706416484541),(1508,7708053498225039626522321135951882),(1509,1085496168560664777),(1510,62128715956241),(1511,1121499123834822825),(1512,1585351189058011166),(1513,12212194982943049449538),(1514,85218459639830),(1515,66499000730108219589451930),(1516,10551960978765486702617),(1517,8560329705972183711912),(1518,8929061901822569136274),(1519,1121523315238314134),(1520,136901546647641),(1521,6937391252185562137352696987500616),(1522,122407096840666035289055259),(1523,11585037196439035723823),(1524,819734302320672799),(1525,1040450275608289415),(1526,70126220951343373106135234),(1527,851280396406726710),(1528,1425454),(1529,163425616307353245215308726278),(1530,9187568538578664751284),(1531,136904768684185),(1532,9187564044322335940742),(1533,1657386792460812367),(1534,1666398390298886226),(1535,927841588460568607),(1536,132502896590993),(1537,1035927981598785670),(1538,32039412254177977467813894),(1539,109413152407687),(1540,1053944579131490442),(1541,132502896558225),(1542,1044962122311000233),(1543,1085496716772638891),(1544,927843788289327131),(1545,1049465169229701254),(1546,1040428282691272873),(1547,11585037213481465929757),(1548,1080966175620202523),(1549,193520355442717),(1550,3948026603128125538351),(1551,9187577558973266985127),(1552,1089968428347703312),(1553,1089970077414260850),(1554,1026919682966675591),(1555,68915929865480813361356946),(1556,70729134154481968390389898),(1557,98967590600734),(1558,837768498281513018),(1559,8412526042313250930856),(1560,65894427117316265315844242),(1561,56826413423925238221193362),(1562,8412566576908987654312),(1563,100617059385479),(1564,1085496168627437740),(1565,851283145722814630),(1566,12416573609),(1567,131955220422673),(1568,1116978479696125980),(1569,1117012564556595289),(1570,9150634525731381903510),(1571,837755298839748666),(1572,282281160255261575416230772770),(1573,100949253964441708053258310),(1574,14631010397),(1575,1089984367642452046),(1576,1089999760805240938),(1577,1089950282781990928),(1578,56826413405907541311021203),(1579,56826413423925238221193367),(1580,8486321992267675230262),(1581,127005338452103),(1582,878300895263449260),(1583,128650444644382),(1584,7969961829223346929810),(1585,127005405601927),(1586,96768768532615),(1587,1121528814071316649),(1588,6789226075725338370219),(1589,13208386729564038815782),(1590,13577348635934797389872),(1591,1085466478122246174),(1592,1121528814205984944),(1593,103915661418669),(1594,1121530463204958380),(1595,104576031423286146071388186),(1596,4243260102541874806826),(1597,131957033476281),(1598,13355929156955920621615),(1599,14630494238),(1600,1121523315976298665),(1601,981896331680506002),(1602,1044936274593112094),(1603,14697709598),(1604,7114276894),(1605,1121499123834814637),(1606,136901480038566),(1607,11745468586),(1608,1117024664621293736),(1609,74962293182682366792278184),(1610,136349643120727),(1611,117657945710681),(1612,136353804386393),(1613,106393368260378210408841294),(1614,1103483076057931942),(1615,136349643120670),(1616,70428415467721786926940354),(1617,1053925882802675799),(1618,1089954680358510679),(1619,8929061902373466046630),(1620,96768767647783),(1621,129204428857517),(1622,103915124400158),(1623,132503232192542),(1624,8929075413172348158118),(1625,128104917229737),(1626,15637799081),(1627,9150431837357253959832),(1628,1044952773643403353),(1629,1080977172481056822),(1630,128106460790951),(1631,235851553112093),(1632,207264250789917),(1633,508965588073578513),(1634,16308191262),(1635,103366375415984),(1636,130307899916463),(1637,614091106010991057464523587752),(1638,8412539555311223431340),(1639,8633913992795529773191),(1640,11812593703),(1641,599232499111751435999570624679),(1642,4908912633630383511871285630451880),(1643,16175112368),(1644,75264635363083714307678375),(1645,579425459663930110100766802054),(1646,68915413320611904489668742),(1647,75264635363083714307678358),(1648,9187523484988258820246),(1649,14020070494802264154141),(1650,136355213410394),(1651,9150675058121249792105),(1652,9150639029324163661929),(1653,68915929865478614002499718),(1654,125356406612143),(1655,8486529193589360418918),(1656,1116991675178483832),(1657,833266548257185912),(1658,4169446097501439787025),(1659,1089988765688963158),(1660,13355924648408021327914),(1661,132503500611645),(1662,1049431082355728518),(1663,1085482423054205080),(1664,8412566580757278351528),(1665,1121528810917257389),(1666,9187568552320681042089),(1667,16242204859),(1668,968375087236792473),(1669,13651113095330339184727),(1670,136355684065397),(1671,9150675030637351862389),(1672,12550791341),(1673,124806650757288),(1674,74962256293718160435437736),(1675,8412557571359201657000),(1676,564559297457987292910505246854),(1677,8412526040113757872262),(1678,102816686661805),(1679,134706416476340),(1680,1090003059340124272),(1681,1117012564825276509),(1682,68915745429567472613580967),(1683,846777896760860839),(1684,12550119454),(1685,1116992770998689846),(1686,136901815558313),(1687,13872496542763753201720),(1688,1012654900665982928595003260938),(1689,6899906541816393212043),(1690,10536337432),(1691,8412557571359201697937),(1692,10536337424),(1693,12550291486),(1694,136904768413785),(1695,68915671629080378624761991),(1696,1589832798050058288),(1697,102816082665638),(1698,43525498956727751356579870),(1699,8006783227888810475654),(1700,14020070494803673833563),(1701,1103498469489172659),(1702,75264561323905290379591846),(1703,6936818046012461760659),(1704,1080943078694838302),(1705,100617126535337),(1706,968375087236792467),(1707,1040432681274720431),(1708,69823878640316744065187990),(1709,842274297401966763),(1710,886438216774040186073144147998),(1711,127005338452137),(1712,927798153926205470),(1713,9187582063672540201140),(1714,1121529363692978356),(1715,1121529363625836713),(1716,11437499272096421175318),(1717,810742502202212376),(1718,1053941280395296874),(1719,1026919682631098536),(1720,981870484633411611),(1721,75264524642109965081100456),(1722,8486484121854260568154),(1723,8486322025807343845510),(1724,13825712175),(1725,8633913996085943459883),(1726,1089954680828477532),(1727,85768014356507),(1728,6862891406993494630427),(1729,4746653355894328173782950527434919),(1730,963872585039691799),(1731,69518842685763405895426071),(1732,1035926881885814886),(1733,128652524994607),(1734,574474002033404908086943563927),(1735,119856431841327),(1736,136349106503727),(1737,132506722099345),(1738,11437373169657520111647),(1739,86441664356074460052430873),(1740,14905496164052754554914),(1741,16711983320),(1742,13355951674954057474095),(1743,117657408553007),(1744,117659422294102),(1745,1824012830908153922),(1746,11585348008035310067762),(1747,13208805619304965660710),(1748,2454431560583373378968413519839266),(1749,1837523629790265410),(1750,222109000056931),(1751,299616854350871959857212489762),(1752,9150666051479267565734),(1753,123617129618052973334986786),(1754,113647956231743665536155704),(1755,31240590317453359759848493981127401501),(1756,1585329197550362641),(1757,1914089222441812010),(1758,9150566962936918769758),(1759,247616118039010497990624362502),(1760,114855848921136460779577430),(1761,120410483581067),(1762,117570471193471488694116358),(1763,7896044218846057586715),(1764,75264524655624065786445995),(1765,508965588342390826),(1766,8892294512816187367510),(1767,487304456093550977346198510397108112375842),(1768,14942159963120948469778),(1769,7896134290842497826902),(1770,963870386016665623),(1771,963874235381686358),(1772,127005405601961),(1773,51683154067485),(1774,96768768688167),(1775,963883575726694431),(1776,132505043869801),(1777,963849490866233375),(1778,963817602411651100),(1779,1085485169819435024),(1780,11437526291494759424041),(1781,2028404384168122559704495900844050),(1782,11437229051169768464411),(1783,16617256657240110539194005292897812511),(1784,963849490866495535),(1785,616567288431679170616388640935),(1786,13651108587333000773682),(1787,6789226029537393106970),(1788,4243233078744483184682),(1789,103916131229862),(1790,73146875104243433854066857),(1791,262473514573408822846990909467),(1792,9187527987483609186358),(1793,1540282755446235158),(1794,6308634663),(1795,66497856824778177679360139),(1796,208914994651196),(1797,1825612478804273427332050008104978),(1798,85767208951836),(1799,131951059927087),(1800,702640709861367836),(1801,9150233627840385245215),(1802,131955220938833),(1803,1080915593789685777),(1804,106394622792063521101897745),(1805,1103503417291497651),(1806,1116971880478531615),(1807,12987489725866297720849),(1808,9187577548526832779416),(1809,819738700904062999),(1810,75264524642088524738650291),(1811,16617053857906804222867422093791944710),(1812,599233706930433093098931609631),(1813,56220806419620202619265055),(1814,62128715923535),(1815,131955220676655),(1816,8412544060560386654376),(1817,7600716159789226647583),(1818,508963938672173104),(1819,119856431865872),(1820,8855419025868774957083),(1821,3468402267056731807775),(1822,981863889845477407),(1823,113262180384815),(1824,62266542601562044521242646),(1825,837748699420811295),(1826,8043708243427744768027),(1827,1032566825939955603658057932829),(1828,73148535320217816925634729),(1829,3948026603128125513754),(1830,206716307021912),(1831,1121528813870317752),(1832,8043744286519219970071),(1833,136128068440738034159215693611858126782470),(1834,15571148995),(1835,51683154042906),(1836,599228873367202127113573752863),(1837,569521333742904006832356163752),(1838,133051376877661),(1839,119859250946183),(1840,6863008500583537827867),(1841,9150639005139001606187),(1842,7343049349592778182643952466083850),(1843,1080992567254687822),(1844,8412526040113757782044),(1845,51682885623881),(1846,1080962878159519856),(1847,594245071879327059109264850984),(1848,1085496168627544240),(1849,128657491050589),(1850,1121529913448792245),(1851,156546505898354161178027518096747805097990),(1852,1085495066230128813),(1853,104576031423285595711201291),(1854,108203104088588605979025455),(1855,128656685744175),(1856,119860592590895),(1857,11437733490063571353655),(1858,931005871798895159290219675704),(1859,777501306706093033125370069039),(1860,11585037195888474447901),(1861,94909827262564250803855407),(1862,8855491099955487432747),(1863,1080963428250927248),(1864,594267439663627308493114171419),(1865,62265435445617609761112095),(1866,62128715923473),(1867,10552217705386602651677),(1868,684626311351885848),(1869,981883686357368922),(1870,1085470876638609560),(1871,1117005967486820430),(1872,9150512885652032708639),(1873,9150566947541339070491),(1874,1116994972370542650),(1875,106394622638973023098224732),(1876,119857237180504),(1877,136349911810141),(1878,113260167405646),(1879,131951865233501),(1880,7896134288639783198751),(1881,480512932877545230698787543445330467168272),(1882,106394622638973023098224731),(1883,8892393606851329228952),(1884,5050919226832315765689456015073430),(1885,981897974504611871),(1886,106394622792125097779642460),(1887,599217387022443343984284336184),(1888,8929075414271926919334),(1889,114856808354500720858873916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577395,get4 s2577395 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577395 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3e2808acf15d1 0xabc158819101dd 0x4446df4acf9656 0x2c0420f807500f2) (w 0x22fc42688e911e2 0x2b8c0a28e0c9b7f 0x35e464d4ae3882a 0x14ec57180f7091a)) (q (w 0x3ca571c9690a26 0x2e243d04c9b9422 0x3992706c0cd1713 0x704535806b0cd2) (w 0xfd4271865b106a 0xc3c537406b9046 0x18fc2be88630be6 0x2c3c3ad806a94df))) (q (q (w 0x10844f587130ce6 0x51419687ad043e 0x209441787f7195a 0x1034287850b1c1a) (w 0x34e2732c51315c6 0x39944b54d398846 0x3b162068e0c9ccb 0x2b8e5718ec792d6)) (q (w 0x3b2632b8ad91071 0xadc1698ae31076 0x18fa571cadb1cca 0x1e844a88b150bc6) (w 0x25ac2068b889ccb 0xc8c1908e9a9713 0x22ac54788e69d97 0x255454d84da951f)))) (q (q (q (w 0x164c5a78b930c6a 0x38da54dc2d30b4a 0x2b8c626806f028a 0x243c1128cf49d9b) (w 0x33d62808e371ce6 0x2a3a767c07d11d9 0x3b3456d4ed180fa 0x2b3c0098a9a9d9b)) (q (w 0x16942c98b4f0512 0x3b3254dc2d31446 0x2bf475d4acf8972 0x197c5674ebb8972) (w 0x3b365c48eba959f 0x2b3e06684b9159e 0x33403e84b9151d 0x33425c86571712))) (q (q (w 0x25ac61c8dbe9da7 0x22ac0d681a715b6 0x12e432d807d194e 0xb3c0b18165019a) (w 0x3b4c06684b91712 0x33425c8ecd159e 0x2e2432f8eba959f 0x2b3e56780cd0972)) (q (w 0xe419683231011 0x230c47c88ad047e 0x12a26dfc85310a2 0xc43a44ebb8906) (w 0x38b2766c2b3095a 0x3b4e47289011932 0xc9419682430291 0x168276ac16302ca))))) (q (q (q (q (w 0xb4c5b2864d099e 0x38fc5748e80899f 0x3b663a089931daf 0xc8c19681fb0275) (w 0x2240ff832c9db7 0x3b6c0a441ff847a 0x313476c8ebc9dbb 0x1cac3d38e809db3)) (q (w 0x313476c8ebd0e6a 0x3a940468c428f4f 0xcd47598e3e9db3 0x31343d38ebd1dbf) (w 0x20c11e808900be 0x1e4202fc43315da 0x310c70f4ee1874e 0x387e7538eb51c6e))) (q (q (w 0x3a1a753c5190275 0x1aa43788735160e 0x2bea583cc4d0d56 0x3a8471f8e810232) (w 0x2bea740c0f7189a 0x33c42808119098e 0x2a3a743ce9b185a 0x31474fc07d1d3e)) (q (w 0x2d92772c2b11dc7 0x183e307861b10de 0x21be326856f0c39 0x191e25286470ae9) (w 0x191c25085711725 0xac4646886f0c1a 0x12842bd46478c1e 0x2d943268359055a)))) (q (q (q (w 0x183c32386190c22 0x183e07b8ee486b3 0xcb2323c0f71dc5 0x3aca437c23f1cf2) (w 0x39e619a8e3f00de 0x35e462687a71d7a 0xd44079886f0f4f 0x12a41b7857109c2)) (q (w 0x186c32382b3095a 0x3dc1ac860f04ca 0x183e56786571bbe 0xd4c2558571135d) (w 0x5ac5d6823f09c2 0x10e46bc8e808c8f 0x183c1698657135f 0x3a7e07b8e9e9dc7))) (q (q (w 0x15cc27084830c39 0xad425684a906de 0x2b3c6ef80f71dc6 0x183c1698e9f018a) (w 0x39e429b45738cae 0x12bc6bc8c4d1d02 0x3142b9861b0952 0x377c30782d31d3e)) (q (w 0x22a22b9cacf0cae 0x20c394832f1d66 0xc8c62681490a6e 0x8fc25784cb065a) (w 0x184464d8b65099e 0xb4c5118b2b04ca 0x377c07b82070c76 0xcbe2b98acf0cae)))))) (q (q (q (q (q (w 0x186c74f80c51d99 0x195c6ef82071656 0x183e1978573159e 0xad455e89af153d) (w 0x15cc5678ddf040e 0x195c1978e9f018a 0x313476f8e80935f 0x20c10182010276)) (q (w 0x103421a8a1b0a76 0x3cc02f87fb047e 0xd441a784850902 0xdc42578e5f09c2) (w 0x12b425487490056 0x3a7c06289af0c36 0x15cc197860f0592 0x195c6ef80f70caa))) (q (q (w 0x35e476a405f959e 0xdc60a28ed4865f 0x3dc02f82cf065d 0x13042628b9880bf) (w 0x2d0c27585370136 0xf4c37889f70e6a 0x1e4404686ab0d52 0xcbe08c850115d2)) (q (w 0x5144e58db90f7d 0x36fc40486f51202 0x93413280391686 0x23fc19780c50562) (w 0x230c47c88ad0caa 0x15ce2fe88f710a2 0x1f22307ccf50a6d 0x1bc3e087b71686)))) (q (q (q (w 0x183c4d7c7410d16 0xc8c1008eb69687 0x1844267823f1706 0xd64595826501e6) (w 0x387267ac2071446 0x39e65a18e5f898e 0x35b4616854f065d 0x3102740c0f31d36)) (q (w 0x2c1c56d8ea515e6 0x3ace0a28b07989a 0x18344aa80bf052d 0xcb42f88a91067e) (w 0x344c548460d8642 0x30b276fc23f0be2 0xc8c7658ee3811a 0x10343068edf065a))) (q (q (w 0x1f0477087b68c1b 0x3b2e626806f0816 0x2a444a9861716c1 0x3b2c3068c911456) (w 0x15841b98409147a 0x15cc07b82071656 0x183602f8acf0cae 0x39e443585a310dd)) (q (w 0xab430c8e811316 0x17f4306824d04ca 0x2b3c2b98cf50caa 0x31407b865700be) (w 0x27e621689f88c1b 0x183266ec32119b9 0x3dc32a8cf51d66 0x2b3c32b805f0ae6))))) (q (q (q (q (w 0x3244204460d818a 0x25346dc87ce99eb 0x3a0607b84c71886 0x2aaa759c61b15e9) (w 0xacc75981950c36 0x21e42554eb38562 0x3b864a984089dbf 0x81c2b9860d1d65)) (q (w 0x15ce02f8657159e 0x23e4456832f11fd 0x41409d460d91ee 0x1034191805b12ae) (w 0x102476584850902 0x31ec4c189f909c2 0x56c6898b61095e 0xdcc4c585790c2e))) (q (q (w 0xaac16982c901ee 0x183407480eb0ae6 0x195c02f8655018a 0x2552242cacf0bfa) (w 0x10e42288e8702d6 0x120c5a54579867a 0x10242bc861d094a 0x2d2e7718e9a9307)) (q (w 0x1a3c0828ed912ad 0x2d2c0af823f1436 0xd3c0fe840d0802 0x128c30e855f1356) (w 0x21ac2d189830672 0x3ac06282c901ee 0xaa432a877d01d2 0xf8c753468f85a6)))) (q (q (q (w 0x57c02d840b1906 0x304191861d067a 0x10345158b4b1356 0x30607b84091d96) (w 0x35b461686fd065d 0x2c1a1f1c00d1d36 0x16c09d495781ee 0xf8c0af8ab30646)) (q (w 0x26ac24484871456 0xce4251861d0abe 0x17f4062860d0182 0x1df43478957028a) (w 0x183407580e9090a 0x17f456780c50552 0x15cc16982c90cae 0x202202dc05f0caa))) (q (q (w 0x1efc01d80c1828a 0x3264280806f0a6e 0x23dc42888c3115a 0x15e4204415f81ee) (w 0x121657a837307c7 0x2af4555837507c5 0x10344d7853a87c7 0x12bc270834f03fa)) (q (w 0xf8c126861b0952 0x21ac2428c451b26 0x17c32a80f7040e 0xb24169815f00b6) (w 0xf8e56786570ae6 0x28f4533861712c5 0x12162b08af506e6 0xdd43c38ee1154d))))))) (q (q (q (q (q (q (w 0xbda2afc2b5157a 0x3a043074579827a 0x157c1268e788c1f 0x81c02f865701ee) (w 0x2a9c54184e08abf 0xad455e80030f0e 0x260e0a28ea88d1f 0x1a3c30d84a9095e)) (q (w 0x57c1f184850abe 0x3dc103865500b6 0xb4c02f8657159e 0x319c513405b8ae6) (w 0x2cc40d386bb0942 0xf8e32a82cf02c6 0x2d92242c24518cd 0x12145a184af0c22))) (q (q (w 0xf8e32a83e3049a 0x1d8c423832f10ad 0x2343db432f8dfa 0x18c4206806f0f82) (w 0x4e409b859700a2 0x914435832d1872 0xb3c1b88ed502ce 0x81c0b1865503b2)) (q (w 0x1f0408c87b68ae7 0x264c347c13f00de 0xcbc2b9860f0e82 0x183407580e907c6) (w 0x195c2fe8acf018a 0xb3c1b8805f0caa 0x142197c0f700b6 0x58c35d8bbb0782)))) (q (q (q (w 0x157a028c00f02ce 0x4dc6f180511872 0x69c4f4832d0272 0x9b40c481ad030e) (w 0x76419782b10566 0x81c32a8ed506e2 0x58c02f8acf01ee 0x1382028c05b059e)) (q (w 0x1964028405b869e 0x15c420188e480a3 0x14dc4808cb90826 0x279c39a83a70736) (w 0x103435586a90f22 0x23dc0468ae90a02 0x12bc768405f915a 0x331a09bc5931726))) (q (q (w 0x92c0a481398642 0x13045b3418782d2 0x2a3c0468419083e 0x239c47488f10f22) (w 0x35e4626807d1156 0x4de09b8e33006e 0x15245c9833f1775 0x2752136c5930b1e)) (q (w 0x215c19d808d081a 0x4dc40f884702aa 0x169c32d805f1aaa 0x2cac6468acf01ee) (w 0x2e4a02fc2d3040e 0x4de2c98b0b0942 0x3ab46088a3b100d 0x39fc03e88ab11e2))))) (q (q (q (q (w 0x377c09b8aed028a 0x153416982071656 0x20246e38a0a865f 0x240403787bf028a) (w 0x81c45688ff1536 0xd144d281548737 0xd160168409086e 0xf06289810b1475)) (q (w 0x211c39987630e7e 0xf8c1e3878287c7 0x4dc1b98345028a 0xcbc43f839b1aaa) (w 0xb402f854d0cc2 0x3dc1038c8d1656 0xb4c0628051159e 0x22b401c8de480bf))) (q (q (w 0xcbe42888c311f2 0x16404381450a35 0x2eec2dd85b5030e 0x28142bd85a502c2) (w 0x196c5b282d31446 0x146e2048aec886f 0x133c2afc2490be2 0x3ac2508437099f)) (q (w 0xb4c3268207065e 0x15ec267443796ca 0x10dc2a6832f0942 0xa245c18b650c9a) (w 0x2941568273050a 0x3dc169805f049a 0x33c202fc051159e 0x3dc75044379d7e)))) (q (q (q (w 0x15ce358868e899f 0x260c7528b0d1885 0x31407b865b0ae6 0x3a2c49a457380be) (w 0x18360a28e408b6b 0x3372307c0c515da 0x17b41968eb70646 0x2a4451e84090be2)) (q (w 0x3dc6f180e906e6 0xb4028854d159e 0x2abc52045ed8ac2 0x17dc19685710402) (w 0x17b421682491b26 0x1ac602886610c1e 0x378c1b98cf51521 0x5146e38b008d77))) (q (q (w 0x324427a89d48e7f 0x2a4451e8879094a 0x198435d873f06e6 0x2cac2b086b10c1e) (w 0x3145678207055e 0x1442b9854d00be 0x15344c58de28c1f 0x1f3456c87ce8d63)) (q (w 0x17c35dce5f00de 0x207e30782b700a2 0x12924d2c0c50c19 0x2a8c1b58a2509ea) (w 0x198439f898b0b46 0x207c12489a51b26 0x153402f80c5159e 0x183c15580510ae6)))))) (q (q (q (q (q (w 0x101401580888b47 0xf1c02b896b081a 0x260c11e814507c6 0x298c63c4405886e) (w 0x25344a5893b126a 0x18344c58405098e 0x1aec39f80e901d6 0xadc16482ab0b46)) (q (w 0x81c2b9854d0c1e 0x3140288acf01ee 0x104c757440580be 0x13e22d1cead0a76) (w 0x564318860d824e 0x102419c836b0946 0x14dc29d84fb081a 0x3ac4b48e5f014a))) (q (q (w 0x2bb435886611bc6 0x2b3c07b8e9d0492 0x37ec663816d0552 0x1440528273055a) (w 0x39046e1895686d7 0x21c0a280eb07c6 0x15cc1b581870e7e 0xab41398dfb198e)) (q (w 0x31402f8405014a 0x14456780f7040e 0x33542c98b4e80bf 0x3b321b5c2d3050a) (w 0xc419784090a96 0x2d942d28a090be2 0x3cc144826319c2 0x196c1b58b83047e)))) (q (q (q (w 0x9341598a23040e 0x18da1f1c2d30562 0x3b6c2568e21090e 0x15c4054809f015a) (w 0x5245a78c9b04e6 0x288c6f9863b030e 0x101616982b30562 0xcbc2658ac50959)) (q (w 0x98c6708b650ae2 0xac412682b30512 0xe4404454b85a6 0x214446188f9115a) (w 0x15c40a280ad095a 0x10142a58b4f04e6 0x288c10383e31be6 0xb4c158824d0566))) (q (q (w 0xb4c6708b4e87c7 0x23cc20a87cc8a97 0xa142af8b828ae7 0x2fe4002803104e6) (w 0x21c1f9455f840e 0x5a414285dd1706 0x2eec13989e900b2 0x12ac05684f509e2)) (q (w 0xb4c15889ed095a 0xe6c6ef40598cc2 0x10140c8857100b2 0xf8c2a5855f1be6) (w 0xb4c51182b10566 0xdcc29e4059840e 0x934131832f15ea 0x2b457a439b8562))))) (q (q (q (q (w 0x9341cd82731b7e 0x25521cdc65b0562 0x1024197816d0f0e 0x14004803104e6) (w 0x81c576839b032a 0xac41268acf00a2 0x12b2197c05f0566 0x36fc43780ad0f12)) (q (w 0x335c14280f304e6 0x1641978249065a 0xacc07b8acf00a2 0xcbe02f82b1049a) (w 0x22b447f81c11439 0x27542f88a908737 0xf8e0c889e9078e 0xe6c1f18b7b0329))) (q (q (w 0xa141318cc7043e 0x15340b8820702da 0x116457a81948737 0xe6c1398dbf000a) (w 0x93415982070cc2 0x15c42fa439b8562 0x2b41008195095a 0x9cc6df8325000a)) (q (w 0x9240a2832d050a 0x934197839b15da 0x17c10382b10566 0x38fa197cacf00a2) (w 0x1d040db868b0af2 0x3a7c1e5853b0b82 0x17d457a840d0ada 0x8fc2ec8a1b0bee)))) (q (q (q (w 0x13841a8834f01e6 0x12b42548395095e 0xad400580ad049a 0xb2432d815f17ba) (w 0x14402f8059065e 0x25521cdcacf01ee 0x28f420484ab08f2 0x27b42b08af506e6)) (q (w 0x2a7c3c384628797 0x2bb41e58195000a 0xc9c10243e3840e 0x3402b81d10bb2) (w 0x12b202bc24919ae 0x10bc3c4835308a6 0x442ec85f70bea 0x644218805702aa))) (q (q (w 0x92466b89ed0592 0x286c2ec800680af 0x92466b8057032a 0x196c0af839b07c6) (w 0x14402f8059040e 0xcbc16480f7159e 0x326456c890280af 0x262c1e6415f920a)) (q (w 0x100427c41918a9a 0x1d2462285f90cc2 0xd3c079823f0322 0xe54270848106a2) (w 0x2a405684ad0952 0x2f7415a80050016 0x33c426384368323 0x12b42b885f883a3)))))))) (q (q (q (q (q (q (q (w 0x191c1a7844f086a 0x3dc1e581d1047e 0x8162a68bad13da 0x15c425788811769) (w 0x191c22784ad0952 0x27b42a680f703a2 0x64415b8661040a 0x2bba102c0f70592)) (q (w 0x2a7c11f84ab08f2 0x65462281d10062 0x57c0c889ed040a 0xcbc15b82c900ae) (w 0x14402f8059040e 0x206202bc0f7159e 0x238443689250072 0x38f429b4191917a))) (q (q (w 0x3aa40a281d192d2 0x12a4257865b040b 0xad405682b702be 0x17c02c8bdd0566) (w 0x57e07b8acf00a2 0xcbe64c8afd11ed 0xd3c079843303fd 0xac4db84e106a2)) (q (w 0x9cc05684ad0952 0x15c3d341ff8562 0x2b3c028805f00b2 0x254c4ea435181ee) (w 0x12ac43c84790b76 0xd4457a8373147a 0x1642b0865b065e 0x3dc567805100be)))) (q (q (q (w 0x33dc4bf435180ae 0x241464c890111fa 0xf3656c89368737 0x14dc29d84131d59) (w 0x38fc0a78e9287c7 0x14da200c20f00fa 0x1b2c4e584058b46 0xcb40a2821f0802)) (q (w 0x61c158824d050a 0x3aaa200c2070592 0xf8e29b83e3079a 0x12ac23c865b08c5) (w 0x14018839b153e 0x81c0af8351032a 0x2b3c028805f00b2 0x6420afc05701ee))) (q (q (w 0x7fc20084c7028a 0xac4159824d02e2 0x16402b82071da6 0x3dc567805100be) (w 0xf8c2638eaa83ff 0xadc0a289691d7a 0x2b3c02f805903fe 0x2bb402b805101ee)) (q (w 0x30628980c083ff 0x32640378adb0f7e 0xdcc51e8ede86a3 0x15342b081ff0737) (w 0x16402b815f06a2 0x3dc567805100be 0xacc0c38cd283ff 0x108c62943e38562))))) (q (q (q (q (w 0x38741e6896b12ce 0x16472f83e3056e 0x14407b8acf00be 0xf8e0ff820700ae) (w 0x10064b3851300a9 0x15602a895b1021 0x28744a88e8d0a26 0x25a40c885370f42)) (q (w 0x12bc1968145043e 0xc413984ab050a 0x9340b88195000a 0x10c610382b10566) (w 0x100629b84011d55 0x42c7558a3b1269 0x3a94263894d1882 0xadc0a289690802))) (q (q (w 0xd440ff83e30862 0x17c02c805702be 0x15e0288acf01ee 0x2d845e28b5d13a9) (w 0x2a4443c89631922 0x158c2b08373147a 0x398c63c893880bf 0x57e49d892f126a)) (q (w 0x39220ffc5610735 0x22042fc435182ca 0x1440b28ca7035a 0xe6e02b82cf048a) (w 0x1f343db85c514fd 0x1d6c03787c90f96 0x196c4b58b0f12e2 0xe6c07b837103a2)))) (q (q (q (w 0x15c167805106a2 0x6b45c98e1c83a3 0x12bc1678165194e 0x74426382cf06e2) (w 0x15e02880f700ae 0x120c1ca813709b5 0x169458582b11726 0x4de1698e250b26)) (q (w 0x2b3c35882ab0bd9 0x74602b80510cba 0xb4c5118d031cb5 0x15c32f8204872b) (w 0x345c69b8c8a840b 0x39b471688ea8737 0x10c61e6893887c7 0x153432f805f065d))) (q (q (w 0x3ae4595432f8cba 0x2fd2219c2d31446 0x2d3c2d0834b0742 0x10de1698b2b04c2) (w 0x25c43e58c5312b5 0x62465844538f9e 0xb3c122832d02ca 0x13c61678d0489c3)) (q (w 0x205c289896d0a6d 0x2d1c6a6453d9266 0x59c2b6c165179e 0xbec1964579859e) (w 0x27e40e884aa8b47 0x4dc64c84cf06e6 0x15c07b865d0a9a 0x4de0288205095e)))))) (q (q (q (q (q (w 0x310c5a9819b0f35 0x249c267865d0cbe 0x81c09b83951932 0x12bc02b805101ee) (w 0x2eaa09bc205098e 0x3464686350ae2 0x193c5c98a231a2e 0x49409d419b85a6)) (q (w 0x7ec24384890292 0xc646458637047a 0x3a4719819b02d2 0x193c32f8eb117d6) (w 0x3b72074c2d3095e 0xc0470d8d4b0912 0x3a41588d590736 0x12bc1698a230c9e))) (q (q (w 0x15c02880f71d42 0x1e434040e9840a 0x1c2c09f8113022e 0x2cdc3cc84191326) (w 0x24042e285010cd6 0x230c47c88ff11ee 0x11f45d5419b90a2 0x10220e8c37316c2)) (q (w 0x2cdc159840d0ae2 0x66c2e28501018a 0x74447f88f71202 0x19742be861f0cbe) (w 0x66e1698b930c9e 0xcbc0fdc3730955 0x3dc074819b1932 0x1304257805700a2)))) (q (q (q (w 0x4dc5678205098a 0x17a420c862281d3 0x16bc10682090ad6 0x24d20cdc5410b8a) (w 0x1e40cd832f8cba 0x25843b28939124a 0x1e843a68b0f0eb6 0x252c49d84cf07ea)) (q (w 0x4dc07484370337 0x15c02880f7040e 0x81426384c50982 0x170c75b40e9959e) (w 0x1e3475584cf0ce2 0xcb44b083070636 0x14407b84f1048a 0xb3c10284c700ae))) (q (q (w 0x341c4c5413781d2 0x166c64c807d11ea 0x66a1cdc4af0312 0x3a409b839b0af2) (w 0x81426084c5098e 0x2b3c07b805100ae 0x5bc0038d1880a3 0x15fc5144057801a)) (q (w 0x22e44ac87b681d3 0x261a09bc8bd116a 0x311c457416f8676 0x81665f86f48337) (w 0xc1c6568be70fee 0x9341328caf1706 0x20d416982071656 0x5143fb439b8caa))))) (q (q (q (q (w 0x105428987ad099f 0x144414896b15b6 0x16ee57e8cc48af3 0x2a7439e84cf1aa1) (w 0x2d3a267c8370b8a 0x185459345c18afa 0x167c2ce85931656 0x20dc209879c8bdb)) (q (w 0xb4c5c9864f0bda 0x12e441584c71076 0x81c4138579095e 0x1fda2bcc0511052) (w 0x1442bc85131af2 0x9144358a9a8af3 0x21bc402848309b6 0x164c2d2826d1726))) (q (q (w 0x12141cd426d85a6 0x10845e9439b8caa 0x51410f87ad00d6 0x20b4287850b0eb6) (w 0x19cc5878e9d1706 0x335457e896b15b6 0x9b41cd84f11656 0x209441880f7040e)) (q (w 0x144411882f104e 0x1fda035c2d30af2 0x1dac60b84cf1a72 0x14dc3a0873b0d16) (w 0x195c41a882d18fe 0x26a21cdc8370caa 0x35443d681870b82 0x20dc16980f7040e)))) (q (q (q (w 0x1ecc644418780a2 0x1a2c39589e7152e 0x14dc3a087350e6e 0x5143fb85130622) (w 0xe6c41c8351030e 0x1ac41b82d31046 0x35446a2418780a2 0x2a3429b439b906e)) (q (w 0x1fdc12685130622 0xe6c1b881451656 0x208c07b82070b8a 0x144035883705a6) (w 0x196c466406b830e 0x1440358835030f 0x18543ec89bc80d7 0x2e4c136859f1656))) (q (q (w 0xd121cdc2d30c9e 0x32341a989d5084e 0x26f4255844f09ea 0xd641b981d116c2) (w 0x193c5c9883d0b32 0x1eb21a2c39b05a6 0x2e4c2be8d51131e 0x12e4415839b106e)) (q (w 0x209c2bc806b095e 0x14410380f71062 0x168430a8396884f 0xd1421383711656) (w 0x2e4c327882b0736 0xb4c03584af0972 0x209c41880f7040e 0x30e2035c57900a2))))))) (q (q (q (q (q (q (w 0x58c12283458b2e 0x20ec26385ba872f 0x61a1cdc05100d6 0x1ce44154427898e) (w 0x109c3308ae312d6 0x20ec263839b09c2 0xe6e2bc805100d6 0x20e41608a4f14dd)) (q (w 0x1dfc3c686571d92 0x1034416850f0a16 0x25ac57e8adb12c2 0x206c412839b1066) (w 0x1ac41d84c71046 0xc3c6d7439b80a2 0x36744d88a970cd6 0x1cdc3ac876b13ce))) (q (q (w 0x171429b87350e76 0x25ac3808dca884f 0x704213850f0a16 0x20942fe8655106a) (w 0x20dc41d882f1036 0xc3c0ae44278ac2 0x1e346d18b8b0cda 0xb0c160841f0a16)) (q (w 0x2b644b58adb12c2 0x20bc40d8825149e 0x572160c83b098e 0xb0c6368da30442) (w 0x18b4331841f0eca 0x25ac56d89611452 0x109c419857f12fe 0x206c41282c11072)))) (q (q (q (w 0x20dc41d84c7105e 0x272c73285348583 0xe6c16042c39336 0x1ae028882300d6) (w 0x1ac160c65f1199 0x34a4335439b80a2 0x197c0e844278c3e 0x1e543b58bfb1052)) (q (w 0x164c41b85c5084e 0x20ec5c9864f0afa 0x12bc25c84c71056 0x196432e88350736) (w 0xe520e8c05100d6 0xbec5c1439589e2 0x10dc0d681b1191a 0x131c41d8b93072a))) (q (q (w 0x19640e882c1095e 0x746028806b040e 0x20ec15b8ad91a75 0x20ec263806b05a6) (w 0x14602881d105a6 0x2d043db83c10f55 0x814517406b8b8a 0x24c40a18c19102a)) (q (w 0x264c74b41d19172 0x14dc12687410562 0x50c40985130072 0x22dc46a88611232) (w 0x1edc50587aa840b 0x1ae03582251d22 0xe6e01784a114b5 0x1f42213c2491d31))))) (q (q (q (q (w 0xf043d48485828a 0x109c3f883c180de 0x109e32a87ef065a 0x133e280811912dd) (w 0xc1c26786570fcd 0x1f743f781c1084e 0x3aa2213c65500a2 0x109c0a184cf8cae)) (q (w 0x247401c8814884f 0x138645c88d910ca 0x14dc02c85d50e81 0x1f9c28081191c76) (w 0x1eaa02cc0510fba 0x1f0c3d785798072 0x93403787b70f72 0x264c34780c50562))) (q (q (w 0x50c62685370e82 0x5be0b7840a8b33 0x1642ccc1470b31 0x16621383510cb6) (w 0x1cdc3e8868b1c8d 0x14dc0a287410e6a 0x1f9c280806f0f52 0x22ba2ddc7dd0fe6)) (q (w 0x1bc3c045c1821a 0x31457683cb1b3e 0x14dc3a089930d1e 0x16ec02c8143189a) (w 0x51c02884270cb6 0x196c21380510b76 0x188428082c28b77 0x1fd43f887f30fce)))) (q (q (q (w 0x1642dd80510b32 0x152a02cc4270cb6 0x164c1368b931b1a 0x29dc2bb426d9616) (w 0x18fc2be886f1872 0x2584339877f0d9a 0x70413687f50c42 0x1fac3ee87f30fde)) (q (w 0xb0e2a682070fc2 0x164c5c980ff0a95 0x2b6c2898e108a97 0xb0c0a181470b33) (w 0xb0e02c842700a2 0x1f743f883c10fdd 0x7440a3806a8783 0xb0c1e08143040a))) (q (q (w 0x2b5202cc05100b2 0x164c5c9406b81be 0x1ea44fc8ea081bf 0x12a20e8cc9900de) (w 0x8160738d090c36 0xb0e25b84911225 0x51c0a182051bc6 0x37c028865703a2)) (q (w 0x31020e8c059095e 0x1bc3d481450d46 0x1f543ef87f30fce 0xf2c57642058fd2) (w 0x50c1618e5901ce 0x8140a384af01be 0x12bc06f80510cb6 0x3102102c1d100b2)))))) (q (q (q (q (q (w 0x1bc3d481451d12 0x1f743f786730d16 0x16425780df00a2 0x113c06142c3840a) (w 0x2fac5d684a90066 0x2c642da43cb81ce 0x109c25b8d9e884f 0xb0c0a381430796)) (q (w 0xd44102854d0cc2 0x16425780df03a2 0x8160a28e9883a3 0x37dc01c42c380a2) (w 0x1f7416187d10216 0x1443f487d50fbe 0x3a3c1498b828587 0x15c4515851a8797))) (q (q (w 0x81c1e58ca70c6e 0x193c5c98655084f 0x51c02c81d1095e 0x2f413944918586) (w 0x2f140568ac50066 0x39c6848beb0952 0x196c70e84b71cb2 0x2f61a88143095e)) (q (w 0x24e47558bcd0f9d 0xcc14381028a37 0x2f416145b584e6 0x51c248865500b2) (w 0x38ac28840bd8586 0x50c248c657189a 0x14405e81d10782 0xf040a383591bc6)))) (q (q (q (w 0xd6602880bd03a2 0x12bc5c984270c9d 0x51c1ac81d100b2 0x2f40e880510782) (w 0x50c01980c286b3 0x12ac228818906de 0x39c5f584a90566 0x387425b8e991bc6)) (q (w 0x2f41e040c3895e 0x30c0a3805103a2 0x30e1ac805900a2 0x12a41b780ad0b69) (w 0x39c6848beb0956 0x387474c84b71bc6 0xf02213c351095e 0xd640618427028e))) (q (q (w 0x14402c81d1017a 0x2f60288e9880b3 0x8fc64d82891771 0x2cac626836b1706) (w 0x195432d84f10286 0x2d1c65340c38c76 0x3fc5b241d19446 0x7440b283cb0866)) (q (w 0x81c05e80c30caa 0xe424240c380b2 0x1f741b88b2b049a 0x51c3f487d50fbe) (w 0x16402882070186 0xd662bf8a748187 0xacc01880ad1411 0x39c68484ab0952))))) (q (q (q (q (w 0x12bc25b8de306d7 0x50c6268e1d15b6 0x2f410386550cb6 0x652061c0590186) (w 0x3b3425682b306ea 0x384c6cf419581ce 0xe44d08af286e3 0x1f7c3ea87e90fa2)) (q (w 0x1f744cd8689028a 0x329a1e0c0c300a2 0xf021e5cb2b19a6 0x31b2061c0c3028e) (w 0x1f243e583c18b8a 0x25843b2806f084f 0x1edc60e87c88867 0xb0a242c30700de))) (q (q (w 0xe440845118286 0x22d442e88d1122a 0x65430a864e8b6b 0x378a0cacb2b09a6) (w 0x81c16181950922 0x203a0cac0590a22 0x153c42c88cb0072 0x124612680f3185a)) (q (w 0x124411f84850659 0x81c595824d04ca 0x8fe02c80c30a22 0x24f43e185790f6d) (w 0x13842bf8359127e 0x1e843b2874d047e 0x16d40ca819112c2 0x14441038b2b049a)))) (q (q (q (w 0x10cc0c8419580b2 0xabc07f824d1726 0x6c40d389470566 0xc94196821f048a) (w 0x65411fc16502c6 0x144416180590186 0x2ab20cac2c3028e 0x91649b89311a42)) (q (w 0x2a12219c5c518a1 0x24ac49689290c42 0x92c2af82b2890b 0x2d943268cc701fe) (w 0xf2c1448169050a 0x164103823f1656 0x14440ca82c30186 0x12bc1b583708187))) (q (q (w 0x16410380c30b32 0x51c28881950586 0x14469a40598586 0x35fc55440c380b2) (w 0x1fdc1888657105a 0x195441a81c10186 0x14da0cac0591046 0x20ec30f8b65095e)) (q (w 0x144c1888b130cde 0x1cd43c680c30fee 0x208c0ca883912c2 0x8143e9405980b2) (w 0x30e028805905a2 0x1fca0cac3111c95 0x6543f78b130caa 0x1f4428983110216))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c3ee87f50186 0x14402c82d105a6 0x23d403887ce80b3 0x6560a38e1c8187) (w 0x8165798ae91015 0x1ea211fce291219 0xcb40a2821f1986 0x9b43f882d30636)) (q (w 0x19643f087eb0a9a 0x16432e87ef040e 0x2f8458a424b80a2 0x92c3e8851315b6) (w 0x153413687f10b8a 0x81c32e87ef0cb2 0x1443f587e100b2 0x2a5c3f7424b85a6))) (q (q (w 0xc6c3e885130cba 0x25845c1878d060e 0xe5421b87f1179e 0x81c3fa824b0cb2) (w 0x652125c05900a2 0x2b6a136c6590a96 0x1cd420242c39d5e 0x1a8c487436b92c2)) (q (w 0x219448e8937102a 0x171458a437191b2 0x193c30f83710797 0x313411f8adb095e) (w 0x197416881430cbe 0x51c28d423f80b2 0x1964136823f0286 0x16211fc0590496)))) (q (q (q (w 0x15b421b426d8cb2 0xb441038a23072a 0x92c136819500b2 0x197c3f34195847e) (w 0x1f4413687f30d46 0x1fa402c80bd028a 0x2f602887df0faa 0x12ac0a3837315d9)) (q (w 0x12bc25b8e5901ce 0x31340ca865915b6 0x16405e81430cbe 0x6240d88576847f) (w 0xc4584832c8313 0x342425582b305f6 0x12bc25b8e5901ce 0x81c32f8c4d15b6))) (q (q (w 0x16405e82d10286 0x2f60ca823f04da 0x258439a89651ba5 0x8fe4078e68832b) (w 0x25ac22984231d5d 0x92e4b0877f15b6 0x1efc48087671011 0x92e31d824b096e)) (q (w 0x20ec41584b70581 0x20c46ac854b01ce 0x9b61688a510cb2 0x12dc21c8b6f1055) (w 0x293c16085df095e 0x20cc1ca8a0f1076 0x20e4103865d04da 0x16402887d30cb2))))) (q (q (q (q (w 0x1fdc2898e17017a 0x1eb402887d30286 0x1443e98147017a 0x58c52f4051817a) (w 0x120c25084da80b3 0xcec1e38bc2817b 0x1eac211881484db 0xdc654b890e8583)) (q (w 0xe5620684091c29 0x22b2202cca311fd 0xb0221bc7dd0972 0x2022248c96b1622) (w 0x1f72270c7d10972 0x13433b4137826e 0x24ec3d989128a23 0x33f228dc8bd1032))) (q (q (w 0x5346cc41b5836a 0x153e14c8e228a97 0x33ba2afcd9b1645 0x14a4625456d922e) (w 0xe9628f83a48af3 0x39ea2ccc52515e5 0x29462a452b8a56 0x16ee0b28d668b6b)) (q (w 0x36e22eac5231609 0x335c50d45ed8a3e 0xeae0a783aa8c1f 0x5ca30dc5551709) (w 0x335c50c417382a2 0x149629286de8c8f 0x1ca2351c151157d 0x147c56846b182d6)))) (q (q (q (w 0x14862908e188d77 0x2d3a365c51f0e49 0x288c5a346df85a6 0x1c060b18d768deb) (w 0x2012392ca231be5 0xf143bd472999ae 0x5de29181768e6f 0x1ac2291c52918ed)) (q (w 0x147c5bc45298482 0x24e4122892a8a3f 0x114e2118452848b 0x179c21185c50f91) (w 0x7dc6b746b18bd6 0x39ac1ae844c8e73 0x1efc3dc87c70f7a 0x1c9c56d896b07b2))) (q (q (w 0xd64487444d9336 0xd6648587c11226 0x22ba39dc5c902b9 0x3584419473f8cb6) (w 0x110442d8b588eb3 0x20644898d23117a 0x1e0623c84f88ef7 0x1e1e190832319e1)) (q (w 0x1e5618c831719e1 0x1b7e0b281b10dbd 0x26c44d685511891 0x230a3cdc5c51b3a) (w 0x8cc5f847a79c06 0xbe617c82128f57 0x60c65387b3855e 0x1eac196816517e2)))))) (q (q (q (q (q (w 0x1a323dcc2cf00a2 0x17142a08171152a 0x22144418b770c42 0x1a3644488871116) (w 0x1f3c29084231a81 0x14864828939126a 0x240441b8e0d0fe1 0x1dfc2068e1508a6)) (q (w 0x8dc64c896112d6 0x1f7e0a1824a8fb3 0x2fc419682370fb2 0x50c64a47d980a2) (w 0x14842e28eab1682 0x241449c89350f9e 0xcb410f82370fb2 0x114a290c05117e2))) (q (q (w 0x25844b583cd0efe 0x10021e6cc99056e 0xf340a289610e6a 0xf361688c99056e) (w 0x1dfc755814508a5 0x24e44b08adb12d6 0x14841688c99079a 0x2fc43dc854d1a2a)) (q (w 0x114c48743cd80a2 0x2b6c4b5877f0a02 0x22b2200cc9912c2 0x1f7c2004521896e) (w 0x25ac0a18c968fb3 0x1f620cace15032a 0x50c75547d98cb6 0x108c4b5879d192a)))) (q (q (q (w 0x1f6448289390f9e 0x10023ecc32d046e 0x196c6de44018cb6 0x1f641688401028a) (w 0x1f660288bf1079a 0x158c3efc5bd1401 0x2fc41e687d9031a 0xf221e6c7b900a2)) (q (w 0x2b6467343c98002 0xc4424247d99452 0x1c8c4d9873e8fc3 0x12f4310895b0efe) (w 0x22ec45c88b51b0a 0x1c8e45e87dd115a 0x20163e88ce30fe5 0xb0c4bf86210a79))) (q (q (w 0x25843c684851932 0x92e0a3824a8587 0x3b1c1f142c38586 0xc841918c991ad6) (w 0xb0c0a18dd7195a 0x3aac3c742c3860e 0x24e449a85c50f0e 0x152161c3070586)) (q (w 0x1564b0877f1622 0x2054289803b0a6d 0x219446c87f1106e 0x1004041872300aa) (w 0x100201dc24b1932 0xee01d8143028a 0x241449d865b0ef5 0xb0c32e803b0f0e))))) (q (q (q (q (w 0x6346fd8cb08077 0x1445f8803b00ab 0xee1e683270f72 0x335c125c2eb185d) (w 0x27bc11c82c90c1e 0x14401d8a8b0236 0xf364fa811a8587 0xb0e01d80510586)) (q (w 0x335c1f1ca1f1a01 0xec02883290236 0x332c30744018586 0x144664811a8a7b) (w 0xca430782010a7a 0xb0c193840114c2 0xc8c66644018076 0xca466b84010642))) (q (q (w 0xc9c028811b00aa 0xca01dc03b0586 0x1f642184055873e 0x46c11b84908587) (w 0xec64c84ce864f 0x6565c48194873f 0x214c6b58c2b019a 0x326411b822d0466)) (q (w 0x10065748836819b 0x10c62bf88b9121e 0x18fc218819511f9 0x266c30f877f0d12) (w 0x195c05c829712c2 0xac40c580c501de 0xe7c0668265055e 0x196408d82370656)))) (q (q (q (w 0x33664c80510076 0x33449c8e950f9d 0x14408d82371932 0x214c25b8326819b) (w 0x65608d822d0466 0x20da193c57f14f5 0xe7e45c88151b6e 0x24a2193c327084d)) (q (w 0x1d941cf83270796 0xa5c626861f12c2 0xac407e86570caa 0xcac10f819504ca) (w 0xec32c811b046e 0x3f6066814300a2 0x206441d82651b6d 0x3f445e8cf11d56))) (q (q (w 0x8cc19580cd0286 0xec32c811b045a 0x186415740cd80a2 0x8cc0668d15031a) (w 0x14401d811b0656 0x19146608800819b 0x22d409b857f028a 0xca406640fd9172)) (q (w 0x3f607e88bc819b 0x2c444b881451021 0x28a42bf813792d6 0x36a456d41959932) (w 0x39b4316862b03c2 0x65443288d91256 0x65664c8a2912ce 0x268c75581450f9d))))))) (q (q (q (q (q (q (w 0x65449c832795b6 0xb3c64c89610e6a 0xcb466382b705a2 0x3b141b54195819a) (w 0x2c443e887f712d6 0xdac588880886d7 0x1eb470687a886d7 0x268c226840d0f7e)) (q (w 0x258439a896b15fa 0x25fc315836b028a 0x32644b0877f1c9a 0x2bf432b890e86d7) (w 0x4dc1b58326873f 0x1cd42fe8c99073e 0x1efa193c03b12c2 0x124425b88090ece))) (q (q (w 0x12421b5c143028e 0x51c1b58901096e 0x3aac54b436b8286 0x1e341b58939126a) (w 0xc1c193814312c2 0x27cc01d8655032a 0x336028811b019a 0x348a0cac6571225)) (q (w 0x14f2193cb5f0cae 0x8e44f78a611926 0x10c6659853c86d7 0xbac215444d9872) (w 0x46c248c239089a 0xec066865500a2 0xee0668051079a 0x27bc1b583230899)))) (q (q (q (w 0x195432c811b0472 0x25245b182ae819b 0x179c51f8765049a 0x15fc31085410b8a) (w 0x222c4418889110a 0x87c1958051110e 0xf362bf897a86d7 0xf342f384330c81)) (q (w 0xf364b0877f0eca 0x9e2b380270c45 0x2fc2219cb4d0d19 0x290c67844cf80a2) (w 0x35b41e08e6c8d1b 0xf06119821f0ada 0x1c8e41b8d5d1065 0x1c8c18b8bd50609))) (q (q (w 0xabc06281710422 0x1d941e082610562 0x34743d0874d12c2 0x39b46878a848ef7) (w 0xc5c3d981831ada 0x1e343bd832d060e 0xc123bdcd1d12c2 0x345c3ca82b116fa)) (q (w 0x32c23c3c9270466 0xcb418b87950306 0x17142d781b70f0e 0x24bc49a883b0a82) (w 0x34743bd893b1272 0x1dee587875b099e 0x36221e0c22d0781 0x39b468786410afe))))) (q (q (q (q (w 0x1dfc2678d110f0f 0xb3c16482b712c2 0x33cc346478f8ef6 0x1dec16482cf0f1e) (w 0x1a3632e8659099e 0xdae1b580510865 0x4da1e0c98d0781 0x15fc35841379296)) (q (w 0x25843b281370867 0x22d43f088108d63 0x1e3e35882448ef7 0x1e3a3d9cb0f0ee6) (w 0x1dcc11b821f049a 0x1c441b2478f961e 0x2ebc2b383870f73 0x15044bc807100da))) (q (q (w 0x24c449587cb1172 0x1e843a6893711b2 0x1c8c0a886b11602 0xabc06287b302e2) (w 0x8dc246878f0562 0x87c3d0874d06d6 0x1d8a358c68d0076 0x1714733840d1b86)) (q (w 0x15fc6368b810bd6 0x1c5c27183b68f1f 0x7142c186b30cc2 0x179c2d6841d037a) (w 0x9d46e587650ebe 0x1e8c2e28867082e 0x33c43e7854112c2 0x24e449788bd126a)))) (q (q (q (w 0x1ac449d886d124a 0x87c1198237045a 0x15a220bc68d06d6 0x5c415680ad172e) (w 0x9ce1428ca704e6 0x35b457983231025 0x18ac3114285916e 0x19b41ec83fb0706)) (q (w 0x842e28a9715be 0x2bcc1908812883b 0x154420e88b7050a 0x60c39185670ad2) (w 0xac415780c502e2 0x264c246857f04e6 0x1d344b0878d0ce6 0x373a139c3070f42))) (q (q (w 0x177c157846b02e2 0x17342a0824d04a6 0x22e4589866d0b96 0x23646908931048a) (w 0x1214139893710ca 0x1e843c687730e9a 0x9ce1838961161e 0x159c2c1858112e9)) (q (w 0x2ca40de8ec102e2 0x19c42d786290c4e 0x1e344bb875f0cda 0x25843d185c50a82) (w 0x24e449788bd126a 0x24ec43688e1124a 0xdac196830704e6 0x109a139c03b0d1a)))))) (q (q (q (q (q (w 0x1dcc3bd82450f1e 0x258458787650f1a 0x87c1e0806b0286 0x62c684824d046e) (w 0x105c07382b30cc2 0x1a3401d827306d6 0x20ec0a1819081cf 0x105c684824d01ce)) (q (w 0x39e346803b04e6 0x1e1c11e83cd1c1d 0xf0408d89610efe 0x87c16782c9056e) (w 0x33cc0af427381ce 0x9ce073868d04e6 0xa1631084c70fe5 0x25843bf86410586))) (q (q (w 0x39c15b82d10afe 0xadc161894b129a 0x25d21b5c0e705a2 0x19b459484730c52) (w 0x2eda1e6c31116be 0x27ac0ae871d0c52 0x13043ce8b291b46 0x1f3c4d185ed0846)) (q (w 0x16041e68819028a 0x2494470886d0b06 0x1cd40f085410b8a 0x1e8c3af89610f1a) (w 0x159a1e6cb0f0ee6 0x16bc0db83cd1bba 0x17142a089770ebe 0x24d40af8cf10f46)))) (q (q (q (w 0x24e449787f5117a 0xb3c139836b1276 0x123407382c905a2 0x2a5a073c68d0076) (w 0x9ce183815f989a 0x5141b5c4231c6d 0x2a5c2bf8adf04e6 0x87c1968657060e)) (q (w 0xbca139c5c518da 0x42c1e6c0c51532 0x2ba441a441795e6 0x195c158890d018a) (w 0x107645b83c104ca 0x1a2c4c984171069 0x131c4d144178ce6 0x50c0a287ef0f92))) (q (q (w 0xcb418384171026 0x46c13988b7083a 0x1cd43b2878d00a2 0x1a3433989611326) (w 0xc3c535427381ce 0x20ca20bc1c10f36 0xac448580c515d2 0x46c2b682650cae)) (q (w 0x21742fe821f082e 0x140448544179326 0xcb41838a970cae 0x1dac3af878d082e) (w 0x24a43d1867312c2 0x39c3468273116a 0xf361e68af284e7 0xac448780c50801))))) (q (q (q (q (w 0x22e41e082650cae 0xf063398993099e 0x205441b8c190799 0x22e4339868b1326) (w 0xe7e4a6839e879b 0xcb418383cd0286 0x39c34682730782 0xadc75280fc84e7)) (q (w 0x3f6346827305a2 0xf0626384230f51 0x2d7c62043cd828a 0x2b7c2e283cd189a) (w 0x2584074878d0cae 0xb4415b80e701fa 0x3a207ec57f04e6 0xadc07e87ef098e))) (q (q (w 0xb4409b827305a2 0x9cc168839f04e6 0xc9c40c40e981ce 0x1f3c2f6819481fb) (w 0x258439a8939028a 0x22f44b0878d01fa 0x3f649c89350b8a 0x3f20cacd7f16e9)) (q (w 0x39e34680e701d2 0x1edc21188e30bd9 0x2c4a074c21f046e 0x22bc074832d060e) (w 0x144289811b0cb6 0x2004073857f1176 0x3a634688b51172 0xc44629851f0f81)))) (q (q (q (w 0x201207ec2c10846 0x14dc07e84c7028e 0x39c32d8c4d0a72 0x3a44b0878d0e6a) (w 0x142432d890e81fb 0x205418888151626 0x3a407e893704e7 0x3a6073865501ce)) (q (w 0x22ec310897d1d09 0x3f6074868d056e 0x24b440889d31215 0x12ac21c8355140e) (w 0x196c0b882ab0952 0x14408d81cf042a 0x25dc257877f0f0e 0x3f43d187d912c2))) (q (q (w 0xb2415b80e70076 0x3a6074832b059e 0x3a449b82731171 0x32aa074c68d01ce) (w 0x195407440fd845a 0x5946fe40e981ce 0x35ac263897e839f 0x8b419642159a1e)) (q (w 0xf0422942738646 0xc84196821f0bd6 0x46c0e78273042a 0x25843bf857f00a2) (w 0x50c3d181370ed6 0xa14320411b828a 0x15fc3bf82b70fb2 0x50c09b89610236)))))))) (q (q (q (q (q (q (w 0x243a08dc68d01d2 0x50c4a6865b15fa 0x1954074811b01ce 0x196c28d40e981ce) (w 0x1e34339868b01ce 0x1a3458789f712c2 0x17b4672411b81d2 0x1cd408d81450f9e)) (q (w 0x3a449c80e712c2 0x17a073c0e70caa 0x2a444c581ff035a 0x3a6038883880bf) (w 0x133c68a818913e5 0x46e073865d0a9a 0x153209bc2cf06a1 0x133c68a81898fbe))) (q (q (w 0x46e073811b026e 0x4de188810b05e5 0x27cc30c82330ac5 0x86a0d6c18d055e) (w 0x133c0c681ad0656 0x27ca073c0e70236 0xb3c02c411b8466 0x92c307405982ca)) (q (w 0x335c1f18a8b198e 0x6b607384cf0472 0x16430782eb0899 0x1643078cc90472) (w 0x39c26781ad0472 0x73e16781ce80b3 0x12442ec8139185d 0x73c3078cd700b2)))) (q (q (q (w 0x39c2678239035a 0x114475d861c80b3 0x31142fc89b506a6 0x86c15582a713da) (w 0x1134167842b0bb6 0x16432a80cd0efa 0x8e466b82070076 0x8e44f980e7099e)) (q (w 0x102a01dc0e7099e 0x2caa02cc3390676 0x148445e40cd96e2 0x4e60b88c0881cf) (w 0x6b66bf8d711059 0x2e2a0ffc1cb1add 0x239a10ac86111aa 0x84a125c8ab161a))) (q (q (w 0x54c3054285855a 0x11046fa42a782a2 0xbae11a8d5285a3 0x100a191c9550811) (w 0x148c414432792aa 0x150467c439f906a 0xf36216899e8783 0x370a1f1c4451ced)) (q (w 0x6bc0ff4401885a 0x15ea0ffc21b043a 0x277c00644178a9a 0xce4252441d99da) (w 0x156c1df4427867a 0x156c3fd442b8c62 0x10ac203445383fa 0x156c2ae85f28857))))) (q (q (q (q (w 0x201c09b88aa890b 0x2cd41a841379052 0x2c051874a86a3 0x133e2a78dd48923) (w 0x85228dc6db1ad1 0x391417a42158b8a 0xc5538c088a43 0x1ffc517888c8a9f)) (q (w 0x12144ee456d913e 0x15dc0d38c66890b 0x300a2edcd730b26 0xf3c20545f383a6) (w 0x18a602989608c33 0x390a1b8c3711219 0x14c01d46318492 0x2c3403887c08077))) (q (q (w 0x32c3f5468d80a6 0x1a3412546b19136 0x464275424b80a6 0x2ba4396868d80a6) (w 0x1c8e0298ada8db7 0x1462396c1450f91 0x30aa28cc3490696 0x17e42fb859f0bb2)) (q (w 0x1d2e1fe8b2e8bb3 0x20da3bdcd9b1571 0x14c3ce478798be 0x239c209890e8f1f) (w 0x1e761d78ae48f37 0x1ece02989d7027d 0x1f664148413106d 0x20ec452810d17b1)))) (q (q (q (w 0x1f7e02987f51032 0x1f863e381790f69 0x2e621a2c1630689 0x1c67547fb897e) (w 0x23bc73385ae800f 0xde40c7857a900b 0x207e0e9815686f3 0x20ca368c6d10451)) (q (w 0x1dea428c1791b0e 0x14c3d04487890e 0x216631487348f43 0xac242dc05315b9) (w 0x313c47a486b962e 0x190e029864290df 0x4fa0c8c1911075 0x14c24a413f80a6))) (q (q (w 0x14ee029853a892b 0x13b229bc0530a6d 0x14c27544ed80a6 0x13a602984e889d7) (w 0x14d229cc0530a71 0x14c24c453580a6 0x126e029849a8933 0x13ba24bc053092d)) (q (w 0x14c1ff44ef80a6 0x21e602989a287ff 0x259a440c05315b1 0x14c339488380a6) (w 0x22160298b0e8ce7 0x1e8a443c0531335 0x14c1dd47a380a6 0x222e0298bbe8777)))))) (q (w 0x2c02465c0531635 0x14c5de48cd80a6 0x1cf6029873c91c7 0x2f8a48bc0531681) (w 0x14c4b5493d80a6 0x251e0298b58927f 0x25e24a4c05315bd 0x95380a6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8412589094907057373352),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,10847144907794660253719),(19,487301631484064890391735115939970007236679),(21,109412682498185),(28,30225580726323327115976733),(29,2031799),(40,12281692207),(41,95),(42,8892123369431062618246),(43,1026919682631073959),(44,1695939),(45,1117012018358452376),(47,74962330121229603585056975),(50,616567288431679170618536394952),(53,828762948898070675),(70,409871550515503126),(88,1032498819066746058076244385818),(89,1103514961828012178),(93,1026940026482221263),(94,9039881987201338376343),(96,117657475719254),(97,1117005966950203423),(102,8486331036855090684078),(110,118477903405421912725274630),(111,1121528813870317751),(115,1117010367815032890),(116,133048558018577),(120,117659959230615),(121,1026919683100868776),(126,15772016813),(132,123615100178952994481725446),(141,127005875364009),(142,1338782645162543749576811622776838),(143,1825580289944514897476308764278790),(150,68916815309192502525001883),(153,117660227911766),(154,119858981961782),(155,11585483122077887742002),(156,1053944579131260967),(159,157232243359766),(165,80273610948643),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,14905419600110310195234),(175,14020507366507517141052),(176,873797843311214726),(183,1026940026280861894),(185,247607957310063223079140941863),(187,1585333595462557769),(191,127007553347719),(192,10847144907794660253702),(195,15771303966),(196,1089998118651879599),(200,1116994972639232050),(201,819750800968704134),(202,94907170881878038780805179),(203,1035927981128999046),(204,1035927981531652230),(205,981886983817895994),(213,109962371203209),(214,119857236893723),(218,128103306305670),(227,10994520702001000833034),(228,10994736874783114616842),(231,1089973376687399081),(232,616567288431679147526644490420),(235,1089995916138823819),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(247,282270278373146871828672757766),(248,1026919682966642856),(250,66497856833793073716871316),(252,1121528813870096557),(253,1040450275608486038),(254,1085496168627699916),(255,8412557572458780418214),(258,86446239585475346231975958),(266,70726329902555008782991400),(279,102816082665617),(287,810742502202245148),(290,916150591401302634678472015922),(291,1121528812259319953),(293,65894058065304357844541462),(301,11289668611578937106450),(302,11289920813158069854226),(303,11289920815357093109778),(310,66196326490279354777616518),(311,837769598330101906),(312,1089971177462849682),(313,101166815223965),(322,6752314572079763898519),(339,203417369329699),(352,1080949682140225564),(353,614091408353108351236677763128),(360,111829881547431942942285874),(363,129206509478033),(373,132503433502889),(380,6973711531410632073382),(401,8892357580805170053314),(403,72846193301955953345216706),(407,136351992184938),(416,14794739153262386675778),(418,1085496168560328873),(422,1121529364297220297),(424,8929264587446643253417),(428,911198831170329092485899042863),(433,13355924648406880313355),(434,12027664488512367419398),(435,12027736546106405347334),(436,102816686669997),(437,981863891188031569),(440,114856808354507317928738876),(443,1089990971155439762),(444,1040455773166362759),(445,8523413693231168536710),(446,4908912642396202648349303235002568),(447,1035945575462789254),(458,131954684067921),(459,132506856513705),(460,1121528813870252208),(461,119310837670039),(463,104580717400684026562592794),(466,1558295504352665629),(468,1777755),(469,247605539200129040543652315146),(472,2028466290842674116885172300431366),(475,12175256455500821782538),(476,12175328513094859710474),(477,827043686533867342118183862342),(479,1085496168627699915),(480,109412029908202684592807978),(482,129207314809039),(484,1338782651207984607975840436797446),(485,522479686363365468),(486,132505043869767),(487,1053962173263995018),(494,132503299317935),(496,136354072559709),(497,19109680895795185690677187267669344262),(500,995410430440046736),(503,130307833176236),(507,1247046469598402444110914919839952431605977935049799202810015844524104),(511,1504246261309063238),(512,1085487920612253835),(514,1053959970750283865),(523,1089999768187879590),(526,1026919682832400523),(531,14497276099),(532,132506856317129),(533,74962293200719307437891784),(536,614091105900306089422638932140),(537,111229809129357254522101808),(539,963872585039945786),(541,9187573052624927908041),(548,12470404365078758055954),(549,12470512453119216607250),(550,74962293200719305290145964),(553,74962293200719307437867208),(555,7969961822627082592394),(557,136354006221005),(558,1089990970954121427),(559,981902380739747986),(560,1089988771796639890),(561,1089990970819895442),(562,1089990970954113170),(568,63140763971218915807341201539184787522),(578,616566985978782262287715107010),(579,75264487744115471537578184),(584,579422437386256546727319494803),(586,1540279456911474758),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(595,118761685803158),(601,122408203798455938494070850),(605,27506272499040244306853919),(612,2434136767347830231678982132613144),(615,963870386016411671),(616,8412692696941886718105),(619,9187505488733100589209),(620,10551947485560669921311),(622,136354006220952),(623,101716369547318),(624,963856092365529116),(626,423388398590615577),(628,1558296054712647754),(629,1558296054712647706),(630,1558296054712582170),(631,1558295504352788506),(632,1121529364296949929),(633,70428415458710187276583046),(646,15052993575241854238749),(648,8486466158036507517062),(650,8412710713539151020189),(652,14832845001),(653,13909362977973501091862),(654,113812742299787),(655,7785373756),(656,777492238729148972721857060906),(657,12765628834750780792858),(658,414375148263784470),(659,12618090910408166268998),(660,9187564032778806075537),(661,12765628834200420605963),(662,12617969311018801094687),(663,1540278906819895321),(664,16174669994),(666,193520221225040),(667,23623073880),(668,23623073872),(669,23623041104),(670,74962293200719305290121384),(673,194620672491619),(674,194621209362531),(675,194621209395299),(676,9187564043225576104141),(677,1819518574713471015),(678,16242262243),(679,8634049122225565851783),(687,1121523865262686420),(689,9150666051479267508390),(694,777497073694674804761036185626),(697,1089984369185931345),(700,12322906976431257542726),(707,13208413748962376736809),(710,931039717331005828323848421448),(711,9187564043226314367183),(712,891425031574052344718489354278),(716,1288061931101593622),(717,136904701575337),(720,1080992019110232232),(721,102816686694576),(722,1121530463808970936),(724,130306088231117),(725,7708172336237054321208571025776666),(730,6936818040514165268627),(732,130305953980587),(733,136905439895721),(735,129206240805039),(736,8043618117555973234715),(746,193522167308361),(748,75264524660114467851730974),(749,75264524655623515695136942),(750,131957302050988),(751,522480785271013458),(754,873796744135131270),(758,193521630535697),(761,8486344547104015343750),(774,8117553796212875042955),(775,9150670557827942449320),(778,134704335896755),(780,8634058125027982229642),(781,277331515939597768003812868140),(785,247614002861602096447494873094),(786,549957784193497929607120731413282958934050),(788,413),(791,8855486620551492485288),(792,8892168410369366548511),(795,134706416484532),(796,136355885252788),(801,544999332760977464),(803,72846340956976084891861126),(809,1121523865061097589),(825,432),(826,14351864145614343323654),(827,1035945575932575878),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,14942159955973048975366),(832,15089733908562725388294),(833,15089887040847405711394),(834,3449143),(835,8634058125027915120778),(836,3514655),(837,3547451),(838,12765561280206010277919),(839,708167595791243879978815971350),(841,3350799),(844,75263602219316446341030067),(846,3514649),(847,3547417),(848,8634004053787322966044),(849,2028404386284037923462673126735878),(850,1666466566462398514),(851,72846414752945833545949355),(852,3383583),(855,1121530462063755417),(856,1031424380426772503),(857,14647165183078376472610),(858,297135834677144667480610062360),(859,14499591248083033849922),(860,3187043),(861,409875946682949654),(864,3350823),(865,3186987),(868,117570471175457090184601610),(869,4243165518152600313878),(870,3547439),(872,14462468055461750177808),(874,3186995),(877,3394610782212584628246),(878,1040456872678252694),(879,1121529360404586665),(880,129206509420683),(882,3547447),(884,7896057741189812011054),(887,4243174508307478405146),(888,3416379),(889,1711431637256339501),(890,75264561576132708304060583),(891,1711434386572542012),(892,111230362982076266950041708),(893,3350845),(894,80273610948709),(895,3187015),(896,8486322025807343886470),(897,3219787),(898,14647165200672710262850),(899,14942313105852063088706),(900,80273610948638),(901,15052993570294320398402),(902,1035908187906162790),(905,3187019),(906,1089951383434608754),(909,3514703),(910,3187027),(913,753752),(914,75264561576132708304052391),(915,3514711),(916,75264524646595972656660652),(917,3383643),(918,128653397409808),(919,3039579),(920,3514715),(921,1080944184179867760),(923,108207753172555520635887714),(924,1067478468093370536),(925,1000289707918863523600560095266),(926,59378997092381),(927,129205099249722),(929,1116972981198831736),(932,8486470663288824971398),(933,108203325476538538166706251),(934,3449191),(935,1085496167017054313),(937,511804786775564539325184919369362346410050),(940,1035941169831927838),(941,3416427),(942,1040432681274695830),(943,3481963),(944,14020070494803673833564),(945,1053922586415644778),(947,7583539217),(948,873794544776331398),(949,3481969),(950,12685009069),(951,3023201),(952,8523413684433464967302),(953,3416435),(954,3449203),(955,1544798451580682290),(957,9187577558973267247304),(958,15705358563),(960,8117553800061904306330),(961,127008023109834),(963,131957099700254),(964,136355079839911),(965,1288077325875011610),(967,753744),(968,3394610777814538117142),(970,1116996623987441784),(973,1080983771161509969),(974,13355951674954057736271),(975,396364600662482975),(976,420),(977,424),(978,4243215057748501389391),(979,1540348726613663766),(981,11879653422),(984,1657386792460812368),(985,2066283055127776673814),(988,15052930516600733884422),(989,120410684907718),(1003,684627416971264024),(1004,131955220422686),(1007,86447346507247450219020379),(1008,8486322008206566809616),(1010,963870386016215063),(1021,2454453842597238586166346861051922),(1022,968376736504135827),(1026,109416642166234889975349290),(1038,9187568539678377894089),(1039,7158178969948368552070),(1054,1040450275608486035),(1055,783706608773414958),(1057,819735405792378934),(1059,837749804301860922),(1061,1121528813870399654),(1063,927821796849270862),(1064,8486186851289478258711),(1065,963869287847886934),(1067,981864992377716826),(1068,353),(1069,50583642456090),(1071,481935743771099215),(1073,2454431560583041301546289728946210),(1075,508965588073840688),(1077,8043757813267330162866),(1079,1117025762320228430),(1081,1040449725315375251),(1084,193521630511121),(1086,1855549574715605080),(1087,1121523315976560841),(1088,66528171720760),(1089,66528238829624),(1090,416),(1091,428),(1093,8296332496021207130562548075782162),(1125,32438948806682),(1126,2080587798),(1127,120410483581133),(1135,10551947485560401289245),(1137,1504253408134668358),(1141,927840490828922958),(1163,508966137426739217),(1182,846849518089030855946956030024),(1183,720976),(1184,1026942225639678146),(1185,13893189713),(1186,13893189833),(1187,12765561280206010277917),(1188,62129588469840),(1189,1117019161626460249),(1190,1117024659184681049),(1191,113813212446865),(1192,3449209),(1193,517972787932479526),(1194,8892357580805304344770),(1198,8486484160886587252763),(1199,1657386792527921231),(1201,74962256293719262832951494),(1209,131951059673118),(1211,3481959),(1215,4464634545523806421080),(1216,1855549574715605048),(1218,963849492678492241),(1219,8412692695292820635842),(1220,113813212455110),(1221,1040455773166624934),(1224,8412670175645416308881),(1225,3547423),(1226,129205167055014),(1227,11142297321521979711530),(1228,13893156945),(1230,30790016974870),(1231,13960339527),(1235,1612398074918617126),(1237,136355885252793),(1238,1711434386102509621),(1240,13577348635934796931113),(1241,12618090910408166268950),(1244,132503701938349),(1245,132506923163821),(1246,134702658117778),(1247,1044962122311065775),(1248,136904768675993),(1249,4464630031478080340028),(1250,13208332681419164295238),(1251,193521630543951),(1252,963850593868234838),(1253,3514721),(1254,136905506881717),(1255,2892123),(1256,2580767),(1258,1040449725382910154),(1260,3449175),(1261,2547999),(1263,96768768712843),(1264,1040432131183337622),(1265,1117010367546597430),(1266,2892119),(1267,3416445),(1269,14315123807345938333762),(1270,14430003350),(1271,132503769120943),(1272,69823804979453883109982342),(1273,127005875372207),(1275,3416411),(1277,118211460325577),(1278,108203104070562660382826534),(1279,9187528005075795230806),(1280,127005875364010),(1281,8929260079443331440723),(1282,15503745190),(1283,13208413754460270542886),(1286,1053905541636317214),(1288,15369437304),(1289,1080985420496978064),(1290,1878064824006098994),(1291,102816149790859),(1294,423364756406353958),(1295,12282355881),(1296,1035930179346415643),(1297,16711983288),(1299,1080983221473689744),(1300,544992735825428536),(1301,131955691233424),(1302,11437499272096421175334),(1304,1116994424628682904),(1305,3383667),(1306,132502963200105),(1307,118211460325511),(1308,8486484158686758821927),(1310,125908511481958),(1312,130307833036972),(1313,102816149790893),(1314,2028448957264014187361744988487686),(1315,29922832695026112912244742),(1316,2170465435547780508135207559380998),(1317,13872496542212319518776),(1318,1693419988129865753),(1319,136347294523422),(1321,208919893803116),(1322,128107534688406),(1323,114363102060679),(1324,1666398390298755122),(1326,6863017556719248441500),(1328,1085469777127088284),(1330,1090003058870067217),(1331,118211393167510),(1332,13208332681418425950255),(1334,208914994790429),(1336,129207314800838),(1337,1589837195895308344),(1340,132502963167313),(1342,1414162722278776874),(1344,13651108582383788974135),(1345,1053962173465305226),(1347,11745444009),(1348,11585073225236054728730),(1352,1044962122311327951),(1353,1040450275608019079),(1355,1711429987989159996),(1358,1657386792460615728),(1360,1035947225669755014),(1362,96768768565387),(1363,118761685573767),(1364,423371354281426970),(1366,13651113095330943262770),(1368,102264245706810),(1370,106696891032379381192032336),(1371,136903694680169),(1373,1914089222441615402),(1376,1121529363693240532),(1377,7261870236196289693586831184281622),(1379,1094495120471548054),(1380,136905573990569),(1381,819734300642893855),(1382,819750799357165599),(1385,1288077324264357913),(1387,9187573055923462799573),(1392,6107578442),(1394,1630365194696540234),(1395,3800425643785501401110),(1396,1288079525166702614),(1397,9664323631),(1398,13825605679),(1400,190221619118106),(1402,1040449725517127830),(1403,262466865186225991416331452422),(1404,13356379571894910541866),(1405,414381199403401242),(1406,745560),(1407,1657386792527913033),(1409,3209985700644520189978),(1413,1121528813870399686),(1414,423388396711567382),(1416,6308954141),(1417,544998783139414076),(1418,63778922938460),(1422,118761685926023),(1423,113813010128967),(1424,1089975025887764626),(1426,1950088878576943126),(1427,69521204589670402503540930),(1428,1630361895557636173),(1430,136904768684201),(1433,1103514964042612871),(1436,70126220951341723301773506),(1437,1040455772629491847),(1438,1121530463808970968),(1439,13892198475),(1442,1080992019110232231),(1444,12765561280205473407007),(1448,7302553858654636807934968194465862),(1449,8929206035155875651785),(1450,11437373169657520209951),(1451,1121523863249158325),(1453,423371354281492506),(1455,1711427238203187229),(1456,1040450275608510671),(1458,136905573990583),(1459,262473514573395310948597170186),(1460,1612416766616059942),(1461,11812593707),(1462,12175256455500821782571),(1465,13893156939),(1469,1026938926433222791),(1471,193138595101796551330933850118),(1473,136901815623856),(1475,63140682836628136580608174587552268354),(1478,2068998919981883390543564107759622),(1479,118761684885527),(1480,108208048433055081739894822),(1481,136904768684215),(1482,1558295504352436253),(1485,299615645683329272013247643682),(1486,1121529912375042229),(1487,13208918209852317950050),(1488,1121515068766748853),(1489,113652604392412726822567977),(1490,13356379571894910541922),(1491,1711431637659377756),(1492,113261911916591),(1493,8929206035155875692742),(1494,1085494518957662409),(1495,123615100291544634567647238),(1496,1121523315976626377),(1497,136905573990553),(1498,132506722107537),(1499,916177787583101432530488442964),(1501,9187505488733838868674),(1504,132502963200081),(1505,7158165463545855164550),(1507,134706416484541),(1508,7708053498225039626522321135951882),(1509,1085496168560664777),(1512,1585351189058011166),(1515,66499000730108219589451930),(1516,10551960978765486702617),(1517,8560329705972183711912),(1518,8929061901822569136274),(1519,1121523315238314134),(1522,122407096840666035289055259),(1524,819734302320672799),(1526,70126220951343373106135234),(1527,851280396406726710),(1528,1425454),(1529,163425616307353245215308726278),(1531,136904768684185),(1533,1657386792460812367),(1534,1666398390298886226),(1535,927841588460568607),(1536,132502896590993),(1537,1035927981598785670),(1538,32039412254177977467813894),(1539,109413152407687),(1540,1053944579131490442),(1541,132502896558225),(1542,1044962122311000233),(1543,1085496716772638891),(1544,927843788289327131),(1545,1049465169229701254),(1546,1040428282691272873),(1549,193520355442717),(1550,3948026603128125538351),(1551,9187577558973266985127),(1552,1089968428347703312),(1553,1089970077414260850),(1554,1026919682966675591),(1555,68915929865480813361356946),(1556,70729134154481968390389898),(1558,837768498281513018),(1559,8412526042313250930856),(1560,65894427117316265315844242),(1561,56826413423925238221193362),(1562,8412566576908987654312),(1563,100617059385479),(1564,1085496168627437740),(1565,851283145722814630),(1566,12416573609),(1567,131955220422673),(1574,14631010397),(1577,1089950282781990928),(1579,56826413423925238221193367),(1580,8486321992267675230262),(1581,127005338452103),(1582,878300895263449260),(1584,7969961829223346929810),(1585,127005405601927),(1586,96768768532615),(1587,1121528814071316649),(1588,6789226075725338370219),(1589,13208386729564038815782),(1591,1085466478122246174),(1592,1121528814205984944),(1593,103915661418669),(1594,1121530463204958380),(1598,13355929156955920621615),(1599,14630494238),(1600,1121523315976298665),(1602,1044936274593112094),(1603,14697709598),(1605,1121499123834814637),(1606,136901480038566),(1607,11745468586),(1608,1117024664621293736),(1612,136353804386393),(1613,6789212565475876470904),(1614,1103483076057931942),(1615,136349643120670),(1616,70428415467721786926940354),(1618,1089954680358510679),(1619,8929061902373466046630),(1620,96768767647783),(1623,132503232192542),(1625,128104917229737),(1626,15637799081),(1627,9150431837357253959832),(1629,1080977172481056822),(1630,128106460790951),(1635,103366375415984),(1638,8412539555311223431340),(1639,8633913992795529773191),(1640,11812593703),(1643,16175112368),(1644,75264635363083714307678375),(1645,579425459663930110100766802054),(1647,75264635363083714307678358),(1651,9150675058121249792105),(1652,9150639029324163661929),(1654,125356406612143),(1656,1116991675178483832),(1659,1089988765688963158),(1660,13355924648408021327914),(1661,132503500611645),(1663,1085482423054205080),(1664,8412566580757278351528),(1665,1121528810917257389),(1667,16242204859),(1669,13651113095330339184727),(1670,136355684065397),(1671,9150675030637351862389),(1674,74962256293718160435437736),(1675,8412557571359201657000),(1677,8412526040113757872262),(1678,102816686661805),(1679,134706416476340),(1680,1090003059340124272),(1682,68915745429567472613580967),(1683,846777896760860839),(1685,1116992770998689846),(1686,136901815558313),(1687,13872496542763753201720),(1688,1012654900665982928595003260938),(1689,6899906541816393212043),(1694,136904768413785),(1695,68915671629080378624761991),(1697,102816082665638),(1699,8006783227888810475654),(1700,14020070494803673833563),(1703,6936818046012461760659),(1704,1080943078694838302),(1706,968375087236792467),(1707,1040432681274720431),(1708,69823878640316744065187990),(1709,842274297401966763),(1711,127005338452137),(1713,9187582063672540201140),(1714,1121529363692978356),(1716,11437499272096421175318),(1718,1053941280395296874),(1719,1026919682631098536),(1720,981870484633411611),(1721,75264524642109965081100456),(1722,8486484121854260568154),(1723,8486322025807343845510),(1724,13825712175),(1725,8633913996085943459883),(1726,1089954680828477532),(1727,85768014356507),(1728,6862891406993494630427),(1729,4746653355894328173782950527434919),(1732,1035926881885814886),(1733,128652524994607),(1735,119856431841327),(1736,136349106503727),(1737,132506722099345),(1738,11437373169657520111647),(1739,86441664356074460052430873),(1741,16711983320),(1742,13355951674954057474095),(1743,117657408553007),(1744,117659422294102),(1745,1824012830908153922),(1746,11585348008035310067762),(1747,13208805619304965660710),(1749,1837523629790265410),(1750,222109000056931),(1752,9150666051479267565734),(1753,123617129618052973334986786),(1754,113647956231743665536155704),(1757,1914089222441812010),(1760,114855848921136460779577430),(1762,117570471193471488694116358),(1764,75264524655624065786445995),(1765,508965588342390826),(1766,8892294512816187367510),(1768,14942159963120948469778),(1772,127005405601961),(1773,51683154067485),(1774,96768768688167),(1776,132505043869801),(1779,1085485169819435024),(1780,11437526291494759424041),(1781,2028404384168122559704495900844050),(1782,11437229051169768464411),(1783,16617256657240110539194005292897812511),(1784,963849490866495535),(1788,4243233078744483184682),(1789,103916131229862),(1791,262473514573408822846990909467),(1792,9187527987483609186358),(1794,6308634663),(1795,66497856824778177679360139),(1796,208914994651196),(1797,1825612478804273427332050008104978),(1799,131951059927087),(1800,702640709861367836),(1802,131955220938833),(1807,106394622693045905977901150),(1811,16617053857906804222867422093791944710),(1814,62128715923535),(1815,131955220676655),(1816,8412544060560386654376),(1818,508963938672173104),(1819,119856431865872),(1820,8855419025868774957083),(1821,3468402267056731807775),(1823,113262180384815),(1831,1121528813870317752),(1832,8043744286519219970071),(1833,136128068440738034159215693611858126782470),(1834,15571148995),(1835,51683154042906),(1838,133051376877661),(1840,6863008500583537827867),(1843,1080992567254687822),(1846,1080962878159519856),(1847,594245071879327059109264850984),(1848,1085496168627544240),(1849,128657491050589),(1850,1121529913448792245),(1854,108203104088588605979025455),(1855,128656685744175),(1857,11437733490063571353655),(1858,931005871798895159290219675704),(1863,1080963428250927248),(1869,981883686357368922),(1873,9150566947541339070491),(1877,136349911810141),(1879,131951865233501),(1882,106394622638973023098224731),(1883,8892393606851329228952),(1886,106394622792125097779642460),(1888,8929075414271926919334),(1889,114856808354500720858873916),(1895,1035941170838364191),(1899,86446239810705904330072086),(1901,8117396149881932038292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577395 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fa2efc0530bbd 0x14c5ec495780a6 0x256e0298bd092b3 0x2c4a4b0c0531629) (w 0x14c5ad496580a6 0x25a60298d9692cf 0x16aa4b5c0531b95 0x14c60e45ab80a6)) (q (w 0x219e029886692db 0x376a4b7c0531bdd 0x14c6fc497180a6 0x25e60298a1c92eb) (w 0x38124bdc0531c75 0x14c72b497d80a6 0x260e0298aa892ff 0x3af24c6c0531d69))) (q (q (w 0x14c272498f80a6 0x1bbe02986ee89cb 0xb0a028c05300a1 0x14c1e542c380a6) (w 0x81602982048797 0x306a347c0530d1d 0x14c70f499b80a6 0x268e0298a289343)) (q (w 0x1e9a4d2c0531621 0x14c4e147a780a6 0x26be0298e2c9353 0x358a029c0531619) (w 0x22224dac5a50b26 0x1f344dbc83900de 0x274e16d8ba09387 0x20824ebc7270931)))) (q (q (q (w 0x326a267c7e5099e 0x21ac30e47e584ca 0x27766c1821a90d7 0x2fc24f4c3bf080d) (w 0xc4445a49f580fa 0x1f441349f99022 0x2e0a505c8c11413 0x27dc2754a0f8eda)) (q (w 0xb6c6174a198d56 0x2ba46c04a1b85c2 0x27bc2da4a1d827e 0x34fc0778011062e) (w 0x288c68b82b1191a 0x16d61698d0309e2 0x347a512c3bd13a9 0x28a659e8e4f051e))) (q (q (w 0x28be26084c50e15 0x32743274a3b975e 0x197420b4a3f859a 0x98e1318d54882f) (w 0x1d9429c83df0bd1 0x14e21efc4190e6a 0x3ba528c40f09fe 0x2912077c0030016)) (q (w 0x291204cc46b0132 0x19ca047c475011e 0x2e4c01d446b9326 0x296e314878c88eb) (w 0xd252fc1b71305 0x70446540358746 0x298e0f486828747 0x15ea343c6870815))))) (q (q (q (q (w 0xc43434a6b831a 0x29d6220885a94df 0x24d253bc44109dd 0x26ec0034a7b8a82) (w 0xb9416e8d6e800f 0xb9612b88b885bb 0x3952291c7310a45 0x79c17a49bb8b26)) (q (w 0x95c1524a7f83da 0xdf61be845c950b 0x2a2e00780130029 0x22ba4e8c9d105e9) (w 0x15d2102c205143a 0x1592546cb390726 0x364466435b86b6 0x2a56393849a951f))) (q (q (w 0x221254cca5b0cd9 0x14ac7294a15942a 0x27dc283850509de 0x221442f835f06ae) (w 0x177a1abc3af0976 0x16ca1afc5570aa2 0xd5a282c14f02a6 0x110425d835f0662)) (q (w 0xebc442875b0a0a 0x13bc1fe849a86af 0x1416086895886bf 0x1e8a283c42d0bed) (w 0x140429b452b9576 0x2a7e1458b569537 0x214a551c2db1ce9 0xcb2554c3170632)))) (q (q (q (w 0x1d7c3d14aab85b6 0x2a662e28a98955f 0x4344664ab38c3e 0x51c40484cf1573) (w 0x23da55dc82b028a 0x4cc6d08abb0cbe 0x2b605682709577 0x4ca55ec4230a71)) (q (w 0xd544a94abf8cba 0x2b3e28184ec958b 0x1efa568c143099d 0x20242678767028e) (w 0x1a1444a82a315a2 0x261454e47678f42 0x3704196821f046e 0x1e343b382b711fe))) (q (q (w 0x2aec3d186290ed6 0x1d9e099865d0266 0x5c409989951575 0x3524482476b8ece) (w 0x197c47b890311fe 0x19643b586290f1a 0x350c42948098266 0xf2c30f86f905b6)) (q (w 0x17144048d2d0a02 0x197c31488f70eca 0x1d9c0b881331576 0x30ea3b5c76b11fe) (w 0x1dac374876702e2 0x4cc1748abb040e 0x214c6e68dd88dd3 0x86c2f785768ecf)))))) (q (q (q (q (q (w 0x373452187668ed7 0x164c32682db0ecf 0xa3c3b34809920a 0x120c4aa89e88ecf) (w 0x20243b38e4f17da 0x164c47d88c50266 0x19743748901120a 0x17bc10c44838266)) (q (w 0x1ba411c89008ecf 0x26024c2c2191013 0x27bc15b89818c52 0xd1461c857d1552) (w 0x2afc4c281cb1012 0x2404099848319ee 0x72c22644838dd2 0x14c411c863b03aa))) (q (q (w 0x120c37489010266 0x120e38d8886889b 0x319c50d8aa90659 0x8e447d81d50396) (w 0x113448282390432 0x341c37489010266 0xafc441444d8266 0x220e1248d9e9013)) (q (w 0x37c420680c10f1d 0x306226887b11ca 0x304216844d1b41 0x379a060c6e91202) (w 0x36d4482407380e6 0xcb415b82db11f7 0x294a429c8531552 0x6cc482832d19ee)))) (q (q (q (w 0x17bc2be88530b3e 0x1cc48048538b86 0x1ce226887b0dd2 0x16b42a089ff11f5) (w 0xadc32f88f7075e 0x15f42e1885306d2 0x240403985f90bee 0x23fc06089030dd2)) (q (w 0x1d7c314878d0efe 0x4cc4728abf0f46 0x24041df80c1080e 0x1ce2d380c10dd2) (w 0x1ce0398abf11fd 0x24142be8cf71301 0x2aa419682b70b26 0x1ba448080730b2e))) (q (q (w 0x113443d88830266 0x1e82060c6e91202 0x23fc73e86e98e9a 0x30447e865d1206) (w 0x225409980730afa 0x4cc32c844d10f6 0x3061d7852a80e7 0x862099c5010f1d)) (q (w 0xb644f7444d8d4e 0x1a9e1d784ee8a57 0x224c44f88538882 0x214c41c487b912e) (w 0x214e414882d106a 0x25423480411489 0x1cc44bf89471692 0x42c4668887003a))))) (q (q (q (q (w 0x220e3c787230712 0x1c2a1e9c3d3076d 0x26ca44ac4b1096a 0x239625c853b13ca) (w 0x2b3a47bc5130f1d 0x275c44348fb821e 0x2582480c35d11fb 0x10844f549858c42)) (q (w 0x349c6a749958836 0x2796169803a93af 0x279401d87250561 0xacc4ffc18d0cb2) (w 0x9844ff81fe948b 0x27fc15a891f148a 0xb241678e6c856b 0xaac48f81fe8593))) (q (q (w 0x7fe1648169056a 0xabc1348261184d 0x7fc46d891f0436 0x275c1498e6c8557) (w 0x1ccc157818319b2 0x347415a88db0bca 0x34b2164c1ff0076 0x98468b8c2705f2)) (q (w 0xb24002802d055e 0xad448f88db1a3a 0x192164c03b03fe 0x144420589450942) (w 0x1343e5807111e2 0x18cc6638305046e 0x336473683170c6a 0xab40c681831a3a)))) (q (q (q (w 0xc0e988370556 0xad40ff803b0592 0x261c55b41ff923e 0xd543a688f10ace) (w 0x236c4a987a100e2 0x8dc3e58541123e 0x336431a8293065a 0x7fc01d82d303a2)) (q (w 0x24c40b8892b126e 0xad628488128557 0x20b2164caaf0b65 0xb3e29384991ca2) (w 0xbe648781191171 0x19d24ebcb250ce5 0x95c46549ff8082 0x294e1d085a0948b))) (q (q (w 0x2aa60e8864d02ca 0x1a62074c0e911e5 0x35942d0834b0742 0x3ca34cc26104d6) (w 0x14441f42318462 0x104c433483f84d2 0x20fc17f821c955f 0x1ddc24b42ff855a)) (q (w 0x20a45fd88368eef 0x356c109483f906a 0xaa42d14abb984e 0x1b7c20b86988b47) (w 0xab413585b50b46 0xbfc01780eb01c6 0x2ab448640e38552 0x3ae30484411222))))))) (q (q (q (q (q (q (w 0xddc327847d08c5 0x105e0288bf085ff 0x38c0078a231576 0x9a413082a9055a) (w 0x9a6250837e81c7 0xaa616a859f1ac9 0xaa41598d590e49 0x98413580f305aa)) (q (w 0x8e466b426181c6 0xaa6310898084d7 0x18ec1698a111c61 0xac4126896685ab) (w 0x14044bd4463818a 0x16d61a786188b47 0x994319886b1739 0x26ec46d4619859a))) (q (q (w 0x72c50d832c8d33 0x144236fc2191a02 0x289a288c04b1402 0x13ca435c0ff1a8e) (w 0x21ac23a8065103a 0xec016818d046e 0x34740c18d1691b7 0x1c924b3c2b30562)) (q (w 0xac466f875d0c22 0x184601d82d30566 0xa146468ab319b1 0xc1c0f9865511de) (w 0x8b44f9832d03a2 0x184401d82d302d2 0x3854433428591e2 0x22ac125865b11de)))) (q (q (q (w 0x87c11b882911e2 0x33644758293198e 0x31401d82d30306 0x15ea475c2850c22) (w 0x19341d085a10312 0x1f9451f82890736 0x288c31d8233184e 0x323405288c105a6)) (q (w 0x195c47341898076 0x5144148e15011a 0x37ec76088ab064a 0xa144758189065a) (w 0x1844062803b05a6 0x18643b68ccc8313 0x288c32a86570efa 0xec169832d13e6))) (q (q (w 0x336414981d0850b 0x27cc19682851d82 0x261a142c03b05a6 0x13cc19d84751542) (w 0xec1698a230cee 0x236c136862e89e7 0x13cc6aa886b08ea 0x336410881d10c6a)) (q (w 0x288c01682ad031a 0x8cc11b803b05a6 0x289c017886a84db 0x323465380a5147e) (w 0x8dc01d82d304da 0x33643198cec84db 0x8b413687e5191a 0x18440c482850466))))) (q (q (q (q (w 0xec1698a230c76 0x9b64c4840a8313 0x1fda142c571144d 0x62420b42ad9c22) (w 0x11d613683528313 0x2a8c64683a11689 0x14921d0c265139a 0xf7420682b1018a)) (q (w 0x46410c8007181e 0x196c47385011052 0xec16988c119ae 0x186461a40078472) (w 0x1df45c18cd70cc2 0xec4f988ab000e 0x13ce0c484170472 0x30e2231c4631199))) (q (q (w 0x159c608857d04e6 0x15040b8874d08c6 0x195c4798ec10f42 0x23b45c1830709e6) (w 0x8e401d82d313e6 0x105c455800711de 0x1ca2003c8290312 0xb4c00381630b3e)) (q (w 0x62420b82390076 0x33fc20440079182 0x16745b280ff04d2 0xa4c190818b0562) (w 0x27bc6fd83dd153e 0xec11c89e513e6 0x27944f78cd7186a 0x105c0038a1f0472)))) (q (q (q (w 0x14044b040078312 0x236c47788e70b8a 0x18d4108865f1a9e 0x346c18b8cc70742) (w 0x33640c5818d0c3e 0x259c13082af0306 0x105c0ff865d1a3a 0x1c01d82d31446)) (q (w 0x323407182b28313 0x1a134c2d301c7 0x3fc05e42738cb2 0x37c2d28b0b1796) (w 0x19744f780cd0a9a 0x13c468d8317198e 0x98469f82b104e6 0xb4c51182691a06))) (q (q (w 0x1e01d8189000e 0x2f641b8a9d1069 0x3361ba83bd0815 0x17e206fc4b70a6d) (w 0x157439c41898b3e 0x1ae165806a84c3 0x2c9a139c42708ad 0x109c65042af884e)) (q (w 0x115e05384908597 0x262231ce551519 0x12341674099866a 0xf8e19a83e2859f) (w 0x26d2032cd9b00c9 0xc288449182d2 0x13ce11c8bf089e3 0x1ca2161c63b0585)))))) (q (q (q (q (q (w 0x101457345118b26 0x190a2cec8ef1252 0x184c252459f896e 0x184618786f28b4b) (w 0xea2e0cd710b81 0x1c400342d585aa 0x15ec2de8c088c27 0xc5c16a45bd986e)) (q (w 0x186601d8c8b1706 0x28142f2802f0b79 0x6346ab875d04d2 0x28fa2dec03b05a6) (w 0x319467689bd1552 0x16f431d8a110caa 0xacc0528269082e 0x179601d82d3191a))) (q (q (w 0xa2451f8a530c99 0x16f416981d1039e 0xec1348c8d082e 0x18be6148b82839f) (w 0x18ec50885e5184a 0x73c1d0826905a6 0x179601d84170b7a 0x9a601d82690c5d)) (q (w 0x2f0c134822d18b9 0x73c1d085e50caa 0xb4c64682b3014a 0x29620b85bd0076) (w 0x104c0e7c5c50e79 0xb541168a0e84d3 0x2940c1803b0742 0x1921d0c4170b7a)))) (q (q (q (w 0xd0c2e28917095e 0x5543998763002a 0x16762ce88fe802b 0x16f41d082ab106d) (w 0x1672155c0a5082e 0xaac1fa8e1510ce 0x8dc00a8d5500d6 0xac419680c5043e)) (q (w 0x1bd439282930c6a 0xb4c60f80070742 0x2940c5803b0b7a 0x31fc3c74015882e) (w 0x22ba1d0c24b0557 0x1f7445d88ad11ca 0x3146aa806b0742 0x196c39282b11c2a))) (q (q (w 0x744149832d046e 0x307c00a86550cba 0xec16985bd014a 0x1ae00383f5082e) (w 0x1ac423824b0e11 0x196c0c5800707ea 0x8dc39282b1018a 0x19740e88293065a)) (q (w 0x29460f80150caa 0x105c01d82d30b7a 0x24fc47b84e0802b 0x1d2430a8cde80d7) (w 0xb4c00383f50562 0x29600a80030076 0x252449f857d1a79 0x38543e481d18076))))) (q (q (q (q (w 0x196c3e5800707ea 0x31405287be8743 0x1f0471b808d12f6 0xfd470a86130742) (w 0x2960288bf1000e 0x20dc15581d1190d 0x1c1fa8e15014a 0x2fc2052c0071562)) (q (w 0x74600383f515da 0x3fc328857d1c69 0x87c32f8149189a 0x60c16a86191a66) (w 0x74c0ff89671a3a 0x5431d8a1103a2 0xb4c05280e3000e 0x8dc30c40a58076))) (q (q (w 0xb4c07184170306 0x10720e8c0a50076 0x284460f81830526 0x8dc5c180150c76) (w 0x60e052803b05a6 0x37ec10981cd0649 0x8dc5c181450306 0x74405280150076)) (q (w 0x75c2bd40a5882e 0x309c3f28a3f0736 0x105c4f9811b045a 0x1c1fa8c8d0566) (w 0xec169863b1422 0x29400a800b001e 0x1c0c68416800f 0x34944f74007814a)))) (q (q (q (w 0x1c31d8a110472 0x105c01d82d301c6 0x2960fc8510802b 0x2fc408dc76d13dd) (w 0x1c01d82d300a2 0x2eec21780888307 0x3be00780ef0092 0x196c0e8cc4d0e45)) (q (w 0xd40a480ef03ba 0xac45b284af01fe 0x35bc1ee83210526 0x86c10c8a1f0316) (w 0x27bc31d8a110306 0x540288bf10472 0x1e01d82d3000e 0x280a00ac9bb0149))) (q (q (w 0xd650a877301d6 0x225a028ca731535 0x2632052c7e70196 0x51c01940eb90b2) (w 0x69c1a240338206 0x6c460a40ef8326 0x46445540ff981a 0x1a9a0c1c82911ce)) (q (w 0x32c466418b8232 0x69e28188828327 0x399a0ebc2350461 0x7e62f585e70826) (w 0x7fe44e80d91065 0x1ca109c4d717ed 0x12042434231800e 0xace20988b88563)))))))) (q (q (q (q (q (q (q (w 0x36aa0c4c2350311 0x8d629b853b0822 0x2002169ccbd0811 0x35c4457810d1afe) (w 0xd1650c813e85ab 0x225a1cdc1c11305 0x282443b43a19cc2 0x9e0138564882f)) (q (w 0x107615f80070ffd 0x1f42240c0f1015d 0x17f41a6441d883a 0x6940ce8566890f) (w 0x31c41f583988a23 0x114426684a88b3b 0x22dc2a088b4899b 0x179662c889e8b7b))) (q (q (w 0x265a309c4b7127d 0xe3404746158382 0x18be20a893e8c33 0x1104353c11909dd) (w 0x248468588f88de7 0x1c962ab8551120e 0x341a01ac0351109 0x1c9c24b47398cb2)) (q (w 0x17ce00185f28e7b 0x1ca40018c130435 0x8e410c81f303ba 0x178c4c2474993de) (w 0x14d631487350a6a 0xb062f081470581 0x19b42f4827d14c5 0x2e6c13b86248bc7)))) (q (q (q (w 0xb042f185c50ba2 0x6942c48dab1b46 0x1fe440689570c7e 0x107428586211006) (w 0x18a43c6877f0eca 0x1ffa160c7a10eea 0x17442c4c0071b66 0x14cc6d58ba30bc6)) (q (w 0x1dfc3c682c10986 0x1fe440686290eca 0x1622160c6211006 0x1fe44068801061e) (w 0x178e44088188b13 0x296415080950891 0x1a0c00382790ffe 0x150c54c886703d2))) (q (q (w 0x1e843728775176e 0x1904697858b0ce6 0x1d1438e86290efe 0x14cc6d58da313d6) (w 0xb042f184b70986 0x2034280850b0a1e 0x206431088030ff2 0x2e6c13c86248583)) (q (w 0x18843208d2f0b16 0xba418a45e38ba2 0x1bec2f1827d0b12 0x17442e7870b0e0e) (w 0x1e844b289850eea 0xf2c40187f9101a 0x130c314877f0c42 0xc561608819097e))))) (q (q (q (q (w 0xc54314853510f9 0xb0640c86210582 0x7044cb8dd11b59 0x8841118dea862b) (w 0x20da18acd9d062a 0x16945d645359292 0x10ec0fe83530726 0x2eec56b8b3d06a6)) (q (w 0x164c4dd8cd70b3a 0xb60168b7a8727 0x11d221dc98b13e2 0x13a223ac373147a) (w 0xca46804589939e 0x54c67c88608b4b 0x14ac61745cf829e 0x113465a8cd70b4a))) (q (q (w 0xc0c10c45d19372 0x14626380508bc7 0x1f5a312cc630e85 0x1896312805118c6) (w 0x190c03984af1079 0x1443f986210b3e 0xdcc343459f8a02 0x1cc64c86ca8c87)) (q (w 0x229449d80cb0c86 0x1894075859f0fea 0x1f4a075c4e30a02 0x74c075883b00a2) (w 0xf7432c85e3060a 0x6cc51882e70a7a 0x52418d89ef056e 0x1744226857d000e)))) (q (q (q (w 0x27bc0e58a1a81d7 0x3ac63385a50432 0xaa43f940eb99ae 0x32c55c405180a2) (w 0x1fd445288191076 0x1c50d865900a2 0x51c0a2857d19ae 0x290c22682b701d6)) (q (w 0x27bc65a85a480a3 0x14666b844d00a2 0x3ae10c81f30861 0x138c0d9cc4d0f1d) (w 0x12bc062803283e7 0x141454d8a1d0fba 0x1c44688011046 0x264c34589cb032a))) (q (q (w 0x170c33887990f2e 0x7cc20685f7199e 0x31341488595060e 0x335c08d8c2f0642) (w 0x14473880eb072e 0x2772075c4e313de 0x3ac633859318e6 0x14400389ef1ce2)) (q (w 0x46e206813281d7 0x286c10c81f70bee 0x3712075c0eb19ae 0x1aca0cac13f00da) (w 0x16b40a780471792 0x1ae436185450b5e 0x15fc11486cf0da6 0x279c0f481a30aa6)))))) (q (q (q (q (q (w 0x221443389490ebe 0x16ba0f9c5c50f46 0x266a114c14f02a6 0x51c3e642a9896e) (w 0xb9e41c888900de 0x205c32f8ab91221 0x1bc06587cd028a 0x1c45188891072)) (q (w 0x205a173c2e70fe6 0x51c3f94431828a 0x1e8c3af8af88a0b 0x228c4b484308b3f) (w 0x1f3441c846b000e 0xb9e17388bb136e 0x1412218c79f1071 0x1c2a173c9c305ce))) (q (q (w 0x1c8c49f84fd0822 0x221c4e58a51145e 0x233404a84ee8a0b 0x25644387310226) (w 0x1422e8c3a715e1 0x84461c40518472 0x6dc61082188bc7 0xb9c20383a70b62)) (q (w 0xb9c52f82188c4b 0x205c41c810b0622 0x144c05846439176 0x2214676832b0652) (w 0x190c08582e71246 0x2c645d88171072 0x1c52194c41311ed 0x2c2359c123024e)))) (q (q (q (w 0x19a42f446b98b4a 0x260c314878f0eca 0x8e461089370846 0x20e2334c2e7043e) (w 0x228c0a187f30326 0x19a41748643000e 0x110c069835e8327 0x308411c8a6486bf)) (q (w 0x13c343444385ce 0x7d410c404f8816 0x2ccc61183070d66 0xb8424489031532) (w 0x2b04652861f051e 0xb9c5fb864b0ca2 0x4cc48884fb095e 0x24fc2be88f7102e))) (q (q (w 0x7d649989490f1e 0x2a6454880e903e5 0x339c25b863d1206 0x25242be81f51276) (w 0xb9c103854d1266 0x4cc488865b127e 0x140432d891081d3 0x164c6e441f38f1e)) (q (w 0x2ebc1ae808083eb 0x9cc6d589030d26 0x15a41aa83850042 0x7dc0e685f50afa) (w 0x81c49088dd10d2 0xf410d8171095e 0x22ec10c81b70326 0x140448882e70cbe))))) (q (q (q (q (w 0x333c00381968103 0x86c0fa892d0102 0x319c32f874d0432 0xb9c3d0893f03e6) (w 0x140448880e9126e 0x50c3f940818f1e 0x205c040893b098e 0x2e6a040c93f11ee)) (q (w 0x308c2f585e904ea 0x8e41168233126e 0x87c17388dd10d2 0x1e3c23786290eca) (w 0x3a649d893f0102 0x308c2f582db156d 0x8e41168233126e 0x12bc314876505ce))) (q (q (w 0x3a4040821f127e 0x27bc0a286b88103 0x17dc10c81f71436 0x3a617389230312) (w 0x16fc49985c50c49 0x24dc20988f3080e 0x1d7c17387cd01d2 0x204221840d0f46)) (q (w 0x169419080b081d3 0x7dc1308a1b13de 0x24dc0c485f70432 0xb9c49180e90846) (w 0x2c60408443081a 0x51c0a28e5d1af9 0x2042b980b11276 0x240c25b843081d3)))) (q (q (q (w 0x24dc503892d06e6 0x5c41aa87890bf2 0x1d34173821b0812 0x228c221840d0f42) (w 0x204058893b000e 0xb4c10d408181d2 0x199430340b18bf2 0x27cc13281d681d3)) (q (w 0x195c04041939aae 0x7ce188896483af 0x202119c6211531 0x32dc61c42738cb2) (w 0xa3e00382391ce2 0x15e2169c6550101 0x15043ce42e78906 0x110e21c8a588863))) (q (q (w 0x120e5168ca905e1 0x122627e84ff13d5 0xc522b9c1c112dd 0x1d7c12b824f04aa) (w 0x19cc3d185730d9a 0x1f9c25e8912849f 0x95624c849b0882 0x153218ac5fd0cc1)) (q (w 0x150404045bf8cb2 0x20b46bf839e8c4b 0xc2412982f28c87 0x274c1a6835284a7) (w 0x92428342f3939a 0xdcc28e87428613 0x1894164434d90e6 0x75449a804f0cae))))))) (q (q (q (q (q (q (w 0x102c1d3892f036e 0xb410e451d86ea 0x4ba016c9270a3a 0xdd4002800314e2) (w 0xc27b8686825f 0xb409783750816 0x8740e98742805b 0x254c197412f8ffa)) (q (w 0x2ae05584ad06aa 0x19742058ac51269 0x5c40558743009a 0x24bc32c8081025e) (w 0x1a1c541837f069a 0x2c002865d1806 0x2ae2b081290146 0x4be4828a8f1149))) (q (q (w 0x2ac497887313c2 0x41405180a91076 0x20ec278812e8147 0x41462d8743069a) (w 0x414547883a8153 0x8740b889d68157 0xc141268007114a 0x29bc10e412f8f2a)) (q (w 0x1c05588a4865f 0x316c097802d120a 0x28c00380a91806 0x353c601402d825e) (w 0xdfa054c561000a 0x1a1c5418cf104c6 0x1584054876d1806 0x197c0058005150e)))) (q (q (q (w 0x36401640a98cba 0x2a1c3438373120a 0x355c452865d0cbe 0x2a4497800b05f6) (w 0x99c68e8cf0805b 0x28c543802d060a 0x99c6478cf0805b 0xa2c3b68cf08153)) (q (w 0x2a1c01680a9060a 0x1f3a016c83b0146 0xcbc3a140a3846e 0xee01d85f28153) (w 0x15d420485f11921 0x219c11c89388157 0x24d410c821f081a 0xe9c570412f8cba))) (q (q (w 0x2414220812f080e 0x86401d80ab06e6 0x244c040854d0152 0xb432f86590cba) (w 0x198c2ef402d950e 0x1e8c3af85ad10be 0x2714173403b875e 0x2fcc36283610e0a)) (q (w 0x1d341d782c9038e 0x111c21f803f0f42 0x16b42e585cd0076 0xebc3d182c90ebe) (w 0x24d432f85411226 0x24bc32c80810cba 0x81c174892511c2 0x22e201dc02d11ea))))) (q (q (q (q (w 0x2a645b88ab155e 0x1832055c11306bd 0x20da097c3c70a2a 0x5143fb88290652) (w 0x13141ef8e2684c7 0x269431488cd0982 0x23c440387e30196 0x1e445f88e9109a)) (q (w 0x5140a3826300fa 0x87c00382491752 0xbee5b4865084c7 0x202131c26315d9) (w 0x18cc040426584ca 0xd3630e8080865f 0x15321afc5fd0c6d 0x185c04044f18bfa))) (q (q (w 0x9c62fe827089ef 0x1172228c4510101 0x17f4230445d8bfa 0x11962fe846488c3) (w 0x2d4a28ec5fd1755 0x17f440e454d8bfa 0x172e2fe8bdc8aeb 0x2f1a032c5fd00c9)) (q (w 0x17f437a45f18bfa 0x185e2fe8c528c1b 0x348230ec5fd1a19 0x17f468746258bfa) (w 0x16ee2fe85ba8c67 0x17a161c5fd0585 0x17f4122405f8bfa 0xd462fe8350848b)))) (q (q (q (w 0x21ba31bc5fd1641 0x17f451446558bfa 0x12462fe84908caf 0x2021bec5fd06f9) (w 0x17f40594659939a 0x19862fe8d1e8167 0x214a331caa30101 0x17f46b246698bfa)) (q (w 0xbfe2fe82fe8d27 0xd21bbc5fd06ed 0x17f439240358bfa 0x1ae656380808d67) (w 0x2b2266c4cd0101 0xe4c04040ad8bfa 0x2060c980808727 0x5611c801513dd))) (q (q (w 0x64e2848523110d 0xbd2291c6210c81 0x43c28483110b56 0xbd60258e06821f) (w 0x36ea2d5c0c11125 0x23bc2fec7a30a82 0x35d42d746cb91da 0x1b4e3d1875f0182)) (q (w 0x1b4a37ac4b71225 0x30e2369c1b70b86 0x1c11c821b1826 0x7642ee86fb8006) (w 0x1b4c32f870583ba 0x16dc36581f70b6e 0xaba369c5c3036e 0x197c48683a906fa)))))) (q (q (q (q (q (w 0x29041a783490da6 0x193a1bec5b703ee 0x258449a861f05ba 0x12bc2028e73096e) (w 0x24341be88ff0f4a 0x1b2c0fb855d0cbe 0x1b4c49485c3036e 0xd3c23042dd8b6e)) (q (w 0x16dc1f78a4109f2 0xdf6025800b03ee 0x16dc16e81f70e09 0x17bc51f8d1485bb) (w 0x86c2e584a104c2 0x6344df8a6b06a2 0x7dc0ec800b09e2 0xadc74143518b6e))) (q (q (w 0x39fc5f844a18436 0x172e2db831503a6 0x1daa369c0b90275 0x7dc0ed85dd09e2) (w 0x1c162db82dd0b96 0x254432082b713dd 0x1b4c15a866b0f26 0x98449a857d0c42)) (q (w 0x63c0aa81f51872 0xfc43828211030a 0xbf41f78a410bba 0x172c0ee81db0606) (w 0xb740fb85c3121a 0x33ea0aac5b711ae 0x28b417883f1856e 0x1de4372868b0b97)))) (q (q (q (w 0x7d40b8893514b2 0x95c0db82390436 0x13e41a88439113e 0xfbc2ee804b06fa) (w 0x197c0ee81d9116e 0x16e40fb85b702aa 0x8440fa415585ba 0x178c2bb46d39096)) (q (w 0x172e12b85ca8bc7 0xfc632083f10cd9 0x1e342e58d2b114a 0x18a4372868b12a2) (w 0xfc22e5c6730f42 0x18a431089510f1a 0x5c42e588bd0f42 0x178c2be85ef0436))) (q (q (w 0x17741be83510da6 0x16e40db85c3062a 0x7dc0ec82dd09e2 0x2fc09d43158b6e) (w 0x22ac06088ae817f 0xdf626980ec86a3 0xb6401580891341 0x98444389cb065a)) (q (w 0x1dc42bb85970bde 0xb7427885db01de 0xbf432f80490006 0x177452083eb03a6) (w 0x1c0fb85b7062a 0x12606089128057 0x1e844a8852311ea 0x6dc2e1832d056e))))) (q (q (q (q (w 0x15f4369865f02aa 0x13c40ed85e30bde 0x77417e85dd05ba 0xae0fb85b70056) (w 0x201a0aac351116d 0x142415a81db8182 0x251c35084e885bb 0x2d7c0ed8812862b)) (q (w 0x10e418a872b0f1a 0xb7410d856f069a 0x1bec11c852b051e 0x17740db85c302aa) (w 0x29041a789ab03ae 0xfbc14682f50506 0x30f4130828b03ba 0x9cc2db81f703b2))) (q (q (w 0x6b44c141558056 0x22bc405831103b7 0xa2c14682f502aa 0x7640db8c3d04c2) (w 0x7dc2db81dd07de 0x556015827303ae 0x98429e826518d1 0x7642ae82eb0102)) (q (w 0x7dc2db85dd04e6 0x31425582308103 0x191415184b3095e 0x15f40b88cbd0e8a) (w 0x15842f1876b0a8a 0x1d7c2d7853f0df6 0x19cc3d1877f0dca 0x241c48688970c52)))) (q (q (q (w 0x7740db85c3118e 0x29041e885dd03b2 0x9cc0eb85b703ee 0x99601581550102) (w 0xd32147c5ab113d 0xa8c12680c51862 0x187c257828f053e 0x19cc32086450dca)) (q (w 0x32f42b7800b03ae 0x15f42f7821b02e2 0x17740ec81b70b86 0x29041a7827303ba) (w 0x55404085b703ee 0x5563bf82650056 0x7640aa82391871 0x7dc2db85dd04e6))) (q (q (w 0x77437d86290056 0x7dc2db85dd03b2 0x14820aac02b04e6 0xc52132c3510182) (w 0x10e413288b7056a 0xf741498321069a 0x32cc60982610ade 0x6dc2e1821b1872)) (q (w 0x77400185dd03b2 0x1a2c18381f70b6e 0x75c44387310ce6 0x27bc11c802b04e6) (w 0x16dc0fb85dd03b2 0x55415b808104e6 0xc1c0ed42658056 0xafc3f389ef0286))))))))) (q (q (q (q (q (q (q (q (w 0x20413288af112e 0x75c0db8155056e 0xac2ee827303b2 0x24d2040c5b703ee) (w 0x170c04088f50092 0xac0eb85b7036e 0x1b4c2c98c748093 0x7640c48261065e)) (q (w 0x17740248a4107d6 0x16dc015827303ee 0x9cc0ec81dd0df6 0x16dc01581f70bba) (w 0x3144f08e508057 0x290421285a88093 0xae01581f70b6e 0x20645b89531169))) (q (q (w 0x16dc0fb802b0bb9 0x20dc4b985e88057 0x20d45068c7c82ab 0x15fc63541d99066) (w 0x7de12b85e483b7 0x22dc45a8e7d1119 0x22e44d788aa84cb 0xad64d78892851f)) (q (w 0x16a16ec2570745 0x12bc4d2405b8692 0x167411c85da85d7 0x7ce28981f285eb) (w 0xc5644e84cf1201 0x1e82175c2eb0ffd 0xcbe4d9832193b2 0x21c21a8c04114ed)))) (q (q (q (w 0x35ec4b543eb9752 0x3140fd84ce87df 0x12ce2e9867087e3 0x8e1508023053d) (w 0x148616c82df0019 0x2294695874f0c7d 0x12bc44d88911776 0x35ea29fc7a112a2)) (q (w 0x101c1d389750cbe 0x157632d889f113a 0x254431f838b0ea5 0x1e8449f83d90a16) (w 0x176c4528d2b0e46 0x12bc44788990ac2 0x24fa2b7c4f11142 0x15bc2ae8597881a))) (q (q (w 0x157610384af0cb6 0x2a622d4c4af0b2d 0x20842ff8ad305da 0x13e41d38ae50b62) (w 0x5fc49e88430246 0x1a242d485c50ac2 0x196c44f88870e4e 0x27ac37f88850eb6)) (q (w 0x24fc1ec850b083e 0x2eec039888f1132 0x223409784d70fb6 0x226c1a984790cbe) (w 0x1c8c27d82eb1122 0xeda097c3f5095e 0x17942fe85ad038a 0x197c446812f113a))))) (q (q (q (q (w 0x196c44f85c509c6 0x27ac38988850eb6 0x1c8c1ec850b083e 0x22641fa84af127e) (w 0x2db42d6412f911e 0x227c44e85e50bfa 0x27ac45087130b8a 0xd2c1c0887f090a)) (q (w 0x224c448888f1132 0x1cda1c0c4f1113e 0x7f42c98e010bca 0x196c1c0812f1142) (w 0x24fc1ec85a91126 0x22143ad87a10e9a 0x2bf444b87230a16 0xc54039412f895e))) (q (q (w 0x9241cc41fd895e 0x135c5dd85a903fa 0x104c45088911136 0x24fc09784150f6a) (w 0x11cc2ef412f895e 0xe2c1ad41fd887a 0x218c308825a862b 0x181c31f8277088a)) (q (w 0x34ac44086d90bbe 0x17940fe83150e0e 0x223c4208899113a 0x12bc49f872307b2) (w 0x1e843ba874d12a2 0x227c452888513ce 0x8cc13e82c483fb 0x1c1c37687550b1a)))) (q (q (q (w 0x220431f838b034a 0x223c44c850b1a56 0xb1645283d9095e 0x137218ac4411279) (w 0x13c454882c501ee 0x18fc32d857d113e 0x158457e8d2b112e 0x12bc49f87231126)) (q (w 0x4bc45287a112a2 0xe06257813486b7 0x108c450865b0a7d 0xe0417581450f6a) (w 0x1116257893f0b52 0x10541ad865b03f9 0x1cc26e81410f6a 0x24fc1c082eb088a))) (q (q (w 0xbaa097c12f095e 0x7f6097805b0282 0x16c07b85410589 0xe2c1a0871f176e) (w 0x24fc45289510c7e 0x1dd444783d11132 0x34ac391850b0f42 0x116c24684af15fa)) (q (w 0x196c44f42c5825e 0x12bc57e8897058a 0x4bc46782b4858b 0x24fc2068afd112e) (w 0x15bc2f242b5895e 0x12bc57e88970cb6 0xfdc44e435b856a 0xb1431d889f0ade)))))) (q (q (q (q (q (w 0x1d6c3d087750e9a 0x368c3aa835b110a 0x224c20883410e3e 0x225c43882b50aba) (w 0x142c44c893f15fa 0x4bc1e884af0e46 0x175c1f942c5911e 0x1ed403082c50786)) (q (w 0x22842ae8893082a 0x225c27d840d056a 0x12bc57e8723127e 0xad6438812f05d6) (w 0x167209ac65f0269 0x12bc09a42c58476 0x228416287b4826b 0xb164498413082a))) (q (q (w 0xd6e09181271085 0x24fc20a81410f69 0x233c4494381895e 0x136c1c0c2eb0702) (w 0x1034097834f0692 0x29da1e1c4af127e 0x9406989eb13fe 0xcbc27e81190706)) (q (w 0x27dc1e18897059e 0x1e84442893f13b2 0x226425780730e46 0x4bc1e8888f1082) (w 0x9609a888d1042 0xb5c30182c9113d 0x1ed444982f709de 0x1a403b803f0082)))) (q (q (q (w 0x22144fb86f10232 0x14144ca8b7e8787 0x31c1e186810cea 0x24fc02984fd0192) (w 0x223c42088990e46 0x223401284d30fb6 0x4bc1038821026a 0xb12064c2b5095e)) (q (w 0x8d2162c40d144a 0x31c44980770d02 0xd6c09f8017019a 0x223c4208899020a) (w 0x1f6c410812f05d6 0x32444b802509a6 0x1a243148735095e 0x6ac04443f3910e))) (q (q (w 0x8ec29481dd042e 0x1ed445080610cb6 0x334449862f135e 0xd3c1a488910006) (w 0x35da030c93f081a 0x253a066c1890476 0x22844d78893077a 0x2f5c20140cd819a)) (q (w 0x1ed420a8893077a 0xb141f98061019a 0x225c28b893f081a 0x12bc01284d30192) (w 0x4d415a812f05d6 0x4bc1c0805a804b 0x12bc012893f081a 0x7f42038bfe80b7))))) (q (q (q (q (w 0x94410893f081a 0x25433a4061895e 0x1843da83a7132a 0xf0c27e801d03fa) (w 0x24fc02d889700a6 0x4d444680250e46 0x210444c84af1042 0x1172012c12f111e)) (q (w 0x1dd43d0405b88f2 0x326278846280c3 0x1172066c2570905 0xfec49f412f88f6) (w 0x62654a8886826b 0x2a5a0d5c2390731 0x17142fe41fd94b6 0x75c57e8908842f))) (q (q (w 0x131c0a187ea856b 0xad42578d9b124e 0x18a43c6810f101e 0x1a2c459888513ee) (w 0x246c0eb89090ce6 0x50c407410f85a6 0x284415f81f30fd6 0x43c459889b056e)) (q (w 0x1ac441842b5800e 0xad46b48a2305c6 0x43c33986e51136 0x34ba162c8b3000e) (w 0x362416289270c3a 0xad451681710aee 0x1dfc44d855b0ab2 0x1b9408788b30c52)))) (q (q (q (w 0x5b4003816b0ce6 0x1bc418410f82ce 0x9ac1248bf10f8a 0x43c48f826b99ae) (w 0x18cc1d48d9a821f 0x1404135891f0796 0x9cc32e89091236 0x5ac0b3810f0cbe)) (q (w 0x162429c410f82da 0x3d401787ba82cf 0xbc20b5c007014e 0x108c29a416d8cca) (w 0x9ae41a87ad106e 0xc20582d3079d 0x119400380f5005e 0x29c0b5845f069e))) (q (q (w 0x5ae71b853881eb 0x102c20683a702cd 0x1404017c02f14ae 0x20b463f802e82cf) (w 0x1b6c32e8846805f 0x39438488570a02 0x3d40538439018a 0x1f9c51d88ae81cb)) (q (w 0x143c4638855120e 0x23343c7893f02ce 0x103432e8017018a 0x394076802f146e) (w 0x10e407a80a7000e 0x29c407a84a30dc2 0x102a017c0f50946 0x39627a80f50946))))))) (q (q (q (q (q (q (w 0x1a1a0b3cc7f0795 0x2dcc27442b58946 0x20b4251843918fe 0x3d407288870e62) (w 0xbae0278c02858b 0x127c25185b50a39 0xd2601780e501ea 0x50c62689990f1d)) (q (w 0x29c1a4800301da 0x3d407284a3000e 0x2fc21a4c273014f 0x221c344868f05d6) (w 0x13dc54842eb8006 0xbac2b08475073a 0x43c228833d1322 0x39406283490812))) (q (q (w 0x128c05382c5005e 0x1f02053c00701ea 0xad2162c7b70d1a 0x3d405380e5005e) (w 0x117c23081d6805f 0x2a743b785ec814f 0x3d655a853881cb 0x1a3a072c42301c9)) (q (w 0x2a1215ac8870d12 0x20cc410882302f2 0xad63d08685056a 0x1c001814301d9) (w 0xd26087835285d7 0x258a1a9c10f09a1 0x43c0b74381821e 0x46087801082df)))) (q (q (q (w 0x2eea006c10f0019 0x43c4a0439d821e 0xf0e08785148753 0x1b721f9c10f16f5) (w 0x43c07943f7821e 0x2ee08780ba81e7 0x33b2201c10f12a9 0x43c6804445821e)) (q (w 0x4b6087812c88a3 0xc9a22dc10f1add 0x43c50d4327821e 0x7c608781f088bf) (w 0x1b7a230c10f1321 0x43c02b4463821e 0x84e087821280af 0xc8a21dc10f0875))) (q (q (w 0x43c2d24323821e 0xbce08782f288cb 0x65a087c10f0a41 0x7d60038c6703ea) (w 0x3ea239c61f0df1 0x11e61ec80f90c32 0x25cc564823708c5 0x2bf4099861f095e)) (q (w 0x31fc028878712c2 0x208c32e865f105a 0x11ee24e8aa088c7 0x1e9a241c5bf0875) (w 0x22fc24188c301b2 0x120e103829900fa 0x121619a833717f9 0x70445384831049))))) (q (q (q (q (w 0xccc44382c90e4e 0x1132241c5a7066e 0x1dfc15b86410afa 0x28cc11c845113de) (w 0x120c310848510ea 0x11362d38273072e 0x197c6b98051118d 0xe5c14c827309e2)) (q (w 0x14622688e10b4e 0xccc5f881c10591 0xb2214cc8a7066e 0x8e419b833316d6) (w 0x7ea028c0510532 0xe740fdcb61005e 0x2a02226c5490533 0x2352241c335066e))) (q (q (w 0x2352242c0510cba 0x1a9a028c05105a6 0x120a19ac3350666 0x146028806180c2) (w 0x1460288485114d 0x15aa19ac3351049 0x15aa241c1790dd2 0xcc43d0874d19a2)) (q (w 0x8e402888d1066e 0x12142418874890b 0xcdc198805111a2 0x1e8c3af8ae480a3) (w 0xdcc136839c8663 0xcc446a448383f6 0xcdc199865d0663 0x229a242c05111b2)))) (q (q (q (w 0x231a030c48500c2 0x221c398833503ae 0xcc4030865d114e 0x14446c83370666) (w 0x7ec1d489d480a3 0x144003888e80c3 0x1440638d3080a3 0x1c243b489f4818f)) (q (w 0xe743284331909e 0xcd64e8813e8667 0x1ca19bc099092d 0x12161aa83730f3e) (w 0x127603980c507ed 0x127e0288be5027d 0xf408980211719 0xcbc4668189096a))) (q (q (w 0x2b0a251c0510882 0x18fa268c0d502fa 0x135e2c28565070a 0x14ea07ac5c501e9) (w 0xc444d444db8972 0x1b2424444dd8a26 0x24fc391841100ee 0xe14173441180a2)) (q (w 0x13be02885330912 0x13d615089db027d 0x13de0fd84d300bd 0x19fa09ac13511f9) (w 0x2d54152854b02fa 0x24c227ec05101b2 0x1cd454d45158a82 0x12a228bc13f0d52)))))) (q (q (q (q (q (w 0x144524451d81c2 0x14ce028867a8a43 0x19fa000c0510001 0x144340453f80a2) (w 0xd0602883408a93 0x1c2a2acc05113d5 0x14435b455b80a2 0x159602886748abb)) (q (w 0x222a2b7c0510cf1 0x144238458980a2 0x16360288b9a88e3 0x2fca2d2c051175d) (w 0x14408445a980a2 0x16ae028861a8213 0x36aa2dac0511b45 0x14401c45b780a2))) (q (q (w 0x16e6028896e8073 0x1b222dfc0511ba1 0x14435145cb80a2 0x175e0288dc48ba7) (w 0x14320b9c05102e5 0x14408f450d80a2 0x17760288b86823f 0x382a0f7c05103dd)) (q (w 0x14408e45df80a2 0x178e0288a2e823b 0x1322047c051011d 0x14444a44c980a2) (w 0x69e02881a68bdf 0x8d22ffc05116fd 0x144282423580a2 0xf2602883c88a0b)))) (q (q (q (w 0x93a0cac0510329 0x144244424f80a2 0x15ce02885728913 0x2fba028c05108f1) (w 0x4c42e04479800e 0xbae00582ea8b83 0x92a077c0ef0331 0x1c3a4419985d2)) (q (w 0x186603c85488497 0xdde0fd837715e9 0x186e00e80d30a91 0x18761e380030ced) (w 0x300a0b1c163032d 0xf1c3c180030096 0x196c37d4633800e 0x1e0c0038c03039a))) (q (q (w 0x284a332c003078e 0x2042336c3c7046e 0x10cc67488b5039e 0x1e3c7578eab0bd6) (w 0x85233ac6290eca 0x17a42f585810b06 0x14ec237894d1296 0x11140a182750f1e)) (q (w 0x1d9444389cb043e 0x118403286750c52 0x19b427c844f08f6 0x251420580030cca) (w 0x75c32d8407081a 0x18cc00387830be6 0x11ee10f800f078e 0x252c12b8953113d))))) (q (q (q (q (w 0x50c183853b05e2 0x272c3458a5d065a 0x30e430688870ce6 0x32f40d4808102ca) (w 0x11ec10d8171032e 0x196c60181b7039a 0x102c1aa800303ae 0x1e0c2f98407081a)) (q (w 0x1ffa0b2c007078e 0x6a644f888d039e 0x18a446687650179 0x32143c581a8817b) (w 0x1e3c49f86891d5e 0x2f4267810f110e 0x32f411c822d00e6 0x196c552821d043e))) (q (q (w 0x41402581270256 0x101c206840b000e 0x13e2025c165078e 0x2c5158a13014e) (w 0x59405ec3c7080e 0x51c035404b8096 0x101c206804b028a 0x30e2025c165078e)) (q (w 0x86c4ef806b997a 0x102c003804b0472 0x86a025c3c70cb6 0xea43c0406b80d6) (w 0x59606c8188821f 0x1f3a0e6c06f149d 0x16f20e6c1cd0c2e 0x7343028a1503ee)))) (q (q (q (w 0x100c3d080650eea 0x2fc43c1844f0176 0x101c32f865b0096 0x1c0eb83c7128a) (w 0x6420e7c439001e 0x50c15b82570a46 0x125401989e301ce 0x624393877f099e)) (q (w 0x1cc21c88870c52 0x15dc32b857d08fe 0x18741cb80ef021e 0xbc0e780bd014e) (w 0x197c025800b0006 0xd5432d84f1080e 0x75c1e389450816 0x1e3a053c00f000e))) (q (q (w 0x103405384f909f6 0x1e3a053c3c7080e 0x13e427d8407081a 0x2ecc75540bd878e) (w 0x133c0a0878f0c26 0x113c39380730936 0x1184443810f08fa 0x102c2038355081a)) (q (w 0x3c0538007078e 0x1fda053c0bd0872 0x254c3e340bd91ee 0x2f403787c90fc2) (w 0x101c1aa840d03ae 0x1c1e384010816 0x2fc432d80a7024e 0xb743db40ef8096)))))))) (q (q (q (q (q (q (w 0x2fc40378acd0f92 0x41400381d7021f 0x12c32d80a70256 0x1c642e383b68283) (w 0x22342a48c7d0592 0x179444f88a11af6 0x1d6c06c80d31082 0x4142b64191910a)) (q (w 0x4ac339868b024e 0x2fc432d8007014e 0x1ee44a941cf8096 0x9940bc85490b02) (w 0xb7445c88b5108a 0x7dc0a387ee83ef 0x6440e780d10196 0x1e84466874d003a))) (q (q (w 0x138c1fa814103ae 0x12c5f88105006e 0x29c095865b01de 0xb740eb40ef800e) (w 0x50641088351046 0x5020c8c2590549 0x2fc4003865b01de 0x29c09581050096)) (q (w 0x2fc416e8c8681df 0x1c41081050096 0x75c053812b1046 0x223418889828283) (w 0x73e5f88d7b0ffe 0x49c082804b151e 0x1e0c03981410256 0x1c05383c701de)))) (q (q (q (w 0x1dc2a4404b8cb6 0x9642b28558814f 0x1982077c2a11496 0x79c2d44127852a) (w 0x5061d78cf90b5a 0x1cf20f3c6e918d5 0x20244ce88870c02 0x2620fbc2bf019e)) (q (w 0xf4010838307b2 0x1cd43c584db0e46 0x33c24b86890c52 0xd8a14ac8870e4e) (w 0xfdc11842f18766 0xc3c53f867086c7 0x6427f808e8753 0x3e429b853b071a))) (q (q (w 0x1b8c34e89cb01f6 0x32c15084f5007a 0x6408b8050811f 0x3ec09f85370a76) (w 0x32c34e86891396 0x13fc3008afa8033 0x15941a0825f022e 0x2d434a86970daa)) (q (w 0xe4400d809108ee 0x6e13d80fb01f2 0x13fc1c580ef03dd 0x14dc29d8117003e) (w 0x1a7c3548741027e 0xa8c13d801b0d36 0x1e143718a4d0c8a 0x131c065808f0032))))) (q (q (q (q (w 0x6e2b2867c8033 0x302028c1d50ee1 0xd3431c86990b8a 0x5a402c826f109e) (w 0x75c0ee876310ae 0xcf40ad81b705a6 0x209a047c157068e 0x27b4118409181b2)) (q (w 0x1a1415280c50122 0x5c442382570f42 0x56c0ab83390af6 0x3be00388908123) (w 0x77a048c1570122 0x2440478a6b05a6 0x23e0ab833902b6 0xcec03e840b1181))) (q (q (w 0x56c19c8a6b17e2 0x23a048c1570e12 0x31415240fb8cbe 0x2724342860313da) (w 0xd5c42f87a10592 0x16442783af04e6 0x1442bd876302e2 0x55c19c815b036e)) (q (w 0x14040488843011e 0x55c41380fb10ae 0x16420b884e80a3 0x164460408f82ae) (w 0x12c41d8409182ae 0x110405584bb096a 0x1cc4393835d0f4a 0x291407740fb910e)))) (q (q (q (w 0x235c0ea88470232 0x6dc3d1875f0782 0x1c34048808f02ae 0x129a077c85700a2) (w 0x136420889c9095e 0x9e400086d704ba 0x232c4c180c50126 0x9cc423811900a6)) (q (w 0x52c0db88870d12 0x55c42b80910dfa 0x24403d807701de 0x7740b18c088123) (w 0x55c048882681df 0x3ba0a5c65f0123 0x23c048865b000e 0x2202028c14b00a2))) (q (q (w 0xb94450408f857e 0x164c24887288123 0x5c414f414b9376 0xed42a44157856e) (w 0x13b400e84470ab6 0x434466885b12fe 0x15920adc8870e62 0x31c466807b0226)) (q (w 0x159424440c780ee 0x139c1ff8021070a 0x3720b1c0770226 0x14044c240dd8ade) (w 0x156425f872282d3 0x104425f855883bf 0x202212fc0770b96 0x155c33e426f898e)))))) (q (q (q (q (q (w 0x6e40df86070aca 0xa86523814f04ae 0x18ec4b285090581 0xcee2df815c85cb) (w 0x205219ec56f0e1d 0xc4c4b242c18582 0xd1e1b783488627 0x2962162ce370589)) (q (w 0x7c21a6c4eb0e5e 0x6be10d821d035e 0x48e22c812309f1 0x2fc20f8c4af03f5) (w 0x6b4377436f9802 0xe360ce86b4835b 0x156a1c8c61f0ef5 0x8ec5f843b18d06))) (q (q (w 0x12ac05d84ac8477 0xece0a188128177 0x1cc42648469172a 0x221c4b0838907b6) (w 0x3dc48c8afd0266 0x75c4868e73106a 0x1abc30f863b091a 0x2e3c42d43b585c6)) (q (w 0x43428183c7919a 0x24340a1881307ff 0x100632f84d3106a 0x16643b182eb1025) (w 0x12a458e80c501c2 0x22dc12b8a150872 0xed444386890802 0x134c17186af0c3e)))) (q (q (q (w 0xed641a8007113e 0x2c7407082eb0ec5 0x1dcc22180e18952 0x227c45b8257110a) (w 0x37a40e44401800e 0x172c29f867d0d8e 0x1bbc129803f061a 0x42c06a80d1148a)) (q (w 0x204a129c2570b32 0x218445b82530802 0x20d4003889f1232 0x19cc34586e51326) (w 0x2d9a129c3b5126a 0x7b42d58045138e 0xf1c26184bf07b6 0x4cc28f866b15c2))) (q (q (w 0x2434739862115fa 0x246407084390cbe 0x1cd41da8935106a 0x38612986290f1a) (w 0x8542c682bd0c81 0x144c26184bf0bba 0x18844d288f714da 0x1e343bf891910c2)) (q (w 0x204c28983130c52 0x24d4003889f01c2 0x137440940e1876a 0x12bc1da89350286) (w 0x39cc39141ed81c2 0x7b445b865f042b 0x1f22070c0e1095e 0x75c73941ed828e))))) (q (q (q (q (w 0x9ca129c0e10e46 0x4641e3430d81c2 0x22dc0eb890d1ce6 0x20d412984af061a) (w 0x14c45b40e181c2 0x38447f80d904e6 0x243441a8007113e 0xd1408683b284a7)) (q (w 0x1c44f80d91ce6 0x24341298441106a 0xe32129c0e111fe 0xea415280df0616) (w 0x279c34287351512 0x1aac35686a90de2 0x95c06c878b1606 0xc3c2598340861b))) (q (q (w 0xc4e16386b50dd6 0xc4c13e827f0cdd 0x189c258877684ff 0x12d43914313887a) (w 0x275a1a0c0e111fe 0x296c1a0827f033a 0x22dc12b831301ee 0x20d407088ff01b2)) (q (w 0x218448c8007113e 0xa9400f853e84ff 0x1d0418786e502ba 0x37c15e82bb0dee) (w 0x44408a8a5b04fe 0x22dc12b80f7061a 0x20d407088ff01b2 0x218448c8007113e)))) (q (q (q (w 0x36445b8257133a 0x23fc41a8007113e 0x6540f640f781c2 0x246443084b50ab2) (w 0x227c07088ff01b2 0x2620cac835000e 0x26629d83830042 0x95c189846b0329)) (q (w 0x1c44f80d9116e 0x143c07088ff106a 0x26424c419581ee 0x221c39389cb0a5a) (w 0x654235878b022a 0x20d407088ff01b2 0x227c45b891910c2 0x197c07b850f000e))) (w 0x26612981d704a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,183),(6,98967590600843),(8,98967590600851),(10,1121528813870055599),(12,20106601902529836385319151595296096281),(13,247603725516224686323537100806),(17,767611684168065468537604784168),(18,119309226369078),(19,59485062437019639940397353020015870024),(21,1941675),(22,9150517408498885935224),(23,14161666199),(25,534850550051423518200377278598),(26,70730646931578211273465906),(28,3689614554609997832221),(29,9150620991290315456632),(36,571994192503022884788084400151),(37,14698537099),(39,1053962173465280683),(40,94018043199622),(41,50031738740758),(42,8892123369431062618246),(43,98967590600871),(44,1695939),(45,981904030141407347),(47,74962256293718162583183475),(48,8523391175782854901954),(50,75264487744112722489966707),(53,72846414604324297063653548),(57,14362787926),(64,70730646787462470421659686),(70,409871550515503126),(71,544998782736457753),(72,8855274924974552252467),(74,50032745373715),(76,15704727658),(81,1116990026111975440),(82,8043600154838469697559),(83,15089792455358753685510),(84,8855491110955569856560),(85,104584701379487241093767187),(86,950359589014364275),(88,8892267506062165672111),(89,1103481976277581939),(93,118211393142934),(94,10469638174),(95,66498779238556251163148428),(96,486447589735653418),(97,1117005966950203423),(99,123627017032356178226831385),(100,70730720777155183646457971),(102,6369444191570174390306302847287351),(110,212942008510136900825406062598),(111,193522167414871),(113,1121499123901980838),(114,508965587872251921),(115,1117010367815032890),(116,13651108588432176685106),(117,9187564044872226037851),(119,579425458483194356601214550150),(120,117659959230615),(121,98968060395688),(122,9187451388356457103440),(125,2332732150294538076734308196016134),(126,15772016813),(127,1040455770481967273),(132,15089589791726120427526),(135,579412160151568597247408201754),(141,1712219),(142,143611321533501596293037899782),(143,222846737750257574251306500102),(145,8117553798961654112403),(147,134704335593587),(150,8043591158639566749851),(151,995415378779332723),(153,745552),(154,48384350740502),(155,11585483122077887742002),(156,1053944579131260967),(159,157232243359766),(160,60149737269758787654810196241998233606),(165,9187564043223495475315),(170,13577884581332884258846),(171,1396217600518053938),(172,873796743799586950),(173,19109822904851572910340543666798714909),(174,14905419600110310195234),(175,14020507366507517141052),(176,873797843311214726),(177,55497297295264956514134079960275738651),(178,391858252256043039),(179,981848498025357342),(180,66528171884635),(181,1585386925266173968),(182,11585082259373344309290),(183,119311240388806),(185,30225322453892447301099559),(187,1585333595462557769),(191,127007553347719),(192,10847144907794660253702),(193,981897980947316763),(195,15771303966),(196,47834259308566),(197,104576031409769848825667615),(200,11437499269896189689875),(201,481935193209544730),(203,1035927981128999046),(204,8043708236829399703574),(205,981886983817895994),(211,3689758674745876013085),(212,70729023455992128345866294),(213,1121528813870252207),(214,8043483040905179914295),(215,101716906598566),(217,14631010384),(218,128103306305670),(227,10994520702001000833034),(228,10994736874783114616842),(230,1116971880277762095),(231,70729023456002026835984410),(232,14631010392),(235,1794162),(236,896339319089083022074815307806),(237,108203325485551235583762470),(238,1053944578930204810),(239,14315218391735279910984),(243,517972787999858726),(247,34456525915544701768908806),(248,127008023109721),(249,66528171483165),(250,75264524655593275434262662),(251,4464630028179209642009),(252,111230030895656834744254512),(253,127008090284239),(254,62129588371516),(255,1035927976699158551),(258,10552519497145680912406),(265,1121523864255873177),(266,128657491050584),(267,517976086736068650),(276,199018853261347),(279,102816082665617),(280,1753174),(281,544998784414605372),(282,1837662168725258319),(285,132503030603822),(287,810742502202245148),(290,916150591327488634579128811570),(291,1121528812259319953),(293,616566985978863319383016931503),(295,279806791333785190817274806303),(298,846825948315481241548315213846),(301,11289668611578937106450),(302,11289920813158069854226),(303,20106601902536183983818464085584109591),(304,130304208887976),(305,13825876015),(306,7261682063565781206096727329161263),(308,508965587067035677),(309,1080992563093897246),(310,13893214406),(311,66528238559257),(312,819754100241612915),(313,1532018),(322,72544146400066923960524944),(327,1080977172749549626),(330,247614607435160831459525386265),(332,9187518998432672481474),(336,4125794401421121043079227024865435404541706246),(339,203417369329699),(340,193522167373853),(341,14630387742),(342,85771571027996),(343,8486475169637500305608),(344,9187559539076595622088),(345,1080966170586767418),(346,569518311391452453468308365334),(352,1117024659453141020),(353,8855473049823051710520),(354,104580127014830262007881744),(356,58830449360938),(357,8597218685024632193230),(359,103371201177185291808202822),(360,111829881547431942942285874),(361,1925234),(362,981886983817388059),(363,129206509478033),(366,4243233054552609906714),(370,5755929149781794578492),(371,481935193277063238),(373,10537328779),(376,13355924648407215857675),(377,9187564034978500591797),(378,75264524655623515695325366),(380,8855419042361449373723),(381,108208048306936699987476518),(383,9187460449436949430387),(388,132506990534801),(394,6937391256114866212516770131591240),(400,343),(401,1085484072321990850),(403,8892285520462017511618),(404,7583948829),(407,517963990832963606),(408,927848185665241222),(409,9187523502032098443448),(410,2213875024314985824278),(411,3813563557349565451057300626683036591835922438),(413,247603725626923168463912689682),(414,1472695771055865862),(419,8523364152535621886146),(420,116561924391106),(422,36574249208860684732219418),(424,12765664862997775073291),(425,977399330331181209),(427,4243233072146943696927),(428,911198831170329092485899042863),(429,8080493645739030790198),(431,134704402956403),(433,127007485771862),(434,12027664488512367419398),(435,12027736546106405347334),(436,102816686669997),(437,981863891188031569),(439,132502560841774),(440,114856808354507317928738876),(443,69823509831548701609443443),(444,1040455773166362759),(445,8523413693231168536710),(446,75263639126312641648279686),(447,1035945575462789254),(448,9150666051479267770566),(456,9187559539076259971189),(457,9187564043225575850098),(458,131954684067921),(459,132506856513705),(460,1121528813870252208),(461,481918149437284378),(462,1121515618656944322),(463,104580717400684026562592794),(464,8043618185727237677083),(465,481917599077490714),(466,1558295504352665629),(469,247605539200129040543652315146),(472,247613398103517349159771635746),(475,12175256455500821782538),(476,12175328513094859710474),(477,827043686533867342118183862342),(479,1085496168627699915),(480,109412029908202684592807978),(481,995415927595483293),(482,129207314809039),(483,7969961764346052993050),(484,143617366974359995321851920390),(485,63779258589276),(486,132505043869767),(487,1053962173263995018),(489,12175256457150223441930),(494,132503299317935),(495,226506979254320),(496,136354072559709),(497,2332724718724998253256490438705158),(500,995410430440046736),(501,113261912899638),(503,579412160151293857328032825391),(504,8523368653384993406999),(505,118211392749703),(507,127008023109782),(511,972895723119173661),(513,1085484072456282306),(514,1053959970750283865),(520,247615514166455059375844483095),(526,702645112874147868),(531,14497276099),(532,132506856317129),(533,74962293200719307437891784),(536,109412029935226482185691215),(537,111229809129357254522101808),(539,963872585039945786),(541,8523413693780991590574),(546,12081045679),(548,12470404365078758055954),(549,12470512453119216607250),(550,9187564043225576104130),(552,851283145722814632),(553,74962293200719307437867208),(555,70730278001249820706267283),(557,98967590625448),(558,981902380739747955),(559,1121498023853416620),(560,954878033860771985),(561,136900942184478),(562,103916399616168),(568,7707612789455434058513330266013768),(569,111230362729872484297744492),(570,69823399137573463825858662),(572,103915124400182),(576,529901812135089093925043077267),(577,1121523315238363330),(578,69823103931107737904537631),(579,1121528812863561843),(580,1747451637243011144),(586,1540279456911474758),(588,1540279456911376406),(589,1540278906820018198),(590,1040445325590577175),(591,122414291183444772698447894),(592,93698577108170782976466999),(593,284757040001736913736708644886),(614,968391028141899890),(615,117659959230487),(616,7261870236196289693586831184224263),(619,113652235457531251960594505),(621,193519885615129),(623,101716369547318),(624,963856092365529116),(626,50033617788953),(628,1558296054712647754),(630,1558296054712582170),(631,117269752556261899925921871),(632,15705333875),(633,16174686254),(634,2066283061724846440470),(635,72544072590571531473723507),(638,421969577030705656456758333513648002187274),(642,1837523629656104985),(643,1085497266461343889),(646,1837523629790265373),(648,1612345298024603689),(650,8855491060922825105507),(651,409875946682925078),(652,14832845001),(653,13909362977973501091862),(654,972895731106128019),(656,264949393471234821048244518918),(658,414375148263784470),(659,12618090910408166268998),(660,9187564032778806075537),(661,1085470876437438617),(663,1540278906819895321),(664,16174669994),(665,1787947744971800582),(666,1080922741420982302),(667,23623073880),(668,23623073872),(669,23623041104),(670,74962293200719305290121384),(671,1823976541990764550),(673,194620672491619),(674,194621209362531),(675,194621209395299),(676,1841990940500246534),(677,1819518574713471015),(678,8043753311868269699187),(679,8634049122225565851783),(684,1747451636638908488),(685,1837523629186318408),(686,1769969634775760968),(687,1121523865262686420),(689,9150666051479267508390),(690,1751918947952836614),(695,1769933346462318598),(697,264949393729525270725957795871),(698,9187460451637516640371),(700,12322906976431257542726),(707,13208413748962376736809),(708,1012735900393213761052850970642),(711,9187564043226314367183),(712,891425031574052344718489354278),(715,1712216),(716,1288061931101593622),(717,136904701575337),(718,1121528813870227632),(719,936862529195171882),(720,1080992019110232232),(721,50033618018335),(722,15089702383366206349318),(724,17531121683048928624328710),(730,222657816272968),(731,224307083714632),(732,247605841542282424690913067039),(733,136904701190259),(734,8634112156672665083962),(735,1823983689890258962),(736,981886975428763675),(741,14351814606019314769930),(743,1630431714076123171),(744,190229135450138),(745,247605841542286926641138581510),(746,193522167308361),(747,14351832620417824284678),(748,75264524660114467851730974),(749,75264524655623515695136942),(750,7707602885330583078687521311957064),(751,222853085496281290389990891538),(753,1837523629521862681),(754,8634112154473641828406),(758,193521630535697),(759,1837523629521952844),(760,134704403030131),(761,1035930730847658123),(766,517973337956999210),(767,23575750736072334194589702),(775,9150670557827942449320),(776,1711431637256331309),(777,8120885328),(778,91277847448039477437923375),(780,15089648340170677829642),(781,15089828484155772690442),(785,247614002861602096447494873094),(786,1080930438875078768),(788,413),(791,5906227217),(792,8892168410369366548511),(795,851280397144834163),(801,856725237389638849465598566430),(803,72846340956976084891861126),(809,1121523865061097589),(810,1117005965138223182),(811,9187564043225643245683),(812,136903694655602),(816,134704335847539),(817,136904768397426),(820,856725237389638826925274415130),(825,432),(830,14315123789751604543522),(833,15089887040847405711394),(834,3449143),(835,1053962173465280650),(836,3514655),(837,3547451),(838,12765561280206010277919),(839,86446239720610822038478870),(841,1121523862913581171),(850,1666466566462398514),(852,3383583),(855,1121530462063755417),(857,1666451723256750181),(860,986407080079573106),(861,409875946682949654),(864,3350823),(865,3186987),(869,70730646877534465519370282),(870,3547439),(872,14462468055461750177808),(873,75264524655623515695079595),(874,3186995),(877,3394610782212584628246),(882,3547447),(887,517946946456313882),(888,3416379),(889,104576326557677776622018591),(890,1117012560395837527),(892,111230362982076266950041708),(893,8892384612296391229579),(895,3187015),(896,8486322025807343886470),(897,3219787),(900,80273610948638),(909,3514703),(913,753752),(915,3514711),(918,128653397409808),(920,3514715),(921,1080944184179867760),(924,1859771),(925,1000289707918863523600560095266),(927,129205099249722),(933,108203325476538538166706251),(934,3449191),(940,1035941169831927838),(941,3416427),(943,3481963),(944,14020070494803673833564),(945,1053922586415644778),(947,1085497817961980074),(948,873794544776331398),(950,12685009069),(953,3416435),(954,3449203),(957,9187577558973267247304),(963,131957099700254),(965,1288077325875011610),(967,753744),(968,3394610777814538117142),(973,1080983771161509969),(975,396364600662482975),(976,420),(977,424),(981,11879653422),(984,1657386792460812368),(985,2066283055127776673814),(1004,131955220422686),(1007,86447346507247450219020379),(1021,2454453842597238586166346861051922),(1026,109416642166234889975349290),(1039,7158178969948368552070),(1055,13577884630817484636190),(1057,819735405792378934),(1061,1121528813870399654),(1064,8486186851289478258711),(1069,50583642456090),(1071,481935743771099215),(1081,1040449725315375251),(1084,193521630511121),(1085,7018293144695921571928420030791706),(1087,1121523315976560841),(1090,416),(1091,428),(1125,32438948806682),(1126,2080587798),(1135,10551947485560401289245),(1137,1504253408134668358),(1147,655389),(1149,1558295503815794717),(1150,48384350666774),(1152,463919145969901590),(1183,720976),(1185,13893189713),(1188,62129588469840),(1189,1117019161626460249),(1190,1117024659184681049),(1192,3449209),(1193,517972787932479526),(1196,1288059732078313497),(1197,193524315070494),(1198,8486484160886587252763),(1199,1657386792527921231),(1200,7785513052),(1202,66528171753532),(1205,62129588420650),(1206,481918149437308975),(1208,6107562013),(1211,3481959),(1212,26391433527334),(1214,401447),(1215,6107537434),(1217,32989308600346),(1218,66528171884636),(1223,12987624852554333225052),(1225,3547423),(1227,11142297321521979711530),(1229,23623041053),(1230,30790016974870),(1231,13960339527),(1232,12987624840459705319568),(1233,66527433523256),(1234,720925),(1235,1612398074918617126),(1238,1711434386102509621),(1239,7584022607),(1240,13577348635934796931113),(1244,132503701938349),(1245,136905372786883),(1248,136904768675993),(1251,193521630543951),(1253,3514721),(1257,136903694917813),(1265,1117010367546597430),(1267,3416445),(1268,1085496168627699919),(1270,14430003350),(1271,132503769120943),(1274,11677589535),(1276,1035930179346415677),(1277,118211460325577),(1278,108203104070562660382826534),(1283,13208413754460270542886),(1285,13826023471),(1286,1053905541636317214),(1290,63779392602162),(1291,102816149790859),(1296,1035930179346415643),(1298,8523382168583667310797),(1302,11437499272096421175334),(1304,1116994424628682904),(1306,132502963200105),(1308,8486484158686758821927),(1314,517946396431958042),(1318,1693419988129865753),(1319,136347294523422),(1320,193520154042445),(1322,128107534688406),(1328,1085469777127088284),(1331,118211393167510),(1332,13208332681418425950255),(1333,1040455772025577647),(1334,208914994790429),(1335,8634058125025498710151),(1338,517964540790104090),(1339,12765664862997775466522),(1340,132502963167313),(1341,9150638968851158327395),(1342,1414162722278776874),(1346,11437499272096353927190),(1349,107212048482320),(1351,47832447049754),(1353,1040450275608019079),(1355,1711429987989159996),(1357,23623065688),(1363,118761685573767),(1365,136901815607472),(1366,13651113095330943262770),(1367,62129588265008),(1374,193521630543889),(1381,819734300642893855),(1382,819750799357165599),(1392,6107578442),(1394,1630365194696540234),(1396,1288079525166702614),(1397,9664323631),(1398,13825605679),(1400,190221619118106),(1403,262466865186225991416331452422),(1405,414381199403401242),(1406,745560),(1407,1657386792527913033),(1423,113813010128967),(1428,1630361895557636173),(1430,136904768684201),(1437,1040455772629491847),(1439,13892198475),(1448,7302553858654636807934968194465862),(1455,1711427238203187229),(1459,262473514573395310948597170186),(1460,1612416766616059942),(1465,13893156939),(1480,108208048433055081739894822),(1487,13208918209852317950050),(1490,13356379571894910541922),(1491,1711431637659377756),(1492,113261911916591),(1496,1121523315976626377),(1498,132506722107537),(1504,132502963200081),(1517,8560329705972183711912),(1519,1121523315238314134),(1524,819734302320672799),(1528,1425454),(1531,136904768684185),(1533,1657386792460812367),(1535,927841588460568607),(1536,132502896590993),(1537,1035927981598785670),(1538,32039412254177977467813894),(1539,109413152407687),(1540,1053944579131490442),(1541,132502896558225),(1544,927843788289327131),(1545,1049465169229701254),(1558,837768498281513018),(1561,56826413423925238221193362),(1564,1085496168627437740),(1567,131955220422673),(1574,14631010397),(1579,56826413423925238221193367),(1581,127005338452103),(1584,7969961829223346929810),(1585,127005405601927),(1587,1121528814071316649),(1589,13208386729564038815782),(1591,1085466478122246174),(1599,14630494238),(1600,1121523315976298665),(1612,136353804386393),(1615,136349643120670),(1623,132503232192542),(1626,15637799081),(1629,1080977172481056822),(1639,8633913992795529773191),(1640,11812593703),(1645,579425459663930110100766802054),(1678,102816686661805),(1685,1116992770998689846),(1704,1080943078694838302),(1711,127005338452137),(1716,11437499272096421175318),(1718,1053941280395296874),(1724,13825712175),(1727,85768014356507),(1732,1035926881885814886),(1733,128652524994607),(1735,119856431841327),(1736,136349106503727),(1737,132506722099345),(1738,11437373169657520111647),(1746,11585348008035310067762),(1747,13208805619304965660710),(1752,9150666051479267565734),(1753,123617129618052973334986786),(1774,96768768688167),(1776,132505043869801),(1780,11437526291494759424041),(1782,11437229051169768464411),(1791,262473514573408822846990909467),(1792,9187527987483609186358),(1796,208914994651196),(1799,131951059927087),(1802,131955220938833),(1815,131955220676655),(1819,119856431865872),(1820,8855419025868774957083),(1823,113262180384815),(1831,1121528813870317752),(1832,8043744286519219970071),(1843,1080992567254687822),(1846,1080962878159519856),(1847,594245071879327059109264850984),(1849,128657491050589),(1854,108203104088588605979025455),(1855,128656685744175),(1858,931005871798895159290219675704),(1863,1080963428250927248),(1869,981883686357368922),(1873,9150566947541339070491),(1883,8892393606851329228952),(1889,114856808354500720858873916),(1895,1035941170838364191),(1899,86446239810705904330072086),(1901,8117396149881932038292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577395 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1692070c5490bdd 0x23342ad80f780f6 0x12c1a488ef07a2 0x157c076876314aa) (w 0x24644308c61089e 0x32c32f88b711ae 0x6563f7889f106a 0x19cc37281390549)) (q (w 0x32c0ca800b0273 0x95c26284c1106a 0x1c44f81d7116e 0x131c49a865f0a9e) (w 0x12bc04c84050fde 0x195c380806a832b 0x12ac4d789310472 0x23bc0ca8c610d72))) (q (q (w 0x1c00180ed0096 0x75a035c0990016 0x24a42c981ab0192 0x6544d789011262) (w 0x23fa064c8ff11de 0x20d4065806b026a 0x2643f78007113e 0x1ae02588ef032a)) (q (w 0x227c0d5c08f03ad 0x24d40ca80990fde 0x1ae03581ed800e 0x8e417a87010df5) (w 0x75c27889af1262 0x65400388d7073a 0x1ac02588ef0006 0x12c064400383da)))) (q (q (q (w 0xc47f80cf03da 0x1c44f80990fde 0x22dc12b81388007 0x8e4369821880d7) (w 0xc32f806a8193 0x2643f788ff019e 0x1ae0eb8007113e 0x108c067c72d1025)) (q (w 0x654498893f134a 0x19242a780ee83db 0x92c10c802b0bea 0x13c432f80070b1e) (w 0x33a125c1d70472 0x92c477862f134a 0xc0ca88d703da 0x29e44d1400380d6))) (q (q (w 0x6540d5406b927e 0x2643f78003126a 0x1e7a001c007113e 0x23fc2028835052a) (w 0x1ae15f806a819f 0x3aa0cac0030429 0x3ae49a890d0472 0x1e3c24480c71069)) (q (w 0x218447784130a0a 0x24c4262890d1232 0x2643f784c701d6 0x65a063c003032a) (w 0x1c5538c13165a 0x8dc2f687c8832f 0x18a439a81970436 0x3ac49880c703f6))))) (q (q (q (q (w 0x12bc20284c7126a 0x243404c87ef032a 0x9b414c40038006 0x3ae46b8482818f) (w 0x129415b835505f5 0xbe062802f0546 0x10e442d8dff15c1 0x1304262802f0952)) (q (w 0x39cc57e8133095e 0x19cc3d086e50e9a 0x2643f78919121a 0x3ac494817907ea) (w 0x1c44f800317e2 0x11641ba8762832b 0x65e02584a90956 0x1e84372874d005d))) (q (q (w 0x24fa0cbc1970ce6 0x12bc1ce83bd1286 0x24a40bc88d7032e 0x227c0018bf101d6) (w 0x21840678195000e 0x1fbc003889f1232 0xc5f88e7f0132 0x6408c8516819f)) (q (w 0x246443088350196 0x131c003889f057e 0x2643f780cf126a 0x293433385368033) (w 0x1aa419a89510e6a 0x1ecc09f81730d5a 0x32c26382bf09ea 0x33c137893481d7)))) (q (q (q (w 0x2643f78007113e 0x3e4314869a82e7 0x1e42eb8695016a 0xafc0018bf110c2) (w 0x32c0678935098e 0x2643f78007113e 0x5cc316862b0222 0x24d40018bf101d6)) (q (w 0x227c41a8919019e 0xe04c87ef000e 0x2434001865f116d 0x131c4d240038032) (w 0x1fbc00180cf126a 0x86c5f840038132 0x26608988cc8033 0x2d600f802112a5))) (q (q (w 0x11602180450591 0x83a075c0d90549 0x162207cc1a1033a 0x2fc20b9c0d30926) (w 0xf6419b41958396 0x1c9c1c18021007a 0x221c47e88cd0e46 0xcbc42a8907127e)) (q (w 0x68601085fe832f 0xe0c18a86ff0911 0x1c8c49f87270a4e 0x14fc35f41ab910e) (w 0x301453b41cb8302 0x7b6443873112fe 0x60435e80770add 0x95c6b482a5057a)))))) (q (q (q (q (q (w 0x2a12107c6730dca 0x186c2f7421581b2 0x6ae0d584a312fe 0x217448581ff0945) (w 0xf7c1f141ff9066 0x94e20f893e8497 0x5c42fe8a3503cd 0xd5c44b41e7836e)) (q (w 0xd440d5426f913e 0xa9c44387310742 0x6ae22088850ee6 0xa9c0d580d90945) (w 0x110444287730d66 0x1e2c43d41ab80e6 0x22340d387fe84ff 0x36472888991082))) (q (q (w 0xa5616a8231119a 0x1ffc44f82691141 0x1d1a134c893111a 0xbd62a382998a92) (w 0x225a17dc21917e1 0x210444687ff034e 0xfe427641a79132 0x175412f430d8f1e)) (q (w 0x294445888bd111a 0xc3212fc8871396 0x1fec42f430d8a02 0x22f445b80df02ee) (w 0x29442808a9b1162 0x8c20bbc1190226 0x16fc36c41f183e2 0x97613c809304ba)))) (q (q (q (w 0xc3e1d1839b00a6 0x46444387310619 0x12bc0fd80e6861b 0x31406c83628627) (w 0x103c2878538862b 0x72429f86c6865f 0xcde5358bf0866b 0xd062a9855512bd)) (q (w 0x17542ad84bf0469 0x67c0114235865e 0x1b046d98641145a 0x18843088573046a) (w 0x3dc466419f84ae 0x354068854881ef 0x37745f8434581ee 0xf546024351843e))) (q (q (w 0x7453a86f301a6 0x6f42e685ae86c7 0xe3610e8bf08707 0x14e429b83890bb9) (w 0x104c0b189c68753 0x11844fd83488767 0xb5c3f684cd076b 0x27b444e87c70196)) (q (w 0x12bc1e343d1818a 0x22aa1eac50115fa 0x1ec41dd42b38566 0x1c0c2ae8385071e) (w 0xf6e08c83d48777 0xd8404a80770ac9 0xb9c3c783af09de 0x22ac15988b7127e))))) (q (q (q (q (w 0xb9e4588845116a 0x2b821b0c3d50461 0x10062468afd0896 0xd7406c85ef0931) (w 0x152438f84010462 0x294403b807b0002 0xebc39a8727012a 0x223445b8629110e)) (q (w 0x22c442288b51156 0x113c26582ae86bb 0xb2e165864a855f 0x4c4f6837d084d) (w 0x25ac430437d8012 0x72a1d7c14f02a6 0x1e6a0e5c19d029a 0x1f02200c53b1536))) (q (q (w 0x10165748205028a 0xe4c15980f51171 0x19642cd8c2d047a 0x1aec0a2880081eb) (w 0x1edc06780f5095e 0x22bc28088ab00e2 0x3d43db440f85a6 0x33c3ee807109a6)) (q (w 0x140420782d30196 0x101207ac8af1156 0x221c34481990106 0x1c40a382c48333) (w 0x12a421c818b014a 0x3144438731000e 0x134c57e80a48317 0x140434642c5895e)))) (q (q (q (w 0x12a40c5843911ce 0x31416980cf058a 0x3d444387310332 0x294407040f5800e) (w 0x22bc09a807b0132 0xf439a88b1108a 0x233431481990306 0x38607a823101b2)) (q (w 0x18a407b87350469 0x239c029890710aa 0x3d607080531226 0x18a4466873502ed) (w 0x3d445788ab05a6 0x1dc1a240f581c2 0x244c42a8907046a 0x3de3148735061a))) (q (q (w 0x3dc473818307a9 0x97c455417781c2 0x3d40bb8845115e 0x239a07ac0e1000e) (w 0x5de02986f5026a 0x5dc07381351155 0x38407a823101b2 0x3d60a387da81c3)) (q (w 0x225c449830d1119 0x38600380e102ef 0x193c17183db0149 0x12a421c86090c3e) (w 0x1e843ba8007058a 0x364118818b818a 0x66607082570332 0x1edc28281470fb9))))))) (q (q (q (q (q (q (w 0x22c404c80710a92 0xbfa162c077108a 0x12a454980330142 0x12bc5ef82e30b36) (w 0x32c20882310fba 0x1ec16280c501b2 0x22c442288af1156 0x83a050c0e10332)) (q (w 0x60c0888855003e 0x14c76b82a51d46 0x1a144438689119a 0x239a0ccc2570f42) (w 0x36411883db01ee 0x28407085610332 0x159424481de81c3 0x1ec03b825f0132))) (q (q (w 0x22bc45585d514a2 0x3844588845117a 0x1c31487350142 0x38600381768143) (w 0x10542c98bb50f69 0x1c449840d1976 0x28605080e081ef 0x72406187c3033d)) (q (w 0x14cc10c86c5046e 0x53c0db81e5007e 0x3540688a450dde 0x18a43c6877f0e6a) (w 0x30e5f887a10d0a 0x5de3fc81430fa9 0x1c42b0813d0185 0x29c11a40c380fa)))) (q (q (q (w 0x18a439a88451162 0x30c45e80d501a2 0x12ac2278346814f 0x83c05140c38952) (w 0xa940b8814d0436 0x1c403d811117e2 0x1e84466807d0d0a 0x8d2051c56104ae)) (q (w 0x5c415282590a92 0x2fc43db82370436 0x1a1403b807100f6 0x18a43d0807d0e6a) (w 0x28c45e88451162 0x51c70a40a3814e 0x95c0a18136814f 0x4de339868b1156))) (q (q (w 0x181c2a181bf0531 0x23a432a85730b72 0x1e843ba8257109a 0x32c09b87e28333) (w 0x6640c041378146 0xaf400f856f0d7a 0x2674152803d0222 0x1e843428137119a)) (q (w 0x23d4455884d04ae 0x2840eb85610146 0x1abc35284a88147 0x1ea209bc2e309a6) (w 0x1f420c0c1450286 0xe63f487d50072 0x1abc25481270065 0x60401c82e309a6))))) (q (q (q (q (w 0x196c2dd84f106f2 0x1c412b89f517be 0x51c3db40338462 0x1c401987dd0073) (w 0x28406280d90196 0x72c15240338146 0x49e12b8d690222 0x52c04883290bbd)) (q (w 0xa8c15282b704b2 0x1edc11b821b02e2 0x1dc5f88127108a 0xcc466807d00e2) (w 0x138c2b0800700f6 0x28c3d086850142 0x8c409b87e28067 0x95c06280d90196))) (q (q (w 0x35e409340919156 0xa9401e8c11003e 0x22ac12b8091119a 0x1e8434287750066) (w 0x2840eb80a30ac2 0x7cc0a287fe8067 0x224c03887b5000e 0x1c4468007114a)) (q (w 0x8dc5f440918066 0x1c2af85710436 0x30c255834f07d6 0x28e00388931122) (w 0x124c0b988e30ab5 0x24fc38d84b1096a 0x28c11888870f1e 0x226444980a1018a)))) (q (q (q (w 0x24407b80251082 0x1492061c033000e 0x4ea09bc10b0a26 0x274091845707ce) (w 0x11e41e182eb1086 0x2ec409b87ff06b6 0x224432d84f10a9e 0x942cd80f7111a)) (q (w 0x28405183eb000e 0xcc0038091004a 0x3d43da40918186 0x8c409a80710972) (w 0xcc44980c30122 0xce05081d7000e 0x165c2044091862a 0x7ec1b984af013b))) (q (q (w 0x8c425b81968143 0xcc4668ea30142 0x28401940a38122 0x3d6242809c8187) (w 0x196c09c82570626 0x28c01980070096 0x1bb416340f78122 0x25b407c85bf04fa)) (q (w 0x35a408881c110da 0x39c25b84b904ae 0x196c00180f50462 0x19cc46686850d9a) (w 0x30c01980070f42 0x3dc5f880910146 0x82c1ef85ee8123 0x393c09385a5121e)))))) (q (q (q (q (q (w 0x35a410a82b7003e 0x65c4578855095e 0x28411886b30356 0x1c18a88cd007a) (w 0x18a401983f50ac2 0x2443d087750d0a 0xe742cb8a248147 0x8c40fd837d095e)) (q (w 0x244019800701b2 0x132c23a40c38146 0x16602c856103f6 0x50c30f8a6d1001) (w 0xb8c25784370c9e 0x95c45c84370b8a 0x18a43c681390192 0x13c443f80590096))) (q (q (w 0x28c32d80f5019e 0x1c01980910186 0x159437382c681cf 0x25b40a6819d04fa) (w 0x95c6b48111042a 0x3dc01c843681ef 0x39c5f8807900de 0x8c406780f50972)) (q (w 0x196c278887f00b2 0x28c06188cd007a 0x24431d87a10d0a 0x225a02cc033000e) (w 0x1ed2048c0070356 0xe2c1f1814700d2 0x2dc245861f0c7e 0xdb41a4849508aa)))) (q (q (q (w 0x102442183bd06aa 0x2264448817f080e 0x12c00380251082 0x37c27d83d9081a) (w 0xfc404889e30c26 0x1cd41fa856101ae 0x221c39386290efe 0xcc01281fb0462)) (q (w 0x28e02c8007114a 0x27647e83550139 0x7ec11880a313c6 0x1c02c8033004a) (w 0x1ffc08581ce8147 0x15c41ca40b7911a 0x2dc0a38c090352 0x1c02585611c02))) (q (q (w 0x24472781430cb6 0x15841f882e317ee 0x28c01981fb07ea 0x2460038059004a) (w 0x50c3ed84b90139 0x1a2404885990ffe 0x940fd8231110e 0xcc0038059111a)) (q (w 0x22342d1889680b3 0x8c402c81d7000e 0x24601980c507ee 0x233404ec1d70741) (w 0x24600380590122 0x3d202cc05903ad 0x28e0198007096e 0x16402989130122))))) (q (q (q (q (w 0x14e048823101b2 0x22f404880a30461 0x14e01980a100a6 0x10da050c1430fcd) (w 0x12e405081190286 0x36446682d501ea 0x24401980070462 0xdf4063405980b2)) (q (w 0xcc029805906e6 0x146c5264033800e 0x244c3f38621057e 0x50c16a4053814a) (w 0xd0c19c838080b3 0x3242ed4091867e 0x1132050c00709e2 0xfbc45040a39376))) (q (q (w 0x15ca05bc5e5113e 0x37b40a68179122a 0x2dc061c25705ba 0x37b205bc7a10d0a) (w 0x1c05b40c79472 0x93a05bc0030066 0x8842e940c9922a 0x2dc0eb40e78446)) (q (w 0x210418740f597e2 0xc00383a1112e 0x2de07a8bf1016e 0xbe442a8907049d) (w 0x15442b340f78232 0x1d3406480e70aa6 0x7044bc81510f42 0x3e61ea890e8193)))) (q (q (q (w 0x35414e80750192 0x1e2c46683a30462 0x2dc443868901ee 0x3d45f880030066) (w 0x102c6038c02816f 0x2ffc0a282688193 0x2b940db83a70192 0x2dc00185e5042e)) (q (w 0x1d6c00388a1113a 0x3d60eb8033110a 0x140425783c70461 0x225c1d08afd0b46) (w 0x1fb207ac00701ea 0x48e51080f78286 0x11b422441358066 0x150409bc60b0c0e))) (q (q (w 0x32c2d28721026a 0x1e843ba80d901aa 0xebc12b81110232 0x17240de85fc826b) (w 0x49c2a086070a96 0x35a4152801f0a7e 0x1a1410383af026a 0x44408a87a10eea)) (q (w 0x1344000412784ae 0x187c23684490e3e 0xe0c305860709fa 0x24ac43282450a82) (w 0x1d343428257024e 0x22143ad87a10eea 0x44408a81190066 0x3d405b800303ae)))))))) (q (q (q (q (q (q (q (w 0xbb41e985b0824f 0x16dc1b8878f138e 0x18a43c687350e32 0x171448388850eb6) (w 0x3540368404826b 0x171457f81350b4a 0x49c4ae82f910aa 0x1d940018119022a)) (q (w 0x3d444386890c52 0x3dc4fc41278066 0x438f81370a82 0x95c522814f038a) (w 0x1dd427181d70dde 0xf5448540018f42 0x271c55e807e81ef 0x14cc2a486910b6e))) (q (q (w 0x10401f85b080ff 0xf5457f890700fe 0x18a43b287350b8a 0xebc09ac8850eb6) (w 0x35406882070006 0x407b80f9119a 0x8c406880d50196 0xc093878b119a)) (q (w 0x3d44438689016e 0x196c4ae40018066 0x205bc0010066 0x95c0c540f58cb6) (w 0x1fc2c085ea81ef 0x101400f897d0846 0x1cd410380f7054a 0x221c34486290eca)))) (q (q (q (w 0x3e612b87a10d0a 0x1c07c814300a5 0x44408a890710aa 0x3d416a82f9016e) (w 0x7c03f40538232 0x39440cb8215096a 0x215448380530462 0x46410380f505f2)) (q (w 0x18a439a8111022a 0x7e00387a10d0a 0x7c029c65b0741 0x281a00fc001000e) (w 0x1e843a6817d0042 0x400f82d2816f 0xfc0f28334803f 0x1bbc52280d1029e))) (q (q (w 0xd8444b40f9803a 0x169c10388cd01f2 0x3ec0f64127800e 0x210444b812701a6) (w 0x7407c889d1132 0x169c0198007119a 0x3d400f82070002 0x31a00fc00105a6)) (q (w 0x1a145f880070232 0x31e12b80330f42 0x2bc207ccde90cf9 0x24e448983df0772) (w 0x3ec6f482a081f7 0x28b438b827d01ee 0x6e410682090a66 0x35403a8231029e))))) (q (q (q (q (w 0x1e2c3778a4501a2 0x3d4063807d119a 0x2fc400085a704ae 0x221c39886890c52) (w 0x7c3d087750d0a 0xbbc0738996818f 0x241c09e82a500f2 0x4544ae82f91472)) (q (w 0x1e8434280070232 0x39e01986730d9a 0xbd207ac3d511cd 0x1f407a40fb82a6) (w 0x2ec0bc89a681eb 0x8c407d80f507a2 0x31406880d500ea 0x39c03788cd0f16))) (q (q (w 0x169c00380c703ae 0x221c3448bf10002 0xcc00f87a10e9a 0x12a4330877a818f) (w 0x94a073c34b13a6 0x2542a440f58986 0x229407a855b16ce 0x8c41da846701ce)) (q (w 0x196c44b897f06c6 0x31403c807505ae 0x1bc46688930f6a 0x221c398805300fa) (w 0xcc5f885a7004a 0x228442088991122 0x400f82d3000e 0x15040914001818e)))) (q (q (q (w 0x5dc2d28721026e 0xcc06c80d50196 0x44408c810b04ae 0x25666882a4803f) (w 0x1e843428775003e 0xc00fc2570472 0x6dc46540c78002 0x95c063821901f7)) (q (w 0xb22063c0010472 0x3bc0db803116e6 0x2ffc02582190436 0x1c2f282390742) (w 0x124c31140318066 0x24fc23383d7070e 0x17f4164895318d6 0x6dc0b8840d0806))) (q (q (w 0x2ffc10c821b0162 0xc44668071003a 0x17943da87a10e9a 0x31c44e88911132) (w 0x8e40018033000e 0x16405240318002 0x772052c00703ae 0xadc4f7876d0df6)) (q (w 0x86410d81710546 0xcc11c87a10d0a 0x40188119014a 0x2a9c324860e818f) (w 0xc1c6098cb513de 0x6dc01589830bea 0x36411882190436 0xcc11c8007119a)))))) (q (q (q (q (q (w 0x17e4015876681df 0x31c07741118bee 0x1c04e40c78002 0x133c0a18294813b) (w 0x1c0eb889707aa 0xc4063809d119a 0x31e21680b08063 0x95c00f80fb1801)) (q (w 0x3ee51a85fc803f 0x227460581e71801 0x8e40198007003e 0x333c0fa8818803f) (w 0x5140a3876d083a 0x5c415182b713de 0x1e843428c0b1802 0x46405281238472))) (q (q (w 0x69a052c0ef0216 0x2940a2800703ae 0xc0008031003e 0x1e8434280c2803f) (w 0x75c34740318066 0xc44438689027a 0x2da432340a597e2 0xfcc10f84cd06aa)) (q (w 0x8c44bc87a90176 0x1f1c3de80c50196 0x1bc466878b053a 0x70405283a300fa) (w 0x1e843a688870d12 0x2965f880310066 0xc403e81d70305 0x141c2e1859e8187)))) (q (q (q (w 0x9240e080c3085a 0x2ee1aa80ba8187 0xf5448588e70ad2 0x1b3c0f4822b0346) (w 0x1d42e5897903ae 0x54414e80c50462 0x1f41cd88cd0f16 0x29404180c30746)) (q (w 0x1e84344874d0062 0x70401985e1110e 0x3784566403197e2 0x2fc40038c6b1752) (w 0x1c6403e83b68107 0x210408c81150b4a 0x70444e85fd07ae 0x224a052c033000e))) (q (q (w 0x29403e810f0612 0x170c3a6808302f6 0x17942fe87a10592 0xc444e8bf10382) (w 0x272041c0070066 0x233204ec0830062 0x2741d1839b04ba 0x2fc401888410106)) (q (w 0x40038003003e 0x27bc1838da4803f 0x412b82390942 0x19cc34587a10d0a) (w 0x1e8434280948063 0x7c01882d28107 0x7c00380528063 0x11f42f840958062))))) (q (q (q (q (w 0x117c32784a913de 0x27600380250472 0x1a404984c701b9 0x10e41a68afb003a) (w 0x1404062848d0952 0x27445280251082 0xbda00ec007018a 0x279c02385dd0c02)) (q (w 0x1aac21f8b670de2 0x1b6c3c884210836 0x74280808d027e 0x3841fa80c70f6a) (w 0x169c2f0865b112e 0x7c07e80010472 0x1c04a80311132 0x154014821a803b))) (q (q (w 0x298419282910206 0x51c4f781430472 0x1c06284cf09be 0x4012801d119a) (w 0x1c018801f01fa 0x7600f82d3012a 0x2fc4152865b1471 0x4643d08685027a)) (q (w 0x196c07b402984ae 0x1f3c3e180f88063 0xadc13e832d0492 0x1bc2e5820d145a) (w 0x53c0df81b9060e 0x1e8452286ef0d0a 0x364118803104ae 0x74014800117e2)))) (q (q (q (w 0x23340038033003e 0x7400f80070052 0xa600f82d30066 0x10b444b85d1080d) (w 0x1bc44987b50cb6 0x221c398805300fa 0x400e802917e2 0x1b42000c01f000e)) (q (w 0x2fec1dd81e30b06 0x22dc45880a9042e 0x221c38d86290eca 0x2ca415988ab1172) (w 0xa3c4e3807108de 0x18a439a88ab05ce 0x16f445c88850eb6 0xcc00088b5116e))) (q (q (w 0x2af41c3850c803b 0x152408f808118d6 0x302412c81710bfe 0x22c4271804b0272) (w 0x1d343148735108a 0x16f402282070f42 0xfd445a88b7016a 0x2642f685fe803f)) (q (w 0x741fa801f115e 0x16f4022813d016a 0x22dc44688b5108a 0xcc00386290e6a) (w 0x7610380011172 0x32c0eb80590fb9 0x740008007111a 0xecc0eb88ae803f))))))) (q (q (q (q (q (q (w 0x211445888ab135e 0x221c38d86290e6a 0x2dc23840299172 0x140457f85ff0832) (w 0x17142f6813315fa 0x18a43c687650e6a 0xfd40eb88af0132 0x7400f803d0052)) (q (w 0x223445a88451162 0x22e445b8033000e 0xe200ec2070002 0xa6455801f80e2) (w 0x7446680cb0fba 0xc60008007111a 0x1cea022c0bb0101 0xdc13a85fd0a7e))) (q (q (w 0x8746048445036e 0x1140b881750436 0x22d442288b10062 0x35406288b9116e) (w 0x1e2c11888cd01a2 0x221c344801d111a 0xc601980070002 0x8c401881d70269)) (q (w 0x23343c580d501a2 0x22d44228207003a 0x221c34488b7111a 0x445c8033000e) (w 0x34419e8364803b 0x1482018c0d901aa 0xa9403c825904a2 0x1f7201bc7a10d0a)))) (q (q (q (w 0x36406582311382 0x160c45e8217006e 0x22c413281db0afa 0x5e43d0874d116e) (w 0xcc45a8007111a 0x22bc09e83d4806f 0x223406c823103ae 0x745f88037000e)) (q (w 0x7ba022c0011172 0x1e403a804b84ee 0x14e46682a50546 0x2fc40bc8037008a) (w 0x1a1444688b5003a 0x22e401980070f42 0xd54193401d8002 0xd242be83e50ad2))) (q (q (w 0x100c53385f90bee 0x75c1ae88ae806f 0x1f742668036808b 0x36406580450462) (w 0x1e843a688a9018a 0x22d4003888d02f2 0x400e86310066 0x223445a817900a6)) (q (w 0x1c00087a10d0a 0x334401b40538066 0x11411887dd099a 0x22a406280d90196) (w 0x1e843a6888d116a 0x8e401980070002 0xde00e805317e2 0x5c4036804b0545))))) (q (q (q (q (w 0xf4091821b0f6e 0x23340eb80830b82 0x14c5f88239006e 0x43d08685111a) (w 0x1eda01bc01d000e 0x38fc037857d1b26 0x116019800704ca 0x5c40db80fb18d5)) (q (w 0x2fc411c821b0432 0x22dc45a8037008a 0xcc00087a10e9a 0xde169801d803a) (w 0x25fc45e80f50ab1 0xed4457846701ce 0xb5c2e5865b06a6 0x1edc09e80751c7e))) (q (q (w 0x211445888a900de 0xcc45c8037003a 0x1f7406c8231018a 0x4003888d0196) (w 0x3d40188a06808b 0x192025c7a10e9a 0x134c073865b0a9a 0x12c034803880a7)) (q (w 0x21141fa8053117a 0x31445c8037116a 0x32c3ee80d90462 0x1c000801d111a) (w 0x32c3ee80290066 0xa60008007111a 0x12e10d82370f6d 0x14c45e86211d09)))) (q (q (q (w 0xcc314877f006e 0x1f7406c8231018a 0xa414d801d0196 0x14e0038001111a) (w 0x14c45580710095 0x1145f8802902e2 0x50c3ee40298002 0x15241ef88790bc6)) (q (w 0x22c40be897d0bfe 0x223401988b5108a 0x81c39a8001000e 0x1cd42f68038808b) (w 0x18a400e865b115e 0x39a01cc0011172 0xb5c1da802f805e 0x17b457e87b7095e))) (q (q (w 0x139415f8231117a 0x11415180390fba 0x22e401b888d116a 0x1d3434286290e6a) (w 0x8141fa803d0f42 0x22bc04c88870d12 0x2334454801d0cb6 0xa401980070002)) (q (w 0xed41ce802e8073 0x139415f8231117a 0xa8c16b81470fba 0xe45f88179056a) (w 0x22d4454865b115e 0x1a1401b801d111a 0x401487a10e9a 0x1cfa017c033000e)))))) (q (q (q (q (q (w 0xbc455828f0766 0x21144588029119a 0x18a439a88b9003a 0xa600088870e36) (w 0x10343c7865b0335 0xa411c81430162 0x223406587dd003a 0x2bda017c001000e)) (q (w 0x22bc4bf8af100ea 0xbc5f8865b027a 0x742d3884507ea 0x34406a88870e62) (w 0xbe0038001111a 0x2234065801f0fb9 0x401788ab000e 0x2c408d88ae803f))) (q (q (w 0x400e82390cb6 0x812017c029000e 0x1c43db81450cb6 0x1a2400e802f1156) (w 0x76000801f110e 0x364c216857d1b4d 0x5e471f806f0f6e 0x1e843a6801d17e2)) (q (w 0x44468033116a 0x2fc2000c029000e 0x2cfc099401d93de 0x7642a080e8803f) (w 0x37c0f840299066 0xbe44389cb0e46 0x20da019c0850c29 0xde41687ad0bda)))) (q (q (q (w 0xe6118840d09b5 0xaaa022c22501c9 0x116428e404b8fb2 0x23d43108aac80a7) (w 0x2d41f1405591da 0x10e41658231096a 0x2ca4303860b0c3e 0x271c50684af05e2)) (q (w 0x20cc41b8257135e 0x20bc40d88231052 0x1e843ba88871396 0x25b202cc8850eb6) (w 0x1e843ba82570052 0x572014c8850eb6 0x18f42da89ad0c22 0x17544e385c50b16))) (q (q (w 0x20dc41d883f135e 0x20bc40d88231052 0x1e343b288871396 0x29f41d840658c52) (w 0x11bc1c782230442 0x14d4557868b0a1e 0x20bc33989af0f1e 0x1a641b81c11036)) (q (w 0x2d9a036c133112d 0x25fc20f8047087e 0x25c447d83a5148a 0x1cc441787f71afe) (w 0x51401b4047910e 0xfd444389cb008e 0x20b441b88230b4e 0x252a023c65b0002))))) (q (q (q (q (w 0x2d7a040c4af03f6 0xae406640838a26 0x16dc5f886830616 0x87c6a881a3044e) (w 0x55455e8879071e 0x1fdc0a287ad04d6 0x1e1c4ad87d30106 0x1b9434587650f1a)) (q (w 0x221c33986291396 0x20bc40d8823106e 0x20a023c0470002 0x196c02540858b8a) (w 0x8a046c0470002 0x19442b086c1056e 0x68c02c87d30bc6 0x2abc4ad850f0afa))) (q (q (w 0xc41f806500d2 0x272c3728765011a 0x19cc314878f095e 0x1f6412b89af110e) (w 0x20bc4118829106e 0xb4c011c0470002 0x5140eb8036808f 0x208c41b80850fee)) (q (w 0x18a44e5878d0002 0x11c0018023110e 0x2f45e080828047 0x1e3412481450fee) (w 0x327c04740378c52 0x1762023c7d31076 0x187c327832b05b6 0x31fc15583a9081a)))) (q (q (q (w 0x178425784c10cb6 0x221c4e5882f0b4e 0x16600086290f1a 0x11c02c8001030d) (w 0x16600080230fa6 0x10540d683c51051 0x1fdc05e8311081a 0xdc3d680590286)) (q (w 0xb4c00080231046 0x6dc0b685fc806f 0x2fc430382390432 0x20cc0148a0d04ae) (w 0x1e843ba86730d16 0x2fc427981108053 0x75c155840d0066 0xa433986cd0f5a))) (q (q (w 0x20cc01180031046 0x20a019c001006e 0x51428387f70b86 0x18a43c680330492) (w 0xce01180011046 0x50c3d684150179 0x75c1554059828e 0x75c32140658002)) (q (w 0x1eb40a287f70a26 0x1cc40148065082a 0x44118829110e 0xdc01980030046) (w 0xce2988bf08053 0x51c3e98c9f00d5 0x20464c40658492 0x50c02381d680d3))))))))) (q (q (q (q (q (q (q (q (w 0xbc63f85130fee 0xbe00080291076 0x103410984db0fa5 0x8c465783990b3a) (w 0x2842c980a30cc6 0xa444389cb005e 0x8c0008827006e 0x327c31787ac805f)) (q (w 0x52023c83b00ca 0x95c2ed884b02ae 0xe200ac00709e2 0x198c65783990726) (w 0x1f4c0238593002a 0x19cc02c89cb0dca 0x208c0178829110e 0x8c01b80290002))) (q (q (w 0x8e25e81f6802b 0x2fc2014c23717e1 0x63c5f8402f83aa 0xe60e98bf0806f) (w 0x2fc2023c18d17e1 0x8445f84059830a 0x1ae1168bf080cb 0x2fc2040ca1717e1)) (q (w 0x81c5ed40838eda 0x2366018bf0810b 0x2fc2047c76917e1 0x32d45f840939a3a) (w 0x2762288bf0812b 0x2fc2050c3dd17e1 0x81c74740a3845e 0x2a610385da814b)))) (q (q (q (w 0x2fc2058cc8117e1 0x318c5f840b786f2 0x30e22f8bf08177 0x2fc2066c52b17e1) (w 0x3fc5f840dd98b6 0x386103843a81bf 0x2fc2073c46517e1 0xec5f840e98be6)) (q (w 0xb60168bf08077 0x2fc2077cdb117e1 0x1245f840f5903e 0x3de59d8bf08093) (w 0x2fc207cc9b917e1 0x6bc5f840fb88c6 0x3fe6af8bf081fb 0x2fc2063c0c717e1))) (q (q (w 0x5441040c98192 0x7f2000c001000e 0x5c41c640158a12 0x155c2a886068207) (w 0x28542be86528217 0x12a41aa84390ad2 0x1b9415280c50956 0x43e3d0874d0ce6)) (q (w 0xd22063c23b018d 0x4461ce8487055e 0xefa08ac5151255 0xc8c203835516d2) (w 0x336c34341198806 0x47e2e68e6e8237 0x201a07ec2cd01f9 0xba40004123934a))))) (q (q (q (q (w 0x4d632e8000824f 0x76a09bc65f0001 0x85c49741038206 0x20143a582c88273) (w 0x1e8c3af89770a82 0x53619488ec8297 0xfe4164414b8296 0x52c478811511ee)) (q (w 0x4e609c89388297 0x15fc0ed835103f1 0x1e8c4bb86290eca 0x12fc08f414d829a) (w 0x161c1288a6d023f 0x189419785d51336 0x23c44958115048a 0x1e3439a814d1142))) (q (q (w 0x1dd43d189770c52 0x99c000414d8f42 0x55618b800082a7 0x20abc31d0001) (w 0xc04000402f805e 0x4ae095800082db 0x2094c1290001 0xc0c0004125824a)) (q (w 0x5de18d800082e7 0x2090c1210001 0x49c12d417b860a 0x60609381c682ff) (w 0x20c1c2730001 0x654000418585fa 0xe601c8000830f 0x20c5c3190001)))) (q (q (q (w 0x204000418d863e 0x63e1b480008103 0x20cac1270b51 0x30cc000419998ae) (w 0x24e04980008337 0x20cec1270755 0x28c000409d813a 0x476093811c8147)) (q (w 0x2071c0e30001 0x3a400040e781ce 0x67e09383c881d3 0x201dc03b0001) (w 0x3d4000402d805a 0x3e607c800081eb 0x207dc12701f5 0x49c0a040018e72))) (q (q (w 0x3261d380c8824f 0x181204ac0951871 0x14f20a0c5e51a56 0x29ec49741a389e6) (w 0x6a65378018834f 0x1d82034c21700d1 0xb7c22d41ab9c6e 0x1a44a641ad85b2)) (q (w 0xadc16181ad00d3 0x242a0d6c1b70272 0x39621981ab01ca 0x5d426b841b023d) (w 0x17f44a98afd0266 0x228431287cb022a 0xd54072892b121e 0x1eac22d868704ea)))))) (q (q (q (q (q (w 0x6b4196821f0052 0x1dfc3b280030272 0x1e8c4bb86290f1a 0x4d40db8039030e) (w 0x242c2e2816881cb 0x5d610b889c823f 0x39609b818501c9 0x6b60a181451341)) (q (w 0x1cd40a581af8582 0xc09c81350c52 0x4dc0db80e5026a 0x40e081811e81cb) (w 0x3824126830702f5 0x40c4878625048a 0x1e3401d81350006 0x1dd43d189770c52))) (q (q (w 0xee09b80e50f42 0x1b2072c34111d1 0xec0c1406d9976 0x47e52781668077) (w 0x188a0a5c1730075 0x15ac57e80d508d2 0x1e2c26b8605053a 0x91408a88cd12fe)) (q (w 0x20dc48788a10c4a 0xc081891d1256 0x19cc4c983f5020a 0x25dc314877f005a) (w 0x4d43d087750f46 0x60c09b803b0296 0x243c1e088f08077 0x5340d740d59256)))) (q (q (q (w 0x271a081c6290e6a 0x40c49c88f507c2 0x52c31487350006 0x60c09b803b026a) (w 0x1cc453b8e508077 0x40e0398887119a 0x110442a824b121d 0x6a41aa821f0312)) (q (w 0x12d408d8687002e 0x18a406c8197007a 0x5e3d087750d66 0x15244bf85ef10f1) (w 0x35c42088a10bfe 0x1e2c0208e5101a6 0x264c0398103027e 0x1acc31487350ce6))) (q (q (w 0x58a069c7a10eea 0x104c4d789c70b9e 0x221c38d86290e6a 0x1d9407287a30ebe) (w 0x1ec09340d78c52 0x6dc06441039262 0x24342a0821715ca 0x1e8c3af890f1216)) (q (w 0x27f415240c9826a 0x1fc1d3817d15c2 0x107c4308919080e 0x6dc0998217081a) (w 0x1a1c1aa8375011a 0x19cc37280e9027a 0x1e8c4bb86290e6a 0x32408b8113026a))))) (q (q (q (q (w 0x2584257839080ff 0x24a42e28afd0a02 0x179400f8ae4811b 0x1d7c046807f113e) (w 0x15d406481350f46 0x1fe3a88b50803f 0x1fa046c5cb0062 0x2d4343856506aa)) (q (w 0x24c40998afd0712 0x219448e892b022a 0x18ec0898117003e 0x4d43d1897701d2) (w 0x7e06483d50192 0x5fc1d686d50ab1 0x181425a84b104f6 0x179457e82d115ca))) (q (q (w 0x5c08988a1113e 0x1acc06981ff0882 0xfd4064801f00e6 0x1dd43d1875f01d2) (w 0x2e9200bc1350f42 0x20d43c38a0d081a 0x1e8c3af88330556 0xec09b8017026a)) (q (w 0x1b0c0c040178306 0x142c57f81e30ab2 0x1dc10b85c5155e 0x242c486832f138e) (w 0x1cd44738907121e 0x1b2a00fc6290eca 0x354498403b9cce 0x9a03fc03b0826)))) (q (q (q (w 0xa04313819d0b06 0x3b0c4b0854103ca 0x10644768e6711de 0x1d9409a80e501ae) (w 0x1e8c4bb86290f1a 0x9e08b85010266 0x9c08a810311e1 0x12341ea8113022e)) (q (w 0x9e3d1875f026a 0x13a424d83f90341 0x110406c8113022e 0x53c013807304fe) (w 0x140461f838900fe 0x1d7c200801f0266 0x264c39a87270e62 0x18a444387a300da))) (q (q (w 0x60c02581350ce6 0x68a00bc137002e 0x5c07c84f3012a 0x27400e401f826a) (w 0x762798c670186 0x5c07c8135003e 0x7607c801c802f 0x58200bc007002d)) (q (w 0x27a200fc1250242 0x1b62a08027973e 0x1404251813d14e9 0x2562818a7480ff) (w 0x27641982171069 0x30e48582171219 0x32603984cf04a9 0xcb2061c0c3121d))))))) (q (q (q (q (q (q (w 0x34e31b82710506 0x20a441687870181 0x5d445040c1906a 0x27441b40d5913e) (w 0x35e10b87c6813b 0x204a072ca8f00e5 0x2592074ce39174e 0x1eac00c40f98a12)) (q (w 0x61c0aa845b00b2 0x32416c832c8033 0xd5402c806500ae 0x17c0c3804f01de) (w 0x4d4393801909e2 0x11040b24019910e 0x1cc16786f513c6 0x62027c8870e4e))) (q (q (w 0x660c18017026e 0x31344c780a70a71 0x221c4e58137035a 0x62c02b40198032) (w 0x55c02b405982aa 0x1642b140a7831a 0x640bd800101be 0xdac4874059802e)) (q (w 0x12dc309872315fa 0x4dc06980290193 0x17c039802d00b2 0x6400b813509e2) (w 0x4405180c881df 0x17c03980ef02a6 0x3fc09a84f1005a 0x16400c8137002e)))) (q (q (q (w 0x14e40d68c4c8147 0x3be01480c99c2a 0x40e44389cb01a6 0x24c51881470191) (w 0x272c08181530022 0x16409b80a3110e 0x60c00c801701fe 0x18409784808033)) (q (w 0x100c1e78067017e 0x5c0638eb7084a 0x4dc01c8187005e 0x5140d940398056) (w 0xfb409d4059881a 0x1640a4843507d2 0x17dc05d80f50072 0x165414681370056))) (q (q (w 0x30e419680cd0142 0xe5c279845b01ce 0xbc0c38019002e 0xe613788928057) (w 0x225c3ff810d0325 0x166410889f1126 0x62030c0a70719 0x660c1802b0066)) (q (w 0x62015c0951059 0x2543ff403382e6 0x1cc46680d90092 0x210c07287088093) (w 0x19e27880dd00be 0x4ac03380dd0661 0x6408280170252 0x19a049c1350066))))) (q (q (q (q (w 0x19e0828121024a 0x225c2e285091309 0xac54788a1113e 0x17c03980670582) (w 0x640828017005a 0x24c09a84f10066 0x221c4e580ee8033 0x64049803305f6)) (q (w 0x13cc01982fa8033 0x6600381830032 0xb62578321059d 0x2c422d81851555) (w 0x13c400b8019030e 0x18d422e4033805e 0x19e0a98297015e 0x3c2016c02d00e5))) (q (q (w 0xb6c05c80670286 0x2432033c185026e 0x187c074810d0796 0x38e416784af0c9e) (w 0x18a402487270f1a 0x4dc6268073110e 0x2c422d80fb05b6 0x19c0c3802f09e2)) (q (w 0x2c422d80f502a6 0x1942bd8355030e 0x64241802f09e2 0x3852033c0170066) (w 0x23c448785790052 0x1c6c3b281f91262 0xbc10f88870c52 0x15f41aa8067026e)))) (q (q (q (w 0xcc03285770af6 0xce00b802f09e2 0x243448785c50bcd 0xe406c81890882) (w 0xd5431480c10eca 0x4dc039821f0afa 0x2dc05d85770af6 0x6dc00b803701ee)) (q (w 0xbe019802f09e2 0xae03980490055 0x3b2017c173005d 0x8fa019c37709ee) (w 0x39b46b68e9b002a 0x66c18380610106 0xbc00080df026a 0x193a00ac017026e))) (q (q (w 0x5ec059864d050a 0xe340aa82db0052 0x6400a81610102 0x6200ac02f002e) (w 0xbea014c0170906 0x37c008803780d6 0xbc00b813509e2 0xd540b74061802a)) (q (w 0x2bc07884d5005a 0xa4c327802900b6 0x54c0bd82910516 0xbc00c801500c2) (w 0x5dc0cd4015826e 0x4ec27d87228053 0xe742578063005b 0x16e0c680190952)))))) (q (q (q (q (q (w 0x47201cc0eb0071 0x19a4152804301b6 0xe440d88210182 0x221c33987310dca) (w 0x16c039837b02e2 0x66412680ad013e 0x22c008818d02f6 0x4d427880df0052)) (q (w 0x4dc01780170262 0x340474029802a 0x20c008400d8316 0x12bc29b400d801a) (w 0x5ec0cc80ad0952 0x37c0148c4d001a 0x272c017801709e2 0x4609b8135110e))) (q (q (w 0x13c406f800d02f5 0x360178017026a 0x30433480430329 0xa9401c808b01b6) (w 0x784006824d04e2 0x1cc1bd817100ae 0x19cc00887310dca 0x13c406f8059110e)) (q (w 0xbc00b8029026a 0xb2006c015026e 0x5ec0ac839d00ba 0x4600c864f095e) (w 0xdec0b880390095 0x19cc372801100e6 0x54c14382890506 0x5c0ab817b049a)))) (q (q (q (w 0x3409a8001026e 0x742008c015005e 0xa24141864f095e 0x34008815502f6) (w 0x360178019026e 0x340908125011d 0x5643980328023 0x5b401580490fed)) (q (w 0x13c409b8011002a 0x340828017026a 0x48409283308023 0x1fdc284839e802b) (w 0xdc0964029905a 0x4d427880df002a 0x3409b8011002e 0xf543cd4015805e))) (q (q (w 0x1cc0828c4d0f1e 0x1a2439880290f16 0x4d40828059110e 0x4409b8015003e) (w 0x5c01780dd001a 0x4d400e400d8306 0x38a006c019001a 0x64006804701fa)) (q (w 0x1f7c489400d802e 0x562848d8e8023 0x313400180690e45 0x6dc09b8147028a) (w 0x1bc0d58e0e802f 0x1e3404e80030272 0x4d400b81370c52 0xea00bc1b7001a))))) (q (q (q (q (w 0x4d404e801980fa 0x5e00b81b7001a 0x1dec086861f01d1 0x18a43c68575078e) (w 0x1cc46f84e0803b 0x313439184af003a 0x1a2406a8147028a 0x35a00ec0c3110e)) (q (w 0x746c58e0f00de 0x340db809d026e 0x27400c8135002e 0x5e00681b7026a) (w 0x243200cc15f0005 0x4200ec23305ca 0x7e0bb8137028e 0x7c00e80f9121d))) (q (q (w 0x1a2418381770582 0x1d8200fc137110e 0x51c0088003189a 0x5ec1268245028a) (w 0x1e344438689003e 0x4dc3d087750c52 0x383c00e8d908023 0xd6200ec30702ee)) (q (w 0x1cc25484af15fa 0x343148765006a 0x66412680ad039a 0x4dc008801d02f6) (w 0x460068135002e 0x660bb83070031 0x38e44ac81470fe1 0x5dc00c88371142)))) (q (q (q (w 0xb84121832c8033 0xa7c428899c803b 0x56a00fc7a10d0a 0x2e9c114862715fe) (w 0x18a43c687650b8a 0x1ffc45087a30ebe 0x7c44e8821112e 0x63c15b80cf189a)) (q (w 0x51400e80f3047a 0x5ec0a3824d0216 0x1e3444386890032 0x4d43d087750c52) (w 0x540fe4019826e 0x5dc18382ad1b16 0x6c434940159c1e 0x193200ec2e1065a))) (q (q (w 0x146415885a106be 0x11445040299db6 0x7c44b87b5113e 0x7e0a18029056e) (w 0x31342e28473174d 0x52470782e3019e 0x27c00e80f3003e 0x540bd819b049a)) (q (w 0x1d943c681370032 0x5c00881350c52 0x91c7674011801a 0xa7a00ac06f0f8e) (w 0x5aa00bc2510576 0x114c206842d026e 0x272c08c8429069e 0x663d18977110e)))))))) (q (q (q (q (q (w 0x25e40f5884d0675 0x9642c385210bfa 0x23bc02a88e90a82 0x1e403e806f0032) (w 0x1a143d18977002e 0x340bc87a10eea 0x23d46c987ce8033 0x159c2be807d00de)) (q (w 0x25dc0bc8019034e 0x10aa00cc00d0f46 0x23b43e38429085a 0x3400c807d00de) (w 0x1734020801a8033 0x6e2fe82c9016a 0x96400d80210a41 0x161c5348607002e))) (q (q (w 0x20ec41a8a0d02f2 0x206c4178833149e 0x1a143d189770032 0x5e00687a10eea) (w 0x152413c85b712c9 0x26c03c8075033e 0x2294695860709ae 0x227441081410bca)) (q (w 0x1dd400b88411132 0x1e8c3d0877f12ee 0x4400681350c52 0x1cc1ce810e8033) (w 0xa7c15282b701b2 0x343d0868502f2 0xd940d28d94803b 0x29a42b38591070e)))) (q (q (q (w 0xd545c8401f82f2 0xe7425484ab0cc2 0x5e406280d900e6 0x10b40b54021801a) (w 0xccc0394029881a 0x25dc2b481890afa 0xa4204402b8f46 0x1f241e6802a8053)) (q (w 0x1c4400f85410c06 0xadc2df85490eaa 0x74151815104b2 0x178408c834f0042) (w 0x1a143d189770c76 0x1f403c81790f42 0x76006806f00ea 0x144400dc5210035))) (q (q (w 0xa8c152809704ee 0x254c1c3808d119a 0x23a442685411cfa 0x1f403a801d11de) (w 0x18ec2f0817900f2 0x1e8434287a312ee 0x14c1e7401d801a 0x2c0da810106fe)) (q (w 0x80c0cd8089000a 0x17dc1a7820104c2 0x14a4203840913d2 0x3624214842d0482) (w 0x1bc00a88ed0f8e 0x16006801d00fa 0x1b420681370555 0x20cc41a87a312ee))))) (q (q (w 0x10bc08882aa8017 0x1cc2d685c30bf6 0x1d6463783fd07f6 0x15f40058aed1052) (w 0x20d45068e7d14d2 0x25dc3af80051066 0x6400681350f46 0x10b403640058022)) (w 0x4d444f8ba91596 0x227441087a312ee 0x16008800d000a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,227),(1,1917034),(2,8486376072301742604403),(3,183),(5,8892384612298538246174),(6,1589294),(11,74962293200719306497613879),(13,156547669297411123247532791192846908669958),(14,41377110008934564599937998198583779359),(15,32887779117115569125032147616458826894986201784326),(17,544998782669348889),(18,119309226369078),(19,108207753240109515046445154),(20,12987593315262381211664),(24,193140409412957761349448032266),(37,131956026753054),(39,74961444560393529729794079),(40,94018043199622),(47,74962256293718162583183475),(57,14362787926),(63,34760380859587025602625567),(66,8560329705972183662639),(72,136355549864131),(76,50029859618835),(82,1080963428250681391),(84,75264524655623515695136815),(85,104584701379487241093767187),(94,10469638174),(97,72544183289052015333425194),(103,16712024170),(105,819753550284472435),(106,72544183289032224123830314),(112,8523413693780991590447),(132,15089589791726120427526),(138,8855491124144945102947),(140,886437914542995161665095131174),(143,9150566908508207144990),(145,113260167364686),(147,7342497225312352008637223834566662),(154,235),(155,219),(169,12148170899),(170,1548469),(174,14905419600110310195234),(179,981848498025357342),(180,66528171884635),(189,103366039781530),(193,114),(200,11437499269896189689875),(203,8043298378478862458902),(237,108203325485551235583762470),(253,127008090284239),(267,517976086736068650),(290,916150591327488634579128811570),(305,13825876015),(310,13893214406),(339,203417369329699),(340,193522167373853),(377,9187564034978500591797),(411,1040455772025577518),(414,1472695771055865862),(427,4243233072146943696927),(435,12027736546106405347334),(439,132502560841774),(446,136903627661494),(459,132506856513705),(462,1121515618656944322),(487,1053962173263995018),(495,226506979254320),(511,972895723119173661),(532,132506856317129),(536,109412029935226482185691215),(553,74962293200719307437867208),(577,1121523315238363330),(590,1040445325590577175),(591,122414291183444772698447894),(593,284757040001736913736708644886),(632,15705333875),(663,1540278906819895321),(674,194621209362531),(676,1841990940500246534),(707,13208413748962376736809),(719,936862529195171882),(733,136904701190259),(741,14351814606019314769930),(753,1837523629521862681),(754,8634112154473641828406),(780,15089648340170677829642),(788,413),(810,1117005965138223182),(825,432),(830,14315123789751604543522),(834,3449143),(835,1053962173465280650),(836,3514655),(890,1117012560395837527),(892,111230362982076266950041708),(915,3514711),(920,3514715),(921,1080944184179867760),(934,3449191),(941,3416427),(943,3481963),(954,3449203),(963,131957099700254),(965,1288077325875011610),(976,420),(977,424),(1090,416),(1091,428),(1126,2080587798),(1147,655389),(1188,62129588469840),(1193,517972787932479526),(1196,1288059732078313497),(1211,3481959),(1212,26391433527334),(1225,3547423),(1231,13960339527),(1234,720925),(1240,13577348635934796931113),(1253,3514721),(1285,13826023471),(1319,136347294523422),(1332,13208332681418425950255),(1334,208914994790429),(1349,107212048482320),(1355,1711429987989159996),(1365,136901815607472),(1381,819734300642893855),(1394,1630365194696540234),(1397,9664323631),(1398,13825605679),(1423,113813010128967),(1492,113261911916591),(1504,132502963200081),(1599,14630494238),(1685,1116992770998689846),(1815,131955220676655),(1854,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577395 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1fd2008c2170005 0x56001814703b6 0xa9406980cb014a 0x6dc0bd824d02a6) (w 0x1a143d189770022 0x460bc81550f42 0x161c12c80790035 0x24e408a8931048a)) (q (w 0x9d40088865123a 0x1e843ba87a312ee 0x4dc0b480c28023 0x6649589290b8a) (w 0x4dc2e5849f1215 0x6ec0e1815d0cfa 0x24bc2e289b10032 0x217448a892b1252))) (q (q (w 0x221c34482750022 0x98a008c6290eca 0x2aac0bc8953133e 0x18642f1401982aa) (w 0x26941ef803d020e 0x24ac3f6881112b2 0x33c00c885d122a 0x2940438147028a)) (q (w 0x5540088aab043e 0x4644386890c52 0x6200dc3870061 0x55455580a5010e) (w 0x20d40bc81db1076 0x25dc0088833106e 0x193c69540118f46 0x93414482830c0e)))) (q (q (q (w 0x55406a81b702f6 0x179401287a10eea 0x1400681350022 0x660bc89788023) (w 0x2aaa010c0d10321 0xb6124802b82aa 0xbe006806f0f8e 0x5a015c21f0055)) (q (w 0x20cc0088005005e 0xb43e4402f826a 0x1c443ab801f0a82 0x1e403e806f0a92) (w 0x18ec0bc85e10042 0x2bb200fc03f029e 0x6400f800b005a 0x1a143d18977000a))) (q (q (w 0x5c006802f0f42 0x5c0158011026a 0x1609a8011000a 0xd542d9820d12a5) (w 0x10b42038409074e 0x1e8c3af8ba91596 0x227c2f28821113a 0x340088135000a)) (q (w 0x1f1c0a387ec800b 0x3446680cb00de 0x1614018400b820a 0x39f44a987af0f9e) (w 0x5e42298003085a 0xe7417940118852 0x4641a78011003a 0x340bc87a312ee))))) (q (q (q (q (w 0x254c2c080308023 0x5e43e487af1cfa 0x29a400d8566802f 0x1e8c4bb8865022a) (w 0x134c3ea401982f2 0x16041aa80310956 0x3140018e7d12a6 0x5c00a81790196)) (q (w 0x1e8c4bb80110032 0x2334065806f00fa 0x1a243c5807300ea 0x2c0bc8105110e) (w 0x460068005026a 0x213473e801b12a5 0x2c0bc801111de 0x233403e87a312ee))) (q (q (w 0x14082813500ea 0x4dc1e7400b801a 0xd54205826d009a 0x140bc883512a6) (w 0x340058833026a 0xfec0a280bc800b 0x340bc895315d6 0x4d441a80051052)) (q (w 0x15aa002c00b1066 0x8242f483a7163e 0x3542e28ae5041a 0x1d3431487651142) (w 0x1794442875b0f42 0x9a005c89f113a 0x1ed4449800b085a 0x208444e806f00fa)))) (q (q (q (w 0x1e843a680050bca 0x17a002c00d026a 0x1e2c24e400b8906 0x463398993119a) (w 0x178a00acba90019 0x256408488f70832 0x5143f188070246 0x38bc474884d028e)) (q (w 0x1a24576807900fa 0xffa00bc00d110e 0x4dc31f88e7095e 0x18a43bf80850afa) (w 0x6415480728033 0x195447a8397100e 0x2a4576807d028a 0x272c2788005002e))) (q (q (w 0x5e09a800d110e 0x6600b81370095 0x1e345368bc111ed 0x9240a287f70c52) (w 0x2bb400c80a9149e 0x3409a84f1002e 0xa9c19e4017800a 0xe14247809906ce)) (q (w 0x1dd40cb804f0dea 0x167a00cc0730f42 0x25242f3840d0412 0x6e31487650b8a) (w 0x6c43284a3121d 0x16ec042857d026e 0x6200dc3f50ac2 0x1d41fa8561026e)))))) (q (q (q (q (w 0x4f4001801b00f2 0x13c400580730022 0x340028017026a 0x1bc1aa80288007) (w 0x2a4314804f0e6a 0x4d409b84f101c2 0x1400b800d0006 0xc1c17186f88007)) (q (w 0x14bc54b861f0fa6 0x1c9c63f811f02ce 0x4dc4168441110e 0x38441588370f0e) (w 0x1d94002801709e2 0x4d441a86290f1a 0x1fda005c00d0006 0x8c3e982a90286))) (q (q (w 0x1cd400580a91076 0x13c407086291056 0x3400b8003026a 0x2e00a8003800a) (w 0x158409b807f112d 0x1cc1fa88411042 0x14005802503f6 0x1a1a001c0070006)) (q (w 0x60a002c135026e 0x1e00480038006 0xa004c3390005 0x4c001400b801e) (w 0x3e4248002801b 0x2c003800d00a1 0x4e50580028023 0xc19b837d0121)))) (q (q (w 0x1512000c0090002 0x49c2a4874706ae 0x1d6c055807700f6 0x221c44287270e62) (w 0x4d400088d7118a 0x209c09b88c90026 0x3c00185611182 0x232421881828003)) (q (w 0x235c442875b026e 0x234c39988c1026a 0x2c00680030002 0xdbc5454001800e) (w 0x230441380711416 0x1c00180110002 0x58009000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h7 h31 h48 h55 h59 h61 h62 h79 h80 h95 h96 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577395 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3945,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),Z1985,Z2922⟩,⟨⟨(R u7 Z326 7),Z4027,(R u7 Z326 7),(R u7 Z326 7)⟩,(R u18 Z1306 18),(R u98 Z2154 98),Z3327⟩,⟨⟨(R u80 Z609 80),Z4120,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u125 Z1492 125),(R u62 (R u48 Z2332 48) 62),Z3632⟩,⟨Z940,Z1799,Z2653,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3964 u79 79),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1186,(R u48 Z2029 48),(R u62 Z2966 62)⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u31 31) u59 59),Z2205,Z3445⟩,⟨⟨Z650,Z4147,Z650,Z650⟩,(R u96 Z1538 96),(R u63 (R u48 Z2388 48) 63),Z3706⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),Z2696,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3983,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1224,Z2076,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4080,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1410,(R u48 Z2236 48),Z3506⟩,⟨(R u80 Z814 80),(R u34 (R Z1729 u2 2) 34),Z2499,Z3764⟩,⟨Z1038,Z1882,(R Z2749 u119 119),Z3908⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,Z1262,Z2114,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z542,Z4099,Z542,Z542⟩,(R u96 Z1438 96),(R Z2275 u112 112),Z3577⟩,⟨(R u82 Z903 82),Z1765,Z2594,Z3816⟩,⟨Z1076,(R u34 Z1924 34),Z2859,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1132 7),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z402 u71 71),Z4031,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1323 82),(R u98 Z2163 98),Z3337⟩,⟨⟨Z620,Z4126,Z620,Z620⟩,Z1506,(R u62 Z2339 62),Z3639⟩,⟨Z952,(R u34 Z1810 34),Z2664,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3969 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1203 u32 32),Z2043,(R u62 Z2972 62)⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1370,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨⟨Z663,Z4153,Z663,Z663⟩,(R u96 (R u80 Z1646 80) 96),(R u63 Z2396 63),Z3726⟩,⟨(R u82 Z998 82),Z1854,Z2706,Z3895⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3990,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1228 96),Z2086,Z3117⟩,⟨⟨Z517,Z4084,Z517,Z517⟩,(R u96 Z1421 96),Z2247,Z3525⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u98 Z1735 98),Z2525,Z3784⟩,⟨Z1046,Z1894,Z2757,Z3913⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4011,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1273,(R u34 Z2119 34),(R u62 Z3197 62)⟩,⟨⟨Z554,Z4106,Z554,Z554⟩,Z1447,(R Z2297 u61 61),Z3582⟩,⟨(R u82 Z910 82),Z1770,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨(R u18 Z1087 18),(R u98 Z1942 98),(R (R Z2883 u55 55) u64 64),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,(R u48 Z2016 48),(R u125 Z2945 125)⟩,⟨⟨(R u1 Z414 1),Z4037,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1331 82),Z2174,Z3385⟩,⟨⟨Z630,Z4130,Z630,Z630⟩,(R u62 Z1510 62),(R u48 Z2344 48),Z3651⟩,⟨Z963,(R u34 Z1815 34),Z2673,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,Z2056,Z2994⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2224 48),Z3467⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,(R u34 (R u1 Z1663 1) 34),(R u48 Z2440 48),Z3739⟩,⟨(R u82 Z1009 82),Z1867,(R (R Z2724 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3995,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1239,Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z524,Z4091,Z524,Z524⟩,(R u96 Z1426 96),Z2258,Z3546⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨Z1059,Z1905,(R u62 Z2768 62),Z3918⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4017,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1285,(R u34 Z2131 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R Z561 u79 79),Z4110,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1469 u31 31) u61 61),(R u125 Z2308 125),Z3591⟩,⟨Z917,Z1781,Z2630,Z3833⟩,⟨(R u82 Z1103 82),(R u98 Z1950 98),Z2904,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u48 Z2025 48),(R u125 Z2956 125)⟩,⟨⟨(R u1 Z424 1),Z4042,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R Z2195 u59 59),Z3424⟩,⟨⟨Z634,Z4143,Z634,Z634⟩,(R u96 Z1528 96),(R (R Z2376 u112 112) u126 126),Z3670⟩,⟨Z969,(R u98 Z1829 98),Z2681,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3978 u79 79),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u96 Z1217 96),Z2064,(R Z3017 u126 126)⟩,⟨⟨Z491,Z4061,Z491,Z491⟩,Z1397,(R u48 Z2230 48),Z3495⟩,⟨⟨(R u80 Z711 80),Z4163,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u98 (R u65 Z1689 65) 98),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3760⟩,⟨Z1025,Z1875,Z2736,Z3904⟩⟩,⟨⟨⟨Z277,Z4002,Z277,Z277⟩,Z1251,Z2103,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,(R u96 Z1432 96),(R Z2270 u112 112),Z3560⟩,⟨(R u82 (R u65 Z864 65) 82),Z1752,(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨Z1071,(R u34 Z1916 34),Z2783,Z3922⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4022,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3319⟩,⟨⟨(R Z588 u16 16),Z4116,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1478,(R Z2324 u111 111),Z3601⟩,⟨Z935,Z1792,(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨(R u82 Z1113 82),(R u7 Z1962 7),(R (R Z2910 u119 119) u128 128),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R (R Z2005 u111 111) u119 119),Z2932⟩,⟨⟨Z353,Z4028,Z353,Z353⟩,(R u82 Z1316 82),(R u98 Z2157 98),Z3328⟩,⟨⟨Z615,Z4121,Z615,Z615⟩,(R u125 Z1493 125),(R u48 Z2333 48),Z3633⟩,⟨Z948,(R u34 Z1800 34),Z2654,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3965 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,(R u48 Z2031 48),Z2968⟩,⟨⟨(R u65 Z443 65),Z4047,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u31 31) u59 59),Z2211,Z3452⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,(R u96 Z1540 96),(R u63 (R u48 Z2390 48) 63),Z3716⟩,⟨(R u18 Z983 18),(R u98 Z1840 98),Z2697,Z3884⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3984,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1225 96),Z2077,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4081,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1414,(R u48 Z2240 48),Z3517⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1730 98),Z2511,Z3765⟩,⟨Z1039,Z1886,Z2753,Z3910⟩⟩,⟨⟨⟨Z293,Z4008,Z293,Z293⟩,Z1264,Z2115,(R u62 Z3194 62)⟩,⟨⟨Z546,Z4100,Z546,Z546⟩,(R u96 Z1439 96),Z2276,Z3578⟩,⟨(R u82 Z906 82),Z1766,Z2597,Z3823⟩,⟨(R u18 Z1077 18),(R u98 Z1932 98),Z2871,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3951,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u7 Z1135 7),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,(R u82 Z1325 82),Z2166,Z3339⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,(R u62 Z1507 62),(R u62 (R u48 Z2341 48) 62),Z3641⟩,⟨Z960,(R u34 Z1811 34),Z2665,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3970 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1208 u32 32),Z2044,(R u62 Z2977 62)⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨⟨Z664,Z4154,Z664,Z664⟩,(R u96 (R u80 Z1649 80) 96),(R u63 Z2398 63),Z3733⟩,⟨(R u82 Z999 82),Z1855,Z2710,Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3992,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1231,Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z518,Z4088,Z518,Z518⟩,Z1423,Z2252,Z3542⟩,⟨Z830,(R u98 Z1736 98),Z2537,Z3786⟩,⟨Z1051,Z1900,(R u62 Z2761 62),Z3914⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4012,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1274,(R u34 Z2122 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z558,Z4107,Z558,Z558⟩,Z1452,(R Z2299 u61 61),Z3585⟩,⟨(R u82 Z912 82),Z1777,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R u18 Z1089 18),(R u98 Z1943 98),(R (R Z2884 u55 55) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3956,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1176 u71 71) u95 95),(R u48 Z2019 48),Z2946⟩,⟨⟨(R u1 Z420 1),Z4038,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),Z2179,Z3390⟩,⟨⟨Z631,Z4131,Z631,Z631⟩,(R u62 Z1519 62),(R u62 (R u48 Z2345 48) 62),Z3661⟩,⟨Z964,(R u98 Z1826 98),Z2678,Z3876⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3975 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1213 96),(R Z2058 u112 112),Z2995⟩,⟨⟨Z478,Z4058,Z478,Z478⟩,(R (R Z1392 u95 95) u123 123),Z2226,Z3488⟩,⟨⟨(R Z694 u16 16),Z4159,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u34 (R u1 Z1666 1) 34),(R u48 Z2446 48),Z3756⟩,⟨(R u82 Z1011 82),Z1868,(R (R Z2726 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨Z247,Z3996,Z247,Z247⟩,Z1242,Z2094,(R Z3123 u128 128)⟩,⟨⟨Z525,Z4092,Z525,Z525⟩,(R u96 Z1427 96),Z2259,Z3547⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z1063,(R u34 Z1906 34),(R u62 Z2773 62),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4018,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1286,(R u34 Z2134 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z563 u79 79),Z4111,(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R Z1470 u31 31) u61 61),(R u125 Z2310 125),Z3594⟩,⟨Z922,Z1789,Z2636,Z3835⟩,⟨(R u82 Z1107 82),Z1955,(R (R Z2906 u119 119) u128 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3961 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u48 Z2026 48),(R u125 Z2957 125)⟩,⟨⟨(R u1 Z426 1),Z4043,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1349,(R Z2196 u59 59),Z3432⟩,⟨⟨Z638,Z4144,Z638,Z638⟩,(R u96 Z1529 96),(R (R Z2378 u112 112) u126 126),Z3686⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),Z2682,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3979 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1218,Z2065,Z3071⟩,⟨⟨Z492,Z4062,Z492,Z492⟩,Z1398,Z2231,Z3496⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R u98 (R u65 Z1692 65) 98),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3761⟩,⟨Z1027,Z1877,(R u125 Z2743 125),Z3905⟩⟩,⟨⟨⟨Z281,Z4003,Z281,Z281⟩,Z1256,Z2106,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z532,Z4096,Z532,Z532⟩,(R u96 Z1433 96),(R Z2271 u112 112),Z3572⟩,⟨(R u82 (R u65 Z866 65) 82),Z1754,(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨Z1072,(R u34 Z1917 34),Z2795,Z3923⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4023,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u18 Z1297 18),(R u98 Z2148 98),Z3321⟩,⟨⟨(R Z590 u16 16),Z4117,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u125 Z1480 125),Z2329,Z3604⟩,⟨Z936,Z1794,(R (R Z2646 u119 119) u123 123),Z3848⟩,⟨(R u82 Z1114 82),(R u7 Z1965 7),(R Z2911 u128 128),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R (R Z2006 u71 71) u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u7 Z363 7),Z4029,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u82 Z1319 82),(R u98 Z2158 98),Z3333⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R Z1494 u95 95),(R u62 Z2335 62),Z3635⟩,⟨Z950,(R u34 Z1801 34),Z2655,Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3967 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,Z2040,Z2969⟩,⟨⟨(R u65 Z446 65),Z4048,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,(R Z1551 u126 126),(R u63 (R u48 Z2392 48) 63),Z3719⟩,⟨(R u18 Z985 18),(R u98 Z1841 98),Z2699,Z3885⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3985,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1226 96),Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,(R Z1415 u32 32),(R u48 Z2241 48),Z3521⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1731 98),Z2512,Z3773⟩,⟨Z1043,Z1892,(R u62 Z2755 62),Z3911⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4009,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1265,Z2116,(R u62 Z3195 62)⟩,⟨⟨Z547,Z4103,Z547,Z547⟩,Z1440,Z2283,Z3579⟩,⟨(R u82 Z907 82),Z1768,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨(R u18 Z1081 18),(R u98 Z1937 98),(R (R Z2880 u55 55) u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3953,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1141 7),Z2011,(R u125 Z2943 125)⟩,⟨⟨(R u1 Z408 1),Z4034,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1328 82),Z2170,Z3341⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,Z1508,(R u48 Z2342 48),Z3642⟩,⟨Z961,(R u34 Z1812 34),Z2670,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3971 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1210 96),Z2047,(R u62 Z2978 62)⟩,⟨⟨(R u65 Z452 65),Z4054,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1381,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨⟨(R Z666 u79 79),Z4155,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z2401 63),Z3735⟩,⟨(R u82 Z1000 82),Z1860,(R (R Z2721 u55 55) u61 61),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3993,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1235,Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z519,Z4089,Z519,Z519⟩,Z1424,Z2253,Z3543⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2539,Z3787⟩,⟨Z1052,Z1901,(R u62 Z2762 62),Z3915⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4013,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1277,(R u34 Z2125 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R Z559 u79 79),Z4108,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1455,(R Z2300 u61 61),Z3586⟩,⟨(R u82 Z914 82),Z1778,Z2623,Z3830⟩,⟨(R u18 Z1094 18),(R u98 Z1944 98),Z2897,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3957,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2020 48),Z2948⟩,⟨⟨(R u1 Z421 1),Z4039,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),(R Z2191 u59 59),Z3412⟩,⟨⟨Z632,Z4141,Z632,Z632⟩,(R Z1521 u32 32),Z2362,Z3663⟩,⟨Z966,(R u98 Z1827 98),Z2679,Z3877⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3976 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1215,(R Z2059 u112 112),Z3007⟩,⟨⟨(R Z484 u2 2),Z4059,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2228 48),Z3489⟩,⟨⟨(R Z695 u16 16),Z4160,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u34 (R u1 Z1668 1) 34),(R (R u48 Z2456 48) u64 64),Z3758⟩,⟨(R u82 Z1012 82),Z1872,(R u125 Z2731 125),Z3901⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3997,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1247,Z2097,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,Z1429,Z2265,Z3553⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨Z1064,(R u34 Z1910 34),Z2776,Z3920⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4020,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1288,(R u34 Z2135 34),Z3317⟩,⟨⟨(R Z564 u79 79),Z4112,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1471 u31 31) u61 61),(R u125 Z2319 125),Z3595⟩,⟨Z926,Z1790,(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨(R u82 Z1108 82),Z1958,(R (R Z2907 u119 119) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3962 u79 79),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2027,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4044,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,Z2198,Z3437⟩,⟨⟨Z639,Z4145,Z639,Z639⟩,Z1532,(R (R Z2379 u112 112) u126 126),Z3697⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),Z2690,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3981,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u96 Z1222 96),Z2067,Z3085⟩,⟨⟨Z501,Z4063,Z501,Z501⟩,Z1403,Z2233,Z3500⟩,⟨(R u7 Z735 7),(R u98 (R u65 Z1694 65) 98),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3762⟩,⟨Z1032,Z1880,(R u125 Z2744 125),Z3906⟩⟩,⟨⟨⟨Z282,Z4005,Z282,Z282⟩,Z1259,Z2111,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z536,Z4097,Z536,Z536⟩,Z1436,(R Z2272 u112 112),Z3574⟩,⟨(R u18 (R Z900 u2 2) 18),Z1763,(R u98 (R u82 Z2586 82) 98),Z3805⟩,⟨Z1074,(R u34 Z1918 34),(R Z2801 u126 126),Z3924⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4024,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3323⟩,⟨⟨(R u80 Z592 80),Z4118,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u125 Z1482 125),(R u48 Z2330 48),Z3613⟩,⟨Z937,Z1795,Z2647,Z3854⟩,⟨(R u82 Z1115 82),(R u7 Z1971 7),Z2912,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u80 Z399 80),Z4030,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1322 82),(R u98 Z2160 98),Z3335⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,Z1500,(R u62 Z2337 62),Z3637⟩,⟨Z951,(R u34 Z1802 34),Z2656,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3968 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1198,Z2041,(R u62 Z2971 62)⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,(R Z2218 u111 111),Z3458⟩,⟨⟨Z653,Z4150,Z653,Z653⟩,(R u96 (R u80 Z1644 80) 96),(R u63 Z2394 63),Z3722⟩,⟨(R u82 Z997 82),Z1852,Z2700,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3986,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2083,Z3111⟩,⟨⟨Z513,Z4083,Z513,Z513⟩,(R Z1420 u32 32),(R u48 Z2242 48),Z3524⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1732 98),Z2513,Z3774⟩,⟨Z1044,Z1893,Z2756,Z3912⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4010,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1267,Z2117,(R u62 Z3196 62)⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,Z1444,Z2285,Z3581⟩,⟨(R u82 Z909 82),Z1769,(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨(R u18 Z1083 18),(R u98 Z1938 98),(R (R Z2881 u55 55) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2013 48),(R u125 Z2944 125)⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1329 82),Z2172,Z3375⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,(R u62 Z1509 62),(R u62 (R u48 Z2343 48) 62),Z3644⟩,⟨Z962,(R u34 Z1813 34),Z2671,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3973 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1211,Z2053,Z2989⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,(R (R Z1389 u95 95) u123 123),Z2223,Z3465⟩,⟨⟨(R Z670 u79 79),Z4156,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1659,(R u63 Z2402 63),Z3737⟩,⟨(R u82 Z1007 82),Z1866,(R (R Z2722 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3994,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1236,Z2091,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,(R u96 Z1425 96),Z2257,Z3545⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2541,Z3789⟩,⟨Z1053,Z1903,(R u62 Z2767 62),Z3916⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4014,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1282,(R u34 Z2128 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R Z560 u79 79),Z4109,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1464,(R Z2302 u61 61),Z3589⟩,⟨(R u82 (R Z916 u66 66) 82),Z1780,Z2624,Z3831⟩,⟨(R u18 Z1095 18),(R u98 Z1948 98),Z2898,Z3935⟩⟩⟩,⟨⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R (R Z1178 u71 71) u119 119),Z2021,(R u125 Z2955 125)⟩,⟨⟨(R u1 Z423 1),Z4040,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,(R Z2193 u59 59),Z3417⟩,⟨⟨Z633,Z4142,Z633,Z633⟩,(R u96 Z1527 96),Z2364,Z3665⟩,⟨Z967,(R u98 Z1828 98),Z2680,Z3878⟩⟩,⟨⟨⟨Z194,(R Z3977 u79 79),Z194,Z194⟩,(R u96 Z1216 96),(R Z2063 u112 112),(R Z3016 u126 126)⟩,⟨⟨Z489,Z4060,Z489,Z489⟩,Z1394,(R u48 Z2229 48),Z3491⟩,⟨⟨(R u80 Z700 80),Z4162,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u34 (R u1 Z1669 1) 34),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3759⟩,⟨Z1023,Z1874,(R u125 Z2735 125),Z3902⟩⟩,⟨⟨⟨Z276,Z3998,Z276,Z276⟩,Z1248,Z2102,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z530,Z4094,Z530,Z530⟩,Z1430,Z2269,Z3559⟩,⟨(R u82 (R u65 Z862 65) 82),Z1751,(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨Z1065,(R u34 Z1911 34),Z2782,Z3921⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4021,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1290 18),(R u34 Z2137 34),Z3318⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,(R (R Z1473 u31 31) u61 61),(R u125 Z2322 125),Z3596⟩,⟨Z934,Z1791,(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨(R u82 Z1109 82),Z1959,(R (R Z2909 u119 119) u128 128),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3963 u79 79),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,(R u48 Z2028 48),Z2965⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),Z2200,Z3439⟩,⟨⟨Z643,Z4146,Z643,Z643⟩,Z1534,(R u63 (R u48 Z2385 48) 63),Z3703⟩,⟨(R u18 Z974 18),(R u98 Z1838 98),Z2691,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3982,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u96 Z1223 96),Z2070,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z504,Z4079,Z504,Z504⟩,Z1404,(R u48 Z2235 48),Z3505⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 (R u65 Z1695 65) 98),Z2488,Z3763⟩,⟨Z1037,Z1881,(R u125 Z2746 125),Z3907⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,Z1260,Z2112,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z541,Z4098,Z541,Z541⟩,(R u96 Z1437 96),(R Z2274 u112 112),Z3575⟩,⟨(R u82 Z902 82),Z1764,(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨Z1075,(R u34 Z1922 34),(R Z2804 u126 126),Z3926⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4026,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u18 Z1303 18),(R u98 Z2152 98),Z3325⟩,⟨⟨(R u80 Z598 80),Z4119,(R u80 Z598 80),(R u80 Z598 80)⟩,(R u125 Z1491 125),(R u48 Z2331 48),Z3620⟩,⟨Z938,Z1796,Z2652,Z3858⟩,⟨(R u82 Z1119 82),(R Z1979 u55 55),Z2920,Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
