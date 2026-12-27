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
private def s1319548 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 5973352521) (lf 3375485) (lf 9518817198302440800262)) (node (lf 8117414155484147122316) (lf 1777753) (lf 12215148598) (lf 8117414155484147122316)) (node (lf 96768768688294) (lf 1630362445917470794) (lf 128656685744206) (lf 96768768688294)) (node (lf 16711622839) (lf 208914457788476) (lf 16711622839) (lf 16711622839))) (node (node (lf 5033385995) (lf 120410416439435) (lf 119856431841296) (lf 5033385995)) (node (lf 1482925) (lf 1558296054712582170) (lf 113261375242286) (lf 1482925)) (node (lf 11879686289) (lf 1657386792527921200) (lf 16108003440) (lf 11879686289)) (node (lf 846779546229620890) (lf 3309875) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403111059) (lf 62127843418129) (lf 10469228572) (lf 10403111059)) (node (lf 3288670247) (lf 106994141352965631956762658) (lf 12214640694) (lf 3288670247)) (node (lf 4094074931) (lf 1099011914909499570) (lf 4094074931) (lf 4094074931)) (node (lf 450607) (lf 3318163) (lf 450607) (lf 450607))) (node (node (lf 1253401) (lf 16443416787) (lf 12482723870) (lf 1253401)) (node (lf 102816082649227) (lf 127558852821190) (lf 131953878499386) (lf 102816082649227)) (node (lf 101717107957911) (lf 136905641238713) (lf 101717107957911) (lf 101717107957911)) (node (lf 1646787) (lf 3408241) (lf 1646787) (lf 1646787)))) (node (node (node (lf 1597575) (lf 15638012103) (lf 3473789) (lf 1597575)) (node (lf 10470228112) (lf 8120901717) (lf 13825761358) (lf 10470228112)) (node (lf 11745444006) (lf 15772442795) (lf 15369683030) (lf 11745444006)) (node (lf 12416524441) (lf 3514795) (lf 12416524441) (lf 12416524441))) (node (node (lf 13624500363) (lf 7315628109) (lf 10200793112) (lf 13624500363)) (node (lf 1368103) (lf 761941) (lf 15369355310) (lf 1368103)) (node (lf 16174686353) (lf 132506990739632) (lf 133056342933606) (lf 16174686353)) (node (lf 4094009373) (lf 3547567) (lf 4094009373) (lf 4094009373))) (node (node (lf 954848893111279762) (lf 132505178579089) (lf 102265050841116) (lf 954848893111279762)) (node (lf 15637749927) (lf 8929278099347788546210) (lf 131953610063926) (lf 15637749927)) (node (lf 7852236853) (lf 8121131093) (lf 7852236853) (lf 7852236853)) (node (lf 1548473) (lf 3473761) (lf 1548473) (lf 1548473))) (node (node (lf 7969822186296669536392) (lf 16443482325) (lf 14362001438) (lf 7969822186296669536392)) (node (lf 8633859947400709554314) (lf 1908841) (lf 14631329882) (lf 8633859947400709554314)) (node (lf 101167352135830) (lf 136905573990584) (lf 101167352135830) (lf 101167352135830)) (node (lf 1745101) (lf 3359091) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1335443) (lf 15638143177) (lf 9663922192) (lf 1335443)) (node (lf 1368227) (lf 8120901657) (lf 15704809578) (lf 1368227)) (node (lf 62125695639569) (lf 7584194637) (lf 133055269191766) (lf 62125695639569)) (node (lf 4094124083) (lf 3195173) (lf 4094124083) (lf 4094124083))) (node (node (lf 5301985297) (lf 1695823) (lf 102264782405656) (lf 5301985297)) (node (lf 127005875314855) (lf 121510666272924) (lf 133052584837166) (lf 127005875314855)) (node (lf 102816619602099) (lf 1666395641519816786) (lf 136355683172466) (lf 102816619602099)) (node (lf 12685107357) (lf 3293509) (lf 12685107357) (lf 12685107357))) (node (node (lf 47830433718279) (lf 63228026200147) (lf 119857237147676) (lf 47830433718279)) (node (lf 8560118009301034123400) (lf 1908965) (lf 13087752250) (lf 8560118009301034123400)) (node (lf 16443154611) (lf 1103514964915290292) (lf 16443154611) (lf 16443154611)) (node (lf 581699) (lf 3342691) (lf 581699) (lf 581699))) (node (node (lf 120407060603027) (lf 1540279456911376406) (lf 15435874334) (lf 120407060603027)) (node (lf 11879686315) (lf 66528037642313) (lf 16107724912) (lf 11879686315)) (node (lf 66524279136281) (lf 1990843) (lf 66524279136281) (lf 66524279136281)) (node (lf 56630687899719) (lf 3375481) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 13355901063) (lf 58829040082955) (lf 102264245534736) (lf 13355901063)) (node (lf 10773348927599370633250) (lf 1117012018828214424) (lf 100067235512366) (lf 10773348927599370633250)) (node (lf 11879702697) (lf 1067481769849749676) (lf 131956025983066) (lf 11879702697)) (node (lf 12685107371) (lf 3326245) (lf 12685107371) (lf 12685107371))) (node (node (lf 936845489248239752) (lf 1712209) (lf 15369175064) (lf 936845489248239752)) (node (lf 127005875298439) (lf 193520221225040) (lf 13087719478) (lf 127005875298439)) (node (lf 133603213631667) (lf 16443662547) (lf 133603213631667) (lf 133603213631667)) (node (lf 851282596235411612) (lf 3359063) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 118209782161559) (lf 8043744303020015894674) (lf 286750) (lf 118209782161559)) (node (lf 102816082665643) (lf 1612345848116297766) (lf 12483076154) (lf 102816082665643)) (node (lf 9002857885867424759956) (lf 1693419988130267192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663171) (lf 3391851) (lf 1663171) (lf 1663171))) (node (node (lf 120409073868939) (lf 972895731106496662) (lf 16643981342) (lf 120409073868939)) (node (lf 11879686285) (lf 136905372803241) (lf 119860592590926) (lf 11879686285)) (node (lf 101717107974297) (lf 7852630077) (lf 101717107974297) (lf 101717107974297)) (node (lf 127008023109831) (lf 3473785) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1138823) (lf 7047094345) (lf 3391869) (lf 1138823)) (node (lf 1286297) (lf 8120901719) (lf 12482723875) (lf 1286297)) (node (lf 96768768688294) (lf 1630362445917470762) (lf 131955220676686) (lf 96768768688294)) (node (lf 136901614297257) (lf 3293443) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 5033517067) (lf 129206509461643) (lf 131951059927056) (lf 5033517067)) (node (lf 1876141) (lf 761947) (lf 117659421818926) (lf 1876141)) (node (lf 16174686381) (lf 1657386792527724592) (lf 16242221170) (lf 16174686381)) (node (lf 1548349) (lf 3244349) (lf 1548349) (lf 1548349))) (node (node (lf 12013723795) (lf 7583965257) (lf 10940022812) (lf 12013723795)) (node (lf 3825606697) (lf 106994141370980030466244642) (lf 15369420854) (lf 3825606697)) (node (lf 7852171315) (lf 2007157) (lf 7852171315) (lf 7852171315)) (node (lf 450591) (lf 3375457) (lf 450591) (lf 450591))) (node (node (lf 119307280507029) (lf 14295916693) (lf 548894) (lf 119307280507029)) (node (lf 129205167055019) (lf 127558852821158) (lf 133053390143546) (lf 129205167055019)) (node (lf 101717107859607) (lf 136904835801273) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745091) (lf 3441009) (lf 1745091) (lf 1745091)))) (node (node (node (lf 1204363) (lf 13490512009) (lf 3506557) (lf 1204363)) (node (lf 352291) (lf 5973385241) (lf 14362632278) (lf 352291)) (node (lf 1450033) (lf 1062978719843958954) (lf 126458199326806) (lf 1450033)) (node (lf 16711622825) (lf 3383707) (lf 16711622825) (lf 16711622825))) (node (node (lf 24740957921293) (lf 14027432139) (lf 10939990040) (lf 24740957921293)) (node (lf 100617059377319) (lf 761933) (lf 126455514972206) (lf 100617059377319)) (node (lf 8855234388183685070992) (lf 132506990543024) (lf 136355146301546) (lf 8855234388183685070992)) (node (lf 11658617006051033448476) (lf 3178821) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 954862087519248530) (lf 1080978823225868432) (lf 13087506460) (lf 954862087519248530)) (node (lf 12416589993) (lf 827491) (lf 133053121708086) (lf 12416589993)) (node (lf 12416622771) (lf 8121131061) (lf 12416622771) (lf 12416622771)) (node (lf 1548465) (lf 3490145) (lf 1548465) (lf 1548465))) (node (node (lf 1269787) (lf 16443416725) (lf 14630469662) (lf 1269787)) (node (lf 8633913990596238000266) (lf 66528037642343) (lf 1876163) (lf 8633913990596238000266)) (node (lf 101167352037526) (lf 136904768684216) (lf 101167352037526) (lf 101167352037526)) (node (lf 1026937276964864194) (lf 3391859) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 873787397950750854) (lf 15638012041) (lf 10939924496) (lf 873787397950750854)) (node (lf 1400995) (lf 136903762043093) (lf 16107462768) (lf 1400995)) (node (lf 11215841098488869093392) (lf 7584194605) (lf 136353804124246) (lf 11215841098488869093392)) (node (lf 3959840811) (lf 3227941) (lf 3959840811) (lf 3959840811))) (node (node (lf 5301985311) (lf 13960339658) (lf 13087473688) (lf 5301985311)) (node (lf 100617059360903) (lf 23623073880) (lf 136351119769646) (lf 100617059360903)) (node (lf 100617462112403) (lf 1666395641519816754) (lf 100617462112403) (lf 100617462112403)) (node (lf 103916399665309) (lf 3342661) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 100615582834835) (lf 63227623530515) (lf 15369207836) (lf 100615582834835)) (node (lf 1400875) (lf 1941733) (lf 113262180548666) (lf 1400875)) (node (lf 12685090997) (lf 2039929) (lf 12685090997) (lf 12685090997)) (node (lf 680003) (lf 3359079) (lf 680003) (lf 680003))) (node (node (lf 102814874558603) (lf 119311441748119) (lf 15704342558) (lf 102814874558603)) (node (lf 12684992683) (lf 66528037642281) (lf 16241942642) (lf 12684992683)) (node (lf 66524279119897) (lf 1925339) (lf 66524279119897) (lf 66524279119897)) (node (lf 56630687948871) (lf 3408249) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 92918464454791) (lf 58829979639883) (lf 13087408144) (lf 92918464454791)) (node (lf 1417385) (lf 1794139) (lf 102266258800686) (lf 1417385)) (node (lf 132503030849705) (lf 1974385) (lf 136354072559706) (lf 132503030849705)) (node (lf 12685107355) (lf 3162411) (lf 12685107355) (lf 12685107355))) (node (node (lf 1812127763) (lf 7583965263) (lf 128653061865496) (lf 1812127763)) (node (lf 8486285992611741450374) (lf 1859683) (lf 113261912113206) (lf 8486285992611741450374)) (node (lf 8929061900174174208146) (lf 16443662515) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 483383) (lf 3424599) (lf 483383) (lf 483383))) (node (node (lf 118209782145171) (lf 8929206032956583854226) (lf 1335326) (lf 118209782145171)) (node (lf 96218878664843) (lf 1612345848116068390) (lf 15369453626) (lf 96218878664843)) (node (lf 1499191) (lf 1693419988130136120) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 3441003) (lf 1728707) (lf 1728707))) (node (node (lf 981870491076804746) (lf 118761685926038) (lf 11677319203) (lf 981870491076804746)) (node (lf 15906349229) (lf 8855486620552901755048) (lf 13825253454) (lf 15906349229)) (node (lf 136901614297269) (lf 208914994790492) (lf 136901614297269) (lf 136901614297269)) (node (lf 118211393151111) (lf 3506553) (lf 118211393151111) (lf 118211393151111))))) (node (node (node (node (lf 1204359) (lf 14027399367) (lf 3416479) (lf 1204359)) (node (lf 1286289) (lf 5973401625) (lf 12483584058) (lf 1286289)) (node (lf 11812593834) (lf 1630362445917274154) (lf 133054732320846) (lf 11812593834)) (node (lf 12416622745) (lf 3350935) (lf 12416622745) (lf 12416622745))) (node (node (lf 11476770955) (lf 8634058123378647646346) (lf 133050571571216) (lf 11476770955)) (node (lf 1876149) (lf 6241869853) (lf 119858445107246) (lf 1876149)) (node (lf 11879653521) (lf 1657386792259289136) (lf 16644874360) (lf 11879653521)) (node (lf 4094124061) (lf 3277117) (lf 4094124061) (lf 4094124061))) (node (node (lf 14161207443) (lf 7583965201) (lf 95667980976156) (lf 14161207443)) (node (lf 7046832169) (lf 8634112179769926238370) (lf 126456051843126) (lf 7046832169)) (node (lf 4094107701) (lf 8121131123) (lf 4094107701) (lf 4094107701)) (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055))) (node (node (lf 10268893321) (lf 16443449557) (lf 1597470) (lf 10268893321)) (node (lf 129204361715851) (lf 127558852591782) (lf 136351925076026) (lf 129204361715851)) (node (lf 100617327796375) (lf 136905574121688) (lf 100617327796375) (lf 100617327796375)) (node (lf 1679561) (lf 3457393) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1335435) (lf 14564335817) (lf 3539325) (lf 1335435)) (node (lf 417827) (lf 8120901705) (lf 14631067738) (lf 417827)) (node (lf 62125695688721) (lf 1941613) (lf 128657222615126) (lf 62125695688721)) (node (lf 9150418326558640242840) (lf 3522845) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 3154370577) (lf 15906513101) (lf 95667712540696) (lf 3154370577)) (node (lf 96218610196615) (lf 761885) (lf 128654538260526) (lf 96218610196615)) (node (lf 1466419) (lf 132506722107568) (lf 133057014022256) (lf 1466419)) (node (lf 12685107381) (lf 3195205) (lf 12685107381) (lf 12685107381))) (node (node (lf 1237015) (lf 1728595) (lf 113260167282716) (lf 1237015)) (node (lf 15637815465) (lf 893029) (lf 136351656640566) (lf 15637815465)) (node (lf 12685058227) (lf 136905641320629) (lf 12685058227) (lf 12685058227)) (node (lf 1515697) (lf 3514795) (lf 1515697) (lf 1515697))) (node (node (lf 50029859676187) (lf 1540279456911474758) (lf 827422) (lf 50029859676187)) (node (lf 1417261) (lf 62129454243913) (lf 15436636262) (lf 1417261)) (node (lf 100617260679318) (lf 1990891) (lf 100617260679318) (lf 100617260679318)) (node (lf 1630279) (lf 3424627) (lf 1630279) (lf 1630279)))) (node (node (node (lf 581639) (lf 1663051) (lf 95667175669776) (lf 581639)) (node (lf 1466531) (lf 136903762043081) (lf 16241680498) (lf 1466531)) (node (lf 11879702701) (lf 132507057873069) (lf 15369715802) (lf 11879702701)) (node (lf 103916399648939) (lf 3260709) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1187857) (lf 13960339654) (lf 113259898847256) (lf 1187857)) (node (lf 127005875364007) (lf 23623073872) (lf 102266795671606) (lf 127005875364007)) (node (lf 133602945179827) (lf 1666395641519685682) (lf 133602945179827) (lf 133602945179827)) (node (lf 12685058205) (lf 3211591) (lf 12685058205) (lf 12685058205))) (node (node (lf 118207768879251) (lf 63228026216531) (lf 131951865233436) (lf 118207768879251)) (node (lf 58827831877675) (lf 2007269) (lf 117660227125306) (lf 58827831877675)) (node (lf 16443187381) (lf 66528306077785) (lf 16443187381) (lf 16443187381)) (node (lf 811075) (lf 3408231) (lf 811075) (lf 811075))) (node (node (lf 120407060603019) (lf 119311441649815) (lf 16107044894) (lf 120407060603019)) (node (lf 15906218155) (lf 136905372803303) (lf 16644595832) (lf 15906218155)) (node (lf 66524279021593) (lf 1925307) (lf 66524279021593) (lf 66524279021593)) (node (lf 98530627489893313900199942) (lf 3424633) (lf 98530627489893313900199942) (lf 98530627489893313900199942)))) (node (node (node (lf 900812294115631238) (lf 129206375243915) (lf 113259361976336) (lf 900812294115631238)) (node (lf 1482921) (lf 1558296054712647754) (lf 11677491246) (lf 1482921)) (node (lf 11879702673) (lf 62129722695729) (lf 15436914790) (lf 11879702673)) (node (lf 12550824107) (lf 3211569) (lf 12550824107) (lf 12550824107))) (node (node (lf 5570453523) (lf 5436465169) (lf 131951596797976) (lf 5570453523)) (node (lf 8486322021408760414342) (lf 63229100089443) (lf 117659958689846) (lf 8486322021408760414342)) (node (lf 1482805) (lf 134706483585203) (lf 1482805) (lf 1482805)) (node (lf 483375) (lf 3359067) (lf 483375) (lf 483375))) (node (node (lf 118209782145159) (lf 5973385299) (lf 11677319198) (lf 118209782145159)) (node (lf 129204361732267) (lf 1612345298024710182) (lf 126456320278586) (lf 129204361732267)) (node (lf 3825655859) (lf 1693419987324829752) (lf 3825655859) (lf 3825655859)) (node (lf 1859779) (lf 3285391) (lf 1859779) (lf 1859779))) (node (node (lf 1286173) (lf 118761685827734) (lf 11678277678) (lf 1286173)) (node (lf 1433647) (lf 9150634525732254580904) (lf 15369617486) (lf 1433647)) (node (lf 12416639145) (lf 208914994790460) (lf 12416639145) (lf 12416639145)) (node (lf 7896134315035445444742) (lf 3187075) (lf 7896134315035445444742) (lf 7896134315035445444742))))) (node (node (node (node (lf 1335431) (lf 14564270279) (lf 3441021) (lf 1335431)) (node (lf 1253521) (lf 66526426882073) (lf 1597603) (lf 1253521)) (node (lf 11812593830) (lf 15906726059) (lf 136353267253326) (lf 11812593830)) (node (lf 16711622837) (lf 3482023) (lf 16711622837) (lf 16711622837))) (node (node (lf 13624369291) (lf 6241787981) (lf 136349106503696) (lf 13624369291)) (node (lf 1026919682631073954) (lf 6241869853) (lf 11677769774) (lf 1026919682631073954)) (node (lf 16174686377) (lf 132506789224625) (lf 128658296356966) (lf 16174686377)) (node (lf 4094074909) (lf 3244351) (lf 4094074909) (lf 4094074909))) (node (node (lf 14161436819) (lf 132505178595473) (lf 100066027552796) (lf 14161436819)) (node (lf 11879653543) (lf 8929260084949279064226) (lf 128655075131446) (lf 11879653543)) (node (lf 7852204085) (lf 7852679221) (lf 7852204085) (lf 7852204085)) (node (lf 1432176570965278750) (lf 3440993) (lf 1432176570965278750) (lf 1432176570965278750))) (node (node (lf 14563877015) (lf 14564368533) (lf 13825064990) (lf 14563877015)) (node (lf 129205167022219) (lf 127008761233574) (lf 13826023502) (lf 129205167022219)) (node (lf 101167352135846) (lf 136905574121656) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745097) (lf 3506545) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1597579) (lf 15638077641) (lf 3383707) (lf 1597579)) (node (lf 811043) (lf 5973286937) (lf 15436374118) (lf 811043)) (node (lf 62125695672337) (lf 7584194667) (lf 131955757547606) (lf 62125695672337)) (node (lf 1531963) (lf 3178789) (lf 1531963) (lf 1531963))) (node (node (lf 5301854225) (lf 8707854109071898132620) (lf 100065759117336) (lf 5301854225)) (node (lf 100616656707719) (lf 121510666338460) (lf 131953073193006) (lf 100616656707719)) (node (lf 92484965266054652776169490) (lf 64329148555347) (lf 136355548954736) (lf 92484965266054652776169490)) (node (lf 12685107373) (lf 3260741) (lf 12685107373) (lf 12685107373))) (node (node (lf 47830836387863) (lf 63227757764691) (lf 117658213859356) (lf 47830836387863)) (node (lf 15637881001) (lf 1876195) (lf 12482797626) (lf 15637881001)) (node (lf 12148170901) (lf 136905641074869) (lf 12148170901) (lf 12148170901)) (node (lf 12617973936) (lf 3162467) (lf 12617973936) (lf 12617973936))) (node (node (lf 102814874558611) (lf 1540279456911474710) (lf 1875998) (lf 102814874558611)) (node (lf 4094042157) (lf 62129454243881) (lf 15705071722) (lf 4094042157)) (node (lf 1515577) (lf 1990875) (lf 1515577) (lf 1515577)) (node (lf 56630151028807) (lf 3252619) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 11208417415) (lf 58829979623499) (lf 100065222246416) (lf 11208417415)) (node (lf 1859747) (lf 977398781112287384) (lf 16644333688) (lf 1859747)) (node (lf 132503030849709) (lf 1080994218402152620) (lf 128657491050586) (lf 132503030849709)) (node (lf 12685107379) (lf 3309861) (lf 12685107379) (lf 12685107379))) (node (node (lf 14027202705) (lf 13893189830) (lf 117657945423896) (lf 14027202705)) (node (lf 127005338427527) (lf 23623041104) (lf 12214362166) (lf 127005338427527)) (node (lf 102816619585683) (lf 1666395090623021106) (lf 102816619585683) (lf 102816619585683)) (node (lf 12684992669) (lf 3277139) (lf 12684992669) (lf 12684992669))) (node (node (lf 100615582834823) (lf 102157552558725185994768402) (lf 136349911810076) (lf 100615582834823)) (node (lf 90067113590792198824411146) (lf 57731273482311) (lf 119859250413626) (lf 90067113590792198824411146)) (node (lf 16443220149) (lf 1693419988130267224) (lf 16443220149) (lf 16443220149)) (node (lf 1630403) (lf 3359083) (lf 1630403) (lf 1630403))) (node (node (lf 120409073885339) (lf 118761685926086) (lf 16241279006) (lf 120409073885339)) (node (lf 12685025453) (lf 136904835915945) (lf 117661569302606) (lf 12685025453)) (node (lf 12416639157) (lf 1794235) (lf 12416639157) (lf 12416639157)) (node (lf 118211393167559) (lf 3449251) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 900812294652502150) (lf 129207314800843) (lf 117657408552976) (lf 900812294652502150)) (node (lf 1876137) (lf 1558296054712647706) (lf 13087653934) (lf 1876137)) (node (lf 16174686383) (lf 1657386792527921232) (lf 15705350250) (lf 16174686383)) (node (lf 12550824091) (lf 3162419) (lf 12550824091) (lf 12550824091))) (node (node (lf 12013707411) (lf 7583965261) (lf 136349643374616) (lf 12013707411)) (node (lf 1384489) (lf 106993846205060452603936802) (lf 119858981978166) (lf 1384489)) (node (lf 3825639475) (lf 16309313715) (lf 3825639475) (lf 3825639475)) (node (lf 483359) (lf 3440987) (lf 483359) (lf 483359))) (node (node (lf 963853893275631750) (lf 14564368595) (lf 12214255646) (lf 963853893275631750)) (node (lf 102815948431499) (lf 128108608413863) (lf 128655343566906) (lf 102815948431499)) (node (lf 101717107957927) (lf 136905641238745) (lf 101717107957927) (lf 101717107957927)) (node (lf 11953940565911115726914) (lf 3375473) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 10478164998020038606860) (lf 118211594469526) (lf 12214255651) (lf 10478164998020038606860)) (node (lf 97318524510375) (lf 9150666052578913616040) (lf 126457662455886) (lf 97318524510375)) (node (lf 12416639129) (lf 208914994659388) (lf 12416639129) (lf 12416639129)) (node (lf 8486466154191170060422) (lf 3219847) (lf 8486466154191170060422) (lf 8486466154191170060422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ca299c20d03d5 0x81411945358472 0x103c1e94537846e 0x14bc148843c8a73) (w 0x14ee1fb83f4887b 0x14f61fa83f707c5 0xfdc1e3453f864a 0x150e15b854187ea)) (q (w 0xbac1ab454586b6 0x152629c83f08a8f 0xe5a2a5c2450821 0x77c04c83b10782) (w 0x8d41158532872f 0x14ce20783de8763 0x8d229fc53f0a8d 0x91415b454d8472))) (q (q (w 0xec61d882368a9f 0xf4a1cfc3fd073d 0x14f419043d38a66 0x14ce18782eb06ba) (w 0xb8a29ec1170209 0x10141e24551816a 0x155615a85538806 0xf2a1c5c38b0801)) (q (w 0x6ec2304557879a 0x1c403a80128377 0x1d620783bc80e3 0x1c426b43bd8786) (w 0x4a038c4d1090a 0x1cc246c4e9091a 0x1c6038807700de 0x1de26884850025)))) (q (q (q (w 0xeea242c0b50205 0x103c1dc43bb87ee 0x12e424080128773 0x12e606d81048903) (w 0x13a625e82830999 0x100a2acc3b90785 0xf2c15a4403880a 0x122c05343898712)) (q (w 0xeac0ef448b8a12 0x14260e1845c8757 0x70422f455b8932 0x15762ad81c1838a) (w 0xe1604c83850731 0x41a1ccc11f039d 0x158608f855f816a 0x11aa2b1c1f90469))) (q (q (w 0x7fa2b2c47704aa 0x6fc24d41ff83ae 0x6f4230456788ba 0xb920dec567038a) (w 0x2d408442e5816a 0xddc1b885648ad3 0x75c0ee82e68acb 0x15b617582da8ad7)) (q (w 0xc922b7c47108ea 0x11d4175856f07a6 0x127c00943d388e2 0x1224009447d88fa) (w 0xaf4239448989ce 0x53c02544e788ee 0x53e1e984788097 0x2ea1e9c0e10209))))) (q (q (q (q (w 0x83c17e40bb8122 0x4ea2b7c32b0652 0x41a2b8c1510676 0xd9a2b9c0ab0232) (w 0x92a2bac2d105aa 0x8d411b820d0456 0x92e1c383e48457 0x6321c3c40f07ad)) (q (w 0xfb20c6c09b0142 0x103c1f443d787ee 0xca4116831887cb 0x27e04f80cf065a) (w 0xf7a0fdc1fb0469 0xe2c1f443ed87ca 0xc6616983188717 0x4121f4c40307e5))) (q (q (w 0xa441ad440f81b2 0x15e61a284788aef 0xfc22bdc40507d5 0xf522bec33307ca) (w 0x7fa1f5c3eb080a 0x100c1f04205840a 0x160600c82348aff 0x81611b82050465)) (q (w 0x73a2c1c0f101d5 0x26c04e81270372 0x161e1a2837e8b0b 0xb1a0b8c1710aed) (w 0xdea163c097059e 0x15041ae4589855a 0x38c082458b8572 0x163e08f84748b1b)))) (q (q (q (w 0x164607980f70209 0xf622c9c0c70209 0x5f40e743d9880a 0x914175858a880b) (w 0x165618783808b17 0x8da2cbc30f0645 0x5541a8459983f2 0xd920aac36506d6)) (q (w 0xbea2cdc2e90686 0x16761b28369019e 0x4a2cfc0e50211 0xb12215c4330856) (w 0x81c0fe42c5859e 0xabc0f482b083fb 0xabe1e683e683d3 0xac61b280cf06d1))) (q (q (w 0xc02219c13302d1 0x156415b45a1861e 0x1b415045a384e2 0x150c1ae45a58436) (w 0x169e17585438522 0xaca2c9c5930211 0xf2a2d4c29f077a 0x8ec18f42af855e)) (q (w 0x16b614882b28b57 0xefa1d9c3b303bd 0xe021dfc3f507ee 0xf2e1e583cd0816) (w 0x2ea0c1c18306d5 0xf360b38169002e 0x6f40e181390931 0xfde1de82b487eb)))))) (q (q (q (q (q (w 0xeee1e383bb04dd 0xc7c2d7c57f06f5 0x88e11182328b63 0xdac2d9c0c905f5) (w 0x9fc02c82988b6b 0x15041ab429984ee 0xfd61fa845c8b6f 0x9da2dcc1a3039d)) (q (w 0x2a416c45bb83f2 0x16fe0c084988b7b 0x6041b445098a12 0xb1e0ee82c68b83) (w 0xb1201fc03f0095 0x25409d404b812e 0x9660ed82588277 0xb22162c2d506a1))) (q (q (w 0x76c12d4097812e 0x3ae04980ea84b7 0x2f2074c09301d1 0x76411240bd8122) (w 0x89616882fa83b3 0xc5a164c2d105fd 0xb4417e42fb85a6 0xbfe04a857085fb)) (q (w 0x7f218bc0930b05 0x23409741fd83ae 0x4be0e98256811b 0x7d206bc08b01ad) (w 0x23c16041d383a2 0x95e04782be83eb 0x2047c08f0585 0xe3c04c40018706)))) (q (q (q (w 0xb061c88098857f 0x262161c3930131 0xe9c0e34099872a 0xd461d681de838f) (w 0xe320efc3af03bd 0xff41e743838752 0xe3e1fe839a871b 0xd42160c3ff0581)) (q (w 0xfbc161435187fe 0x2661ee80988587 0x20efc3dd03bd 0x24400940018782) (w 0x24e04980128123 0x4a04ac0950025 0x123c009439188b6 0xe5624a80128727))) (q (q (w 0x4a1cdc4930025 0x125c00943a78886 0xeb624880128753 0x29a009c4130025) (w 0x340534007800e 0x4600880a6801b 0x7d2053c487014d 0x75412b41f583aa)) (q (w 0x23e0ea808e84af 0x95a0eac2cb03e9 0xb2c04741f58596 0x12e0ee804a811f) (w 0x29a04bc2cf012d 0x11941c840a789d6 0xb2e276839284af 0xe6a167c4f30729))))) (q (q (q (q (w 0x112c1d3439189e2 0xe5627a83a88727 0x4a1cdc4ef0759 0x1c04a40138836) (w 0xbc25043a7801a 0x8041cb43a9882a 0x600083a08403 0x9621d0c2a70b49)) (q (w 0x15fc1be4259808a 0x44003847c875b 0x100c1ea43af801a 0xf3e0e185be8783) (w 0xc3c25683750935 0xf761bf837b034a 0xe5a1f7c2bd0959 0xda2188c3130622))) (q (q (w 0x6041b543fd8686 0x1b4153829e87ff 0x106e0d881bc8827 0x9fa221c3750379) (w 0x12a41d7444b83da 0xc940618358875f 0xc3c1bd445b85e6 0x9dc022825a88cb)) (q (w 0x7d4199425b84fa 0x12b41b684b0890f 0xcc401e812e891f 0x154c159403d8666) (w 0x1192248c37f025f 0x8241714465868a 0xeec159449385ce 0x125609c81668777)))) (q (q (q (w 0xd9a24bc2ad0569 0x6040e744a98686 0xa5414981ea89d7 0xafc1c780d689db) (w 0xdec2cd831e89df 0xf1420183c90496 0x13d60bd836889e7 0x60a2b8c1570589)) (q (w 0x274162418385ee 0x8e41c44583844a 0xef4150459b8816 0x8e419543bd8566) (w 0x13d61a684f48b4b 0x73a2dfc2af0569 0xe3415f45c3835e 0x7e4170408f811e))) (q (q (w 0xb06160839c8b8b 0xe7617c82f50175 0xc8a2e3c2450569 0x172e15a85c9855e) (w 0x96e0f381f704b5 0x88e11181fb08f9 0x9fa2a0c5410565 0xd441da427f849a)) (q (w 0xc7c15782b686a3 0x17360f6854c876b 0x16ea2a6c54d056d 0x173e0fc827d008a) (w 0xbc42dbc5b7056d 0xabc19245d18486 0x1756122854f0ba7 0x9b22ebc25504dd))))))) (q (q (q (q (q (q (w 0xefc1ac426d84aa 0x17661b884b0877f 0x12b22edc12d02cd 0xe042eec30f0886) (w 0x177e15983c50806 0x178614084af0546 0x73a2f1c3770379 0x21422245e58216)) (q (w 0x9141bc841507ba 0x73c08583250642 0x100c2f085e78346 0xacc1e483c50496) (w 0x12bc2f184a50546 0xd8e1b182e90502 0xf2e15683cb0565 0x17862e181ad075d))) (q (q (w 0xdfc1878345091d 0xacc1e284030702 0x68c20d8445055a 0xb2406680cf039e) (w 0x84414084af0966 0xd0c1ee436386c6 0x99416243dd86ce 0x12622f4c367091f)) (q (w 0x11741fa81c302ce 0x4ac05085e887eb 0x12ba2f5c1cf010a 0xacc1e2840307ba) (w 0xa042f58445055a 0x92c2ee832287bb 0x1054122854f0792 0xa0425783dd024a)))) (q (q (q (w 0x153a1eec1cf0216 0xeba2f5c2450b92 0x17ac20a81250242 0xd341b684ad061e) (w 0xa0425783dd06ce 0xf761b181cf0216 0xf1420184a906fd 0x106c22282ad0566)) (q (w 0x1242254c2810346 0x12a41ee4491855a 0xe5a1b1c50906c6 0x90c17983490352) (w 0xc841bd8381047e 0xf1412584030646 0xab409e82b30792 0x2140908445075e))) (q (q (w 0x129c2f58415024a 0x1774085847b093a 0x90e2598281039e 0x177a1cbc2eb0a7d) (w 0x68c20d8445055a 0xdfa121c2810486 0xc441d282a90356 0xd6c22d81730132)) (q (w 0xf1c12584030a76 0x153c0df83c9078a 0x1054216845d048a 0x129c03e80850106) (w 0x1744189847b093a 0x5740464173868a 0x7d4198833304a6 0xe1415f83d1073e))))) (q (q (q (q (w 0x694179815d8622 0xd5c2a3835b034e 0xf94201853b06fe 0xacc1e183c5078e) (w 0x17440b98445055a 0x11ec24e84a7068a 0x12ba0b9c313061e 0x35424d41f58486)) (q (w 0xe140ea83710606 0xd241d583b3071a 0xbcc178823f0696 0x14ec190832306b6) (w 0xf241e383870496 0x11ec24e84a70786 0x3562588533061e 0x14ec1ad83450bb1))) (q (q (w 0x10540de854f078e 0x8fe0b78281010a 0x1684181821901ad 0xe341c783b303aa) (w 0x6a40d282bf070a 0xc441b68381095a 0xd141a583490962 0xd6c17582f305e2)) (q (w 0xe1c201853b06ba 0xacc1e183c5078e 0x129c11f8445055a 0x5bc140847b093a) (w 0xe0418e835c81af 0x6ac155838083ab 0xe1418883a50766 0xd2c1a480ed0132)))) (q (q (q (w 0xd6c1d782f305e2 0x14ec0bb817d06ba 0xf141e384990806 0x11742a781bf0386) (w 0x129c03e8085082a 0x2660b7847b093a 0xd8c25980d703e9 0xd2418840d7895e)) (q (w 0xbc40ae41f58696 0x6a40d381a505e6 0xdec1ad83570a8e 0xf941a2837f08ca) (w 0x14ec1e284030786 0x4fc243415d878e 0xc3c1d58311071a 0xdf415482ab05e2))) (q (q (w 0xdfc1ad83570a8e 0x100c1e183e5068a 0x4fe1e3853b078a 0x5ce1a2817306f5) (w 0x866179817506b9 0xd0c11fc5e706fd 0x92c1b5836905d2 0xacc1e284030792)) (q (w 0x12cc0b985d88487 0xf1420181bd0486 0x5ce06b84af0566 0xf141258403047d) (w 0x158c05d423f8792 0x128c0b4816700ba 0x10b41d782850262 0x128420a80870242)))))) (q (q (q (q (q (w 0xad411c823b048a 0xba40668343047e 0x70c24c836b06d2 0xdfa11fc45d037a) (w 0xbcc1aa8311034e 0x92c20183250646 0x91415a83c9078a 0x20c0438445082a)) (q (w 0xa241468291085a 0x73c085823f0966 0x8fe23d849d094e 0xcca121c3fd06fd) (w 0x16c096822307de 0xfd40b581670962 0xdac1a184ab0192 0x128c24c82b10306))) (q (q (w 0x6f414281c30bc2 0x1054043842d08ba 0x8e411d82450942 0x102c1f28557056a) (w 0x72c0d182430802 0x7d41c04183847e 0x2fc1e2840306fe 0x6f412285e1056a)) (q (w 0xa442168087082a 0x72c0c184b3051a 0x129c0b9823f0346 0x35c257847b093a) (w 0xa8c2f184a481af 0x35425640d781ae 0xd6c1a284b106da 0x75206ac3c70a76)))) (q (q (q (w 0xf1c06a84030a76 0x5fc2ad40d5878a 0x5742ec849a82e7 0x35404c8445034a) (w 0x11ec24e84a70566 0x1424259816f095e 0xf3c25940d581ae 0x111404c818388ba)) (q (w 0x35c25780d5055a 0x26414881828133 0x26606b8173085a 0x11600b80450121) (w 0x105a06ac2910999 0x3424040d7805e 0x16a20c1c4c30022 0x1c0c141d5854a))) (q (q (w 0x88e08f81068307 0x8fe08383170211 0xdec15c830d0b49 0xfcc1fd84030aae) (w 0x94e12f82588487 0xb6a0c1c4c30305 0x2f212cc35d0a92 0x6b40c1425f8192)) (q (w 0x2a40844289835e 0x5542c1859c851b 0xaa607a810482ab 0xaae04d81170add) (w 0x412158c3eb0665 0x10c04a42b9864e 0x97e17a825e857f 0x422178c0b502d5))))) (q (q (q (q (w 0xc82179c0930122 0xda41748343075a 0x15d4292431786d6 0x7441a881d2863b) (w 0x74e1f4837c83a3 0xd14148824306b5 0x82610481fe864f 0x11820ffc20703fd)) (q (w 0x1042103c419005e 0x1072018c0310066 0xb60188467005a 0xa82018c23b0769) (w 0xb3a019c2a507ee 0xd26291800d000e 0xd2e08c8115000d 0xd4608c8115074d))) (q (q (w 0x42075c0f301d5 0x1c03b435588de 0x95a1b1c4db001a 0xd54237800d000e) (w 0xe3e0c181c3071b 0x40a0ddc1bb08bd 0x3400380930122 0xf4c12b439f814e)) (q (w 0xe942378006874b 0x70c1aa81830386 0xa0c2d443558306 0x5fc2078354874b) (w 0x5ca1aac189030a 0x5ce1aa817f0382 0x6ec0e181bf0969 0x5ce0bf817306ab)))) (q (q (q (w 0xca1b1c01106c5 0x4412b40338436 0x70c237834b001a 0x6140bf81150306) (w 0x5fc2ae81730312 0x60e008839e82e7 0xd620c2c0b30211 0x74c1ac41898afa)) (q (w 0x40c0af81a083a7 0xc3c17581d282bf 0xcb4116831883a7 0x664081439f8652) (w 0xd6e2a0835a8757 0xe921d6c53905b1 0x91428143a584aa 0x16fc19243b5847a))) (q (q (w 0xf4612285a6879f 0xca1eec2a50891 0x2cc0b643e98476 0x61c0c5800687d7) (w 0x26419384b087df 0x5cc0b7842d0966 0xa8c1568450864f 0xfde1a2842487eb)) (q (w 0xff6148834506b5 0x41a20ac37501d1 0x38424040ad815a 0x464053441b820a) (w 0x12040e18256885b 0x13240e1847488a3 0xa442bc835a88b7 0x12fa23dc47908ee)))))))) (q (q (q (q (q (q (q (w 0xdd4239448186ee 0x126614885ea890f 0x41a24dc597090d 0x45c1c6449d802e) (w 0x8442d944a78236 0x16d2254c36706d2 0x12a4162826503ce 0x5141138200896b)) (q (w 0xdec18f80ef0186 0x11720a2c32106fa 0x3fc0b34201805a 0x130e11d82b4844f) (w 0xc82264c40b0aae 0xe642ae450985d6 0x121a0a5c1310296 0xdac23c453f861e))) (q (q (w 0x11ca2a0c2810506 0xa8c187846b06e6 0xad22a4c37f06fa 0x11cc041837307ea) (w 0x92c2ab831f061e 0x9142a484090816 0x15261a181a305d2 0x1556156855506fd)) (q (w 0x6dc19584410472 0xbe41c680fb01ee 0xd0c0d1854908ea 0x3341c640f782ae) (w 0x21c20845498242 0x157207bc0f70ab7 0x65c0cc81670206 0x55c1c681b90192)))) (q (q (q (w 0x16ec112436186c2 0x8922b1c1e704c2 0xce413b85bb03ee 0x130c2338563058a) (w 0x26c07d832b08ea 0x8e4142846906c2 0x102c2ab82b50566 0x21422082ad06fe)) (q (w 0x55c1a181a30a92 0x3de07b842906be 0x59a13bc1810b85 0x83c16443398302) (w 0x158e0c7835486c3 0x15f61418285087d 0x4ea21bc291086d 0xcf60a8833d008e))) (q (q (w 0xae610782b90449 0x10de2be84370a25 0x59a2c1c11d0821 0xcf40b4459d82a2) (w 0xe2c1be433d84f6 0x10a414884788717 0x2cc02f45a1837e 0xdfc11481de8b4b)) (q (w 0x64c0c883b70606 0x15ec2018333007a 0x139c16c83d507b2 0x59c05480b508e2) (w 0xdcc17f847708e6 0x11a419e805b06de 0xba414782850516 0x6042e083ff0686))))) (q (q (q (q (w 0x118c23684290b42 0x158c0df818f0502 0xf0416c403d8536 0x64e142843a8323) (w 0x77e08a8591039d 0x4742088245079d 0xe640e784750216 0x91407b84108453)) (q (w 0x3ec0c140f7856a 0x3dc23a82f90656 0x102c2ab82b50472 0x68c0e5815706fe) (w 0xd0c23782a30452 0x17041ff818105d2 0x10a4140829108f2 0x10c09d428b88d6))) (q (q (w 0xe32147c16b02ce 0xa2a14dc28f0156 0x6f40df8563007a 0x9f4234403d831e) (w 0x82c1ff84790506 0x6ec03282810426 0x82e01e81bf031e 0x5ac05580b30039)) (q (w 0x21c0b980650416 0x63c0dd803d037a 0x9ec234401d837e 0x9ac2e084790506) (w 0x5a4034803f04c6 0x166c195403f8502 0x6e415680fb06fe 0x47c1cc81a302ae)))) (q (q (q (w 0x1552032c3430882 0x8a2034c3430346 0x11d41228069055a 0x11e417485c100ca) (w 0x16423482830a82 0x1044220801d007e 0x5cc14080870106 0x6f40df81bb007a)) (q (w 0x91424b401d831e 0x21c04184110882 0xfe02c8468807b 0x1960db81b50719) (w 0x1a609381230719 0x6ee0c581870719 0x82e147819702cd 0x82c2ae83ab06a9))) (q (q (w 0x98e06481068453 0xae411a427b819a 0x76429b42098412 0x70c23941d983ca) (w 0x60c06c815e84fb 0x57e0e7817d02ee 0x25a145c1f30b45 0x76c022409783ba)) (q (w 0x76e1398252808b 0xe9a0eec2d10b65 0x1741f542538022 0xcf62ba84a884e7) (w 0x7d2188c2cd0621 0x29c12941f5859a 0x96e14a825a84a7 0x52a14ac0a30555)))))) (q (q (q (q (q (w 0x164c104414b829a 0x23401080008413 0xa7401d80510286 0x175c19b8331053e) (w 0xd8a000c2bd04aa 0x3ac080402189b6 0x14612a81d48077 0xaca046c1570305)) (q (w 0x3ae1fd82ad0aae 0x50e00e81a50795 0x139c151836f08d5 0x14e42ab82d90566) (w 0x11e41ae83f107f6 0x1940e7816f0302 0x2a405a80ab08e2 0x6f42b1801d020e))) (q (q (w 0x50c22082e9031e 0x73a0eac1bf061a 0x1940c1829d82ee 0xc542b9806588de) (w 0x158c0a1844103aa 0x6f4195830d065a 0x7560df8239031e 0xaae0be81770305)) (q (w 0xcac166c3070209 0xc62183c18f037a 0x2ac0c141e583ca 0xba41cf4315820e) (w 0x73c0a68168866f 0x15ba1b1c2ab0306 0x28c07a859109d6 0x41c05a8573020a)))) (q (q (q (w 0xb4416983288147 0x158c05182aa81eb 0x6fc0c781bd08de 0x3cc24282948557) (w 0x2ac2b742d381f6 0x11bc083837f816a 0x63c08381bc874f 0x7960f282fc8757)) (q (w 0xe9c05a832d060e 0x73c16983ab0156 0x6fc2b1818f037a 0xb3418c43078556) (w 0xb4c1d38307045a 0x6fc2b182ab039e 0xa6a116c18f037a 0x6fc0c781bd0146))) (q (q (w 0xa6e2b1822d0302 0x7cc12b805b08d1 0x41423384e701ca 0x11c412382db05b2) (w 0xba417a80a90112 0xd9c0b3801700ce 0x5340da83630b82 0xa6c04e80a102ae)) (q (w 0x7415b83c30a72 0x6f40df846f03aa 0x8b40c081cf031e 0x50c220429b8ac6) (w 0xbe418680fb00ca 0x6f40df832d0656 0x8b40c081cf031e 0x28c1c640658ac6))))) (q (q (q (q (w 0x6fc0c781bd05f2 0xdf2155c563045a 0xca41b3830d0686 0xd041b781da85a7) (w 0x59c05482d90576 0x55c0a684f506c6 0xbd415584710142 0x100c16982e905f2)) (q (w 0xadc1e183c50a72 0x73c0d180650536 0x6f4237822d0302 0x740df818f03aa) (w 0x2d419e40658ac6 0x93415d834083ab 0x8b62b9801083b7 0x7542b985910119))) (q (q (w 0x1940c781bd020e 0x158c0c0831d09d6 0x7540b5408d86a6 0xb8c24982c88537) (w 0x4fc0a3808e8557 0x23e1e3853b0a8e 0xd740f780c303e9 0x92c29d856d064a)) (q (w 0xf0c1e483c70a72 0x7415b85b70062 0xbac22c84630152 0x2d4238808d08f2) (w 0x11d411d8563020e 0x11da018c1bf00ca 0xc4233413f8af2 0x155c2a64031837e)))) (q (q (q (w 0xd7412c83fb03da 0xada0a3c2eb003a 0x14e42ab856d0b9a 0x7be00e83f107f6) (w 0xc4c1e1808f0759 0xab40a182b3061e 0x50e175801d034a 0x92c043854b0649)) (q (w 0x86406183c90852 0x7bc15681430566 0x11b422c8463003a 0x30e0a382eb037e) (w 0x43c1878379011d 0x92c16c8325063e 0x16dc1e183c90a72 0x10a4122854f02ea))) (q (q (w 0x110404280830822 0x1164231801d0186 0x2a417581bf08da 0x2d4238808d08f2) (w 0x158c0328475020e 0xc40a38031037e 0x2d423a847908e2 0x158c0df81070152)) (q (w 0x63c0de808d00ca 0x19617a83668063 0xef2046c18f0379 0x9142c1408f854a) (w 0x30e0468031037e 0xffc014828d029d 0x7e413a8257044a 0x158c0df805b03ee))))))) (q (q (q (q (q (q (w 0x464061831b0216 0x43e0f6808d0062 0x7b408785a308d1 0x1342c082350466) (w 0x43e0df80c3003a 0x2a40a8833d029d 0xc6c085816b02d2 0xe340bb82f10186)) (q (w 0x6fc0188119022a 0x7b40a1c563011a 0xada087c10f046a 0xb942384147803a) (w 0x50a0bac1ed03e6 0xba40ba8271009a 0xf241dc824b064a 0x740df81470786))) (q (q (w 0x234018810b0ac6 0x87418541438186 0xb1c0b3847301fe 0xd340a884ed061e) (w 0xbac23c836707fe 0xc9417482e508e2 0xf242f5824b061a 0x16c12b800f0a9e)) (q (w 0x30c085801d00ba 0x5dc08e841108de 0x23408c8115071a 0x5d62b181bf0062) (w 0xba4175836708f1 0x7be1b9846a834b 0xc941f38557028d 0x11c40a881a503e7)))) (q (q (q (w 0x30c08582f102d2 0x46408a838d02ee 0x158c0df8031011a 0x167c09a8096834b) (w 0x11c405a82e302ce 0xba41ff847905d6 0x153c1e4824b064a 0x16c0ba825704ea)) (q (w 0x50c23481a500ba 0x1044061810b003a 0x4541c68177023a 0x6fc018808d0232) (w 0x167c04b41438ac6 0x43c0a18466834b 0x76c16c410f837e 0xf7c1dc853904de))) (q (q (w 0xbac0ba832508d2 0x2d40a7847103da 0x5a40b3804d0152 0xc6c085801d026a) (w 0x4541c681770186 0x158c018808d0232 0xd5a0a1c1bf08f2 0x14ec13782d9065e)) (q (w 0xf7c1f183b90a72 0xbac0ba832508d2 0x2d40a7847103da 0x42c2b1801d0152) (w 0x30c18d808d0062 0x53e02681bf08f2 0x95a0a3c0c3028d 0xb9404b80190b3e))))) (q (q (q (q (w 0xc9417584710556 0x4cc0a383c90496 0x30c085814f02ce 0x158c08a838d02ee) (w 0xc408c836108f2 0x11dc046810f0636 0xbac0f94133837e 0x42c09982f108e2)) (q (w 0x4541c681770186 0x6fc23c85630232 0x11c2099c08d0062 0x59c1a180b5072e) (w 0x11e409981350286 0x5dc061810b003a 0x23408c8115071a 0x762b181bf0062))) (q (q (w 0x19c14b827502e9 0xae41a783ff041a 0x59c05a80ff03aa 0xc6c00e810f02d2) (w 0x46408a838d02ee 0x158c0df8031011a 0xd9c17481f2821f 0x42c00e810f02a2)) (q (w 0x4541c681770186 0x6fc018808d0232 0xbac298401d8ac6 0x4417940c38a52) (w 0x464053834b001a 0x44165410f822a 0x46408a834b001a 0x50e28e81770267)))) (q (q (q (w 0x1c00680110729 0x5dc0c081478a4a 0x17aa0a7c0cb022a 0xd142884175861e) (w 0x23400e858e83b7 0xf2a00ec1bf0062 0x47c2c64031861a 0x23611180c9073e)) (q (w 0x3640c6825f0205 0x6fe148835a831b 0x11ac151837108f5 0x7ce00e846106ee) (w 0x14f20fac40f0375 0x6ec0f941f781b2 0x5cc214816f03ee 0xe7a0ddc01d08c2))) (q (q (w 0x7e608180c906ea 0x170c0d6808d0719 0x11840dd8399023e 0x6b4116408d803a) (w 0x47c07a815f035e 0x59c055802082bf 0x740e481b5036e 0x8660b181068377)) (q (w 0x10c08f81bb0732 0x13720ddc04102be 0x41c26980b50516 0x87600e8239048e) (w 0x58c1cc81a30795 0x41c08f832b061a 0x6ec2248089043a 0x10c426a811f050a)))))) (q (q (q (q (q (w 0x134020805b02be 0xa220afc01d00a6 0xca0ddc39904f6 0x38c263848100da) (w 0x22412381050976 0x8e40e1844706aa 0xa240cc81f88067 0x7e60b983990b86)) (q (w 0x57c1aa811f0066 0xf2a019c08d0386 0x68c14482f909d2 0x1560b980550732) (w 0xa2417c80d50795 0x133206ac3990346 0x61c1fa821d87fa 0xdc41c784cb06ee))) (q (q (w 0x3540b780cf031a 0xcac1868055085e 0x70c2238033065a 0xd5408f849d011a) (w 0x61c10e403382be 0x12fc06782a3071e 0xdd41bb80d9073e 0x684217816f0996)) (q (w 0x6c4041839906e2 0x47c0af83550066 0x10c020808d0386 0x15608f82188067) (w 0x7a06ac11f0145 0xa4c2e0401f8426 0x83c12482fd03d6 0x941cf801f0072)))) (q (q (q (w 0x17c044810501ca 0x2ac007849d01ea 0x7e08f8107016a 0x13941bf82830061) (w 0x16403384d506d2 0x55c0da8449003e 0x1dc08380ab0042 0x47c24e80f5003a)) (q (w 0xcc02a83990346 0x6b418a401f81aa 0x1541cc80d5003e 0xd5200fc11f01ea) (w 0x1274019801f0836 0x7e04681c3023e 0x2340e181f906a9 0x47c0564031823e))) (q (q (w 0xe611e85428067 0x47c07a81e50add 0x414071811f073e 0x7dc1f78223016e) (w 0xa241cc811f01ea 0x2340e183550066 0x15612380888067 0xd1425f82a30485)) (q (w 0xba4148837706ba 0xdc426684cb073e 0x441cc818702de 0x10bc08f80f50512) (w 0x36404681c30062 0xcc1aa80e108a2 0x6c404f8398815b 0x27e1aa80d9023e))))) (q (q (q (q (w 0x15419680cf0375 0xc408f80ad013e 0x1561aa808d0386 0x12fc1a283bf0741) (w 0x133426581c306ee 0x33c008818706e2 0x6ec17481c302de 0x11441aa811f01ea)) (q (w 0x70c22384bb0066 0x131c08f839f011a 0x1541aa80e101b2 0xe2056c08d0386) (w 0x5bc0c384cd066e 0x27c1cc84170022 0x12ec05681b1010a 0x38406c845100aa))) (q (q (w 0x10bc1aa811f01ea 0xcc04681c30062 0xd542c6811f020a 0x6b40c14031823e) (w 0x3d41b14033835e 0xc4055801f023e 0x41c018811f0146 0x48c13b401f823e)) (q (w 0xd9c13285708063 0x49c17c84eb07fe 0x52c09c82530073 0x157401881810aea) (w 0xb1202ac01f037a 0xd9c046c26506e2 0x13ac0d6818107fe 0x1a40e283ae813f)))) (q (q (q (w 0x27c093803100d3 0x5a40b38017073a 0x6f42ae818100aa 0x10540d040a3803e) (w 0x25a056c00b0082 0x17c13a82e106ea 0x6b41a68067015a 0x27c09380bb0146)) (q (w 0x5c1ce83ff06ce 0xc402a816902ce 0x7c2ae81bd0302 0x27e0e2825680ab) (w 0x166410081c50751 0x284056805f0052 0x5a400b80bb037a 0x28e04e855d02ce))) (q (q (w 0x28c0d080730111 0x27c23e40a3837a 0x73c09480a2813f 0x2b40b38017013e) (w 0x6b42ae817702d2 0x7c0de80a10296 0x2de03683a48147 0x12cc25284450946)) (q (w 0xeea067c1c50962 0x11ac23482550506 0xfd4067847708f2 0x164041837106ee) (w 0x1540b4804d0146 0x15740bb81bd0296 0x49c20240a3803e 0x35602c8168819f))))))))) (q (q (q (q (q (q (q (q (w 0x7c091812700d1 0xfc21440698146 0x15e424882910506 0xfe23c844108ee) (w 0xe32072c01f0885 0xdc41934123838a 0x6f40e284a50546 0x49e0348055003e)) (q (w 0x5cc09381f30851 0xeba02ac05502de 0x6f402a85c30246 0x15603480a3003e) (w 0xdc41cf80c90451 0x1540be81cf0136 0x7c2ae81bd01ca 0xd6a02ac0690146))) (q (q (w 0x152034c291055a 0x7e00f81bd06ee 0xc3c15e819106f9 0x14941a2852280ab) (w 0xe541a283488137 0x26c003800d0022 0x39605a82aa8147 0x170a091c13104a5)) (q (w 0xd142964127822a 0x1fc1c1840c8253 0xae0d4802b0b2a 0x131a03fc0ff039d) (w 0xfb4190414b84fa 0x57e15e82eb0666 0x63616183a30355 0x64622081c3088d)))) (q (q (q (w 0x6ae151837708d5 0xc8c1f38557056a 0x7c22d8411048a 0x12020ddc355010a) (w 0x155c0f5c2b50546 0x105c122832307ce 0x64404281bb0386 0xd5407783130352)) (q (w 0x7aa077c01f08b6 0x5240c641eb848a 0xc3c2cb837b0222 0x12fc1518111803a) (w 0x11fc1ba8377098e 0x92c20182450982 0x105c0f583c9078a 0x214077801f08b6))) (q (q (w 0x121a0a4c3550322 0xf1412584030222 0x116407782b50792 0x70c208824508da) (w 0xd540c880850292 0x70c0d5801f08b6 0x12fa088c3550292 0xddc0a4c46b0386)) (q (w 0xd540f5c2a7031b 0x13320fcc11103ef 0x4fa100c4cb068a 0x73a09fc2010386) (w 0x119a0c5c18b0232 0x35a100c4bb0386 0x70c26240d78386 0xbac1ac421388e2))))) (q (q (q (q (w 0x31416081128433 0x8ec2d583230227 0xc3c2c684c6843b 0x35c01a811d043a) (w 0x15740e1847f0982 0x4440d380ef0382 0xd5426183c90496 0x35e00f845b03f2)) (q (w 0x474187858d08e5 0x7042ae8411043a 0x92c08881a701de 0x7e41aa84c30792) (w 0x11b422c801f08b6 0x14fc1aa421d81ae 0x35e06b801f08b6 0x5cc06b85e50645))) (q (q (w 0x92c10e80350112 0x116c11d84c30792 0x44403e81a3003e 0xdc41aa40d783f2) (w 0xd540fa81ce843b 0x87409f41f58aba 0x10a209fc1a303ea 0x155c29d803d02e2)) (q (w 0x4fc1bd840b080e 0x7c22d81f508f2 0x4fe22f81f90346 0x104401e82450b91) (w 0x4fc085811d0112 0x1f400f845b0aba 0x9142e5413f8222 0x5c6085811d082e)))) (q (q (q (w 0x68c0448173039d 0x70c0b8811100fa 0x157400f845b027e 0x44c18f407d83f2) (w 0xc1410a85350646 0x41406980e3098e 0xe1c125807d006a 0x3bc0e083c30792)) (q (w 0x130423f8111034e 0x7e409f81c302e2 0xd542ae801f08b6 0x2f201ac0d70402) (w 0x7ec0c584510b9e 0xa1414884bd099a 0x105c0438107085e 0xad41408239048a))) (q (q (w 0x5c41e980350566 0x116c1aa813f0386 0x8040fc81a3003e 0x52a01ac55d01ae) (w 0xd403ec30f06ea 0xd600f845b06aa 0x7c22d807d06a9 0x2f61ba835480fb)) (q (w 0x133206bc1050ab9 0x17ac1488281062e 0x6ec0e18417085e 0xd400f845b0106) (w 0x73408e810b00fa 0xbbc10940ef8aba 0x12f41d983850b8a 0x1b412a82510056)))))) (q (q (q (q (q (w 0x25c26581490826 0x12dc1aa837106ee 0x1d40e184c108fe 0xd40a585950802) (w 0x904174801f08b6 0x92c19183210406 0x52c01a85950812 0xe3c09e810b017a)) (q (w 0x47420b8119022a 0x1f406b80ef0322 0x70c2ae801f08b6 0x3bc0c8835503d6) (w 0x7dc0c8402b81ae 0xc8a036c0d701de 0x1654204824b048a 0x474015841100da))) (q (q (w 0x116c2ae80d70216 0x52c03e8035003e 0x13242ca402b817a 0xd541bb81490546) (w 0x52c01a801f08b6 0xae0158201017a 0xad410a85350401 0xe1c2ab83050986)) (q (w 0x116c2ca84010816 0x34c03e8035003e 0xd5401580e30296 0xa8c0c6402b8aba) (w 0x71a015c3550056 0xc8c062810d0586 0x156c00e8245063e 0x100c2ca81a70352)))) (q (q (q (w 0x56c1e483c50496 0xc3c23684590056 0xdd42304035807a 0xd4243403d803a) (w 0xd6214801d08c2 0x11d2036c5650775 0xd601a807d803e 0x68205ec57f0b2d)) (q (w 0x10a2062c1b30262 0xd601a84410106 0xad41e4824b0935 0x117408680d7848a) (w 0x74230801f08ea 0x484092812281c7 0x38c042841081df 0xee40f88270821b))) (q (q (w 0x93c1a383c30622 0xeec24882b30796 0xbdc2348471050a 0x344026805d007e) (w 0x2fc057801b02d6 0x73c0d181af0246 0x1164231846f01de 0x4e423b801f08ea)) (q (w 0x110400e84610056 0x1840868089006a 0x60423d401b806a 0xac09c801b02de) (w 0x6e01a801d08c2 0xfe0d0837700f5 0x1c0be80af02cd 0xac01f81ad035e))))) (q (q (q (q (w 0x95c237801d08c2 0x6e12b801b021a 0x68407780e30821 0x118401581b100e6) (w 0x104201fc46f003a 0x118401580ef01ae 0x7c23a846f003a 0x18404440bf8216)) (q (w 0x16641f4846681a3 0x5a40b3805f0176 0x484092838d02ee 0xdd4235847301a2) (w 0x6840358079004e 0x74230802b017e 0xc00f847500c2 0xd400d803f0882))) (q (q (w 0x14fc23a401b8396 0xfe00e8461003e 0x11e41ff80f706d1 0x102c14082910aae) (w 0x5f401f83810796 0x68c0d681af071a 0x11d400e84610056 0xfe01a8441003e)) (q (w 0xacc0ae837108ed 0xfc27584790522 0x74230802b0882 0xd4236845908c6) (w 0x43400d801f08ea 0x5bc0c081f28037 0x4dc0d0804102d2 0xfe00e84610056)))) (q (q (q (w 0x16c234828500d9 0xe340be8169009a 0x4dc01f81ad035e 0x74230802b0036) (w 0x5bc0f9401b806a 0x3a407885c304ee 0x1184015800b06ea 0xfe00d8035003a)) (q (w 0x1b6148812f08c9 0x13b411d84f30985 0x16640f4822f08ce 0xa40128085006e) (w 0xbec02f812b001e 0x5c06380bb01d2 0x13ac0b4816701e2 0xac03684790302))) (q (q (w 0xfc01a806108de 0x6c0ce819906ee 0x11cc187837108ee 0x11d400e846106ea) (w 0x5c0b4401b803e 0x5a2012c139092a 0xfe00b80af0246 0x59a036c2af0b2d)) (q (w 0x11bc1c6812302f6 0x124042812a80f3 0x73c056826700c6 0x11841c681ad02b2) (w 0x1042024c01f003a 0x152408580638bd6 0x5a402480a104ee 0xa0423a801d08c2))))))) (q (q (q (q (q (q (w 0x7c1b380c90b82 0x42c09080628093 0x324024812304ee 0x11d400e846108de) (w 0xd9c2e08281003e 0x18e13a805e8093 0xdd404b82e70032 0x89400e846100ce)) (q (w 0x4dc24a80cd003e 0x8440b5801d08c2 0x6040e7816706d2 0x2ee00e8461035e) (w 0xd64198825d0289 0xf5c1ef840106ae 0xc0c1ed83870a76 0x116423184e705d6))) (q (q (w 0x11dc239830f08da 0x741b88460817f 0x100c151846481a3 0x15dc00f847507e6) (w 0xddc239857908d6 0x5bc1b8847706ea 0x60423c81730852 0x110206bc01d08c2)) (q (w 0x2fa071c085055a 0x9142a240bf8af2 0x35c01540ef8522 0x24007825681af) (w 0x83c106836a8013 0x436066810081ef 0x7423081ab0035 0x4e409882c48223)))) (q (q (q (w 0x7404684608227 0x9d41d88466811b 0x184047805f0436 0x1cc1518441006a) (w 0x684239846b00d6 0x2340ab837506ee 0xd9c132811302d2 0x95c140800908de)) (q (w 0x7423080d70056 0x28401f81668013 0xd9c132848f0226 0x11842378009004a) (w 0x2601580d7003a 0xd605c801f0679 0xe34066820b039d 0x59c09880250176))) (q (q (w 0xac06b835f006a 0x96004801d08c2 0x89201ac4a70205 0xe32030c211021a) (w 0xd405d806105ee 0x59c098800906be 0x74230802b01ae 0xf423940358222)) (q (w 0xe7423a8049061e 0x941af802b01ae 0x312012c009006a 0x7c0ea403d80e6) (w 0x24012835f01ae 0xb62004c0350056 0x82c27540258562 0x27406480cd092a))))) (q (q (q (q (w 0xffc06b801d08c2 0x16ba01ac0090056 0xc3c2208321054e 0x67c239846b0102) (w 0x42c07c837506ee 0x170c0d7826904d6 0x11840b380790226 0x7c23a80d7003a)) (q (w 0xffc17485c10686 0x12601a80090056 0x11a41f285650669 0x4b40b2827907be) (w 0x68413082df0642 0x6bc16284b50216 0x118423780a10b86 0x7c23a80d7003a))) (q (q (w 0xffc17485c10686 0x18623b80090056 0xe3409181ad0341 0x74230846f00c2) (w 0xdea01ac0350056 0x1cc2018441054e 0x5c190825707c2 0x67c0e781690216)) (q (w 0x11ac18780350336 0xdd41b8837708e6 0x11d406b801d08c2 0xba42e08343003e) (w 0x124004802b07fe 0x12d4058838c8013 0x11bc00f81af035a 0xac06b801d08c2)))) (q (q (q (w 0x1041b881a1006b 0x2409b816702d2 0xac06b801d08c2 0x68402081688013) (w 0xc3c0af4049826e 0x156175805480c3 0x11d41c680b108e2 0x118400f81af035a)) (q (w 0x2a40d1802b003a 0xd1402a4079868a 0x11cc03c847680ab 0xdd41b8819702ce) (w 0xac06b801d08c2 0x1f2040c00908f2 0x1f6004847905d6 0x14e408583df0641))) (q (q (w 0x2a418782d9039e 0xdd40b3847309ce 0xac040837101ae 0x57a046c01d08c2) (w 0xdd4239830f0bca 0x11dc004847901ae 0x74230808106e2 0x7c23a808d025a)) (q (w 0x334155407d80fa 0x44405a85510206 0x1f423880090636 0x11840158371012e) (w 0x7c23a8375003a 0x11dc2bc801d08c2 0x74230800906e2 0x1f605581068013)))))) (q (q (q (q (q (w 0x5a2040c1e5073d 0x2d40b3408d80b6 0x3c407f80e8811f 0xd405cc1cf06ea) (w 0x2406b801d08c2 0x2e4230403581a2 0x2e600480d7003a 0x100c2c382a703dd)) (q (w 0x11a4141854707e6 0x11cc2388257011a 0xe3403c80b1015e 0x6c40d684410af2) (w 0x11e405c81a301e6 0x35c00e8461006a 0x7c23a80090056 0x6a01ac0d108ee))) (q (q (w 0x59a00dc12b01c6 0xd601580d7006a 0x118401a819d0011 0xa41194035803a) (w 0x1e60ca81ce8053 0xac05880bf08e1 0x39c00f847501a6 0x2400e8461006a)) (q (w 0x2be068847706a6 0x2400e819d08c1 0x2bc00d81ce8173 0x35c05c81670332) (w 0x37c070801f0056 0x742308009006a 0x13ac063801a815f 0x35c0ce819902ce)))) (q (q (q (w 0xd406f80e1003e 0xac00e84610012 0xffa004c0af08f2 0x123c1b5401b8bd2) (w 0xcca057c367006b 0x4421540b98716 0x10e40038439001a 0x34003839a8177)) (q (w 0x24a05fc51f0022 0x1222049c011000e 0x13f4008800d000e 0x118402784d4818b) (w 0x441a440d18862 0x35e0e2800881a7 0x37e16a82d106c9 0xda2071c2a30569))) (q (q (w 0x38a073c34d030e 0x54425a40e3848a 0x54c0b340e9867a 0x2ac14740f3829a) (w 0x107411d842281f3 0xa0c297410d876a 0x44615a82b3048a 0x24e053800d0125)) (q (w 0x59a069c52301a5 0x1c00681218122 0x8ec2e984c2824b 0x4f61518518825f) (w 0xa3a09fc2a30841 0x48c1e641458162 0xc002807a8293 0x49612981248297))))) (q (q (q (q (w 0x35204ac0950241 0xda2090c179026a 0xc3c28141138226 0x441c941538a02) (w 0xe420acc00d000e 0x57600680070022 0xd9a0b8c2a30a2d 0x8642724173869a)) (q (w 0x4920c6c4dd09c2 0x262053c0a70022 0x1c2464125803e 0x572003c011001a) (w 0xa44283415d8a42 0x14540034191886a 0x10c414884e4800f 0x67e15684568337))) (q (q (w 0xad40c8823b0879 0x14428241918566 0x14627b844d09f2 0x13920d3c31d04a5) (w 0x2740a241a9803a 0x6ae0f6827e828b 0x6042ba80310291 0x28c2a3851c8293)) (q (w 0x4c40ae81470246 0xe60be80388367 0x10620cbc197039d 0x139426e84e107a2) (w 0x7061ee84d68377 0x7f20a4c0390291 0x10ca0e1c01904ea 0x12d4147405380a6)))) (q (q (q (w 0xbc21341c78aea 0x21c21341e58a0e 0x2c406682e283d3 0x56622981588163) (w 0x13520c9c1930a19 0x10c20f5c431050a 0x9c10241bb8376 0x11241a2806883db)) (q (w 0x7421884e309ca 0x51c05181be83df 0x147409941bf8176 0x2b602180ac8267) (w 0x13ba0f8c0f50add 0x60400d408b8116 0x7ce2ba84b48037 0x2074c57501d1))) (q (q (w 0xc3c2c44001803a 0x2fc0ae80a302b2 0x10841d2842683eb 0x10620fbc425083e) (w 0x17520fcc4e10bd6 0x7401041fb85d6 0x1d41f2800083fb 0x7042d683c30772)) (q (w 0x120c272843109ae 0x135426784dd09c6 0x621b801d09be 0x9b41ab82d70661) (w 0x101c1dc83e50a76 0x135a100c2550802 0x2f4232420386e6 0x6d40db8146817b)))))))) (q (q (q (q (q (q (w 0x274066801a841b 0x83e08c8098819b 0x59c0cac1950201 0x264055828f0427) (w 0x35c10781cf013a 0x176c05c420f82fa 0xd1418782bd0152 0x12b4255805580aa)) (q (w 0x2e625884af0966 0x6fa109c0ab0425 0xa0c100421582de 0x28c069800703ea) (w 0x4c408a81330916 0x13dc1418050800f 0x9c10281f7005e 0x684035807b0296))) (q (q (w 0x47400382270092 0x1b2003c00907ea 0x14ac2138111048a 0x138a028c5130a5e) (w 0x112426b84d5016e 0x14400e8009000e 0x734085811d07ea 0x59c2d28168800f)) (q (w 0x6cc036c2270092 0x10dc15983c70a76 0x1484030851c80f7 0x4b4091809b0a46) (w 0x1ec0b8806d00c3 0xc3c270406d8216 0x7403dc1f909be 0x1b621b810b00da)))) (q (q (q (w 0x14bc2958175084d 0x1c041843700da 0x42c08a81cd023a 0x56c2078000800f) (w 0x60bf83f5042a 0x4a42c583450a51 0x2ea036c35b07ee 0x26e051815d01de)) (q (w 0x14ec1ae83450185 0x153c12283c70a8a 0x1b6036813f027a 0x95402782a30775) (w 0x144c23c843f0a36 0x4042806d0a62 0x73c0b7817f086e 0x2641078007053a))) (q (q (w 0x18428f400181ae 0xddc03d40078246 0x42c21b801d009f 0x42c0274061823a) (w 0x16c2027c1cf023a 0xc3c17582ad048a 0x1434285844f083e 0x13c14181db0a1e)) (q (w 0x26404181cf023a 0x73c0008061003a 0x15f2027c0d70132 0xc3c0cf85eb0106) (w 0x14bc295842700a2 0x42c08e804f0a26 0x13e06b8099039e 0x14600e83770375))))) (q (q (q (q (w 0x1a40ac406182de 0x103c034c0a30176 0x5fc0bb816f03de 0x5fc0e68061010a) (w 0x51c20781a880c3 0x13c0bb81cd00c2 0x35c04c820f0002 0x264107809701ca)) (q (w 0x7ec20c400181ae 0x13e00e84e109ba 0x74027828309a9 0x6a40e7804f8216) (w 0x1860e7811d06ea 0x1b600e858d0375 0x1b4042837503dd 0x1840bf81cd02de))) (q (q (w 0x18606b80990002 0xaac036c3090ad1 0x2640008061016a 0x80a000c20f01ae) (w 0x151c1f883b90bae 0x13740688287068a 0x10c426a84e309c2 0xc3c1e5406189ca)) (q (w 0x28c141849080f7 0x6b40d781590916 0x1ea05bc1a30362 0x135427084490506) (w 0x7f203dc01d09be 0x2dc03d81b5036e 0x7a42be40c38346 0x102c2ab83cb0b8e)))) (q (q (q (w 0x8340cf84570702 0x144c297852b061e 0x1242061c1a30186 0x138c2248283068a) (w 0x68c00e80b709aa 0x20c00e8060816f 0x30c1ba81a9016e 0x2d4079820a80c3)) (q (w 0x35c04c8061016f 0x600081c9041e 0x159c0d681af075d 0x3d4154818280c3) (w 0xe6408f817703e2 0x35c00080cf024a 0x3d406c81828187 0x2d408f81770206))) (q (q (w 0x35c06781250732 0x159a067c0010186 0x30c06780d18ac2 0xca061c00101ae) (w 0x72c09280f50ae6 0xce061800101ae 0x1122040c08103e1 0x159a067c01d0796)) (q (w 0x3ec04080d7059a 0xcc2c281cb03e2 0x3be00080c30392 0x3bc0da81b70629) (w 0x159c05b81cb01ea 0x30c0e480d70066 0x47402740018002 0x35c00083710ace)))))) (q (q (q (q (q (w 0xce00083710352 0x39405a833f02cd 0x159c0e681190066 0xce06b800106e2) (w 0x2141ae80eb0891 0x138426e81bb05d6 0x10dc00e804f89ca 0xdc40e7816f02fe)) (q (w 0x8205bc0010066 0x1ec0da81b700fa 0x74272801d0346 0xdc42b3836d0066) (w 0x157c05b800101ae 0x35c1b885670066 0x98c04040338002 0xaa414a407b873e))) (q (q (w 0xdc42b3811f00f6 0x4019836d01ae 0x1ec1b880d080f7 0x6000803301ae) (w 0x4b429c85bd02cd 0xc3c190815f07be 0xce1758345057a 0x12cc25584b1095a)) (q (w 0x42c0e680d7095e 0x2062dc80b880f7 0xa6205bc0d70131 0x1140ec81d703c6) (w 0x3fc0d08073012a 0x9cc0b4808d02ce 0x4c400381a6808b 0x4740e58089008a)))) (q (q (q (w 0x412022c10b0232 0xddc02281cf0332 0xa8c05e4045824e 0x4341cd82cf0722) (w 0x3fc0d0807300e2 0x1c139808d02ce 0x2240f2810b031e 0x2408c811d0396)) (q (w 0x402003c045024e 0xa441e540718156 0x2fc05d8159061e 0x6c40d681a30426) (w 0x115421e84908173 0x6c40d180b90252 0x16542a981908173 0x2e4297852b033e))) (q (q (w 0x1c0e781a30362 0x2dc0938001008a 0x2ec1488532800f 0x50c0a780bf02ba) (w 0x5dc0b7810b022a 0x144210404582fa 0x1a404d82a3010a 0x5dc0b7840f037e)) (q (w 0x51a028c04502fa 0x5f40228051081e 0xdc405b800702ee 0x35c040400786ea) (w 0x5fc06a813900f6 0x92022c001000e 0x48c28e82eb057a 0x2fc069815d0146))))) (q (q (q (q (w 0x11409380ab028e 0x5ac0548131025a 0x5fc06a813900b2 0x1e1ba8001000e) (w 0x9608a811903f9 0x138426f803309b9 0x1c085801d09c6 0x1372019c0070352)) (q (w 0x138c27084df00aa 0x112c16d4045803a 0x4ec0548165008e 0x112023c14d051e) (w 0x1c0e781a90346 0x8c04540338066 0xc0418185090182 0x14e41c3824b05b2))) (q (q (w 0x6241f883f90282 0xaf40e980ed031a 0x841a282eb061e 0x138426c84df09ba) (w 0x2dc07e801d09c6 0x5f40bb816f000e 0x8e00381a90066 0x742188291019d)) (q (w 0xe041b781c08067 0x840db8032808b 0x940e781a300fa 0x6f400e84df061e) (w 0x126420c4033800e 0x146187810b023a 0x100412680750825 0x55c22480450682)))) (q (q (q (w 0x1440e781a3036a 0x4d41b784d70012 0x8c02584310066 0x6f400e84df061e) (w 0x9141c44033800e 0x11420c840b055a 0x20c04381a30892 0xcc0908025039e)) (q (w 0x7426f830f037a 0x8e01180070002 0x8c012c01d09c1 0x66c0274023800e) (w 0x1c011817f02de 0x8e00381a9003a 0x106412285d301c5 0x352019c10b023a))) (q (w 0x10040cd8539008e 0x73c0d185870922 0x159c1b984d70066 0xd1400080d7055a) (w 0x112401182eb09c6 0x7400384dd09c2 0x19c02306da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644751543),(3,1117024664419786935),(4,30),(6,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,1121529363692970164),(14,59),(15,241),(16,837768498281513018),(17,1117024664688574647),(18,16107651184),(20,114363102224523),(21,182),(22,13825605679),(24,1121528810917257389),(25,74962256289191471063728249),(26,9187582063672540201140),(28,1121529364296949929),(29,70729134154481968390389898),(30,6899906541816393212043),(31,68915671629080378624761991),(36,6936818046012461760659),(41,828762948898070675),(48,103915527143470),(49,8006783227888810475654),(50,1121530463808970936),(54,1058472921260286127),(56,824255500577489065),(58,3383643),(59,837749804301860922),(60,842274297401966763),(63,846777896760860839),(70,968375087236792467),(71,1040432681274720431),(72,873790146729820294),(73,1026919682631098536),(74,7158165463545855164550),(75,16242262243),(76,16107552814),(79,95667310641286),(83,8412544060560386654376),(86,6936818040514165268627),(87,1121529363692978356),(88,1040455771018895529),(91,1966254),(98,927840490828922958),(102,1121529360404586665),(111,16711983320),(114,74962256293718160435437736),(115,136905506881717),(116,75264561576132708304052391),(121,103916131229862),(123,136903225057464),(124,73146875104243433854066857),(134,131955220938833),(135,125356406612143),(137,75263602219316446341030067),(145,8412557571359201657000),(146,1425454),(147,102816686661805),(151,508963938672173104),(162,8929264565456276480169),(164,75264561580636308132782254),(169,1080992567254687822),(170,616567288431679170618536394952),(174,1080962878159519856),(185,1121529913448792245),(194,100617059385479),(197,136901815558313),(198,931005871798895159290219675704),(201,1053959970750283865),(202,6973711531410632073382),(203,102816686694576),(210,1089995916138823819),(211,6789212565475876470904),(212,16644522104),(213,118207566995527),(222,1523886),(225,119310837670039),(227,616567288431679147526644490420),(232,247614002861602096447494873094),(234,75264635363083714307678375),(238,1080992019110232231),(239,12349464749),(245,963872585039945786),(246,8486466158036507517062),(249,75264561576132708304060583),(255,1035947225669755014),(259,102264245706810),(260,70428415458710187276583046),(274,1080992019110232232),(277,1080983221473689744),(287,1053944579131490442),(297,1026919683100868776),(301,9187568539678377894089),(315,1121499123834814637),(325,3800425643785501401110),(333,75264635363083714307678358),(334,103366375415984),(341,9150666051479267508390),(351,873796744135131270),(376,1040432681274695830),(383,134702658117778),(398,15369437304),(412,136901480038566),(414,9187577558973266985127),(421,1026919682966675591),(424,68915929865480813361356946),(456,1080944184179867760),(460,132503769120943),(461,1053922586415644778),(506,14631010397),(511,136904768684215),(521,1558295504352436253),(534,878300895263449260),(580,927821796849270862),(590,96768768532615),(604,96768768712843),(629,136901815623856),(667,13893189833),(668,3383655),(684,2892119),(687,127005875372207),(693,15503745190),(698,16711983288),(712,12685009069),(718,1103483076057931942),(731,544999333566283856),(746,508963938403483665),(747,12618090910408166268950),(757,508966137426739217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1319548,get4 s1319548 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1319548 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x135c16d81ab0825 0x40c1b980a902c6 0x1d429c81bd01ba 0xbac0c6846107e2) (w 0x13742248021068a 0x5bc011800109c6 0x734003817d02ee 0x1c012801d0066)) (q (w 0x16da000c02306da 0xd141758291048a 0x138c26e84310832 0x11604e80f88067) (w 0x214041801d0065 0x92000c0070002 0x8c1b68001000e 0x400381a88003))) (q (q (w 0x394058855e8003 0x41ba8097016e 0x512011c1bd000f 0x1b404b403382fa) (w 0x1c019802301ca 0xdc40de40078002 0x4641554023800e 0x2d40b3855f067e)) (q (w 0xcc0e681068067 0x40038023016a 0x1e08c855e8003 0x112000c01f0001) (w 0x364049402382fa 0x11608d80708067 0x41c08480cb0065 0x11e04b82e68067)))) (q (q (q (w 0x3608784b90019 0x1222025c15306f5 0xd2027c07300de 0x69a01ac06505ea) (w 0x16442754051826a 0x6b41cc80ac80ab 0xce401f805f0022 0xe42ba812302d2)) (q (w 0xda2008c1810062 0x11a018c17b0b3a 0xffc000403986ea 0x11e0c38172807f) (w 0xa1415b85590bad 0x12603f804880b3 0x5a202fc1810001 0xdc402f800101d2))) (q (q (w 0x1960b5805f816a 0x194098805f0065 0x17e02f816d0a42 0x1960bb817d02b9) (w 0x17c0b185210065 0xd42019c0650142 0x41c0b381370262 0x19601984f10a42)) (q (w 0x754024815702b9 0xafc1c881670156 0x4093805f09e2 0x6540c540698066) (w 0x59c098812306a2 0x49c0348005002e 0xcc02f852109e2 0x9d40aa40058002))))) (q (q (q (q (w 0x140c0f682370a6e 0x4740138423005e 0xd3c1a6829d0342 0x49c0ea815d035a) (w 0x1940b280b50156 0x1400180e108ea 0x148402f80330002 0x5dc19e80008007)) (q (w 0x960018024800b 0x274013c2110449 0x44a017c1c706ce 0x2bc11281e70422) (w 0x94a019c1310272 0x4c40228103022e 0x17e09b809e808b 0x59402f819d0211))) (q (q (w 0xd4403c810080bf 0x1a60b0819680cb 0x1a406680390065 0x15c0b281390022) (w 0x58402f801900ba 0xce07080448023 0x4c409c80350291 0x440b085750066)) (q (w 0x15d403280b702ca 0x5840b28011001e 0x29a008c1370262 0xce1a98181063a) (w 0x88411f801700ed 0x74201ac01d043e 0x954128821705da 0xa8416c82dd002a)))) (q (q (q (w 0x100403a8539053e 0xaf422682a70096 0x141427c806b009e 0xdc41bb81a10686) (w 0xdd40d680050a02 0x2ac09384ff018a 0x13ec2508503016a 0x24054801f038a)) (q (w 0x19c031822a800b 0x55412d8208802b 0x2d408e8015007e 0xd3c00ac001002e) (w 0x73c000809903aa 0x2940d6837106ee 0x26201cc163003e 0xdc400081f3016a))) (q (q (w 0x7c0e280410072 0x5940b180050012 0x2d40304005802e 0x400d81f30192) (w 0x141b881a1035a 0x594004801f038a 0x6e0cc800582c6 0x4ac04a80370051)) (q (w 0x3c4250849f015a 0x6c0e780c701fe 0x71400b8163000a 0x2002c009003e) (w 0x44000401b8672 0xa4002801a8053 0xa0417485d4800b 0x47401883670832)))))) (q (q (q (q (q (w 0x10c1a882ff0216 0x136c268801b020e 0x6f400e801f09c2 0x6e0008181000a) (w 0x7426d80350029 0x13ac07f834f069a 0x7c0c081d502ae 0xfa00ac1bd0002)) (q (w 0x5402d820903fe 0x2d400b8233046a 0x7540ab84eb01fe 0x6f4000801f0302) (w 0x8ac13a81fe802b 0x47400a80f702aa 0xd341a7815709d6 0x2d400b801d09b6))) (q (q (w 0x6f4000818103aa 0x77c0104015803e 0x60400d80ab002a 0x6f400e84d30002) (w 0x7ca002c02b000a 0xbc40b5816902a2 0xdc400081810536 0x49c0558122802b)) (q (w 0x5200bc16b02d2 0x4940158005003e 0x71a004c009038a 0xbc40b481510676) (w 0x6f400081810536 0x7c002802b0012 0xce410881dc800b 0x2609a80e7008e)))) (q (q (q (w 0x4619c801102d5 0x5e402940158302 0x8606f81548037 0x140429381930515) (w 0xce01980008053 0x6141738309047d 0x13ac0d68032806b 0xd201bc00104ee)) (q (w 0x542b582bf0032 0x60405a808f05e2 0xbc01840198002 0xdb424e810f05fe) (w 0x2dc00c8353063a 0xce40b58043002a 0xd9a017c0010302 0x8c0a88031004e))) (q (q (w 0x2dc00c8181038e 0x8e00080150672 0xd2c013c03b09d5 0x6041a9831d005e) (w 0x640118009002a 0x9a017c001016e 0x10b200ac001002a 0xdb404a8015022a)) (q (w 0x10c0118009005e 0x40c0833902d6 0x15200ac0b70032 0x40048033022a) (w 0x2dc00c80150156 0x17ac14080208013 0xe6c00981e1061e 0x17aa009c0910722))))) (q (q (q (q (w 0xc3c00e841903d6 0x8e014850c8043 0x8a012c025016d 0x94118810d0042) (w 0x4c024808d0036 0x73c026810b023a 0x3a40ab834f02d2 0xcf4002800903e6)) (q (w 0x2cc00080190302 0x135a004c0b7002a 0x10c427184d500b2 0x134046801b003a) (w 0xdcc0748169021a 0x71c0ab81cf023a 0xcf4004836d06ea 0x40c08019002a))) (q (q (w 0x4e0028231016e 0x2cc009801d00ed 0x2dc00a800906ea 0x1400e82068013) (w 0x8c401680988027 0xba40974015800a 0x2241fa806706d6 0xdc01e810b06ee)) (q (w 0x5c09380ab0066 0xc7400a80e10006 0x44002800906a6 0xe00081810026) (w 0x2dc055811d006d 0xc00081810022 0x2ac0ab800c8023 0x241a9831d067a)))) (q (q (w 0x40c0811d09d6 0x36c0dc400d8006 0x21400680f30202 0x24000811d09d6) (w 0xe05b80110006 0xc40e181a505cd 0x1c08a835100a2 0xce40b580b70abe)) (q (w 0xd4c18e80050462 0x2c00780010302 0x2da000c0030012 0x7c0018001016a) (w 0x56 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h48 h55 h59 h61 h62 h79 h80 h95 h96 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1319548 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z1810 34),Z3873,(R (R u1 Z18 1) u2 2)⟩,⟨Z722,Z2223,Z3984,Z722⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2721 u55 55) u61 61),Z4109,(R (R Z1176 u71 71) u95 95)⟩,⟨(R u96 Z1427 96),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1893,Z3908,(R u1 Z212 1)⟩,⟨(R u82 Z910 82),(R (R Z2300 u47 47) u61 61),Z4022,(R u82 Z910 82)⟩,⟨(R u96 Z1222 96),(R (R Z2881 u55 55) u64 64),Z4146,(R u96 Z1222 96)⟩,⟨(R Z1494 u95 95),Z3560,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),Z2027,(R Z3940 u79 79),(R u65 Z443 65)⟩,⟨(R u18 Z971 18),Z2512,Z4042,(R u18 Z971 18)⟩,⟨(R u18 Z1293 18),(R Z2962 u123 123),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3756,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨Z565,(R u98 Z2151 98),(R Z3965 u79 79),Z565⟩,⟨Z1063,(R (R Z2641 u119 119) u123 123),Z4061,Z1063⟩,⟨Z1370,Z3112,Z1370,Z1370⟩,⟨(R u98 Z1730 98),Z3827,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1828 98),Z3877,(R u65 Z27 65)⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u48 Z2235 48),Z3994,(R (R u80 (R Z825 u79 79) 80) u112 112)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u125 Z2744 125),Z4117,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1437 96),Z3337,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1922 34),(R Z3919 u79 79),(R u65 Z239 65)⟩,⟨Z917,(R u62 (R u48 Z2341 48) 62),Z4027,Z917⟩,⟨(R u96 Z1228 96),(R (R Z2907 u119 119) u128 128),Z4155,(R u96 Z1228 96)⟩,⟨(R u62 Z1520 62),Z3620,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩,⟨⟨(R Z507 u66 66),Z2053,Z3945,(R Z507 u66 66)⟩,⟨(R u82 Z1000 82),Z2539,Z4046,(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),(R u62 Z2977 62),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z3761,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨Z615,(R u98 Z2160 98),(R Z3970 u79 79),Z615⟩,⟨Z1072,Z2647,Z4084,Z1072⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z3833,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1839 98),(R Z3897 u79 79),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2242 48),Z4008,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1201,(R u62 Z2767 62),Z4121,Z1201⟩,⟨(R u31 Z1448 31),Z3489,(R u31 Z1448 31),(R u31 Z1448 31)⟩⟩,⟨⟨(R u7 Z310 7),Z1958,Z3924,(R u7 Z310 7)⟩,⟨Z952,(R (R Z2379 u112 112) u126 126),Z4031,Z952⟩,⟨Z1262,(R (R Z2933 u59 59) u61 61),Z4165,Z1262⟩,⟨(R u96 Z1529 96),Z3639,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z521,Z2070,Z3951,Z521⟩,⟨Z1021,(R u98 (R u82 Z2583 82) 98),Z4052,Z1021⟩,⟨(R u82 Z1323 82),(R Z3016 u126 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3774,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z651,(R (R Z2195 u47 47) u59 59),(R Z3975 u79 79),Z651⟩,⟨(R u82 Z1103 82),Z2664,Z4096,(R u82 Z1103 82)⟩,⟨Z1404,(R u127 (R u125 Z3163 125) 127),Z1404,Z1404⟩,⟨Z1754,Z3858,Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1862,Z3902,(R u65 Z129 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2275 u112 112),Z4017,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1213 96),(R Z2804 u126 126),Z4129,(R u96 Z1213 96)⟩,⟨(R u125 Z1482 125),Z3496,(R u125 Z1482 125),(R u125 Z1482 125)⟩⟩,⟨⟨(R Z402 u71 71),Z2011,Z3933,(R Z402 u71 71)⟩,⟨Z963,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z4037,Z963⟩,⟨Z1274,(R u125 Z2944 125),Z1274,Z1274⟩,⟨(R Z1551 u126 126),Z3716,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨Z548,Z2112,(R Z3961 u79 79),Z548⟩,⟨Z1051,(R (R Z2616 u55 55) u59 59),Z4057,Z1051⟩,⟨Z1337,(R (R Z3093 u59 59) u64 64),Z1337,Z1337⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3803,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z664,(R Z2218 u111 111),(R Z3979 u79 79),Z664⟩,⟨(R u82 Z1114 82),Z2691,Z4104,(R u82 Z1114 82)⟩,⟨Z1423,(R u62 Z3195 62),Z1423,Z1423⟩,⟨Z1789,Z3862,Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1811 34),Z3874,(R u65 Z24 65)⟩,⟨(R u96 (R u80 Z815 80) 96),(R u48 Z2229 48),Z3985,(R u96 (R u80 Z815 80) 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),Z4110,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1429,Z3325,Z1429,Z1429⟩⟩,⟨⟨(R u1 Z213 1),Z1894,Z3914,(R u1 Z213 1)⟩,⟨(R u82 Z912 82),(R u62 (R u48 Z2332 48) 62),Z4023,(R u82 Z912 82)⟩,⟨(R u96 Z1223 96),(R (R Z2883 u55 55) u64 64),Z4148,(R u96 Z1223 96)⟩,⟨Z1500,Z3601,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z446 65),(R u48 Z2028 48),Z3942,(R u65 Z446 65)⟩,⟨(R u18 Z981 18),Z2513,Z4043,(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),Z2965,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3758,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z595,(R u98 Z2152 98),(R Z3967 u79 79),Z595⟩,⟨Z1064,(R (R Z2642 u119 119) u123 123),Z4062,Z1064⟩,⟨Z1375,Z3117,Z1375,Z1375⟩,⟨(R u98 Z1732 98),Z3828,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1829 98),Z3878,(R u65 Z28 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2236 48),Z3996,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,(R Z2749 u119 119),Z4118,Z1182⟩,⟨(R u96 Z1438 96),Z3341,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z261,(R u98 Z1932 98),Z3921,Z261⟩,⟨Z948,(R u62 (R u48 Z2343 48) 62),Z4028,Z948⟩,⟨Z1231,(R (R Z2909 u119 119) u128 128),Z4160,Z1231⟩,⟨(R Z1521 u32 32),Z3632,(R Z1521 u32 32),(R Z1521 u32 32)⟩⟩,⟨⟨(R Z510 u66 66),(R Z2063 u112 112),Z3948,(R Z510 u66 66)⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2551 18) 34),Z4047,(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R u62 Z2978 62),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z3762,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨Z618,(R u98 Z2163 98),(R Z3971 u79 79),Z618⟩,⟨Z1074,Z2652,Z4090,Z1074⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3122 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3835,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1841 98),Z3899,(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2252,Z4010,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1203 u32 32),(R u62 Z2768 62),Z4122,(R Z1203 u32 32)⟩,⟨(R u31 Z1458 31),Z3491,(R u31 Z1458 31),(R u31 Z1458 31)⟩⟩,⟨⟨(R u7 Z320 7),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3927,(R u7 Z320 7)⟩,⟨Z960,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z4032,Z960⟩,⟨Z1264,(R (R Z2934 u59 59) u61 61),Z1264,Z1264⟩,⟨Z1532,Z3641,Z1532,Z1532⟩⟩,⟨⟨Z541,Z2074,Z3954,Z541⟩,⟨Z1023,(R u98 (R u82 Z2586 82) 98),Z4053,Z1023⟩,⟨(R u82 Z1325 82),Z3071,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3784,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z652,Z2200,(R Z3976 u79 79),Z652⟩,⟨(R u82 Z1107 82),Z2665,Z4098,(R u82 Z1107 82)⟩,⟨Z1410,(R u127 (R u125 Z3164 125) 127),Z1410,Z1410⟩,⟨Z1763,Z3859,Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z173,Z1866,Z3905,Z173⟩,⟨(R u82 Z906 82),Z2276,Z4018,(R u82 Z906 82)⟩,⟨Z1215,Z2859,Z4131,Z1215⟩,⟨(R u125 Z1483 125),Z3517,(R u125 Z1483 125),(R u125 Z1483 125)⟩⟩,⟨⟨(R u1 Z417 1),(R u48 Z2019 48),Z3935,(R u1 Z417 1)⟩,⟨Z966,Z2488,Z4038,Z966⟩,⟨Z1286,(R u125 Z2945 125),Z1286,Z1286⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3719,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨Z554,Z2115,(R Z3962 u79 79),Z554⟩,⟨Z1052,(R (R Z2619 u55 55) u59 59),Z4058,Z1052⟩,⟨Z1341,(R (R Z3094 u59 59) u64 64),Z1341,Z1341⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3805,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R Z666 u79 79),(R (R Z2219 u111 111) u123 123),Z3981,(R Z666 u79 79)⟩,⟨(R u82 Z1120 82),Z2696,Z4106,(R u82 Z1120 82)⟩,⟨Z1424,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1424,Z1424⟩,⟨Z1790,Z3863,Z1790,Z1790⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1826 98),Z3875,(R u65 Z25 65)⟩,⟨(R u96 (R u80 Z817 80) 96),(R u48 Z2230 48),Z3986,(R u96 (R u80 Z817 80) 96)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2724 u55 55) u61 61),Z4111,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1432 96),Z3328,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u65 Z226 65),Z1903,Z3915,(R u65 Z226 65)⟩,⟨(R u82 Z914 82),(R u48 Z2333 48),Z4024,(R u82 Z914 82)⟩,⟨(R u96 Z1225 96),(R (R Z2884 u55 55) u64 64),Z4150,(R u96 Z1225 96)⟩,⟨(R u62 Z1510 62),Z3602,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨(R u65 Z447 65),(R u48 Z2031 48),Z3943,(R u65 Z447 65)⟩,⟨(R u18 Z983 18),Z2537,Z4044,(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),(R u62 Z2966 62),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3759,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨(R u80 Z596 80),(R u98 Z2157 98),(R Z3968 u79 79),(R u80 Z596 80)⟩,⟨Z1065,(R (R Z2645 u119 119) u123 123),Z4063,Z1065⟩,⟨Z1381,(R (R Z3118 u123 123) u128 128),Z1381,Z1381⟩,⟨(R u98 Z1735 98),Z3829,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1836 98),Z3879,(R u65 Z29 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2240 48),Z3998,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1192,Z2753,Z4119,Z1192⟩,⟨Z1444,Z3458,Z1444,Z1444⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1943 98),Z3922,(R u7 Z308 7)⟩,⟨Z949,(R u62 (R u48 Z2345 48) 62),Z4029,Z949⟩,⟨Z1235,(R (R Z2910 u119 119) u128 128),Z4162,Z1235⟩,⟨(R u96 Z1527 96),Z3633,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z512,Z2064,Z3949,Z512⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2560 18) 34),Z4048,(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),Z2995,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z3763,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨Z622,(R (R Z2191 u47 47) u59 59),(R Z3973 u79 79),Z622⟩,⟨Z1076,Z2653,Z4092,Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u125 Z3161 125) 127),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1746,Z3837,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1852,Z3900,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2257,Z4012,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1210 96),Z2783,Z4126,(R u96 Z1210 96)⟩,⟨Z1478,Z3493,Z1478,Z1478⟩⟩,⟨⟨Z353,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3928,Z353⟩,⟨Z961,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z4034,Z961⟩,⟨Z1265,(R (R Z2935 u59 59) u61 61),Z1265,Z1265⟩,⟨(R u96 Z1538 96),Z3644,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z542,Z2076,Z3957,Z542⟩,⟨Z1032,(R u98 (R u82 Z2587 82) 98),Z4054,Z1032⟩,⟨(R u82 Z1329 82),Z3085,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3786,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z653,Z2205,(R Z3977 u79 79),Z653⟩,⟨(R u82 Z1109 82),Z2678,Z4100,(R u82 Z1109 82)⟩,⟨Z1414,(R u127 (R u125 Z3165 125) 127),Z1414,Z1414⟩,⟨Z1768,Z3860,Z1768,Z1768⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z1888,Z3906,(R Z190 u66 66)⟩,⟨(R u82 Z907 82),(R (R Z2297 u47 47) u61 61),Z4020,(R u82 Z907 82)⟩,⟨(R u96 Z1216 96),Z2872,Z4142,(R u96 Z1216 96)⟩,⟨(R u125 Z1491 125),Z3546,(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩,⟨⟨(R u1 Z426 1),(R u48 Z2020 48),Z3936,(R u1 Z426 1)⟩,⟨Z967,Z2499,Z4039,Z967⟩,⟨Z1288,Z2948,Z1288,Z1288⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3733,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨Z558,(R u34 Z2119 34),(R Z3963 u79 79),Z558⟩,⟨Z1053,(R (R Z2620 u55 55) u59 59),Z4059,Z1053⟩,⟨(R u31 Z1342 31),(R (R Z3096 u59 59) u64 64),(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3823,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z671,(R (R Z2221 u111 111) u123 123),Z3982,Z671⟩,⟨Z1129,Z2697,Z4107,Z1129⟩,⟨(R u96 Z1425 96),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z1794,Z3866,Z1794,Z1794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1827 98),Z3876,(R u65 Z26 65)⟩,⟨(R u96 (R u80 Z820 80) 96),Z2233,Z3992,(R u96 (R u80 Z820 80) 96)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u125 Z2735 125),Z4112,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1433 96),Z3335,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1916 34),Z3916,(R u65 Z238 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u62 Z2339 62),Z4026,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u96 Z1226 96),Z2904,Z4153,(R u96 Z1226 96)⟩,⟨(R u62 Z1519 62),Z3609,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨(R u65 Z452 65),Z2047,Z3944,(R u65 Z452 65)⟩,⟨(R u82 Z997 82),Z2538,Z4045,(R u82 Z997 82)⟩,⟨(R u18 Z1303 18),(R u62 Z2972 62),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u31 Z1574 31) u32 32),Z3760,(R (R u31 Z1574 31) u32 32),(R (R u31 Z1574 31) u32 32)⟩⟩,⟨⟨(R u80 Z598 80),(R u98 Z2158 98),(R Z3969 u79 79),(R u80 Z598 80)⟩,⟨Z1069,(R (R Z2646 u119 119) u123 123),Z4080,Z1069⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z3831,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1837 98),Z3881,(R u65 Z30 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2241 48),Z4006,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1198,(R u62 Z2755 62),Z4120,Z1198⟩,⟨Z1447,Z3488,Z1447,Z1447⟩⟩,⟨⟨(R u7 Z309 7),Z1955,Z3923,(R u7 Z309 7)⟩,⟨Z951,(R (R Z2378 u112 112) u126 126),Z4030,Z951⟩,⟨Z1256,Z2920,Z4163,Z1256⟩,⟨(R u96 Z1528 96),Z3637,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z519,Z2067,Z3950,Z519⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2577 82) 98),Z4051,(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),Z3007,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3765,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨Z650,(R (R Z2193 u47 47) u59 59),(R Z3974 u79 79),Z650⟩,⟨(R u18 Z1087 18),Z2654,Z4094,(R u18 Z1087 18)⟩,⟨Z1394,(R u127 (R u125 Z3162 125) 127),Z1394,Z1394⟩,⟨Z1752,Z3854,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1860,Z3901,(R u65 Z128 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2271 u112 112),Z4014,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1212,(R Z2801 u126 126),Z4128,Z1212⟩,⟨(R u125 Z1480 125),Z3495,(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨(R u80 Z399 80),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3929,(R u80 Z399 80)⟩,⟨Z962,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z4036,Z962⟩,⟨Z1273,(R (R Z2938 u59 59) u61 61),Z1273,Z1273⟩,⟨(R u96 Z1540 96),Z3703,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z546,Z2086,Z3959,Z546⟩,⟨Z1044,Z2597,Z4055,Z1044⟩,⟨(R u82 Z1332 82),(R (R Z3092 u59 59) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3801,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z654,(R (R Z2217 u111 111) u123 123),(R Z3978 u79 79),Z654⟩,⟨(R u82 Z1113 82),Z2682,Z4103,(R u82 Z1113 82)⟩,⟨(R u96 Z1421 96),(R u127 (R u125 Z3166 125) 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z1777,Z3861,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z1892,Z3907,(R Z191 u66 66)⟩,⟨(R u82 Z909 82),(R (R Z2299 u47 47) u61 61),Z4021,(R u82 Z909 82)⟩,⟨(R u96 Z1217 96),(R (R Z2880 u55 55) u64 64),Z4144,(R u96 Z1217 96)⟩,⟨(R u125 Z1492 125),Z3553,(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩,⟨⟨(R u65 Z440 65),(R u48 Z2025 48),Z3938,(R u65 Z440 65)⟩,⟨Z970,Z2511,Z4040,Z970⟩,⟨(R u18 Z1290 18),(R u125 Z2956 125),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3737,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨(R Z560 u79 79),(R u98 Z2145 98),(R Z3964 u79 79),(R Z560 u79 79)⟩,⟨Z1057,Z2630,Z4060,Z1057⟩,⟨Z1369,Z3111,Z1369,Z1369⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3826,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z2222 u111 111) u123 123),Z3983,(R Z695 u16 16)⟩,⟨Z1156,Z2699,Z4108,Z1156⟩,⟨(R u96 Z1426 96),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z1796,Z3868,Z1796,Z1796⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
