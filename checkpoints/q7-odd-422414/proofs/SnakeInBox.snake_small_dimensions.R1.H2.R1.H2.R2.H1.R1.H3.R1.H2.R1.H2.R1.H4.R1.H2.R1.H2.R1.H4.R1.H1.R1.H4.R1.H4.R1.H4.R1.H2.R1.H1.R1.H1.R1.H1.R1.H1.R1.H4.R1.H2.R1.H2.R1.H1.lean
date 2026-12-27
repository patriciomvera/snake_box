import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1414163272302936090) (lf 15101296856) (lf 3441003)) (node (lf 927820697673220230) (lf 50033081294923) (lf 68727060930637) (lf 126454038577176)) (node (lf 85837127663781805736280076) (lf 133605361377491) (lf 2040053) (lf 136351119769646)) (node (lf 1417261) (lf 12765570287955625001034) (lf 3522863) (lf 126458870415456))) (node (node (lf 4765048839) (lf 680003) (lf 1908965) (lf 3375481)) (node (lf 7748434236364146507923) (lf 8634004080183119200394) (lf 7584194665) (lf 10469810204)) (node (lf 6509830173) (lf 14832804051) (lf 16980476124) (lf 14362894422)) (node (lf 11745452175) (lf 53332555817037) (lf 3547567) (lf 16912449637))) (node (node (lf 9597722763) (lf 1026937276964864194) (lf 66528037642343) (lf 3441023)) (node (lf 1261056276323049480) (lf 12322848423038629232654) (lf 1099011914909499570) (lf 14362001443)) (node (lf 1482915) (lf 14430134471) (lf 3350935) (lf 16913031292)) (node (lf 7718002739) (lf 121510733455517) (lf 3195219) (lf 138555109113976))) (node (node (lf 1140973575) (lf 7896134315035445444742) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 120407060603027) (lf 7584096333) (lf 139104664330421) (lf 16644333688)) (node (lf 7046766601) (lf 119311441764505) (lf 3359007) (lf 126458199326806)) (node (lf 2007221) (lf 6376087639) (lf 3408225) (lf 2007221)))) (node (node (node (lf 1597575) (lf 12550815898) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 1812111379) (lf 58829979607051) (lf 139104396091627) (lf 136349643374616)) (node (lf 120956816408724) (lf 8043744303020015894674) (lf 2072701) (lf 117660227125306)) (node (lf 1417387) (lf 121510733439179) (lf 3408183) (lf 136354475212896))) (node (node (lf 13355901063) (lf 1728707) (lf 1612345848116297798) (lf 3506553)) (node (lf 86321931657363) (lf 6241755211) (lf 1990771) (lf 131951865233436)) (node (lf 18143888220177) (lf 16443449557) (lf 8658067569) (lf 1597541)) (node (lf 16174669997) (lf 68725718605901) (lf 3260741) (lf 133056342933606))) (node (node (lf 13624270987) (lf 56630687948871) (lf 66528037642281) (lf 83572547584016)) (node (lf 972861642219094152) (lf 113813011087502) (lf 66528306159669) (lf 15033172003)) (node (lf 125356406571170) (lf 1777753) (lf 3514795) (lf 13825253454)) (node (lf 133603213615283) (lf 139103322218709) (lf 3408215) (lf 133603213615283))) (node (node (lf 3154239499) (lf 5973286983) (lf 129207851638955) (lf 136349106503696)) (node (lf 120409073868947) (lf 7584096273) (lf 2040039) (lf 11677491246)) (node (lf 58827831894059) (lf 136903762043081) (lf 3490079) (lf 136353804124246)) (node (lf 20804157478) (lf 778327) (lf 3539297) (lf 20804157478)))) (node (node (node (lf 1335443) (lf 68723570860085) (lf 8929260084949279064226) (lf 3482023)) (node (lf 5570453523) (lf 120410416455883) (lf 139104127639725) (lf 95667980976156)) (node (lf 6375563279) (lf 5973385299) (lf 14020102025498824900700) (lf 126456320278586)) (node (lf 15906218125) (lf 120960977617098) (lf 3522871) (lf 15704342629))) (node (node (lf 110510650499207) (lf 1646787) (lf 15638257891) (lf 3375485)) (node (lf 118207768879251) (lf 15906480331) (lf 1666395641519816754) (lf 11677319203)) (node (lf 417827) (lf 1761367) (lf 8657969249) (lf 15705071722)) (node (lf 1417361) (lf 68725987057741) (lf 3211591) (lf 133056611369066))) (node (node (lf 15944059559947) (lf 98530627489893313900199942) (lf 132506789404873) (lf 102264245534736)) (node (lf 50031738724379) (lf 6510207053) (lf 112434528969722038816768052) (lf 15436374118)) (node (lf 3154436103) (lf 66526963769431) (lf 3178773) (lf 131955220676686)) (node (lf 1089970077883973778) (lf 139103322218653) (lf 3359067) (lf 1089970077883973778))) (node (node (lf 5301985295) (lf 7047028745) (lf 129207784521898) (lf 95667712540696)) (node (lf 981886983818403986) (lf 63228026216531) (lf 1892567) (lf 119858445107246)) (node (lf 129205167038635) (lf 136904298930377) (lf 3309861) (lf 15369715802)) (node (lf 16644472984) (lf 53332555800609) (lf 3359079) (lf 16644472984)))) (node (node (node (lf 1006706695) (lf 68723570810909) (lf 860261) (lf 3506547)) (node (lf 14161207443) (lf 120410416439435) (lf 8855504637150434525356) (lf 113260167282716)) (node (lf 157236471267342) (lf 7852499029) (lf 139104664527069) (lf 136351925076026)) (node (lf 166029410254862) (lf 990912328639266970) (lf 3506491) (lf 16241279077))) (node (node (lf 1812062219) (lf 1876169) (lf 127008828350631) (lf 3539325)) (node (lf 117657945956486) (lf 5302214727) (lf 16443662547) (lf 1597475)) (node (lf 1466531) (lf 1540282755513507910) (lf 3227907) (lf 16241942642)) (node (lf 1466419) (lf 123709890977997) (lf 3440975) (lf 136355548954736))) (node (node (lf 95118293082253) (lf 127007083520135) (lf 1925227) (lf 119856431841296)) (node (lf 6107127819) (lf 7583948873) (lf 139104664576213) (lf 16107462768)) (node (lf 127005338427527) (lf 66526963769417) (lf 3490073) (lf 119861129461846)) (node (lf 7852236853) (lf 9298154428528259072156) (lf 3539291) (lf 7852236853))) (node (node (lf 113811198713999) (lf 15638143177) (lf 62129722712109) (lf 117657945423896)) (node (lf 33537319477275) (lf 102158438020455122562727954) (lf 13872528070710125199448) (lf 126455514972206)) (node (lf 129205167022219) (lf 1794139) (lf 3408175) (lf 133055537627226)) (node (lf 33539064422427) (lf 15101296856) (lf 3211625) (lf 33539064422427))))) (node (node (node (node (lf 1138823) (lf 1414162721943142426) (lf 1859683) (lf 3457387)) (node (lf 2214731791) (lf 58829979623499) (lf 68727060930605) (lf 128653061865496)) (node (lf 121506572230797) (lf 120410953375891) (lf 16712016089) (lf 138550143057966)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3162419) (lf 128657893703776))) (node (node (lf 10134610055) (lf 811075) (lf 1941733) (lf 3408249)) (node (lf 15944596496403) (lf 8634058123378647646346) (lf 1657395039200706664) (lf 15369207836)) (node (lf 2214797329) (lf 16443416787) (lf 1056863) (lf 14631329882)) (node (lf 11745419407) (lf 68725987057755) (lf 3178821) (lf 16913309820))) (node (node (lf 10403029131) (lf 1630279) (lf 66527500755017) (lf 3473791)) (node (lf 10268893333) (lf 113813078204559) (lf 2007157) (lf 14362632278)) (node (lf 1482925) (lf 14430134423) (lf 3416479) (lf 117661569302606)) (node (lf 7717937171) (lf 139103053766861) (lf 3277139) (lf 7717937171))) (node (node (lf 3154255887) (lf 8486466154191170060422) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 102814874558603) (lf 6510190609) (lf 9298276040563618513076) (lf 16912449571)) (node (lf 1400875) (lf 123709622509769) (lf 3408159) (lf 128657222615126)) (node (lf 20804157478) (lf 6376087631) (lf 3440993) (lf 20804157478)))) (node (node (node (lf 1204363) (lf 12550750362) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 3422724115) (lf 99739700883462732043010058) (lf 132507057873101) (lf 138548666662936)) (node (lf 120956816408716) (lf 8929188018558074372242) (lf 70926889558077) (lf 119859250413626)) (node (lf 15906218155) (lf 121510733439131) (lf 3424567) (lf 138553498501216))) (node (node (lf 13356032135) (lf 1859779) (lf 1612345848116297766) (lf 3539321)) (node (lf 117108525670547) (lf 761933) (lf 64329148424243) (lf 133051376877596)) (node (lf 53328528744465) (lf 16443482325) (lf 8658067553) (lf 1876163)) (node (lf 1433745) (lf 51133398229021) (lf 3293509) (lf 136354877866086))) (node (node (lf 11476885643) (lf 47834057990151) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 1269787) (lf 13893189774) (lf 68727329415221) (lf 15033720928)) (node (lf 1368103) (lf 53332287348821) (lf 3547567) (lf 15369617486)) (node (lf 133603213598867) (lf 123709890928797) (lf 3424599) (lf 133603213598867))) (node (node (lf 5301723147) (lf 860233) (lf 129758144512202) (lf 138548129792016)) (node (lf 120409073868939) (lf 1728595) (lf 2040023) (lf 13087653934)) (node (lf 90067113590792198824411146) (lf 119311441666201) (lf 3522847) (lf 138552827412566)) (node (lf 1482905) (lf 778319) (lf 3162467) (lf 1482905)))) (node (node (node (lf 1597587) (lf 33539064438813) (lf 8929278099347788546210) (lf 3359091)) (node (lf 12013707411) (lf 129206509478091) (lf 139104396091597) (lf 102265050841116)) (node (lf 157232310468622) (lf 6241820755) (lf 14020102025498824900668) (lf 128655343566906)) (node (lf 1433647) (lf 990912328639266970) (lf 3359035) (lf 15705350250))) (node (node (lf 110511187370119) (lf 1679555) (lf 15638257863) (lf 3391869)) (node (lf 118207768879239) (lf 15906611405) (lf 1666395641519685682) (lf 11678277678)) (node (lf 811043) (lf 48934106587207) (lf 3162371) (lf 16107044931)) (node (lf 1974445) (lf 68725987057693) (lf 3162443) (lf 136355146301546))) (node (node (lf 24740957921293) (lf 98531217785703672605851654) (lf 136905372803273) (lf 13087408144)) (node (lf 3959644179) (lf 7583948877) (lf 112434676543674628493180980) (lf 15704342563)) (node (lf 6912598055) (lf 53332287348761) (lf 3277077) (lf 133054732320846)) (node (lf 1482805) (lf 139103053717661) (lf 3391835) (lf 1482805))) (node (node (lf 81605370723237347941498886) (lf 14564270279) (lf 1941613) (lf 102264782405656)) (node (lf 981886983818403978) (lf 50033618214931) (lf 136355684073686) (lf 123156980039726)) (node (lf 102816082649227) (lf 123709622395033) (lf 3326245) (lf 126458467762266)) (node (lf 1531963) (lf 6510321697) (lf 3424615) (lf 1531963)))) (node (node (node (lf 2617319431) (lf 11658900734476825231388) (lf 893029) (lf 3277173)) (node (lf 12013756563) (lf 129206509461643) (lf 9298226494919463764140) (lf 117658213859356)) (node (lf 157236471218190) (lf 6241820693) (lf 139104597410012) (lf 138550948364346)) (node (lf 166029410222094) (lf 120410617757850) (lf 3522875) (lf 16242221170))) (node (node (lf 2885902347) (lf 1745101) (lf 15503777959) (lf 3359103)) (node (lf 117657878806662) (lf 5302214671) (lf 16443662515) (lf 1597603)) (node (lf 1859747) (lf 1540282755446358086) (lf 3260675) (lf 16643981379)) (node (lf 3959857203) (lf 139103322218715) (lf 3457359) (lf 138554572243056))) (node (node (lf 112711552966797) (lf 127008023109831) (lf 59930565173291) (lf 123154966773776)) (node (lf 6107389979) (lf 7584096335) (lf 139104664576181) (lf 16241279011)) (node (lf 95668720124038) (lf 66526963769369) (lf 3522841) (lf 123159664394326)) (node (lf 1482931) (lf 6510338139) (lf 3244381) (lf 1482931))) (node (node (lf 113811198697611) (lf 14564270217) (lf 68726792478797) (lf 119856968712216)) (node (lf 51129505521691) (lf 120410953392339) (lf 1693423836756607080) (lf 128654538260526)) (node (lf 6862972516324592599178) (lf 51133398278219) (lf 3440943) (lf 136354072559706)) (node (lf 32439015923739) (lf 15101296856) (lf 3309929) (lf 32439015923739))))) (node (node (node (node (lf 1204359) (lf 102816351084699) (lf 63229100089443) (lf 3309933)) (node (lf 9731956877) (lf 58829979639883) (lf 110016382146554406048989228) (lf 131951596797976)) (node (lf 121506572181645) (lf 133605361344659) (lf 2040025) (lf 13087752250)) (node (lf 7315234859) (lf 12765570287955624935450) (lf 3309875) (lf 131956428636256))) (node (node (lf 11208351879) (lf 1630403) (lf 2007269) (lf 3424633)) (node (lf 29139004497941) (lf 1679437) (lf 16175177961) (lf 126454307012636)) (node (lf 6509830169) (lf 14295916693) (lf 25636634718) (lf 15033983072)) (node (lf 96218677297294) (lf 53332555816989) (lf 3195205) (lf 128658296356966))) (node (node (lf 10403045515) (lf 47834058006599) (lf 66527500754985) (lf 3506559)) (node (lf 119307280507029) (lf 13893189830) (lf 68727597867123) (lf 14630469667)) (node (lf 1876141) (lf 14430036119) (lf 3449251) (lf 119860592590926)) (node (lf 92487031319405306755432466) (lf 121510733389981) (lf 3342675) (lf 92487031319405306755432466))) (node (node (lf 5301739535) (lf 1646665) (lf 130307900334283) (lf 131951059927056)) (node (lf 120407060603019) (lf 7583932433) (lf 9150688575524852891828) (lf 16912769148)) (node (lf 32438747504683) (lf 136904298930391) (lf 3440927) (lf 131955757547606)) (node (lf 2539570) (lf 778331) (lf 3490145) (lf 2539570)))) (node (node (node (lf 1335435) (lf 102816283967642) (lf 133606435250403) (lf 3408241)) (node (lf 3422773267) (lf 99740291179273090748661770) (lf 132507057873069) (lf 10469269532)) (node (lf 120956816359564) (lf 8929206032956583854226) (lf 68727329366109) (lf 123157785346106)) (node (lf 1417357) (lf 121510733373595) (lf 3473719) (lf 15435874405))) (node (node (lf 22541666230281) (lf 630857) (lf 1612345848116068390) (lf 3187075)) (node (lf 117108525703317) (lf 893005) (lf 63228563054643) (lf 136349911810076)) (node (lf 319523) (lf 16443416725) (lf 8658034801) (lf 15435874371)) (node (lf 1974447) (lf 68725718605853) (lf 3342661) (lf 138553901154406))) (node (node (lf 13624369291) (lf 56630151012359) (lf 108807751488355205353373736) (lf 10939924496)) (node (lf 3959660571) (lf 13893157006) (lf 68727597867093) (lf 1876003)) (node (lf 3154452519) (lf 66526426882133) (lf 3383707) (lf 126457662455886)) (node (lf 837768498751226002) (lf 139103322218701) (lf 3490135) (lf 837768498751226002))) (node (node (lf 3154239495) (lf 598025) (lf 129758144512170) (lf 85772107743256)) (node (lf 837755303000948874) (lf 50033618231379) (lf 1990887) (lf 113261375242286)) (node (lf 102816082665643) (lf 136904298930389) (lf 3178789) (lf 123159932829786)) (node (lf 2039989) (lf 1843297) (lf 3309923) (lf 2039989)))) (node (node (node (lf 873787397950750854) (lf 68723570860077) (lf 1876069) (lf 3391859)) (node (lf 14161191059) (lf 129207314784459) (lf 139104396091565) (lf 10469531676)) (node (lf 157236471267354) (lf 6241853525) (lf 14020102025498824769596) (lf 131953878499386)) (node (lf 25841409253391) (lf 120960977617050) (lf 3391803) (lf 16107044965))) (node (node (lf 109960827576454) (lf 1679561) (lf 15504007367) (lf 3416479)) (node (lf 83573018345606) (lf 14832738445) (lf 1666395090623021106) (lf 12482723875)) (node (lf 1368227) (lf 12617996333166656897094) (lf 3187075) (lf 16107724912)) (node (lf 1974417) (lf 105181121517887267174711324) (lf 3244363) (lf 138554169589866))) (node (node (lf 86321394720907) (lf 118211393167559) (lf 1117020816129425608) (lf 113259361976336)) (node (lf 6107127827) (lf 5302231057) (lf 112434676557187076642734132) (lf 15704809578)) (node (lf 6912532487) (lf 66526426882073) (lf 3375385) (lf 136353267253326)) (node (lf 4094074931) (lf 139103053652125) (lf 3440987) (lf 4094074931))) (node (node (lf 113809185431691) (lf 15638012103) (lf 68727060930667) (lf 13087473688)) (node (lf 981886983751221386) (lf 63227757748243) (lf 2039929) (lf 11677769774)) (node (lf 129205167055019) (lf 136904298930329) (lf 3211559) (lf 128657491050586)) (node (lf 33539064487979) (lf 6510288929) (lf 3457383) (lf 33539064487979)))) (node (node (node (lf 2617368583) (lf 581699) (lf 958565) (lf 3309941)) (node (lf 14161240211) (lf 129207314768011) (lf 9298240007367613317292) (lf 119857237147676)) (node (lf 2214830105) (lf 7852433429) (lf 16980541676) (lf 13826023502)) (node (lf 1360112928808026126) (lf 1810525) (lf 3309885) (lf 16643981413))) (node (node (lf 5033385995) (lf 1876173) (lf 1044962122311188646) (lf 3383707)) (node (lf 1253401) (lf 5302181903) (lf 16309313747) (lf 13825064995)) (node (lf 10773348927599370633250) (lf 14564384979) (lf 3293443) (lf 16644595832)) (node (lf 7717953587) (lf 123709890977949) (lf 3490127) (lf 136355683172466))) (node (node (lf 918828891648401546) (lf 118211393151111) (lf 1630362445917470794) (lf 9664503824)) (node (lf 85232590957988797898440714) (lf 6510206993) (lf 139104933028053) (lf 16241680498)) (node (lf 126455045701766) (lf 66526426767385) (lf 3244315) (lf 14362124374)) (node (lf 16443154611) (lf 6510338135) (lf 3318163) (lf 16443154611))) (node (node (lf 113811198697607) (lf 15638012041) (lf 68726792478765) (lf 123155503644696)) (node (lf 51131384602653) (lf 118211795902611) (lf 1693423836756607064) (lf 131953073193006)) (node (lf 8633859947400709554314) (lf 51133398212635) (lf 3457327) (lf 138553095848026)) (node (lf 1414163272303001642) (lf 1843420) (lf 3359083) (lf 1414163272303001642))))) (node (node (node (node (lf 1335431) (lf 12550815914) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 79724123619464) (lf 50033081278475) (lf 110016824881924623227781164) (lf 133051108442136)) (node (lf 86321998758028) (lf 8929206034056162730178) (lf 136905641238745) (lf 113262180548666)) (node (lf 7315365933) (lf 12765570287405265141786) (lf 3359031) (lf 133055940280416))) (node (node (lf 13355835527) (lf 1663171) (lf 1892455) (lf 3449251)) (node (lf 10182981059645553156114) (lf 630859) (lf 16175169768) (lf 128653330300956)) (node (lf 6509830161) (lf 14832836821) (lf 8658067577) (lf 1876035)) (node (lf 1433773) (lf 68725718605909) (lf 3227973) (lf 131956831289446))) (node (node (lf 11476787339) (lf 56630687899719) (lf 66528037642313) (lf 3539327)) (node (lf 119307280507017) (lf 113813011087502) (lf 66528306159701) (lf 14631067738)) (node (lf 1876149) (lf 972895731106496662) (lf 3482023) (lf 123159127523406)) (node (lf 102816485367955) (lf 139103053766813) (lf 3359063) (lf 102816485367955))) (node (node (lf 43433863553039) (lf 598087) (lf 130307900334251) (lf 133050571571216)) (node (lf 120409073885339) (lf 7584096329) (lf 2040051) (lf 102266258800686)) (node (lf 32438747488267) (lf 123709622509721) (lf 3473695) (lf 133055269191766)) (node (lf 2539558) (lf 6376054863) (lf 3514795) (lf 2539558)))) (node (node (node (lf 1597579) (lf 33539064504349) (lf 8634112179769926238370) (lf 3457393)) (node (lf 5570256915) (lf 99740291233316286277107722) (lf 139104127639757) (lf 10940022812)) (node (lf 2214813711) (lf 1744981) (lf 68727329235005) (lf 15369453626)) (node (lf 1941677) (lf 120410684874907) (lf 3506487) (lf 15436914790))) (node (node (lf 40133852274697) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3219847)) (node (lf 954862087250813074) (lf 14832738507) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 352291) (lf 9003002018649834406036) (lf 8658034785) (lf 15436636262)) (node (lf 16174669969) (lf 68725987057749) (lf 3162439) (lf 131957099724906))) (node (node (lf 13624500363) (lf 56630687883271) (lf 136905372803303) (lf 95667175669776)) (node (lf 6107144219) (lf 113813011087502) (lf 68727597867061) (lf 15435874339)) (node (lf 6912548903) (lf 53332287348809) (lf 3244303) (lf 128656685744206)) (node (lf 1089973376486105250) (lf 123709890863261) (lf 3539287) (lf 1089973376486105250))) (node (node (lf 5301723143) (lf 7047159881) (lf 129758144315562) (lf 10939990040)) (node (lf 981870491076804746) (lf 63227757764691) (lf 1990871) (lf 117659421818926)) (node (lf 102815948431499) (lf 123709622493337) (lf 3195173) (lf 14630559834)) (node (lf 2039961) (lf 6510321753) (lf 3342691) (lf 2039961)))) (node (node (node (lf 1105927) (lf 68723570860061) (lf 827491) (lf 3424627)) (node (lf 10403111059) (lf 129207314800843) (lf 139104127393965) (lf 13087506460)) (node (lf 1288081172622163982) (lf 7852466261) (lf 14020102025498287898684) (lf 133053390143546)) (node (lf 166029410254886) (lf 120960977551514) (lf 3473723) (lf 16108003440))) (node (node (lf 1138699) (lf 1745097) (lf 15504007335) (lf 3441021)) (node (lf 117657945956498) (lf 1695823) (lf 16443662563) (lf 12483584058)) (node (lf 1400995) (lf 1540282755513507922) (lf 3195139) (lf 16241279043)) (node (lf 131953073684624) (lf 123709890978005) (lf 3342667) (lf 133057014022256))) (node (node (lf 112710479093899) (lf 127007486189767) (lf 1117024664621449416) (lf 117657408552976)) (node (lf 3959644171) (lf 6510207049) (lf 139104933028083) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 66526963769429) (lf 3424537) (lf 138552290541646)) (node (lf 7852171315) (lf 9298167940976811344076) (lf 3490139) (lf 7852171315))) (node (node (lf 113809185431687) (lf 13490512009) (lf 62129722712141) (lf 113259898847256)) (node (lf 1286173) (lf 102157552558725185994768402) (lf 66528306077785) (lf 15369355310)) (node (lf 129204361715851) (lf 9150562459341049888920) (lf 3309867) (lf 131956025983066)) (node (lf 33539064487963) (lf 106390194929471084095537184) (lf 3506535) (lf 33539064487963)))) (node (node (node (lf 4764852231) (lf 614467) (lf 1876195) (lf 3252619)) (node (lf 14161436819) (lf 8043708269824413548682) (lf 1974385) (lf 123155772080156)) (node (lf 2214830097) (lf 14564368595) (lf 16980541660) (lf 14362001475)) (node (lf 11745452199) (lf 53332555817045) (lf 3350935) (lf 16644874360))) (node (node (lf 5033517067) (lf 1876181) (lf 1908841) (lf 3408255)) (node (lf 1261056276323049492) (lf 43435743043599) (lf 16309313715) (lf 13825761358)) (node (lf 1417379) (lf 14564384967) (lf 3326211) (lf 16912449603)) (node (lf 3959840787) (lf 139103053766869) (lf 3162451) (lf 138554706460786))) (node (node (lf 1171471) (lf 127007486173319) (lf 1630362445917470762) (lf 15369109520)) (node (lf 102814874558611) (lf 7583948817) (lf 139104933028021) (lf 16643981347)) (node (lf 7046766631) (lf 123709622509781) (lf 3490077) (lf 15369683030)) (node (lf 1482901) (lf 794719) (lf 3375457) (lf 1482901))) (node (node (lf 783705509597364358) (lf 1663051) (lf 59930564993069) (lf 15369175064)) (node (lf 85837127663781805736280084) (lf 133605361361107) (lf 1693423836756508760) (lf 133052584837166)) (node (lf 8633913990596238000266) (lf 50033349713947) (lf 3506479) (lf 15369764960)) (node (lf 1414163272303001626) (lf 1843416) (lf 3391851) (lf 1414163272303001626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6623e1c2db0ea9 0x18f42f847c580c6 0x158631e85608be3 0xb2a3e3c6270af5) (w 0x11043c447c9808e 0xd6c34047cb8f02 0x1a123e7c4410f9b 0x1f463dc878506b6)) (q (w 0x1e023e9c0db0229 0x8223e6c7ab0f9a 0x189c31247d58196 0x1f6606d870c8faf) (w 0x178a3edc36b0481 0x110427c47dd8c4e 0x1dcc06d87108fbf 0x1f8e2b085de8fc3))) (q (q (w 0x1f962a6863b0a49 0xb2a3f3c63d0c41 0x18f431d47e980be 0x1fb629285df0fd7) (w 0x10a42f8c5f10c41 0x164a3f7c4410fbe 0xba433045938c7a 0x17742b847f18f4e)) (q (w 0x1fce117813d0b56 0x10bc3fac5470be9 0x1fae3f586208fef 0x161a3fcc7df0a4a) (w 0xa5c1c847e78fce 0x89c115846a8ff7 0x1ffe12182c48ffb 0xb12400c25b0589)))) (q (q (q (w 0x18f4305480384ba 0x201e02282ca900b 0x15aa404c2930595 0x5d40d2480b8a96) (w 0x203e0a98196901b 0x82a408c1630415 0x191429248138196 0x205e2b48549102b)) (q (w 0x20662be86110acd 0x206e02f82430599 0x1db240ec0db022d 0x66240fc3df07ca) (w 0x72c00a482182d2 0x18b42c148238272 0x133c10885128b07 0x206408b48258a4e))) (q (q (w 0x20a60928118904f 0x14720e6c1db0399 0x1224253482b8316 0x20be244846a905b) (w 0xffa418c1eb0291 0x1b0c00a483386e6 0x153431848358e42 0x17962f385e4906f)) (q (w 0x16f22ddc6110b75 0x15142c545bd8bce 0x38407280148a8b 0x177c31e85d09073) (w 0x20ee31a85948ba3 0x1b1c00a483d8ac6 0x1d0400a46c78e46 0x1c9400a483f8dca))))) (q (q (q (q (w 0x1adc00a48418d96 0x190429246b78e0a 0x9041e683fc9087 0x21161ff837306de) (w 0x211e1e683c90481 0xe5a424c18f0a41 0x1f6a425c3c30522 0xeec1fe436186c2)) (q (w 0x21362a3857c8fb7 0x3c6079800b01e1 0x1d0a079c3e90ed5 0x4c076484f87d2) (w 0xfac42740ed801e 0x89c1148390909f 0x161e31e858690a3 0x79c429c5490b1d))) (q (q (w 0x109428d48558ad2 0x189c2e548578846 0x216e19c856510b3 0x188442ec63d0b8d) (w 0x21862a2856490bf 0x15f4431c6110c85 0x21960cd857d8a4a 0x9022c0c54b0b01)) (q (w 0x18d431948678786 0x15262a4856890d3 0x522435c1a70291 0x8ba361c75f0d86) (w 0x4e4103486d8b46 0x109428e486f826e 0x21bc41888718846 0x1e8c372814890df)))) (q (q (q (w 0x4f42a085728dcb 0x15ce0c482068a83 0x21ce104804b040d 0x7fc43ac83b0b11) (w 0x18d42e9487783d2 0x44a2e4c5c910f3 0x954166487b90c2 0x21fe42383fc90fb)) (q (w 0x220629585270f11 0x220e29685310f11 0x1b2c3bf886b0de5 0x162e3e3858a90d7) (w 0x1fa3e3c3e90ddd 0x221616682c50092 0x1d7a443c22504c5 0xabc120488987d2))) (q (q (w 0x222e1fe82c5044e 0x1d62446c85b0231 0xe42447c3e907ca 0xfa439048918532) (w 0x22561f2877a9127 0x1da244bc4410859 0x1bac00a489987d2 0x1afc00a489b8d66)) (q (w 0xf7c3ad46bf8e3a 0xf7c3c0489d87d2 0x1e1c2028782913f 0xf7c3bf48a187be) (w 0x22961ef86ca9147 0x229e3c0852f0f55 0x66e0cd88190231 0x206638880cd0d49)))))) (q (q (q (q (q (w 0x15a4322c5e70c89 0x22a640b81188ad3 0x220c3c2852f0f71 0x183e2a3860e9107) (w 0x22ae37783510e01 0x1a7c3c583ad0ed9 0x22be31e85fc915b 0x97c16648b18c42)) (q (w 0x85c0b4820084bf 0x22d60a181f09167 0x81c105809b03a1 0x185e3138616916f) (w 0x54c3c281ad0de5 0x162427d81e30f96 0x18542a685430c42 0x101429184b10c26))) (q (q (w 0x1e2c26287830f02 0x20142fe454d8f12 0x11d43e5845f0946 0x12c0be81ad0f0a) (w 0x148c104820702c6 0x101445a87830d96 0x6e43c587830f02 0x13c42a681c10e1a)) (q (w 0xfa43ad84ef0f0e 0x17f42b988308bfb 0x15340dc81c10e1a 0x1e1c278877f0d96) (w 0x15361f4875b09de 0x19622b9c25d0599 0x89c16245fd85d2 0x54c3b946cb844a)))) (q (q (q (w 0x20c643e8240900b 0x78c30a86350b11 0x22e60dc820690fb 0x22ee16283410735) (w 0x1532309c8370c25 0x188427f454d87be 0x22f61748764906f 0x1ea245fc4230935)) (q (w 0x1d9a460c4f109de 0x2304461c76109da 0xa601482cc9183 0x188a462c1db0411) (w 0x162c0ce48c790d2 0x1534275889c9193 0x232e31685328a9b 0x233609e80010ada))) (q (q (w 0x1e0a263c4c709f9 0xd6c27e48cf87be 0x234e31a861491a3 0x1da246ac473094d) (w 0x1d8246bc7ab09e2 0x235e46b84e909d6 0x236627384eb0ecd 0x23643de84ef0ed1)) (q (w 0x14d4299800091b7 0x14d614c82ca8a67 0x12ca46ec02b0599 0x6240bf48df898a) (w 0x238e31a857891c3 0x23740d245958b2a 0x238647081a491cb 0x238409a81370349))))) (q (q (q (q (w 0x1c640b4870091c3 0x23a61a082cc91cf 0x672475c1c10405 0x152c2cd48ed82a6) (w 0x166e31c88eb0a97 0x10ba477c4c50a29 0x107c20848f182a6 0x164c31848f38276)) (q (w 0x23de1d9851091eb 0x11c22a3c5470b19 0xb3a47cc04b009a 0x13143c348fb852e) (w 0x23f627584ef0f12 0xe74386859b0a21 0xd04420839101d2 0x23f4065852304ba))) (q (q (w 0x58c47c87870f16 0xa5c235847308e2 0x23cc40f83eb0e8e 0x13c41ef872509de) (w 0xa5c162854d113a 0xf7c2a683eb0e8e 0xa5c45d459b903e 0x23e61f587469177)) (q (w 0x153440f859b1176 0x1d422a6c89d07be 0x110427f459b85d2 0x23f6244846c9177) (w 0x23e247fc4c30961 0x207c14b88f987be 0x240e261851a9203 0x147a482c1c10e19)))) (q (q (q (w 0xf7c33e49078986 0x22f645e86569213 0x242e27484e70821 0x243609d822b0821) (w 0xe6a433c3bf10cd 0x902487c0e90606 0x9542478391077e 0xb3c23582250682)) (q (w 0x23e427884ef121a 0x24042a6889d1146 0x200c47c4911903e 0x2102401c901113a) (w 0x954162491387be 0xe441df89158482 0x200c48980130606 0x11c42358047091e))) (q (q (w 0x23e427884ef121a 0x207c488889d1146 0x20aa401c54d1202 0x5fc480c14309ca) (w 0xe6c1c880e9077e 0x20ac19484e4921b 0x25c0bf83470286 0xc0c27784eb01d2)) (q (w 0x24040d0817c812f 0xb0c04b8395077e 0x228c401854d121a 0x13bc27588f9114a) (w 0x25e44e881f0606 0x244c04b80e90415 0x20e41ca4097903e 0x21ec0f2417f878e))))))) (q (q (q (q (q (q (w 0xd8405883468343 0x3340d0482b8026 0x1c3434f811d0382 0x242443dc3df0f0e) (w 0xa4416180971056 0x17c27788f91146 0x4c44e830302fe 0x153440f88a51226)) (q (w 0xefc1e18914812f 0x4c18180970722 0x207c44e854d1226 0x82a04bc8f91146) (w 0x8240e8814302fa 0x15341c683c710f6 0x13bc452881f1006 0x77428f417f913a))) (q (q (w 0x21ee10388b70787 0x148443d818b02f9 0x5fc27788a51006 0xb1414883611212) (w 0x1534451800904ba 0x25c00288f900fa 0x22de40f889d00be 0x1e1c38681c10341)) (q (w 0x48c32d41a187be 0x32c45b83df0342 0xd84484817f072a 0x207c19e82c50522) (w 0x1402f84ef1146 0x1dc44e825d0012 0x5fe47c809700fa 0x23b40d0c8e30c29)))) (q (q (q (w 0x1bcc0e08169096a 0xf7c3c187870e1a 0x21f425a48b79142 0x58c103487d82a6) (w 0x240e23989029213 0x185422f890d895e 0x23b42bc85430bfe 0x6e4104838b1212)) (q (w 0x1e0c3c386f310fa 0x228440f854d07be 0x5fc1a382eb116e 0x25c03e802304ba) (w 0x13c444f805f11f2 0x25e401889d09de 0x22da0bfc90102f9 0x1241cd82eb0416))) (q (q (w 0x25c022804700f6 0x23e440f880300be 0x2274278889f09de 0xe240bf887a812f) (w 0xd0417d82cf0532 0x20c20bfc4ef09d6 0xe542a1c227077e 0x1bca30ac84b0736)) (q (w 0x15cc489483187be 0x25c0bf861501d2 0x207c45188a511f2 0x18562a68803113a) (w 0xe5243dc39d120d 0x90448983bf01d2 0xb34148825504ba 0x207c44e854d0596))))) (q (q (q (q (w 0x21f604b88f91146 0x185407582990735 0x2274401854d02fe 0x23e445288a3103e) (w 0x219c448417f812e 0xa64167834104aa 0x9544334615801e 0x22461678391044a)) (q (w 0x25c44882910a85 0x207c2a6889d1146 0x1844301454391f2 0x23ac23185970c07) (w 0xf7c3c3870d02d2 0x9fc2a183950196 0x228c40f854d1122 0x13c444f88a111f2))) (q (q (w 0x233c44e809709de 0x23a40bf88311006 0x5fe44e88f9012e 0x21f412e815d11c1) (w 0x185427888a5059a 0x25c0bf88e9044e 0x227440f88a311f2 0x22420bfc54d1006)) (q (w 0x25c0bf82cf0682 0x227440f88a311f2 0x151c2fa40978a9a 0x9760e081fe82ff) (w 0x17fa2a1c16908c1 0x15362c485478c6a 0xe42308c4c30a39 0x7f230ac3bf05fe)))) (q (q (q (w 0x114425348038a96 0x17fe47185fe903f 0x148243ec2e90f6d 0x8a41cd48918656) (w 0x18b42df489d844e 0x18b42d945bf8b46 0x8bc14585a30b67 0x22861dd83f8913f)) (q (w 0x22ea451c2970735 0x11d428b48a58a46 0xc7c19083f8916f 0xc06180839a919f) (w 0x902471c6270be5 0xee41c848e98772 0x2406193824091f3 0x902488c455094d))) (q (q (w 0x65a1afc35f06c6 0x24560f389138b16 0x90248bc3710481 0xc84120491984e6) (w 0x24761db88e89237 0x247e262835509f9 0x1172490c87503c9 0x5fc0f3490d921a)) (q (w 0x5dc0d2417f885a 0x248e301846082ef 0x19be33a866f0029 0x2482492c36507fd) (w 0x23ae47589218382 0x168a493c143036d 0x232e11780011196 0x24a60dd81bf1199)))))) (q (q (q (q (q (w 0x8d411d837707fd 0x24b6194851a9257 0xf9e37683e70ddd 0x1a6a497c27907fd) (w 0x7a2498c75901a2 0xf8437849139226 0x107c20749338dde 0x9861398260881f)) (q (w 0x147a49ac2970589 0xfa408a49378776 0x10e621c88f29273 0x13f249dc6350ac5) (w 0x131449ec5250fd6 0x1fb63f683f6927f 0xe044a0c8790c7d 0x14ac1d189438a4a))) (q (q (w 0x13c4208494587b6 0xa1c465441189de 0x20f410042818502 0xe4402682a0928f) (w 0x218408c4949872a 0xacc24d494b83ca 0x253623a845c8937 0x1f4c49dc93b0ba5)) (q (w 0xe124a7c0db070a 0x15ac2e9811b0576 0x191c31f85a10c6a 0xbb4465456b87ca) (w 0xdbc120495185e6 0xdb448b436f86e6 0x254e0678384922f 0x63c24d4955850a)))) (q (q (q (w 0x33408a449b894e 0x192408f866c92af 0x256e1d1838492b3 0xfda403c04d100d) (w 0x45a2e8c3830ba2 0x16da2b4c5250ad2 0x4146853f0b3e 0x214e42985cc92bb)) (q (w 0x2b4348495f83ca 0x258e40b811492c3 0x4544b2c86103c9 0x1bf4244870292cf) (w 0xfda4b4c52d0a4e 0xb223eec5cb0fba 0xb6c37e42c980be 0x25b6381848912d7))) (q (q (w 0x25b242dc85b0229 0x484348496d8746 0x10061a4840092df 0x191629286450b99) (w 0x205c3e949718672 0x25ce31f8524902f 0x25ca4bac3b30fd9 0x14444bbc6330c6a)) (q (w 0x25ee1d187ec92f3 0x25f631986350c7d 0xfda2d6c5ad045d 0x25bc1fb496d92da) (w 0x1bca4b7c39d0782 0x218c2fa497f87f2 0x1bf422084290a4a 0x10a42f884fe8beb))))) (q (q (q (q (w 0x17c637c86fd0882 0x1bac27782630589 0x26062f385cc90c7 0x25f6292897d0a2d) (w 0xf8c4c1c8ab12e1 0xfe24c2c6ef0492 0xcba4c3c3290656 0x25861ce83ad12c2)) (q (w 0x25c24c4c24912e1 0x13bc377824907c6 0x1be437888630dda 0x26362a586469317) (w 0x14924c7c5250406 0x1a441f180cf0ad6 0x15ae1fc839d0796 0x2614379898b0692))) (q (q (w 0x218c37684ef09ce 0x452431c6f90de2 0x139c455896f0fc6 0x1bcc418812109de) (w 0x32c41c83b70d22 0x1acc431839b0722 0x188c27e47e38dd6 0xe8c28886330c6a)) (q (w 0x136438184c308e6 0x1bc4273870112fe 0x25fa319c32b0652 0xcac31988319156) (w 0x18ce27384ef0652 0x1bb241cc9890dd9 0x16842c8486385b6 0x14940f286470b23)))) (q (q (q (w 0x25ba4c2c1b912df 0x13040dc84ef1266 0x1f8c23286331317 0x1b9c10b897c9323) (w 0xcac34884c11046 0x264e375839d0782 0x25c4418c3491061 0x264e1f386ef1326)) (q (w 0x13641ca809b0981 0x9244c98703077e 0xa5c14e86ed002a 0x13bc27386ef1322) (w 0x1bac35987e308ca 0xb123f1c6f908e6 0x218c013c2cb004e 0x260a4c8c6f30dfa))) (q (q (w 0x25fc37c86ef0492 0xe4414b86ed07ce 0x13bc194832b0c66 0x9c41c432989ce) (w 0x24cc45586338df2 0x1f8c27786ef09ce 0x90c4b848398de6 0xba43278077059a)) (q (w 0x7240a449838dfa 0x12340e686f70d66 0x119414f84c11306 0x1acc37988ab1072) (w 0x14001823b0dd6 0x1f8c19484e70dde 0x1bba41cc4ef1266 0x13bc49987e30c66)))))))) (q (q (q (q (q (q (q (w 0x9c2b586ec8c67 0x1bc43f186330692 0x211c28f456b9072 0x15ac232898a8c67) (w 0x8140bd456b8652 0x1b9a41cc4bf08e2 0x119c4be8217040e 0x264424688390982)) (q (w 0xedc3818691012e 0xe4430a839d0782 0xc23986b30736 0x12362b587e30652) (w 0x261230ac3b707f9 0x119414b84c107ce 0x13bc194856b091a 0x16440f4432989da))) (q (q (w 0x25a42738700891b 0x9c13143298652 0x10044b84263858a 0x1bb412482db0de6) (w 0xe44377893304c6 0xacc15886f909de 0x1c0c24586fd0a52 0x1bac1948241091e)) (q (w 0x1a42194c4ed0dee 0x15ae06580f90212 0x17544b685170706 0x18f431385df0c62) (w 0x92419a85c70b96 0xacc1fc46b38dda 0x17ac31685a28fc7 0xb64266840b045e)))) (q (q (q (w 0x17dc3ef84290b47 0x173431e85e70c42 0x92422083350b8e 0x16ac2ee861c8b8f) (w 0x20da269c22f09a6 0x10a22e6c4410a62 0xb4c2e348398882 0x25b60da864e8b8f)) (q (w 0x169c1174983824e 0xf9c41885c68b4f 0xacc13187030dda 0x1ac437482b1091e) (w 0x1be422c86eb0dea 0x1bf438089690dde 0x22ac3f285cc8b8f 0x1be438086fd12d2))) (q (q (w 0xc7c190893312fe 0x1bdc2e3824105fe 0xca417584a90dd6 0x171e27384ef09da) (w 0x17361c0827f04c5 0xcdc2e586270baa 0x1acc1d186ef0dd6 0x1be423988ab0746)) (q (w 0x25fc38089690dde 0xc7c19086f11266 0x1c0c12082ff064a 0x139c2e384890916) (w 0xca417584ed09de 0x146a17fc6eb0dee 0x36c101432589ae 0x171e14982628653))))) (q (q (q (q (w 0x902359c8630dd6 0xa5447c45c78b8e 0x1ace35986fc9063 0x8ba431c0db0709) (w 0xf9429245ab8b56 0x23e43f584fe91f3 0x190e32185248fd7 0x10a4217815f0899)) (q (w 0x16fe2df822e889b 0x14922ebc5e70bad 0x1fe437e4969931a 0x17d62fa86f892ff) (w 0x1bf24bfc97f0df1 0x13c14f498b9222 0x14524c6c46d08d6 0x18dc1fb895b0ad6))) (q (q (w 0x15ae1d185e30baa 0x98a4b4c96903fd 0x1bca4c8c6ed052e 0x24cc1ee87fb076e) (w 0xf2428d43dd8dde 0x1c0c37984d91327 0x1faa4cac5270a5e 0x1be437e89978882)) (q (w 0xd241ff4995932a 0x266e20185f49333 0x8ec3758379131a 0x267637c86ed0492) (w 0x1c044ce86150de1 0x13bc37782ff09ce 0xbfc27386f71222 0x14f406c80008c2b)))) (q (q (q (w 0x258413f85dd070a 0x554338846b0bda 0xd54201840b05e6 0x17d419d842d0692) (w 0x1bd435886e912e2 0x1be437e844108b2 0x172c31f86350ba6 0x23e432086270be6)) (q (w 0x19c44b085cc8b97 0x1bac1a483550666 0x174c2e584ff0dde 0x18fc31e86350c42) (w 0x110437788f90c76 0xe0a2e5c6f90dfa 0xffa2e6c5251282 0x172a2f9c3fd064e))) (q (q (w 0x264c38184ef0952 0x139c380861505fe 0x18ee1db87fa8b97 0x18ec37889110b95) (w 0x139c17f86f70c2a 0x1bcc45589948b97 0x13bc27387010b96 0xbfc37b891105fe)) (q (w 0x25ac4c8461589ce 0x13bc2e586f30dd6 0x1bdc48886150de2 0x11aa2e5c4e705fe) (w 0x92420082af1336 0x17d230ac6f90dda 0x1ac4374897f0b46 0x1bf437c82490dea)))))) (q (q (q (q (q (w 0x18ee423851a8b47 0xa9422c86150b45 0x18ec38189110dda 0x1bbc17f84a90b8e) (w 0x904273870109de 0x18f637b86eb0b96 0x18f437989110d65 0x1bac37b85cb0482)) (q (w 0x172e27384ef05fe 0x1bdc1f383dd0b8d 0x18543fc43dd8dd6 0x1bf44c382410b8e) (w 0x1bbc37c86eb0dee 0x172c26184e70e02 0x244417f84ef07ba 0x185617f84e70dee))) (q (q (w 0xcb4195856b0e05 0xa5c12086f109b2 0x189c16d86ed0526 0x1bac37b87df0c4a) (w 0x22ac4c5827f0986 0x12dc23586150de6 0x1be417f86f70b96 0x13bc1ee84e70e02)) (q (w 0xcb4296898a865b 0xbfc37b84e70e02 0xf7622784a6865b 0xe0a196c4ed0659) (w 0x18fc31a85d3019e 0x8ac479444f8a4a 0x10e6112843889b3 0x56a207c13b081d)))) (q (q (q (w 0x8a4184415b826a 0x139621284e48613 0x742209c13b0825 0x8a418641d18272) (w 0x5ee09b817a861b 0xa7a0bec13702f9 0x8a4183429f844e 0xc2e114830a860f)) (q (w 0x138a0aec13502b9 0x4e40e744e3884a 0xa8e11382a2839f 0xa8224cc4230931) (w 0x108422b42a1844e 0x1276211849c88af 0x242a22ac42108a9 0x894130456b8276))) (q (q (w 0x104609d841084c3 0x112a2e5c52d0fbd 0x87c147444b8832 0xa3610f828c851f) (w 0x1352145c21f0515 0x107426844d5883a 0x71609881c489a3 0x1212243c41b090d)) (q (w 0x88417c44858836 0xbde11082f685f3 0x55a0b5c12f02d5 0x8741294157825a) (w 0x94610e825084a7 0x101a204c1330811 0x4cc20544078266 0xf7e1ef88288817))))) (q (q (q (q (w 0x1f4a2e9c52f11a1 0xf6c4ad461587ca 0x18d629687ee8c4b 0x25720e6c1390399) (w 0x87c140463d843e 0x18fe1ed897a8503 0x1742320c22112a1 0x8d444545d187b6)) (q (w 0x14f629e80008d67 0x229fc53f0001 0x14e400045378a6e 0x629d80008a73) (w 0x4f229dc56d0279 0x15c409e456d8ade 0x15be2d2822e827b 0x1492117c5a9045d))) (q (q (w 0x189c2ab45258c8e 0x15662f385588aaf 0x156a2afc5e70abd 0x18b42f5455b8b42) (w 0x168631685ae8ae3 0x14da2d2c62f0b81 0x18bc2b645378c5e 0x15be317856e8adb)) (q (w 0x169a29cc61f0a71 0x182400045a78c3e 0x8be304822e8003 0x16aa29ec5dd0a79) (w 0x167c29f45a98bba 0x4d609a80148a7f 0x520a0c1410029 0x4dc00a413b8276)))) (q (q (q (w 0x4e609c8014826f 0x5209fc13f0029 0x1b7400a459f8da2 0x16be36c80148b57) (w 0x522e0c68f0029 0x1b5400a45dd8dc2 0x5632680148bcf 0x522003c0070291)) (q (w 0x440a4400d801a 0x52635d81488023 0x101a204c2230811 0x88c20544078446) (w 0x102620b84088817 0x102a203c417080d 0x8ac207440b882e 0x104e20f84128bd7))) (q (q (w 0x10422b5c22b0ad5 0x8ac09d44118456 0x52639581488277 0x16aa2cfc72f0b3d) (w 0x1cd42d745ab8e72 0x170634b85c08b5f 0x179a2eec73d0bb9 0x194c00a45e78e62)) (q (w 0x18261f2894e802b 0x25c230fc52b0c7d 0x8f4359462787d2 0x1bac46782408c5b) (w 0xcea317c32d0dee 0x168a31fc84310b2 0x149c15789110802 0x11ac38183e70dda))))))) (q (q (q (q (q (q (w 0x18ec37785c70e02 0x12e427784e7097a 0x1bac317823b054a 0xbfc22c84a90dee) (w 0x22fa1f3c4ed065a 0x171e48885a3831e 0x18be00680070271 0x25ca31dc3cf07f9)) (q (w 0xa144a1464790f2 0x110c22287f28c9b 0x1ace025817c8d1f 0x161235dc93b022d) (w 0x152449c45858a7a 0xcda36ac8150da3 0xcda36cc4fd10be 0xa4413146dd8c8a))) (q (q (w 0x794368858e8dc3 0x1bdc2f982408da3 0xe432047d38dd6 0xe141c0815505b2) (w 0x16ec2eb842d0582 0x210c321881511c6 0x1bb422082850492 0xabc48882630dfa)) (q (w 0x1bdc375839d0566 0x1bbc37c86b10dea 0x1f4c15284e70e02 0x1bec37884ef1266) (w 0x33c49c42a587ce 0xa9615283fc87cf 0x1c0c37e84931221 0x1c0437b85270a5a)))) (q (q (q (w 0xff2216c7d309ce 0x10b415287df8772 0x12415142a58fa6 0x1fbe16682c5085b) (w 0x190a414c5a3094d 0x1bec37e894d0c06 0x22fe13f82ca90bf 0x91612582451195)) (q (w 0xa92467c3ad12a9 0x14fc2e242a589da 0x44003889a91a3 0x17c08b48f3801a) (w 0x1bf423a897c91f3 0xbac1ca490b8df6 0x260449c83370196 0xcda499c8150a92))) (q (q (w 0xbc422749418b92 0x23ca4a7c6ef089f 0xb324a8c6f703da 0x256e0248003110e) (w 0x259a191c3230a3d 0x62c24e495d8382 0x11ac4b3c47112c3 0x15a6032856892d7)) (q (w 0x112e2b685f90895 0x10142e588b11299 0x9c44d45cb898a 0x226a1c7c38f100e) (w 0x1fca2fcc82b0166 0x146a458c4830902 0xa5c4b544dd89ba 0x25c6065893892d7))))) (q (q (q (q (w 0x25ee06783ad0705 0x25cc37d887912a9 0x32c0dc820892fb 0x23ce37b88f2930f) (w 0x232a4c5c39d0a41 0xf54120499180de 0xb744b643d387a6 0x181e2a0860687ab)) (q (w 0x1be2496c3271259 0x11d4288496d89e2 0x14540c384849327 0x13c448844858a22) (w 0x144421f88d4932b 0xf5437e48d589f2 0xcda4cdc2db07ab 0x7ac479499d85e2))) (q (q (w 0x268613a84a6933f 0x1be24d1c9830fd9 0xce24c4c4ed1312 0x103423549a58496) (w 0x169c2ed83b4934f 0x12bc04882f6876b 0x125428e42f78962 0x16a430284848b4f)) (q (w 0x176e2df82f6890b 0x219c4d085f9068d 0x17e637b86eb0a42 0xa742fc83890a41) (w 0x13c426c846b052a 0x13144c9429d8912 0x181603588ca8bf3 0x10344d382af1319)))) (q (q (q (w 0x26a613c882c9327 0x5e44d5c0e30415 0x2cc058889a82f3 0xe5c04e830a935b) (w 0xee414a8831135f 0x9e441442958476 0xffc1a4893c9363 0x1c0437f89b3898a)) (q (w 0x26d6381899b0de6 0x1bbc1ff83491311 0x26264da899b0de6 0x1aca4d9c9b30e05) (w 0x26de10382090312 0x5c424e4985930a 0x26ee23384c09373 0x26e623889b908d5))) (q (q (w 0x20a24dec36307fd 0x12ca4dfc23508a2 0x23524e0c39505d6 0x26d246ac8690fae) (w 0xffa4c4c98909de 0x26f437749b59352 0xeec34886f1089e 0xff41ce884707a2)) (q (w 0x1bcc4c486f70dd6 0x1482227c6ff1336 0xa841cb49c38926 0x2524185800b013a) (w 0x263422884d88543 0x25f2185c489105a 0xf44348839d136a 0xa941fe83bb0de2)))))) (q (q (q (q (q (w 0x26244cd86f3089e 0x25f61ff86f29293 0x22ec37c49899336 0x1f5c227870109da) (w 0x26241a486fd1086 0xf04120444f9292 0xacc4b043c1878a 0x24321e2c46b08e2)) (q (w 0xe541cb82eb04fe 0x252624584a6921b 0x11aa4b0c2f50675 0xb4430249898916) (w 0xcd416082ef05ae 0x181612489a512c2 0x1bba4c6c4e9089d 0x1ac4c8499b89d6))) (q (q (w 0x258430282c10696 0x181616882d70492 0xce415d83f51151 0x13ac37782490c0a) (w 0x113c35886e90dea 0x16ec42188590dfe 0x1bcc4c686f90c86 0x18164d783908b77)) (q (w 0x7424b0c4df0a3d 0x2636103820b0136 0x245a4c8c3ff0b75 0x1bac37b87df8fbe) (w 0x16ec22789910de2 0x264626f88f28b77 0x269611b823b0fa5 0x13a437c82490c7d)))) (q (q (q (w 0x113c37f85bb05e2 0x262a2ddc44f1336 0x1bba31fc45d08e6 0xbc436e499b89e2) (w 0x113c27385ba935f 0x16ee10b86e6889f 0x18123ffc27f0ffd 0x227a4dac7fb063e)) (q (w 0x9cc131403f807e 0xc7c3fd489f858a 0x271e1488604938b 0x45a116c22d04a5) (w 0xbac1cd89c98196 0xb2c121805f066a 0x62c0bd49cb858a 0x1dc03a889a939b))) (q (q (w 0x21b42d9828c80eb 0x12d40eb84d4851b 0x124428e45b3895e 0x274614c82c4939f) (w 0x9024e9c353066d 0xa3226ec86709ba 0xe041c1803d05c2 0x26bc43c834f0696)) (q (w 0x1ba437a86fd12e6 0x1fa4eac2f1089e 0xb2c0138047036a 0x275e22786ed08e2) (w 0x19c24ecc0cb11f1 0x21644e989db83de 0x275c13f83810baa 0x275417886f70ad6))))) (q (q (q (q (w 0x175627586ef08b2 0x21b4299824f0675 0xe040e182830512 0x21e41a7834b096a) (w 0x25cc4d788590c2e 0x175437d84051086 0x1ac437486f505e2 0x13ac37784e90df2)) (q (w 0xe6c04f82088507 0x11c44d817b01d2 0x11ac0c582cb004e 0x113c376829708e2) (w 0xa0c37886f70ad6 0x22a2023c6f30dfe 0x1bb4165809f80be 0x4944ed4289889e))) (q (q (w 0x16ca144c2890bab 0x10a411783330c36 0x17541fb84a10696 0x11cc23b84dd04ca) (w 0xa4442f845d0e06 0x1bdc375828904fe 0x113c37686e90dea 0x238c20286ef09ea)) (q (w 0x25cc2a388430c2e 0x1bec37c87e50bbe 0x2542144c6fd0dfe 0x98c16289a1031e) (w 0x6f4258434b8dd6 0x11ec2d4813d0996 0x53c123830f0e06 0x10ac214824109ba)))) (q (q (q (w 0x614253843f08a6 0xa4422e846308e6 0x1bac144834b04fe 0x1ac437486f50dee) (w 0x1014377844f0dda 0x151c421861711c6 0x1bfc37d86f912e6 0x13ac14186f1008e)) (q (w 0x11e37f86f309d2 0x91e120848f0a41 0xa0e2f088d50bc5 0xa2628882ad0909) (w 0x2712156c7c908e1 0xa4c4c4430f864e 0xe3e04e838e8697 0x11de14b87fb072e))) (q (q (w 0x12162d882e10add 0x1f9431088bb0df9 0x1214128448f8df2 0x17d4220842b0042) (w 0x113c37486f50dfa 0x132e3f28836890b 0x13fc38044dd8882 0x1c0c26282828bab)) (q (w 0x1f5c2ea843f105a 0xfda141c7010bc6 0x123c37982831306 0x1bfc023870109e2) (w 0x175626284fa8507 0x130c0f589cf11e5 0x18842ea870309f6 0x11041ad86710fca))))))))) (q (q (q (q (q (q (q (q (w 0x175627886f90dfa 0x1ba437a86310511 0x116426287e5093e 0x2652144c7010e06) (w 0xbac4a145e184aa 0xa6c4d685e1068e 0xa7423586f104fe 0xd641a482890912)) (q (w 0x17541ad867106ae 0x1bfc02387010506 0x1bb437b84110de6 0x268c2474283889e) (w 0xcc4242428989e2 0xd6442188e3080a 0x13c437c828906ae 0x11140a7842a853b))) (q (q (w 0x11cc484845e888b 0x1b9c27d843f094e 0x188425881b90382 0x185c14e89730a8e) (w 0x1be420287e51086 0xa9c22e429d89e2 0x16c42b7856d08fe 0x10a4215802104a2)) (q (w 0x111414e84c909ee 0x151c144835906ae 0x1014421897311c6 0x13c437c82830df6) (w 0x1ac437486f50662 0x11c38086f3089e 0x122428e40218dfe 0x4f40c0899e84a3)))) (q (q (q (w 0x13f42d484490992 0xb8417384c709fe 0x1fb431081250ce2 0x1ba437a86fd0fca) (w 0x1c0437f89a30d62 0x1bcc02380211156 0x1364218882c8043 0x16a430e84d0808f)) (q (w 0xa0e02f82cc8303 0xa2619c881b0231 0x240214ec01f04a5 0xc5c0c0447f855e) (w 0xa6c165418183b2 0x14420ecc0751136 0x129a0c0c5170302 0x114c41443178562))) (q (q (w 0x23429944538482 0x26a44968240890b 0x10b416644d18912 0x1fba216c25b1002) (w 0xac42d1456d84aa 0xc5e18b88288adf 0x246a2b7c56f1221 0x12f428d846b055e)) (q (w 0x1bac19682ff0972 0x22ac26542ff8dee 0x1be437e844109de 0xcb6273870109da) (w 0x139c27788ab0fd9 0x1bcc010832d1306 0xcb62d4861c8043 0x151c22f82e7007d))))) (q (q (q (q (w 0x1bd4202897310be 0x1bf423a844f0dd2 0xa74454403f8df6 0x168442188590672) (w 0xebc1f782e710da 0x10fc414429d8762 0xb2c12182910852 0x217414444bd859a)) (q (w 0x13f431586211016 0x11da144c44f0dda 0xe8c37885a3873a 0x113c37686f30042) (w 0x175401f896c8bab 0x841d183b1075e 0x178638186ff0de6 0x8437486f50539))) (q (q (w 0x11dc01f844f0de6 0x1bb437e85e10dde 0xec41d7839d089e 0x1bcc01083a30de2) (w 0x8201fc7030dfe 0xa7622786ed0b46 0xe5414882fb08a5 0x17c08b80cb072e)) (q (w 0x9ac2df42fb897a 0x1c0426284f905ee 0x152446988e305f6 0x20544b988430c42) (w 0x13c437c84050fca 0x1ba437a86f70dd6 0x1bc41d883af073a 0x1c0c37980210746)))) (q (q (q (w 0x113c37686ef0df6 0x1bdc37582fa85ef 0x13141ac85da85f7 0x234c47182fb0e02) (w 0x20544b988430a92 0xbdc27886f9080a 0xe7437486f50dde 0xe8c37883b1075e)) (q (w 0x113c37686f30042 0xa2217bc6fb0e06 0xbdc2748701098a 0x1bfc01f87030baa) (w 0xe5406589628513 0x117428684af05d6 0x151c46989cb04fe 0x20544b985491302))) (q (q (w 0xe7414486f9080a 0x1bcc01083a30de2 0xbdc37d844f0dda 0x1bfc01f87030baa) (w 0x258c01c84848513 0xccc12784b51152 0x210c46988e3089a 0x13a437c840512e6)) (q (w 0xd3c43685a90bf6 0xcc414483511156 0x127c2ea86fb05ee 0x1ac437486f5007e) (w 0x1bcc01083b1075e 0xfe27787030dfe 0x1bba144c27f004d 0xe8c378803f1266)))))) (q (q (q (q (q (w 0x841ce86f30e06 0xfe01086f307de 0x7660ec80750ae5 0xf7c33880a90211) (w 0xcfc19742f780be 0x13ac380897f0986 0x95412082fd0156 0xbdc16582cd0526)) (q (w 0xe7437b86eb03b2 0x1bb401083a50d22 0x193c40a8549089e 0x2ae37986fd05d2) (w 0x123c2d9837b0c7d 0x151c37c8509080a 0x16a430e897311a6 0x1ba437a86fd05ce))) (q (q (w 0x8437983a1073e 0x37c30a86e685f7 0xbec37d81d90156 0x20542a482e90c9e) (w 0xe94348803f0dfa 0x1bb437786f30042 0x12244c540ab889e 0x1fbc249898a83b3)) (q (w 0xdf447c82ca85f7 0x129c239845d04fe 0xbec1218429087e 0x210c2a4854711c6) (w 0x1bec202881512e6 0x266c37c80ab03b2 0x8401f86f10dfe 0x1bca055c44f0dda)))) (q (q (q (w 0x2ac17dc02107de 0xbf631084f88157 0x17c03a89c905ed 0xbde4c0861880eb) (w 0x2aa197c4890a41 0xfbc37886ff135e 0xa74055c0210de6 0x13c436a86ee853b)) (q (w 0xe7417583950196 0x1bba199c0ab0042 0xcce19984f10dba 0x13c419984e91155) (w 0x129c37e43338de6 0x90c214843f0942 0x276422e82cd08e6 0x210c2a4854711c6))) (q (q (w 0x1bec202881512e6 0xe441ca87fb04fe 0x113c3768021073a 0x1bfc19986f90156) (w 0x234c1c7890c86fb 0x1bec20289730a8e 0x841ce837d053a 0x113c37680ab007e)) (q (w 0x2ae37f83330df2 0x202c12180750599 0x102c27f862b0be2 0x21b417485710c9e) (w 0x1be438082650882 0x1bf427684e705fe 0x1ba437a845903b2 0x12a41ce844f0dda))))) (q (q (q (q (w 0xe7c1d0803f0156 0x8437883a50d22 0xc9448840758de6 0xa8a0ecc2410926) (w 0x98c0ec895b0476 0x90c19c41d989de 0x1bf40ec82350fde 0x210c4c087d71176)) (q (w 0x1be43778701102a 0x1d427684ef09ce 0x113c37686f70dd6 0x84055803f073a) (w 0x8ec24c407585f6 0xa7627780aa83b3 0xfc010839d0a3d 0xe5406586d4807f))) (q (q (w 0x1bbc010839d0972 0x2ac01f8075053a 0x86379802107e6 0x25fa01fc2f10669) (w 0x265c37c4075898a 0x1bf449f86ff09da 0xef438086f1036a 0x18ec1fe8349122e)) (q (w 0x1c0c37586f707fe 0x208c10440ab8042 0xbee1fe8020853b 0xffc139809f0599) (w 0x8417d83cf0fa6 0x19c4091844f0dda 0x1bac37b83ff06de 0xbec1e780ab0c9e)))) (q (q (q (w 0x191401f409f8042 0x1c044888074807f 0x1bb4010836504b6 0x1d61a486f7089e) (w 0x90c03a803f0ddd 0xf6411a862d0566 0x26941ff83fd0692 0x1bc422786ed0042)) (q (w 0x1c0201fc09f0e06 0x841dc89171366 0xff401f86eb0dee 0x24d4414403f8042) (w 0x1d63e9827904e6 0xfe010803f07fd 0x27c4d283d907f9 0xfc37f82a5046a))) (q (q (w 0x26142dd40ab8042 0xa5c1fe839d1216 0x1bb41398075058a 0x27c3488703089e) (w 0xfc37f82a5046a 0x841ff80ab0042 0xd941dc8604807f 0x211c1234075922e)) (q (w 0xbec1ce8942813f 0x1bbc16282f104fe 0x269404f836304e6 0x1bac37b844f0dda) (w 0x27e37f8021007e 0xfc37586f710fd 0x9cc3f740ab8042 0x27c0558235048f))))))) (q (q (q (q (q (q (w 0x27e378844f0dda 0x8d413989a90fdd 0x20542eb89528157 0x1bc412a82c504fe) (w 0xf443488847073a 0x1bac37b809f07f2 0xfc010844f0dda 0x1bfc1ce86f1129e)) (q (w 0x27c1fc83d10d22 0x1be204fc03f0042 0xd2437e84ed09ba 0x27c15283710e02) (w 0xbee01083ff0042 0xffc11a84d1048d 0x1bb404f82a505f6 0xfc37586f7089e))) (q (q (w 0x8401f87db0042 0x1224283851c8043 0x141c28f403f905a 0x12544b088f2813f) (w 0x147204fc09f094e 0x9e428382410566 0xbee19386f70dd6 0xbfe253849512a1)) (q (w 0x129428e81b31321 0x1bf4297870105fe 0xbfe29587030a62 0x6cc4a843258de6) (w 0x149c38085290dfa 0x211a199c0210e06 0xffc19ac3fd06e2 0xc9437b86eb06fb)))) (q (q (q (w 0x8429687010666 0x9e443f438f8dfa 0x147a1f9c6f70dd6 0x25041c0444d89b6) (w 0x13b420784c0889f 0x113c17582f10dfe 0xff41ce851903b6 0xa141af88f30dde)) (q (w 0x129c37d8493092a 0x1bac1a483f3105a 0x136c28e43f38dee 0x1bc41f983fe889f) (w 0xccc01083250dda 0x1aec4674325871e 0xe3e2a582008667 0x129a1f9c59103cd))) (q (q (w 0x82229c2410566 0xf7444f447785fe 0xd941fe82af0566 0x1c0437b86eb122e) (w 0x8429486fd0a4e 0xffc23b86f3064a 0xf7623b86f30e06 0x1bcc37b86eb0669)) (q (w 0x1bca19ac3dd08ee 0x2ac423847707fa 0xcd4380852d0dfa 0xc9401086f70dd6) (w 0xffc1ee84770de6 0xf52192c4770de6 0xcd637680210a62 0x1bac29387df0e01))))) (q (q (q (q (w 0x1f6c38143d58dee 0xcd437983d507bb 0x1bca19ac3250042 0x1bdc375852b0fbe) (w 0x1354171832c87ab 0x185c19b84b105de 0x70422e860110b2 0x1be40e986e7080a)) (q (w 0x5f4479820b0dfe 0x9fc1c684e709d2 0x63c239864f0092 0x6d416682c50dde) (w 0x9941398369094e 0x27c37d886705f6 0x1bac29886fd007e 0xd2437486f50dee))) (q (q (w 0x271a01fc70309ea 0xd941b683bb054a 0xfc3798371122e 0x1bdc37583d50e06) (w 0xfe19a83250042 0x14bc29383dd0de5 0xc94010803f0e02 0x8417f897c807f)) (q (w 0x63c28e4021807e 0x133c26688b0807f 0x27e06883828093 0x145a152c40d08e1) (w 0x112445842e3842e 0x35c29f42fb888e 0xf2c12042ff81a6 0xf242904325879e)))) (q (q (q (w 0xcd6073820a865b 0x9601281a302b5 0x82a0d1c27f0591 0x1ec167436982ea) (w 0xc7e18f830887ab 0x10e21eec15d0349 0xc9c47444778952 0xe5c04e8390890b)) (q (w 0x123e4a489168723 0x12e620784c109e5 0x82225ec1c9040d 0xabc48c44d18396) (w 0xdba26ac2cb059a 0x10ec0ae45078c76 0x269c206896682bb 0x82c04d82068877))) (q (q (w 0x33c1f281168a1b 0x22cc47a88b68a33 0x219c1ca4571842e 0x15362a681e68ae7) (w 0x7422d1c1c10961 0x16040cc45b383ba 0x16fe16f865a8b77 0x4d609b81350349)) (q (w 0xb2c12d804f07b9 0x5a43c145d5859a 0x16540fe45db8e1a 0x273423545958332) (w 0x17fc23045e188e2 0x7a22f8c1990bc7 0x162e0a988ed0b16 0x12ca2fac243085d)))))) (q (q (q (q (q (w 0x234c25945fb8382 0x18062c081968967 0x233230dc1c103c5 0x1e5a30ec223082e) (w 0x231c27d463f894e 0x193e0a987808c8b 0x9d641482750599 0x8dc1df83230ae5)) (q (w 0x8440fe4323913a 0x125c29043bf8376 0x15ce1fe8096892f 0x14602880531199) (w 0x11c2029c4050961 0x1942348c46d0562 0x1952358c70705be 0x1d1a35dc07100c6))) (q (q (w 0x15f40ce46d58b7e 0x1b7603888a88afb 0x1e9a373c15310c9 0x33434c46eb85b6) (w 0x33435446ed8e0e 0xecc1fb46f18e2a 0x1bde40185248deb 0x5ae0b5853d0aed)) (q (w 0x16aa2bbc1ab0ccd 0x1be63cd800d000e 0x18ba37dc1a7000d 0x1c35b4701834e) (w 0x1c0e008870f001a 0x1f261c583210619 0x148428e832b09c9 0xc2619083088fa7)))) (q (q (q (w 0x322190c89109c9 0x76c10340338066 0xc8619084e28fbf 0x1aba271c2dd0b35) (w 0x1dda1d2c3a3074a 0x1c522cdc74505b6 0x17bc20446b18d62 0x200e1af83fe8ff7)) (q (w 0x1eba40dc2db0cc9 0x7b4003483785d2 0x1a741d9877c90bf 0x131433343a5874a) (w 0x135c28e48658cd6 0x1f763ee899c9123 0x5d444dc2b30931 0x1f7c455c51f0a3a))) (q (q (w 0x5d423848b183c2 0x22ee27684b89167 0x16fe3a385bf0f09 0x16fc271881b0ca9) (w 0x8d411b83d88b7f 0xe961d288ac87b3 0x103a1ecc3d907f9 0x1434260817509da)) (q (w 0x103e00984d1013a 0x134628e889b0a3d 0xe74200481b83c2 0xc261c583089137) (w 0x128a1c5c4c109de 0xa141c248ad8882 0x23360738394918f 0x117a13cc27908ad))))) (q (q (q (q (w 0xd5436c48cf82d2 0xbc01687f28db3 0x1e2c29787c0805b 0x1fdc321402f9102) (w 0xd5433947f7880a 0xd5433e48d58e32 0xd4c3c448e986a2 0x19e2474c8e90d12)) (q (w 0x23a43b4875b06b6 0x184e309851291d3 0xd4e3c183530d05 0xffa2eac07b0ba9) (w 0xbdc25a48f386de 0x9d217bc2f1133a 0xa8c1654275846a 0x47408a48f5846a))) (q (q (w 0x3400885e691f3 0x217e0f6879310be 0xd2480c8370cc5 0xef41fe490984ee) (w 0x243627082409217 0x15aa209c22b0825 0x107c208456b883e 0x1f2604e87c88823)) (q (w 0x11fa015c02b02b9 0xf94431415d844e 0x18be008862e88ff 0x22da431c52711dd) (w 0xfa419b48b78a52 0x23be1f0899c866f 0x25ea48cc3e312a9 0xf9440e491b87ca)))) (q (q (q (w 0xf9e08e83e6903b 0x1872496c3e90231 0x8ec316461d8266 0x24ce27589948c5b) (w 0x15c210fc21f0519 0xc9c26a428d8a52 0x5ae097816a89ab 0x22c211fc23f0645)) (q (w 0x14b43fc43238286 0x1fe6293893e8ae3 0xc2a370c2350dc1 0x106417d430b8462) (w 0x12620d804885f7 0x223220cc4190d1d 0x2144150468f87d2 0x1d61b680748543))) (q (q (w 0x2de05b80050171 0x103a05cc1490c5d 0x14b42fc41cb8396 0x103e1f1864c86db) (w 0x1faa185c2350615 0x153c03945f98a4e 0xe3415140738a72 0x484357454f809a)) (q (w 0x1c3c381462f8f16 0x1c0e1ce83948c9b 0xb2a3f5c4050855 0x9243d6488d852e) (w 0x23d444348b18eae 0x23d616f8668910f 0x1f0249fc15d07f9 0x5ea4a0c7ad0882)))))))) (q (q (q (q (q (q (q (w 0x5ee236846b009e 0x127623686910939 0x1a463d484410f79 0x1bec00680110269) (w 0x17724a1c1a70292 0x1e7c003800d0022 0x1d9c262876a929f 0x2556142846292a7)) (q (w 0x8224adc297004d 0xeec29049678d66 0xbc4257496d8912 0x125419085a6895f) (w 0x1e6c26287a28b4f 0x131437c497b8f3e 0x3400885dd107e 0x4ea4bec97b000e))) (q (q (w 0x107c003800d0022 0x1eec26287b692ff 0x82c02680ee9307 0x89416249858a1a) (w 0x110427d489f913e 0x89c11989b89313 0x1f4472498b8456 0x28c052805091cb)) (q (w 0xe5a028c10101fe 0x50c40d40a381ce 0x4061aa88ee81ff 0x13443e981d909c9) (w 0x12740c7846c83b3 0x1f4e13f839a88db 0x218a381c2eb0e05 0x79240dc52712ee)))) (q (q (q (w 0x184c25849778382 0x26463ef897e8c27 0x19fc00680110cdd 0x179a4cac67f000e) (w 0x1e4c008800d000e 0x440038136932f 0x3400386be9337 0x1d324cec74b0022)) (q (w 0x33434e499f82a6 0x269608b881d1347 0x178e0b485e31041 0x68625881a1032d) (w 0x129e2108423094d 0x15324d1c0db1345 0x254432688cf02a6 0x4dc0d68405040e))) (q (q (w 0x265c0a486f90b3e 0x3405c8011000e 0x108c2398489092a 0x147427484e703da) (w 0x19c3a9454d8a02 0x5fe0a9817e92a3 0x269e0f288750405 0x3400880071081)) (q (w 0x424021805c9353 0x33c349405d821a 0x48c092865a935b 0x26ce0068014935f) (w 0x167a4d4c77f1351 0x1e3c0068011000e 0x1be600886f89373 0x2716239827f08c1))))) (q (q (q (q (w 0x190a300c6010a49 0x33447c49c98a52 0x244e0a989129397 0x17ea4e6c0710e8d) (w 0x11d446745fb85e2 0xf3c390836e93a7 0x27561b3875f0d36 0xb14120827307fd)) (q (w 0x1d0a4ebc75f0e42 0xebc2d449d9852e 0x10661d8841893b7 0xebe1d883af0b59) (w 0x10221d8c3b113b5 0xb6c4ec45ad8bda 0x276e06f883493b3 0x168e3b389530b45))) (q (q (w 0x117a45fc05f117d 0xa5c1c849dd8c06 0x278606b853293bf 0x272623a89dd1391) (w 0x18921c7c38f0a49 0x9fc14b875901b6 0x98c11b89d693c7 0xa4c23749d78e42)) (q (w 0xa5c44742938916 0x141c1ff49e5909e 0x223c06d89688a0f 0xac16649e78eb2) (w 0x236c29389628057 0x1d6444784a901b6 0x22f60d588bc93d3 0x242c34d49eb835a)))) (q (q (q (w 0x258c4f7c0cd13db 0x236a4f8c9eb0eb6 0x27c625489f10a4e 0x1724f9c70913d2) (w 0x27de49589f583be 0x1224fcc3bd03d6 0x79c251835d029e 0x18340a7c8a509f6)) (q (w 0x110429186230b12 0xae01581a486bb 0x1f5c2a2860f029d 0x17c08985650ace) (w 0x20ec10081630056 0x6b43b2844106ba 0x19e429186c10e3e 0x1d8446d86e111e6))) (q (q (w 0x25c42784ed13de 0x12a4390875f13e6 0x1d6a015c70913d2 0x27c4384414f93d6) (w 0x25c1de857286bb 0xac10b869b06ba 0x1b0a015c70913d2 0x25721aec1eb034e)) (q (w 0x18363ac888f01b6 0x271a311c2e90eb5 0x25da11dc23b0772 0x24840ff48a58a8a) (w 0x1d9432b862313de 0x18340e081ad0356 0x44a46dc7090ece 0x7b44fc411380be)))))) (q (q (q (q (q (w 0x1d9432b86c30c46 0x1a6c0d681ab034e 0x1d9c30688db042e 0x19e2015c02b0e12) (w 0x195c361812303d6 0x1d62306c1ab034e 0xaa311c0db13de 0xb7c3a1402b8c1a)) (q (w 0x2486485888e91b7 0x1d824e3c18d020d 0x24ec48c49e989da 0x13ec48184a29233) (w 0x100427e49038882 0x234c06589c093d7 0x25a64f3897312d2 0x223a4e0c14b03c5))) (q (q (w 0x27da4f7c0970776 0x25743b3435d86ba 0x12624f8c51f09b6 0x138411d860513ca) (w 0x223c49b852109b6 0x1a6c06689f1109e 0x18340d581ad06ba 0xd760d386c3029e)) (q (w 0xf441dd893112c5 0x18340a7835d13de 0x1da40d687650a5a 0x53e015876b0e12) (w 0x1b0a1aec52d1311 0x25ba302c1a712c2 0x18140a7460d8382 0x22f2302c02b0ed6)))) (q (q (q (w 0x1dac0a7875b0a9a 0x257446c48bd8056 0x24c40f78679023a 0x22f41e883bb0d36) (w 0xac3b5870913de 0x1782015c605029e 0xab614b814f855a 0x1786165805f0331)) (q (w 0x209421584cd0831 0x100c0a985130a2e 0x11bc238876108e6 0x17840b18165054a) (w 0x14ac360871f13c6 0x10ae0a988c08833 0x46a28bc4a9033a 0x15240a981e903f6))) (q (q (w 0x23042928591102a 0x1d0c03885170bc3 0x175c3b486ef0832 0x18c42928581102a) (w 0x25c42188e30fca 0x12a43b5875b0a56 0x145e40787608833 0x7a2302c02b0dde)) (q (w 0x1d84302815303ea 0x1c2401586ef09da 0x20960a681e28c0b 0x160401586050831) (w 0x14ac04b85250b22 0x1066384876b0eb6 0x1d8c0b484ed0a2d 0x34c0df898e8a2f))))) (q (q (q (q (w 0x1bbc20c85168c0b 0x14ac29285810056 0x1c2404b876b0eb6 0x5440a6861c8833) (w 0x7f406b821503d2 0x16441df8605131e 0x25a228bc5250a96 0x7a2302c81b073a)) (q (w 0x704292859102a6 0x15040a6861a8c3b 0x84430e84070bde 0x1b043ae84590c0a) (w 0x145c0b285250b22 0x5a43b142118382 0x70428b82110a83 0x10643b389530b46))) (q (q (w 0x1bbc3b488430c2e 0x14ac04b87090056 0x278220cc76b0eb6 0x53429d851781a6) (w 0xefc0f4821502a2 0x152c2c8898f03fa 0x14ac30642158a4a 0x1d6c20c84e70ece)) (q (w 0xefe384876b012e 0x23b43b0840d029d 0x27942cb884d0dde 0x149c41d8973109e) (w 0x1fa4015876b0ed2 0x20ec4b9884f13ca 0x53e3b587690a4e 0x165c206c84d0331)))) (q (q (q (w 0x1d9229dc2010833 0xe7424288b704ea 0x14ec02f83ff07fa 0x213c447814f0ec6) (w 0x164c41d863112e6 0x1bbc390875f0402 0x1c241df86230056 0x53e3b587690a4e)) (q (w 0x12a4377880f1181 0x1da429385250b02 0x1a6c490802b0ed6 0x1dac384814f042e) (w 0x12a42f0414f877e 0x6540f3453b8a4e 0x149c29285910a76 0xa9437089d68a77))) (q (q (w 0x14ec427888f13ca 0x53c0b181690ec6 0x1dac37787210ed2 0x53e384802b077e) (w 0xffc2b983b9122d 0x5440a689288a77 0xffa2c9c16502ce 0x1d0c4048597922e)) (q (w 0x1c843af805f00e2 0x53e273814e8bc3 0x27b22cac1c10b29 0x23aa2cac595042e) (w 0x85444785950222 0x1b043ae871f0a4e 0x16563b381c10ed6 0x9d41ff893f0595))))))) (q (q (q (q (q (q (w 0x17c03885e10e86 0x1d9431182030832 0x223a13ac1c10ebe 0x9d429482150a76) (w 0x1d7438f85950ed2 0x1dac39086c10ebe 0x168a13ac7670382 0x1d9c42182110c2e)) (q (w 0x8464a9876b0a4e 0x1a6c1de89b507f5 0x11cc2018613042e 0x223c4f2846f08e2) (w 0x149c4a98211109e 0x8463b381c10ed6 0x188c08d88a50ac9 0x8443b485e10ece))) (q (q (w 0x9d40b4876302c6 0x15ac23844198dde 0x8443b4841913ca 0x9d40b181690ec6) (w 0x1bbc38483bf029e 0x7b4361414f8056 0x9d60b486f68423 0xefe1fe83b90b2d)) (q (w 0x10661fe83cf0b2d 0x1644237c15303cd 0x27a42b5c5250a77 0x132425845958a5e) (w 0x101e2f6813d080e 0x54420380d30a79 0x20940b381650c36 0x70412e827503fa)))) (q (q (q (w 0x234c2c885950ece 0x15ac4b985251076 0x1c24360875d0e3e 0x14bc04b802b0dde) (w 0x1d920b3c75b0ed2 0x2764238425d8366 0x7f43b1816313ce 0x1d9c26c81c104ea)) (q (w 0x109c4b9883b09ce 0x235c2a687650a62 0x1bbc27a80970e12 0x1d6c0a781670056) (w 0x1b4034853c82cf 0x54c0fa819683fb 0x14942c0859103d2 0x1d6c04b87690a5e))) (q (q (w 0x59c38484e702a6 0x14920b3c02b0dde 0x1da42978275891a 0x14c413a44c98382) (w 0x704264854d0eca 0x1c240a981670ece 0x25c0a7802b0dde 0x14bc30641678eb6)) (q (w 0x1c243b489e90ece 0x13a40b3875b012e 0x8020b3c1670ec2 0x9d62bc883b0c46) (w 0x65a264c3f30a49 0x15ac460419784ea 0x6cc22786c28a7b 0x1884481456b8912))))) (q (q (q (q (w 0x161c23745958c16 0x168c4f785948b47 0x1d9c3b1856b0eca 0x279415245958382) (w 0x14f42ca87670ec2 0x1d8c215819702c6 0x21d40f342a58382 0x67426481110402)) (q (w 0x230a088c16904ea 0xa9408881530382 0x65e0b481968223 0x65c100c15313d1) (w 0x14b43b2856b0ec6 0x4460e087670222 0x27aa0cbc42b1229 0x223c4f789370986))) (q (q (w 0x130404e838a84eb 0x9d613a8524854b 0x1da408881f5032d 0xac37787090382) (w 0x9d2088c167029e 0x65e2c385910c42 0x65e0cb820103c5 0x1d8c0b48623134d)) (q (w 0x65c29687650ad6 0x53c01586ef0e12 0x65e088876902ce 0x23fa0f1c9ef07f9) (w 0x122447e851d0806 0x80c0b181690ec6 0x7920fac83b11a6 0x14b43b281f50b12)))) (q (q (q (w 0x1da431181e312de 0x4440cb86ef0ece 0x59c0a7802b0e12 0x65e1e883fc8223) (w 0x15ca0f1c4e70221 0x7d60e0896f13de 0x46c10185e10a81 0x163c2c485491076)) (q (w 0x188c0fa852312ee 0x4440f187670382 0x53c01586ef0e12 0x78428e402b82ce) (w 0x53e03186568223 0xb1a0b3c607090d 0x137c26841e384fe 0x25cc2a3846283eb))) (q (q (w 0x1c440e4201880a 0xe2e142854284eb 0x1182215c30b108d 0x16140e24487917e) (w 0x14e42ae80dc8993 0x874110833a81bb 0x4c404684c889bf 0x14f612488f08993)) (q (w 0x1e122a0c07d0349 0xb6c3ab45438a52 0x4622b5c7bb0abb 0x344cd458580e2) (w 0x3407745958292 0x259c10345a38022 0x18163cd86f88bc3 0x3ba303c2bb0c49)))))) (q (q (q (q (q (w 0x33c3bb460d808a 0x246428c46138d52 0x16542d1820c8c3b 0x146640585188b47) (w 0x188e36e86ed12c5 0x42a312c0e313b5 0x14077405980b2 0x2e42d1410b8006)) (q (w 0x1c00889b28b47 0x1bde0ee80b88d83 0x16001800501e9 0x210207ac8e70f65) (w 0x7a237cc0e301be 0xbc44a248099192 0x2096124842e903b 0x1d4243ac1c90411))) (q (q (w 0x1702452c74f08ea 0x22f600680070022 0x3400380110b5d 0x1e5439987f2917f) (w 0xe8c3ba46d78dae 0xb6c35f47958f6a 0x230e17788ca8fe7 0x1652194c1690651)) (q (w 0x48434948c98312 0x146628c85d891af 0x1ed43d7854d0f65 0x1ebc4c487b291b3) (w 0x49c32548e78f4a 0x50c26848eb8242 0x23c6093865091db 0x23fe298852b0f75)))) (q (q (q (w 0x240e38a81690f5d 0x136248cc0710e0d 0x108c0bd4921903e 0x24c60d885be9253) (w 0x3ba49fc11f0d3d 0x1b1a439c20910e6 0x2516008800d000e 0x49432481b11329)) (q (w 0x484336495d824e 0x1e5c45f466d824a 0x25862ca8206917f 0x259e3bd80db0e31) (w 0x1b024a2c7711289 0xd6c3e049698cbe 0x494324499b8d16 0x22943ab49a7824e))) (q (q (w 0x128e25182db1367 0x26d608b893b118d 0x169a375c6eb0e99 0x12240bd45a78286) (w 0x1c6c06d877c93af 0x196406d865093b3 0x276e08c811500c6 0x27863dd87f90f6d)) (q (w 0x278e38d81690f69 0x1ee23e1c7c30f71 0xfc26849e193c2 0x197c0f586c093cf) (w 0x63c0db465f824e 0x1a4c067870a8d83 0x199423a88ac93d3 0x14a4f5c66b0cc6))))) (q (q (q (q (w 0x14e3db87af1306 0x1a724f6c2db0e99 0x25e24f7c9570c2a 0x5bc4d549f188ea) (w 0x26ae4f5866082df 0x6624f9c13708e1 0x1a8c45e4827904e 0x22de45b8776917b)) (q (w 0x199a1a9c3530ec5 0xabc2a7495192a2 0x27de2a685a68a9f 0x23da119c2330dc1) (w 0x14b445646e18a56 0x164e0988592915b 0x59a42dc3e910b5 0xfac36e41678836))) (q (q (w 0xf6e1ed87dc8837 0x1422b4c3eb0ad1 0xf8c46340518252 0xbde1f082f687c7) (w 0x14e3dc80530f4d 0x25820c5c18b0b29 0x10142cf43e18172 0x147c4e1890c8dbb)) (q (w 0x5f23eec14710ce 0x11d43c148c78312 0x2436073820891ef 0xdda4b0c88d0e8d) (w 0xf644e1c3ff0be6 0x235646a870893f3 0x25024fdc0d10d5d 0x19ea4a0c4cb0ff2)))) (q (w 0x192a4fec6590246 0x474357464b8246 0x280608e86a893ff 0x280e1fe83b911e5) (w 0x192e4ac811d0c95 0xce447782490ee5 0xffc12389c292b3 0x2479256))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,119859250946183),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(16,11677712430),(18,1368207),(19,13893189767),(20,113809588076679),(21,14362820694),(22,16617053857904990317674203731435069449),(23,138555109933185),(25,7969898747490334834823),(31,16980541613),(35,1139543762806857955),(36,2535600817311215543840439949131810),(40,3166841946425577600608726120151796729356886022),(41,7505115550093248009750285254524978),(44,990887036314665105),(46,8117486221324723585168),(57,1582191371073917348503010435743750),(58,616567287988934789903635005634),(75,1835103),(79,104575551798932480008347677),(81,990912328102273181),(85,9335137988668561154249),(91,14362542231),(92,125356406628524),(110,1825580289944514897476308764278790),(118,107214867234971),(120,119859250954395),(121,138552827412575),(122,9150639005139001606187),(127,139104328958133),(128,12618117945200271351833),(133,119857237680263),(136,16980476085),(137,157239759601690),(154,7158124910807975280774),(155,873792345753075846),(156,873796743799586950),(157,124804368777350),(158,14905419600110310195234),(159,873793445264703622),(160,873797843311214726),(164,13087703212),(167,963849490866233359),(171,10847144907794660253702),(173,11678310534),(174,1026942225639629000),(179,307042983687456028022492430370),(181,163425616307353245215308726278),(183,102815948316811),(187,1058442130840731787),(188,129205166907531),(189,8707921672960638042284),(190,1053937981860438154),(191,57181517430831),(192,4237315833064303522959802078134545244209348674),(197,130307430187179),(203,16980385949),(205,423364206046478350),(208,35063091961341453690814502),(209,113812741644303),(226,11289920815357093109778),(229,1099011912291967123),(230,12483715218),(231,133053390684339),(232,133052988022930),(236,76473708765688922161709228),(241,113812742193227),(250,9335174029561348661420),(254,14942159963120948363279),(256,38689869460746878073782314),(264,136903560364118),(266,21270183481375530474336862734947532834),(271,262473514573395310948597170186),(278,12027736546106740891654),(279,14794739153262386675778),(281,1035948325181448397),(285,8929237562002467578061),(287,139102919499930),(290,16617114724944771795730637837180223498),(291,74962034905763282190721176),(296,139104597450987),(297,12027736546106405347334),(302,117659354923094),(303,127007485706375),(304,977398780709625990),(305,8486466158039662133442),(314,10551947481162623344672),(316,136355549880537),(320,2028466290842674116885172300431366),(321,13893156879),(324,13892640843),(325,12175256455500821782538),(326,309519165923766777377276010522),(327,12175328519691929477130),(329,1085496716705767594),(330,8929282601297611768013),(334,8965991420965225054342),(335,981897982156300426),(336,599233709292125307270466224332),(337,1053962173263995018),(338,9003105606939358675099),(342,8670987648569691291822),(356,113813011087375),(369,114852675792881974466011165),(379,4243192539750364536882),(380,12470512453668838203410),(381,2535600816102142132265419658395682),(382,15200693644017212915800),(383,15089733922307694616582),(384,1094495120404332698),(387,1089990970954121427),(388,995413179554291858),(389,76473487400253688167121097),(390,1089990970819895442),(391,1058466323519676623),(395,1135039612953886923),(399,981904030141407378),(400,1117027414004564148),(401,1139542659670909103),(402,8412728729037172129949),(404,11585037213481465954351),(406,139104060448981),(407,139104396075228),(409,2535566148037980298539400262008846),(410,120409073991837),(411,188022394642514),(421,1085496717980852429),(425,8634085150470546735193),(430,1693419988130340967),(431,8412728726839155589314),(432,8412692696941886718105),(436,129205167055002),(438,114852565094406983399596124),(439,8412728726838417309849),(446,1139547610225057986),(453,109411771653779054783848495),(455,4722789854223926640666),(456,120960977551507),(466,1135030266030686301),(471,123315045737123898500644930),(472,122408351372412926619615298),(474,2515266406971510306941989988876316),(479,1121521666642108610),(480,8412710713539151020189),(481,139102986346675),(482,9298240006267967611082),(489,9335079443521531822237),(490,932356186829086859),(492,1135030815786868892),(493,316947410253454002462005059616),(494,1035924132972314758),(495,157236672536590),(496,125356876398764),(497,12765628834750780792858),(499,1288079527045734425),(505,3547174),(512,15101296729),(515,549957784193497929607120731413282958934050),(516,194621209362531),(517,194621209395299),(518,233649375363086),(519,4722848418613416312911),(520,1859799),(521,16242262243),(524,1121521666641903773),(525,70374046162976),(533,42041744306580179925009874519949164738),(534,8634116677871190270156),(540,133056142303399),(541,76171292834334579537576138),(546,1612355193965133865),(549,2271889873848535090615370251567138),(550,139104530170037),(551,139104530301109),(553,72846340947973834312057026),(554,136355080093896),(555,136355549880520),(566,1135039063265132714),(567,20804591663),(571,124807925784691),(575,1558296054712582203),(578,68917073748282960992862402),(579,13356375013869389955087),(582,29058547750),(583,616566986015765833424005963970),(587,139102986543277),(588,1080994218401956012),(589,9298244509318241878237),(590,9298240006267967209642),(593,7464550728467797728587283751043169),(595,1974501),(599,13651113095330339184727),(601,1878064824006098994),(604,614092012594657280801826685106),(606,133603213615274),(611,13872528070710057959509),(612,282270278373146871828672757766),(613,576527279736995928),(616,1139544862251368620),(617,2515308503280075497729613917339700),(618,8412710712440109154446),(620,16242229475),(622,4722911480553876996184),(623,188022797295683),(625,131955220553745),(626,1117027414004367540),(643,1026944423119003801),(646,12550750355),(651,14351864159359312551942),(652,1562799100624347150),(658,28992077918),(665,14351864145614343323654),(666,120410415939723),(667,14499438098204019736582),(668,14647012050793696149510),(669,29058981935),(670,13208332681419566997551),(671,15089733908562725388294),(672,932341341542989959),(673,1080987064529297504),(674,3449143),(675,3416427),(676,3514655),(677,3547451),(678,16980582641),(679,128657693171867),(683,3449113),(684,3514649),(685,3547417),(686,1135020364117450849),(687,3514653),(688,3383583),(692,576504185160417297),(693,1135039061318140001),(694,8634058129426230116553),(695,623996742093032377857938645192),(696,4464634545523806421080),(697,1802335),(699,133052651946000),(702,4722789847075960176654),(704,3547439),(705,3186995),(706,1288081175776452640),(707,3383607),(709,463898252564316174),(712,3547447),(713,30225580726323877744304167),(714,125356406571179),(715,1121521666641985730),(717,1080983771161567322),(719,1035908187906162790),(720,3187015),(721,8412697185146740506780),(722,3219795),(723,1139547061408899245),(724,14942313105852063088706),(725,1089951383434608754),(726,222109000056931),(727,1080944184179867760),(729,134706416214162),(733,238047421874190),(734,3514703),(735,131956429406352),(736,702641815480746012),(739,623996742093032377857938653384),(740,2842967),(741,309521584070648513799190675530),(742,4722789871818260496410),(744,316941969902793790644325449754),(745,1693419988130209817),(746,968387731083321478),(747,3514715),(749,8634085135073625366571),(750,1116972981198831736),(752,1053945129088696492),(753,3984978645767281827854),(754,3514721),(755,1053922586415644778),(757,15705358563),(760,3984978645766476480526),(761,1843413),(762,1612398074918617126),(764,563016480854859864),(765,13651113095329869389883),(766,981863891188064346),(767,2973999),(768,576512432504389670),(769,3481963),(770,133052987965554),(771,104576695519583047935803407),(772,414381198463688736),(774,981870491076804751),(775,3481969),(776,16980476021),(777,1080983767806246939),(778,157236270161952),(779,3449203),(781,170432020308006),(782,32342160285471891928621070),(783,563003285842886688),(785,62266542601580739373162528),(786,7896048723000072126550),(787,70374650470470),(790,123708951339206),(791,1135030261869674529),(793,9335151504965538218178),(794,36574286196931022469922886),(797,15101173917),(798,262466865186225991416331452422),(799,129757943210096),(800,2028466291749516060052333485178886),(801,28455207006),(802,1715941834893459560),(803,23287824478),(805,85772108693537),(806,102266662387770),(807,1035951066040360999),(815,774703258211721249),(822,85772108308513),(823,684627416971264024),(839,396364600662294542),(840,9150675058121249792105),(856,1080977172750008378),(857,1053937981860438171),(859,837749804301860922),(861,113259361722383),(863,927821796849270862),(864,131957301559440),(865,117659825176662),(867,981864992377716826),(869,1695939),(872,47832111513626),(874,1008919575893254240),(875,594245071879327059109264850984),(876,38690090862203210962714649),(878,69518621698681124309262435),(880,14020088509751603503133),(882,138550546104444),(883,576517383460872206),(885,1080990368231374945),(886,927843788289327131),(888,1080966175620202523),(890,871548477895258300936769241117),(891,134705476690092),(892,8264983604474263158880),(893,125356406595719),(896,8412589094907325833362),(897,120406858768467),(970,9298212975316300472413),(993,1117024662808625249),(994,166029410254865),(995,117659421892654),(996,133055739748507),(997,9150621011627119288416),(998,9150621011629736509529),(999,69518842983037269615321177),(1000,9150666047626010296409),(1001,120410617364555),(1002,12550815771),(1003,3449209),(1004,1008908577555570715),(1005,16980386011),(1006,9335137989217176010933),(1007,12550840490),(1008,1035947773545725979),(1009,130307229155533),(1010,27717009502),(1011,3088695),(1012,13893189647),(1013,13208386729564038815782),(1014,4722803383716721393696),(1015,1053962173465329862),(1016,1080990364070625377),(1017,7600716159789227188321),(1018,3481959),(1019,38689869460746878073749542),(1020,563016481593081944),(1021,224308023312483),(1022,15839617219),(1023,13892149319),(1024,127008023109834),(1025,1026944424528675010),(1026,1035947767102824487),(1027,13892804747),(1028,225205822710661134),(1029,3547423),(1030,1058448728514674830),(1031,166033168392234),(1032,12550619179),(1033,12550750235),(1034,28723642462),(1035,576512435457318944),(1036,1035930179346415643),(1037,4612231017210527318076),(1038,4612203985716957077578),(1039,132506990731465),(1040,1360145915297783822),(1041,8965991420966902775942),(1042,13208332681419566997542),(1043,3468199578131773997070),(1044,1135039612953886924),(1045,68916704763853643288092819),(1046,139104396075240),(1047,1139543212648317130),(1048,1058469622188753101),(1049,15101141145),(1050,963850593868234838),(1051,1080992560543703057),(1052,13208413754460270772294),(1053,3416379),(1054,2580767),(1055,1134987379708313724),(1056,1008886590141939808),(1057,28186771550),(1058,1139536065151385753),(1059,9335079445721964413122),(1060,16980345005),(1061,1139531116141191322),(1062,3481903),(1063,14362984543),(1064,14765744323),(1065,2810167),(1066,2351142),(1067,16980418780),(1068,3449175),(1069,396364600662294554),(1070,3383639),(1071,136904902541418),(1072,2547999),(1073,14020088512500852293692),(1074,9298248963432396005392),(1075,9335079443522806939842),(1076,3416445),(1077,123157382692910),(1078,14315123807345938333762),(1079,139100771680409),(1080,2072805),(1081,981887535050621074),(1082,133603213615258),(1083,270248416591003674),(1084,3416411),(1085,16979501149),(1086,1090003058870198289),(1087,1139536065151434946),(1088,136354475286653),(1089,136355549806721),(1090,932353986194964614),(1091,4746653365566915461945481910894726),(1092,15369683039),(1093,8412728724089839616198),(1094,129207314800782),(1095,14631485535),(1096,139104933011692),(1097,14362894431),(1098,136354072559711),(1099,13208413754460270542886),(1100,136353804124255),(1101,15100256345),(1102,14698438810),(1103,1035947225669820618),(1104,139103322202328),(1105,1058466323049865370),(1106,8855491110951476633678),(1107,1117019166458519654),(1108,70375052673038),(1109,76473561182699992212930731),(1110,1657391190910009447),(1111,3383659),(1112,9298194954321929101383),(1113,1058470170803527855),(1114,16644415640),(1115,940906973449409311594649436220),(1116,12550750259),(1117,614092012926716688527108096178),(1118,98967590502428),(1119,131953476337776),(1120,7651246166),(1121,156546505898354161178027518096747805097990),(1122,12550840474),(1123,128654538793098),(1124,15302295723),(1125,2028448957264014187361744988487686),(1126,990912328639144093),(1127,13355929156955920621615),(1128,12507189738243388162054),(1129,3416435),(1130,9150548933144977547322),(1131,837755299107913761),(1132,1053910490579599466),(1133,963883577538953233),(1134,113810661818503),(1135,13651153631026661179442),(1136,8633913992245169733770),(1137,3449191),(1138,113811198918791),(1139,931005871798913197878790750314),(1140,1117015867252736089),(1141,85771571437601),(1142,1139544862251368629),(1143,1540294300586934359),(1144,837748702038147105),(1145,1026944423790395545),(1146,1116971880479072335),(1147,8634085101539662078048),(1148,1288081172420837401),(1149,1058466322848465038),(1150,1139543212648317098),(1151,138554572284001),(1152,1080992563093913697),(1153,8855491099955487432747),(1154,1008908578830680115),(1155,16980344949),(1156,109411071762566),(1157,15101288605),(1158,120409074057373),(1159,986406529451647123),(1160,9150670557827942875336),(1161,56628204658730),(1162,3154460710),(1163,9187505493132019597506),(1164,927843781712404495),(1165,1558314196654506013),(1166,8412728729038447247554),(1167,113643749973274493660618777),(1168,1090003616814358729),(1169,1914089222441615402),(1170,16711950551),(1171,131953543463056),(1172,8671001163215454716076),(1173,1117016417008984216),(1174,157236001505294),(1175,15638208713),(1176,131956429406381),(1177,1085497267870949576),(1178,129207314800838),(1179,139104597319899),(1180,157236001505306),(1181,2842911),(1182,576527280542302296),(1183,1008892084880678929),(1184,5111781307897664034773888895008856),(1185,125356406595726),(1186,119858848432218),(1187,1292566082363932698),(1188,132506923630797),(1189,51680402210830),(1190,13356005721448725102666),(1191,136351522848888),(1192,8929151952371149299727),(1193,9298249001915302977622),(1194,13355924648408021327914),(1195,1288081174434152477),(1196,846820508149126330986011484239),(1197,129207314800775),(1198,98966247841825),(1199,2809906),(1200,8670978641366073737294),(1201,70375052673050),(1202,2351154),(1203,1117012566838542363),(1204,98967590404112),(1205,76171182131347190535807180),(1206,1139543212648308955),(1207,8590704690),(1208,157240565358624),(1209,27918336094),(1210,38690238350587407785787421),(1211,20804689979),(1212,4722929496601989464156),(1213,1135043461781430389),(1214,9298276038910189863029),(1215,15235186860),(1216,3514711),(1217,9298249016208954138736),(1218,981896331747737756),(1219,12549775387),(1220,13872528070710125273191),(1221,1135039063264878779),(1222,133053457793194),(1223,4722789853673566847002),(1224,124807120519338),(1225,601710194387062244390360170690),(1226,98967590469656),(1227,128654941454442),(1228,1843289),(1229,9298275989428407902297),(1230,113261778665550),(1231,1035941169227751463),(1232,132506990485703),(1233,119857236893723),(1234,86446239585475346231984142),(1235,83572548182049),(1236,123157383315552),(1237,7464550728467797836682471907729424),(1238,837755298705260571),(1239,123154966257689),(1240,9298244509317235048649),(1241,9298240005716868702286),(1242,264947581558443103175523385358),(1243,128655411265710),(1244,126455918198886),(1245,73753441181594520896553131),(1246,15101255881),(1247,1135039612953878729),(1248,20805115954),(1249,1117016417008943256),(1250,1630433370859986986),(1251,95118293155988),(1252,4612194984015730294826),(1253,1288081174434127897),(1254,1008919572671488015),(1255,139104597401773),(1256,120410416398475),(1257,109412398870107956040917039),(1258,8302030247994227081244),(1259,76473450479738993033724076),(1260,1135026965348057115),(1261,86446239720610825192726560),(1262,1914089222441812010),(1263,1058466873409659027),(1264,76171477310785256680046680),(1265,9298212957725321977899),(1266,129206979223647),(1267,139104597442794),(1268,981886983817609243),(1269,7464550728467797449364107390935056),(1270,1035941171577012321),(1271,10552519480648845975584),(1272,38690238436166247341867100),(1273,71032730740514567887077510),(1274,8117486226273532616848),(1275,139104463233197),(1276,76171477234211975232454808),(1277,9297861642867312123931),(1278,981868291314892833),(1279,1134992876326101017),(1280,1080949679992348697),(1281,1026944424797028505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3226fc4df0e3d 0x1a42502c70906a2 0x196a348c4cb1282 0x1a9249fc8eb127e) (w 0x1a444f04941823a 0x27860d680208d23 0x1c44503c9570d49 0x1e2c1a8876a9413)) (q (w 0x283650086849417 0x7fa507c11d0d3d 0x1aaa0ffc217019a 0x2102508c687023a) (w 0x279a3f9c5af0fe6 0x47445e4a1389ca 0x285632581b1132a 0x1b0c4a783511351))) (q (q (w 0x1d941a88784942f 0x281438c4a198f72 0x286e0a588e0940b 0x27aa4d5c2e91355) (w 0x4dc24e49eb85d2 0x221e44382cc943b 0x287e38388170e89 0x21a510c3c70729)) (q (w 0x169c4eb4a2380be 0x8f415889108b4f 0x28963f782c5046a 0x25524f9c85113e5) (w 0xbd44614a27880a 0x230e1f4876285eb 0x28a61f283eb0e89 0x1dca515c3eb0e95)))) (q (q (q (w 0xf943be4a2d87ca 0x28c61f28770945f 0x24a620f81451251 0x1b1a1f5c3eb0d7d) (w 0xf943bb46bf87ca 0x28d61f487609467 0x1de251bc3e90ec9 0xf943ba4a3987ca)) (q (w 0x172c3ff863487cb 0x1e6c3c9897b080a 0x3c00986be8b97 0x12144f289b08c6b) (w 0x224c1ff83fd113e 0x223c04b82331112 0x15bc2108316890b 0x20a421085c6862f))) (q (q (w 0x289412a89110566 0x3c00983ea8adf 0x171e1f4870887d7 0x20c21f5c00907d5) (w 0xd7a19ec35f067a 0x1e7a148c2270522 0x1e3c3cb87a30b96 0x13c404b83490522)) (q (w 0x172e1f4802a8523 0x18d235fc3e912a5 0x52c0f346358012 0xfac51588028e13) (w 0xfae04b85730772 0xd8c1af82251115 0x1e3e25383b70772 0x25ac19f82910589))))) (q (q (q (q (w 0xd943c784f109b2 0xfac04b83b90776 0x13bc04b83ff0ae6 0xef41f4869a8523) (w 0xcfe1488573012e 0x83421e81b91381 0x58c27d85cb087e 0x164445787d708c2)) (q (w 0x144431c86310c6e 0x9fc1c68a3708ea 0xb1420988c3137e 0x13cc35f8257126a) (w 0x3cc1ce85231132 0x2224120884f0776 0x25c2b983b70772 0xee42cb82911126))) (q (q (w 0xa4444488930ae6 0x6e40f2420d812e 0xfae1ff809687d3 0x13ec26183e90981) (w 0x18e431b85910fae 0xa4444c820d0a46 0x25c1dd84848b97 0x13b42b98291109e)) (q (w 0x9cc1f54485841a 0xedc1dc88890482 0x15cc04b82911126 0x1f42c587c6876f) (w 0x82c0dc882302c6 0xb8c26185c70982 0xa6402f85cb0a22 0xb141668389071a)))) (q (q (q (w 0x28dc2208475076e 0x148c46185eb090a 0x15cc1dd80f3073a 0xcfc04b884f1126) (w 0x8342768a351132 0x227c1ff40f38522 0x83427680f3052e 0x139c04b8291109e)) (q (w 0xabc21640f3841a 0x15cc2b7820d9002 0x3cc5188a29111e 0x289412a88468523) (w 0x28a42b980970522 0x223c27886351462 0x19141b6425581e6 0x15cc1ce8523098a))) (q (q (w 0xf342b642918882 0x25c1488a2f108e 0x28c4514888f0ae6 0x28cc07983e50c6a) (w 0x28b451c889504aa 0x956079888f09e2 0x200a148c98508e1 0x28c451480970696)) (q (w 0x3cc44784110c6a 0xf140ae83fe867f 0x28c42b98097108e 0x25c4de80f30c6a) (w 0x223c12a833f0822 0x3cc44784ef01e6 0x25e079888f09d6 0x3ce3ba828d0e15)))))) (q (q (q (q (q (w 0x287212ac3550ced 0x8242d3413f827e 0x4fe09d813e851b 0x2fc06080a50059) (w 0x2960b983dc805b 0x2ba19fc4e71319 0x25c3f24095812a 0x14b429387ba815f)) (q (w 0xe264fd877c8697 0x1ee21dbc8b70ee9 0x19621eec5270a52 0x25c40b88a900ca) (w 0xe0a1f2c097143e 0x24ec1f5c09701b6 0x26bc33e442d8c2a 0x25c3234485934e))) (q (q (w 0x15b616d870c8a47 0xf5e11a823707ad 0x15be04b81530af9 0x1f022b9c155112d) (w 0x23dc3c2457d8696 0x7ac0d3897e8b8f 0x18d643c847e8b97 0x18de04b88550229)) (q (w 0x18e605480b10191 0x19163aa852d0ea1 0x191e3d9852d0f5d 0x1afe3bd852d0eed) (w 0x1e3e3a3852f0ea9 0x1e8e4d4852f129d 0x47c00a47c78366 0x3d429787828fcb)))) (q (q (q (w 0x25c0f9802102d2 0x1dec297876c8fff 0x1eac29687a69053 0x215629688f4909f) (w 0x211a444c1ab0909 0xd9c1ff488b86c6 0x146628c891a911f 0x19da1eec3dd0af9)) (q (w 0x23e22bec699023a 0x25c34486ad019e 0x225648d86989127 0x25c3d786130665) (w 0x225e0a986608667 0x8240e4816d0171 0x25c4da48998416 0x1d1c2958756915f))) (q (q (w 0x230e06f813a916f 0x15b6383856d0e29 0x1d5c3a788a508bd 0x230e07188c2914b) (w 0x161247ac5c70f15 0x5cc09b4585812e 0x246e0a987a691ef 0x150e47f85430f15)) (q (w 0x41a4a9c0650ca1 0x25c42140c38186 0x25ee1ab86d69087 0x1732493c92703e1) (w 0x25c08a45cd812e 0x46604b8118822b 0x45a1fbc09707ed 0x25c08d4117812e))))) (q (q (q (q (w 0xe1604b83848237 0xe021c1c0970705 0x25c19c4381812e 0xcee04b833a8673) (w 0xb021c3c097070d 0x25c45442c1812e 0x66e04b819a9153 0x1fb24a5c0971295)) (q (w 0x25c3fc47ed812e 0x255e04b89568ff3 0x24f24b7c09712dd 0x25c292493d812e) (w 0x25ce04b89728a4b 0x190a40ac0971029 0x25c36c4643812e 0x263e04b898e8db3))) (q (q (w 0x824b1c09712c5 0x25c04f4021812e 0x1fde04b87f6813f 0x23e22b8c0970ae1) (w 0x25c4bc48f9812e 0x269604b89a492f3 0x272a40dc0971035 0x25c4e449a7812e)) (q (w 0x85604b8214935f 0x1802100c0970401 0x25c3734601812e 0xe3e04b838e8dcf) (w 0x209a26ec09709b9 0x25c3484827812e 0x26c604b89f08d23 0x27ba4acc09712b1)))) (q (q (q (w 0x25c4ed49b5812e 0x270604b8a08937b 0x278237ac0970de9 0x25c26549c9812e) (w 0x188e04b86228997 0x137a4bac09712e9 0x25c40b44df812e 0x25e04b8a06902f)) (q (w 0x14ac3db854d0f7d 0x54c0cd49cb8a62 0x9fc49d838493b7 0x7b430243e787ce) (w 0xce24f0c1b31277 0xcda2fbc5f71302 0x139c4f0495f92be 0x1c4c30e869293c3))) (q (q (w 0xffa30ec70b0e0e 0x17dc29e49e58a0a 0x21e41c145f78492 0xbc444a49ef8ac6) (w 0x1d0e3a187570e8a 0x225608a86151359 0x4624d6c9db0ec1 0x276e0cc857f0a92)) (q (w 0x27c645f85290dc9 0xbc428c49fb83da 0x14a43bb86a90eca 0x281e0a1898c8a33) (w 0xa42504c0650231 0xb343a9429182ea 0x276a50ec05f00e2 0xb1c3a94a1f80c6))))))) (q (q (q (q (q (q (w 0xc4c04788ca944b 0xc6c04488ca8627 0x2fc04481148637 0x232e08180868113) (w 0x6c4514c1eb0c09 0x1a1a515c1270cce 0x41a515ca2b024a 0x9ec4654085810a)) (q (w 0xff43c34a2d864a 0x28b4518ca2b145f 0x1ce4515878707fe 0x3642644a338f36) (w 0x16ac08d801701b6 0x20544b780a10a92 0x181450e81d303b6 0x15408281ab0dfe))) (q (q (w 0x9cc3bc8307010e 0xc941e583bd04f6 0x2dc45a8a331462 0x1ef41af87370a5a) (w 0x1e1c31d83ff122e 0x1563cd87391456 0x15602a81b50f6d 0x2142a480cb0235)) (q (w 0x17c30281df102a 0x1edc29688b500aa 0xffc48b87bd036a 0x1ce451587870c76) (w 0x202c29240558f36 0x79a082c11b010b 0x48c333427b8b26 0x1efa02ac68700aa)))) (q (q (q (w 0x154508430786fa 0xf2e057863080ab 0x18ec333811f0d55 0x1e6c1b78a290362) (w 0x15451587870e72 0x156515878707fe 0x263a508c05f0209 0x9cc49a4a1d82d2)) (q (w 0x14bc4e587bc9457 0x150403d81389397 0x28ce17885cc9463 0xe1a429c8530671) (w 0xabc14f4a3585e2 0x28e63ef898c946f 0x68251dc1a50041 0xa820d0c1530382))) (q (q (w 0x1ff43984a3d8776 0x10ae1dd842a947f 0x290600780130029 0xcea521c2f10705) (w 0x22543854a4585e2 0x260419d4895936a 0xf2e1e58512936b 0x25ca289c3d11091)) (q (w 0x4cc23144b38966 0x1c408d4a47825e 0x46c15f833a9493 0x47c2b442bf870e) (w 0xa7c21d87609497 0x17e403b87670882 0xd24516876b0ff2 0x24ac1fe83ff032e))))) (q (q (q (q (w 0x1da43b2875f0e42 0x38c3ef817d0eb2 0x1a6c462862501ce 0x6d40d581b1023a) (w 0xac0f681eb0cf2 0xa7c092875a853f 0x6c436181eb0cf2 0x10ee4918642853f)) (q (w 0xa7c32b81270eb5 0x17e44ea83fc8bf3 0x3de2fc83ff01ee 0x195c07b811f0d35) (w 0x48c33c40f7853e 0x3de14f865701ee 0x23244c6818f1121 0x1da43b581ed0d86))) (q (q (w 0xac3af852d0a52 0x17e61d183f6853f 0xf2a312c6030c85 0x211a1e5c4750a52) (w 0x32c46246799066 0x6c414f86c312c6 0x28e234dc02b01ee 0x26b44ed84ed02c6)) (q (w 0x1bbc0a7802b01ee 0x7b4464469b8d36 0x63c4488a389247 0xfcc29248918312) (w 0x27560ac8540935b 0x26b2516c39d07f9 0x150446d49ad853e 0x143432b8045106a)))) (q (q (q (w 0x5d440681ab06d2 0x26b40a5802b0d36 0x3dc14f89628caf 0x1d7c44c48db8196) (w 0x26b6015869b11b6 0x5b426881dd0b29 0xdec1cc8758949b 0xdb446f839d05d6)) (q (w 0x9fc3b084e90ed2 0x11d422f8461080a 0x180c30b8a4d0ed6 0x2bc32188430c62) (w 0x58c4d68767053e 0x236c104820b0372 0xac34d849f0ebe 0x7d214fc6570ec6))) (q (q (w 0x6b43b241f58286 0x2bc310437b853e 0x10f401282cc8733 0x202c0a78118804b) (w 0x1bbc0da80f70a4a 0x53e14f876506f6 0x149c3b481b30421 0x231424486b28423)) (q (w 0xdec32bc1110fbe 0xac108876b13ee 0x1b0c0a7829f0eca 0x53c108876b13ee) (w 0x9720a7c29f0eca 0x72c184425d853e 0x12c244817d1176 0x81c104851d0a3e)))))) (q (q (q (q (q (w 0x97436181c909b6 0xa7c3b287210a9a 0x10ea0bec02b029e 0x54c30041cb850a) (w 0x81c0b188c104bb 0x12a40d986c30392 0x5f43b58211029e 0x1bbc015829f0eca)) (q (w 0x42c146402b86f6 0xb120a7c88509b2 0xa9c145417d855e 0xa3612486268423) (w 0x57214fc4c512f1 0xb2c166830984e6 0x19940d586fc86f7 0xffa21dc06500e2))) (q (q (w 0xb2c16683fd0612 0x17c3cb843b0ea2 0xf4420c83dc8597 0xc261fe87970e6a) (w 0xeec48e837107b9 0xf721b8c7970e6a 0x1e5c39a83651116 0x18b4121868e8877)) (q (w 0x1cd41ba8917141a 0xb1234dc3490f2e 0x2114139868507ce 0x1d9434d83dd108e) (w 0x10ec35487770c26 0xffc184839d06e2 0xc263cb873507fa 0xeec3bb86130709)))) (q (q (q (w 0x158c43c83fd073a 0x280434781190572 0xf7416583090ea2 0x22fa15cc7b906aa) (w 0xf44289851f03c2 0x19e215cc3dd0572 0xff41ee87970e6a 0xdf215cc2b90d0a)) (q (w 0x1e9a1f3c7970e6a 0x1a3c3db82491326 0x283415985190666 0xd241ba89170eee) (w 0x1eec1fe83ff06e2 0x1e5c39a86a907ce 0xcc416583090ea2 0x1cd415c84190572))) (q (q (w 0x10ec1ff42b38f2e 0xacc3b242b987fa 0x762159c7850572 0xdec1ff40ff81fe) (w 0x1ed41d686a683b3 0xb2e31284628573 0xc2634e847f0d25 0xcce3bb80db0e29)) (q (w 0x82410581c91191 0x39c1bac77f06e3 0x1e142e388ac86f7 0xa8c3058235062e) (w 0xdec1ba804d015e 0x139c44087890a12 0xe1218bc4ed0f02 0xbc18b83a50a46))))) (q (q (q (q (w 0xa8c15885210f16 0x9fc065804d0a9e 0x118218bc76d09ce 0x171c32186031022) (w 0x1484488878b005e 0xa8c11a82af0562 0x13b4273827f0efe 0x82a151c3170f06)) (q (w 0xa8e18b82a3009e 0x54c18bc48d0a49 0x147c0d3802f0de6 0x12ec0c4820b071a) (w 0x13b43c084e70372 0x232410342a38546 0xa8e0a281430546 0x22b427d861111e9))) (q (q (w 0x139c3c487850f96 0x9721bac4ed0f02 0xdd40d486f302d2 0x2bc310860b031e) (w 0x1c343c184ed0f02 0x139c0d988828353 0x6a615181a904bb 0xa8e01789f71105)) (q (w 0x263438681c112dd 0x624151878706eb 0x203a1bdc1430352 0x1bcc0b484630bfe) (w 0x1e043868405034e 0x6241bd84e9067e 0x50c13f81a90f0e 0x12a450341a98f06)))) (q (q (q (w 0x233c0d988f4867f 0xc844b9851d0a8e 0xcfc38681430546 0x1e0c254818f0312) (w 0xdee0e089128643 0x5a419084e90f02 0x6243c1833f0e1a 0x90c16787468643)) (q (w 0x1fd402f842f0a7a 0x1d6c32186e702a6 0x13b4277825d0f02 0x6a60d483210f0e) (w 0xc860a184a906e9 0x116c45681b30f09 0x13b43c48781101e 0x2134190878709ce))) (q (q (w 0x6a40c486430c1e 0x1e02190c7830de6 0xa8c3c384e9080a 0x1e0c0d4832104ba) (w 0x263a0d4c1a70de6 0x96421e42a38382 0x7fe41e81fe84b3 0x17ac28e8467040d)) (q (w 0xc8627684b7097e 0xce419d831105f1 0x1edc4f087bc86eb 0x18121f3c5290a4e) (w 0x18c413443b83c2 0x118e04d860c88b7 0xb02246c1db1191 0x18c0cd44b780e2)))))))) (q (q (q (q (q (q (q (w 0x12ee2448a3e8337 0x1a0225fc5bb0a49 0xcda289c781024a 0x210c42c87ed0e06) (w 0x148e1248a448a33 0x1d1224bc3cd092d 0x26ac029453d92b2 0x190c421860f0c2e)) (q (w 0x1ffc297870c8a9f 0x153445b45bb81ea 0x1b2c38e45c78f1e 0x89411382ce8c1b) (w 0x184626b89e68c1f 0x253a0ffc1ff12ad 0x1b92309c8bf0a5a 0x1efa312c94f0a4e))) (q (q (w 0x14bc334467987ce 0x33422d468f8cb6 0xff4055884688b7 0x2ae25383ff0fb6) (w 0x62a34dc5270ea9 0x14ac37a418b8846 0x17e629585f88d67 0x126a377c527123d)) (q (w 0x129c488449b894e 0x98e36582628de7 0x26c232bc1430cad 0x14ac4ba46f58a52) (w 0xc4e11083128dfb 0x27aa17ac22105e9 0xd2c34847038a5e 0xb6094802c8697)))) (q (q (q (w 0xf722a7c52f0a9d 0x14b426e469193f6 0xa7e293829e89bb 0xd2a3acc64711cd) (w 0x13d42a7434b89ea 0x1d6e0f580068a9f 0x1d8645d822b0981 0x82428f83210549)) (q (w 0x1d960f588c88643 0x1c623b3c8550565 0x1bc429686ad019a 0x19a429686648f1f) (w 0x1dec293877c8fff 0x19ac29386689023 0x20f60328968904f 0x215638c85270e35))) (q (q (w 0x3441c485270d59 0x21c41f043899022 0x220608f869c87c3 0x22de42483c91425) (w 0x22ee356852d0d51 0x236e38a852d0e31 0x19f2473c8ff0565 0x1c1a47fc66d141e)) (q (w 0x2692488c74501b6 0x72a48fc9a3128e 0x1db43a3878311ea 0x49445441cb8a86) (w 0x24f43e784fa929f 0x1c1a3e7c8430fae 0x18e24acc745102e 0x1c43a8463986c2))))) (q (q (q (q (w 0x25e651881a492eb 0x11c24c7c1eb0909 0x114a0c5c46b0316 0x18ec4014453864e) (w 0xbc4278802a9327 0x4c3f285c0934b 0x5fa3f2c009001e 0x69c010417f8492)) (q (w 0x63c280851c9357 0x6260c48a068a03 0x26b627784e50a39 0x21241e4818f0286) (w 0x118c10343c98a02 0x20f44ce44638416 0x1a8c34b8846907b 0x6cc3ff49b187a2))) (q (q (w 0x268c4f449eb8362 0x198c08f86a69347 0x27be4f7811493d3 0xe3a4fdc495103d) (w 0x241c2fd4a0182d2 0x42c105490791a6 0x284e430811a941f 0xbc451989870965)) (q (w 0x9e613c83fe930f 0xbc447785c9013d 0x8ac11384709463 0x10143884a3f82ea) (w 0x5a44074a458e26 0xc3c5158240949b 0x28ae136831a861f 0xb02527c41108e1)))) (q (q (q (w 0x24bc22a4a518b7a 0x1e64257875c925f 0x107620e84170ede 0x1dea011c0230051) (w 0xa63b487bd11de 0x9a257c3a3053d 0x260419b4027855e 0x14bc29588d88ebb)) (q (w 0xc03d80a48ed3 0x29613e845680f7 0x1ab213ec4a1053d 0xfbe34f83ef0ff2) (w 0x112417d81d5080d 0x131429684fb1312 0x185c24085a90906 0x1a84421881b053e))) (q (q (w 0x1bd429686950d1a 0xd640578621098a 0x1a7c356852d06ae 0x9f417e41d587de) (w 0x14b41f781d5015e 0x13f20eac6ad098a 0x14b41cc84c50a5a 0x7560ea89990d5a)) (q (w 0x16b213ec5c90705 0x5a4410880f03fa 0x222c1fe42fd93a6 0x26c41fe435987fe) (w 0xd8c24989328707 0x6ac2df439986be 0x101e0d3864c87df 0x250c23684bd09b1)))))) (q (q (q (q (q (w 0x12fa22bc175035a 0x119421e448192a2 0x114412b881f058a 0x103a149c2930482) (w 0x11b21d3c3a705da 0x28440d2448382ea 0x5663df852902b2 0x5dc21c8a4b1449)) (q (w 0x4ec3558045009a 0x15dc06581591186 0x1efc294850d0416 0x120c26c81750f6e) (w 0x82c0b18a1e82b3 0x1d94105417780aa 0x1bfc0bb8666834b 0x6c430241778136))) (q (q (w 0x7420bbc1c702ee 0x23e20bbc17703b6 0x248c10341c792ca 0x5dc3ea89628873) (w 0xc1c3c344a180aa 0x14b44e585290f7a 0x1284183c7390f36 0x221421544bf8f6e)) (q (w 0x42c0da88471342 0x25b41978489032e 0x19e410489f70bc2 0x12fc25089cb0f0e) (w 0x5de39c879b02ee 0x1e1c33c87390155 0x5340b3442b9396 0x83c109838b033a)))) (q (q (q (w 0x247c2a3884d0756 0x1c42b18567115e 0x1aac068816904ea 0x1de424f80550db6) (w 0x65c215875307ce 0x1c5c4e587870cf2 0x1ec402385a682cf 0x19e437f89e102ce)) (q (w 0xc1c3db404782ee 0x1544b14047808e 0x5dc38b804701b6 0x10ec28f40478ef2) (w 0x1c44e5894e82cf 0x1edc0d98a28841f 0x1bfc107868705b6 0x79a109ca2f041f))) (q (q (w 0xb8c28a8049029a 0xef413286ab042e 0x1edc109839d123a 0x16443df87370db6) (w 0x19e44b988690a4a 0x1e6c39c87170fb6 0x11c10787870f7a 0x1202024c6ff02ee)) (q (w 0x1cdc0da896f04f6 0x19e429285910f32 0x1e1c02487170fb6 0x5dc02382b7041e) (w 0x1ce43cd83bf0dfe 0x126023820f0f0e 0x83e03188210f61 0xab426c84351269))))) (q (q (q (q (w 0x4642b3884d041e 0x5dc38b86ff00c6 0x11c024875300aa 0xf1c0d88166841f) (w 0x59c17e87be82cf 0x180c06680d30d56 0xc1c3218963109a 0x15439b86db0f6e)) (q (w 0x180c24341678f62 0x19e2109c6431152 0x9d64e587870fb6 0x17c44681b502cd) (w 0x9d404280550232 0x1c5c37f820f0cce 0x1243a9804702ee 0x12606a8962808f))) (q (q (w 0x15d2042c07d04bd 0x55e17c81570b4a 0x15da0b3c5690ea5 0x5de02381ad10fa) (w 0x281a107c1ad008d 0xbcc15f427582da 0xafe21388c084f7 0x1543de852d102d)) (q (w 0xa543bc82e38e2e 0xafc19881770f0e 0xffc3c3430789d2 0xc9c1fe43ab82ee) (w 0x1ce43cd83d90482 0xc9e1bc81770f0e 0xb142b1827f0c69 0xc940ec82730226)))) (q (q (q (w 0x1e6c193805d073a 0x5dc3c380550e72 0x77c2bb81ab02ce 0x14b402380550c0a) (w 0x13a438b88b50f7a 0xc1c3cd83ab06de 0x5dc3c387390f6e 0x79a02ac71701b6)) (q (w 0x6fc224833702ae 0x26042c884cd0496 0x24f4313896f0996 0xc3c3a988150a4a) (w 0x64c39c879b0692 0x14b415f8427008e 0x1e1c02a83ff0ef2 0x1ef4183871702ee))) (q (q (w 0x1563df87b709d2 0x44e3db84e905c5 0x1de40bb87db0f0d 0x16aa02ac0550226) (w 0x10d41ea81138a1a 0x55e02381751166 0x2140ab829b0225 0x44e023805502ea)) (q (w 0x7741e18937146d 0xda4103898d009a 0x5dc3c3804702ea 0x283a089c11300aa) (w 0xf0c2d5893707a2 0x2634286804503ba 0x11c0ba8369040e 0x10dc40681770f0e))))))) (q (q (q (q (q (q (w 0x15402381131166 0x83c02a804702b2 0x1644384843c80ab 0x14b431385250486) (w 0x7b43de827906aa 0x104c15f81eb0d0e 0x69c30281770f0e 0x15402381ad0f6e)) (q (w 0x13741a483aa80ab 0x1eda02ac0550f52 0x24ea02ac055041e 0x1543de8047034e) (w 0x1561de83fa808f 0x218a089c0db0235 0x11a07cc0fb01f2 0x13141e540fb89da))) (q (q (w 0x1314319868a82af 0xd8c1a485710986 0x1a24342867f0cea 0x1a04277804706ca) (w 0x19fc33a839909e2 0x149c1a4893c82b3 0xd9434481590d16 0x5de277804682cf)) (q (w 0x5643458167098a 0x5661ff83650d12 0x59e1cf83a110d9 0x852107c4e7008d) (w 0x6fc17e421582d2 0x8542c086030382 0x257214dc5250c86 0xf1c28f82bf83c2)))) (q (q (q (w 0x11c26287ce85c7 0x1a2c29584ef09e2 0x1fe217ec6850cfa 0xbf4344430787ea) (w 0x7b40da867d05c6 0x19b4242867d12ba 0x7b44ca42e38cfa 0x288a193c1b105fb)) (q (w 0x40c0cc866f0062 0x5e40b180df07a6 0x13443ef88c50a3e 0xc9c0f882bf0ce2) (w 0x121444481b1036a 0x19f433a867f0cda 0x12f426d88aa8063 0x40e0d681a707c2))) (q (q (w 0xafe0d6832307c1 0xafa191c1ad0645 0x7c2081c10304ea 0x23ca13ac1431122) (w 0xeec28680ef001e 0xdc442488c907a2 0x125c0c4814310e2 0x49c3c440ef84ea)) (q (w 0x1f9c0f242758cd2 0x284a15fc35109fa 0xafc32d81e500c6 0x6e426186d104ea) (w 0x32c10388830a3a 0x6c446481ef031e 0x21c401581b306e2 0x8407781890286))))) (q (q (q (q (w 0x139c0f840ef8206 0x3be0c480ef0286 0x21c421c81db07c2 0x1ddc298876c8313) (w 0x76c19084f2831f 0xafe0c481f103c2 0xbc433d83550ef5 0x27ba190c3390676)) (q (w 0x13fc3c44327873a 0x1f5c2ef843f07ee 0x15942b0814b087a 0x216c49c86370486) (w 0x2844465439991fe 0x296065843d014a 0xf4a1d5c6010041 0x894219813704b2))) (q (q (w 0x37c1d5814b014a 0xac47488830732 0x249c0b182bf10e2 0x231c23380cb0cae) (w 0x1f7c462804b0206 0x78428f839d0222 0x982052c18903e2 0x211c21e83ff04ae)) (q (w 0x21cc085801302b6 0x119c0ed82bf10e2 0x1f7c462804b118e 0x24dc28f83d10222) (w 0x7c432b827903c2 0x21bc05281890206 0x14c42ed404b81de 0x842dd854d1206)))) (q (q (q (w 0x3340cb86a6814b 0x2ac32340ef8236 0x1cc4038874f06fa 0x14c43b4410b8f26) (w 0x34410b88768313 0x1e940a984190d4e 0x7041df877509d2 0x1cc427a89e111b2)) (q (w 0x1ebc0c487830f26 0x25dc43080ee842f 0x3be0c487830216 0x54c124885303cd) (w 0xd2401584ed0f4a 0x2ac1ff83590e9e 0x1e4c39880ef008e 0x149c4f181890f06))) (q (q (w 0x64c389821701ea 0xd6402540f58f5e 0x6243c187930e62 0x1ecc0d9885e8217) (w 0x3d408587b50a4e 0x13ac02540f58f5e 0x191c1be87b48217 0x1e0c07a849f0a52)) (q (w 0x3d639887930312 0x294386852b13c5 0x29607a81690326 0xf4430e811d0d25) (w 0x1944033839d0776 0xf341b78673036a 0x2ac1ff870707fa 0x5a4387870511b6)))))) (q (q (q (q (q (w 0x1c14387837d01ea 0xf8210bc0f502d2 0x28e40e482598792 0x58c10b804b040e) (w 0x1d04293873c842f 0xafe0a3862484c3 0xf740d987df0c49 0xd660b182170a0a)) (q (w 0xffa1ccc69b0ead 0x14a4332435986b2 0x266447743ab8cd6 0x54c0f3858f1302) (w 0x1c3c1df870b0793 0x1c4442a89e10e0a 0x249401543cb82d2 0x14a438a84e90796))) (q (q (w 0x85c1ac89e310aa 0x1b9207ac0f502d2 0x7b410bc9a90a56 0xf2e0d983598a9a) (w 0xf2c01787df07c1 0x18444c643cb8366 0xf2c2a1888303ea 0x2960b180f5014a)) (q (w 0x3d63c0852b0f59 0xf2e34585270d11 0xf56335852b0cb5 0x1e0a1ecc4eb005d) (w 0x109437b41898312 0x76c43880b887cf 0x244c4dc43f58366 0x2940ed862509d2)))) (q (q (q (w 0xfd61fa81b30372 0x6642bd854503c9 0x1a440d883ab00c6 0x10ae1fa80a50372) (w 0x10ce30881ed039d 0x22ec21ac11f08b5 0x24c30989c713d6 0x236c0e681db0136)) (q (w 0x10ac1fa80a50866 0x279c0ee82588127 0x10ac1fa80930096 0x16cc00588c68127) (w 0x18444f381f5131a 0x7340fa81ce839b 0x64c04988830c22 0x1e9a049c42b07ea))) (q (q (w 0x4620e6c7ad0a52 0xeec1ca41cf8c96 0x1c34297871883bb 0x24b41ec802a83eb) (w 0x15241ea8063131e 0x6cc40782170afe 0x13a407a80a5036a 0x149c3d540f5805e)) (q (w 0x13a44dc42178f5a 0xf564f280f484b3 0xf663da85270f65 0x6cc04981930bc1) (w 0x24bc24d83fc87eb 0x11c277802a8857 0xf5421580f48867 0x20441c483e28857))))) (q (q (q (q (w 0x9841ce891d064a 0x6642bc887907fa 0x6cc15f80a500ce 0x21541ec81b5104e) (w 0x10ac4df83d507ea 0x7ac495432581ea 0xff4120891d041a 0x26fc19283990be6)) (q (w 0x98415f86250856 0x3d607a81b307aa 0x10d432a40ab8156 0x222c0258707036a) (w 0x294055869907fe 0x129c07a83d10c1a 0x138428f40ab87fa 0x125424987a30482))) (q (q (w 0x92106c8570a9a 0x114412b844d0826 0x148424a820d0f46 0x11a192c6cb0a9a) (w 0x11cc226845f080a 0x15340d985210f46 0x54c0ce85790a8e 0x6240528325114e)) (q (w 0x2ac2e380f50a9a 0x3d42a6868f00c6 0x83429043258156 0xc960da8324841b) (w 0xe26392852f0e79 0x162c03181b50d1d 0x175c1f543d58382 0xac2cc82f107b3)))) (q (q (q (w 0xf8e41484f10652 0x219c22882570049 0xe741c4887107c6 0x229a012c54d0382) (w 0x171c2a6802507aa 0x7d44fb85e0804b 0x64c2548413004a 0xc940c48093014a)) (q (w 0x9605580f50a9a 0x1e8a12bc4ef0095 0xc962a6825d03d6 0xcdc2e78581101d) (w 0x23a426d84b905d6 0xc943d188a70056 0x29412e84ed09de 0x3d42a683890126))) (q (q (w 0x9601280470156 0x117a055c2430879 0x54c202819d0bfe 0x1304175833a84bb) (w 0x9240d987a309b6 0x15ec42c84ef0056 0x54c12e819d008e 0x24c05285eb114e)) (q (w 0x3d42a68189004a 0xf1c0f581ce833b 0x13c441484ed0542 0x151c2a48461050a) (w 0x1e8c0cc85790afe 0x8d411b89fb036a 0x62401282b7014a 0x6760ce80f50a9a))))))))) (q (q (q (q (q (q (q (q (w 0x8320e7c2850be1 0x2940e7882910ce 0x15341c48189004a 0x676253819d01ea) (w 0x14841ce89a50701 0x1f744148285008e 0x207c2a68389089e 0x15340d987a30312)) (q (w 0x17840d081f4839f 0x229c202851d0986 0x6240498193039e 0x2940cc857910f2) (w 0x6cc3d1844f008e 0x94038819d08e6 0x19320c4c0f50a9a 0x6cc4b488bd086a))) (q (q (w 0xf44277804b036a 0x25120cec521089e 0x19c2f182850fb6 0x6864cb89690c9a) (w 0x23cc35d864b13b5 0xf4427787610452 0x95c0d084db089a 0x21c42a68093036a)) (q (w 0x674249849508e6 0x29401282b70312 0x9742cf419d81ea 0x4c398815b087a) (w 0x64c0048225001e 0x56e2098047014a 0x1612077c0ef01e9 0x23cc077838b13fa)))) (q (q (q (w 0x15fc2a3854902b6 0x29435d81990af2 0x11c0c48025056e 0x3d424984730846) (w 0x3be0da84a5033a 0xfe41af84e11479 0x56e1dd8851126e 0x194414280670be1)) (q (w 0x56c07787130e16 0x124c0da85e10342 0x64c2118473092a 0xadc07a8093014a) (w 0x960ce8189004a 0xcb428e811109c9 0x9407a81890a9a 0x14c43864025833a))) (q (q (w 0x9447340ef8e2a 0x446294877681eb 0x26a20adc4ad041d 0x184a0c4c8bf0a62) (w 0x14040db419d83c2 0x9620d0c193004a 0x6c40f6864d06f6 0x184402389b70342)) (q (w 0x9404980a50326 0x6860918a1e8127 0x6de0a381450c25 0x203c2bd854503cd) (w 0x13b44278153039f 0x11c0498025014a 0x83626d88ec83eb 0x220c0ce81e1116d))))) (q (q (q (q (w 0x24c0fa84a913ce 0x6c43484093804a 0x3d604980f483eb 0xeac0d081ef0d15) (w 0x29407a852903ea 0x96012809307ba 0x24e0a3814513e1 0x1cac115892308e1)) (q (w 0x1df2052c025044e 0xf240e640f58222 0x13a4492802b008e 0xdf207ac4e701ea) (w 0x5ea088c0f5014a 0x51c0a2842307c2 0x13a427384d90222 0x3d6012819301ea))) (q (q (w 0x108c04983bb0a35 0x29407a83bf084a 0xffc281848e8127 0x2940128093094e) (w 0x209c091819a8127 0x24c1e583dd036a 0x3d62968684814b 0xcbc2278921108d)) (q (w 0x12c34289d70912 0x19d434481590a5a 0x51c0a180930326 0x26840a74111804a) (w 0xf9c416830b08a2 0x113c1dd83d1108e 0xcbc12881b50ffa 0x50c04981930912)))) (q (q (q (w 0x2940a7c025028e 0x163c175875c8337 0xac0ed81e70982 0x227c2fb86448343) (w 0x213c0d0840308ca 0x11c26d844f09da 0xac02588db1462 0x22ec1ff88030692)) (q (w 0xf341dd83d10d7e 0x24c0128147073a 0x2961fe80a50336 0x29439e852d0e69) (w 0x1cd2052c0930336 0x1cf4130852d0976 0x81c42a419b88b2 0x207c27883768343))) (q (q (w 0x85c04983ff0be6 0xe620e6c09302a6 0x6d441341f583b2 0x17c04981f500ce) (w 0x9cc4e1406787fa 0x7d621e84f107fe 0x6860dc81c10341 0x1440c182d50059)) (q (w 0xe6c0cc86af0196 0x21342ac855f077a 0xbbc2c6858f1022 0x257c0f282f705d6) (w 0xac41383990342 0x200c0da82930692 0x51c0cd83ff0be6 0x1cfc04983cb004a)))))) (q (q (q (q (q (w 0x119c023839d0f42 0x12940fa840308ca 0x122c03383fd09da 0x52c0a38527039a) (w 0x5440a68025025a 0x24c0528153042e 0x142c028402d829e 0xe6c25886ad0196)) (q (w 0x20442af88d3077a 0xbdc175858f0b12 0x209c0d0895f03ca 0x200c0da83490056) (w 0x1f040a383fd07fe 0xff41ce879d0e76 0x66c0fa840308ca 0x5341e5812d0296))) (q (q (w 0x2940a9821702a2 0x122c049814f005a 0x7d2016c4a5004a 0x52c0168467094a) (w 0x2940a98217004a 0x85c07d814f0126 0x53c04980a502a6 0xb6052814f039a)) (q (w 0x224a028c4f10095 0x28c42ec83551016 0xf4417888bb013e 0x11c01586bf073a) (w 0x13b427889370a3e 0x236c0888143033a 0x2940a9884f00a2 0x7c4049802d07ba)))) (q (q (q (w 0xf844eb402d8126 0x19e012819312fe 0xf72049c0f50d11 0x66c01681b7108a) (w 0x24a443f409f804a 0xb40c980511066 0xb2052c0250336 0x6cc052862503d6)) (q (w 0x51415f40a5813e 0x7ac03340f591e6 0x11544a481b301ea 0x294012819b1066) (w 0xb40f7802d013e 0x19e0f68188805b 0xd6204fc0710225 0x24c2052c1b3005a))) (q (q (w 0x136415680a5005a 0x135c275804b0326 0xb42a18025139e 0x186207ac4e9014a) (w 0x63c17885fb07b2 0x1484023839d01ea 0x273c24884c309ae 0x12c077802b004a)) (q (w 0x294016854309d6 0xbc4193890681df 0x3d630a856301b6 0xb405280ef00cd) (w 0x20b4218882e814b 0x9441958241055e 0x1224290838910e2 0xb4052802f1106))))) (q (q (q (q (w 0xbc244881f004a 0xb40528883004a 0xe341c2882881df 0x15e410488790196) (w 0x6cc40783e702f6 0x64c2908251073a 0x58c07788a70912 0x220c417827f11fa)) (q (w 0x9401680a5005e 0x136422787c68223 0xbc24480ef0222 0x9401680a51106) (w 0x840d68882804b 0x26ec227402d804a 0x40c010402f83c2 0x1e3c0e340a5804a))) (q (q (w 0x83445d80470382 0x184c0f58093032e 0x6b405288db034e 0x3be01680250042) (w 0x840d681a70339 0x58c5274103804a 0x70407a82030056 0xacc172863c81eb)) (q (w 0x1912088c7ff0ece 0xdc14381410a82 0x2dc0aa80a10222 0x13b4277802f109e) (w 0x3d40f280470122 0x52c096883b0a8a 0x158c2b282eb04fe 0x10b430480f10c6e)))) (q (q (q (w 0xe7422c83ed134e 0x24c09480ef0336 0x3440d587ff03d6 0x236c28f83d11176) (w 0x40c49b86bf014a 0x184c0ef81db005a 0x9401081a7035a 0x19c0a4837c805b)) (q (w 0x21c4016854d03da 0xb60128021034e 0x1a42017c0251391 0x94010802d034e) (w 0x23942ee4025805e 0xb6105850d100e 0x2022017c0251151 0xde0978131025a))) (q (q (w 0xc5a033c0d504f5 0x9415181c1032a 0x24e038899c8123 0x1fb2050c0710e39) (w 0x941ad893d10f6 0x2de0e48046814b 0x11a068c4c1008d 0x12a420940ef9046)) (q (w 0x3d625481d081e3 0xfda081c4a90619 0x9427e4111804a 0x50e01284fe8253) (w 0x13ea0a6c02509f1 0xc14023414f804a 0x5ee012851082a3 0x13ca0c1c0250a29))))))) (q (q (q (q (q (q (w 0xc0402341898952 0x65625484d8831f 0x1fb20cdc025098d 0x944b7419d804a) (w 0x6de01285d08343 0x2ba0e3c0250c4d 0x9449e40af804a 0x73601285248393)) (q (w 0x25ca0e8c0251085 0x9440a41db804a 0x80e012864283eb 0x1b6210bc025081d) (w 0x944b14235804a 0x60601281808483 0x1d2128c4a90529 0x12a43e440758952))) (q (q (w 0x966152804684af 0x219212ec0250fed 0x12a44c142618952 0x9ee254897c84e7) (w 0x80211dc4a90475 0x943734201804a 0xa4e012841a850f 0xf6a14ac025071d)) (q (w 0x12a44c642a1804a 0xa96254834a8547 0x188a029c4a900a5 0x9440b42b3804a) (w 0xb56012856e857f 0x1732172c899008d 0x941f242ef804a 0xa7614e804685ef)))) (q (q (q (w 0x28e2180c0251465 0x12a42d943058952 0xc360128a4a8617 0xb2a146c0250519) (w 0x9428c42cb804a 0x4160128104862f 0x153a192c0250965 0xdc402343278952)) (q (w 0xcb60128a1c8657 0x128a197c02512b1 0x944c3434b804a 0xd7e43a804686b3) (w 0x28021b8c4bd008d 0x12a420e4377804a 0xa6254802886f7 0x84a1bec025074d))) (q (q (w 0x940244213804a 0x85601282148093 0x3fa012c0250535 0x83402340ff8952) (w 0x8362a281d0808f 0xb2a14dc99b0f15 0xe2627881770dba 0x27721c5c1c10341)) (q (w 0x1d3c1c7c203080a 0xd443bd43998e9a 0x11043f543a78eda 0xf260e0832c8757) (w 0x95e1a3825702ed 0x7421e5c06f0235 0xf4647783cd90b2 0x80a1eac05f005d))))) (q (q (q (q (w 0x18c14343d98fea 0xbec0c3844a87b7 0x13dc137817b0306 0x60e009863882f7) (w 0x320c3c1eb0021 0x49c00a426f83d6 0xd4426e40159082 0x246048810485f7)) (q (w 0x16440f384f10c9d 0xbc413e88ee87bb 0x1a74090876c84fb 0x8d6262823487c3) (w 0xc021f1c9b503e9 0xf443b843e5819e 0xfae1dd885687cf 0x101422e827f04c5))) (q (q (w 0x25ac3cb879308ea 0xa342a3874b094e 0xf9c1f586e503b6 0x26e401583ff0692) (w 0x51c10784e909d6 0x8f40a28239083e 0x53c0af817a87cf 0x1b3420a834d03ce)) (q (w 0x1fe41f3879f0e4e 0x1a8c10c8189084e 0x1e7c40d8331077a 0x7342c8839d07ce) (w 0x76c43481d10fae 0x237c0fb870e829f 0x1dc4178830106b2 0x206c0e88617029e)))) (q (q (q (w 0x1b941f3879f04f6 0x53e1ce8147028a 0x57e1f381c90f3d 0x13740bdc6f30f2d) (w 0xf9c3cf84230472 0x26640a381451372 0x1e7a0a7c14f01f6 0x1f5c0bd83e706ba)) (q (w 0x5dc4dc827b03a2 0x8e40a7875f09e2 0x51c0a283e70846 0x53c200815e829f) (w 0x5140a383e704f6 0x7443eb835c82bf 0x1e7c20084dc82f7 0x57c07d89b907ce))) (q (q (w 0x18fc0a78147028a 0x109428e84230842 0x11d41c7414f8846 0x25ac40e877082bf) (w 0x62c13f82db0e96 0x53c3bf823d083e 0x5140a388710dca 0x98c3a5418b8f2e)) (q (w 0x10144a6827f05b6 0x8e43cb818b0f26 0x26e4372814f0efe 0x21c40ed85470d86) (w 0x13ac2538145028e 0x5ea0c5c20f09d2 0x51c0a2887104f6 0x5ee25387970f3e)))))) (q (q (q (q (q (w 0x5ec0bb82fb0d85 0x1e7c0a381451372 0x1dfc25387970316 0x285c0e4417b829e) (w 0x5ec07d84f104f6 0x51c0a28871029e 0x23320a2c18b0f3e 0xef44284147877a)) (q (w 0x23cc32540ed81da 0x18c017414f828a 0x62e4d1824082f7 0x2ea0fbc283005d) (w 0x1f02011c0990046 0x51419540999416 0x8e1a180228433 0x19ea11cc1250ce5))) (q (q (w 0x49c0bd423d824a 0x9ba0bdc6610f02 0x692131c1450362 0xc2ea41a5828a) (w 0xa64072839a84f7 0x11402080c28657 0x23c43864041859e 0x26f40a981e90382)) (q (w 0x15140fa854902f6 0xd1402040c383a2 0x10600180bb016a 0x82c0bb82630185) (w 0x134195800f1326 0x2d413d8021009e 0x2ec01184f10082 0x21a011c1450006)))) (q (q (q (w 0xd9c2df804500ae 0x41c0a2800f06c2 0x314063836100ae 0xc05a80bb001e) (w 0x412020c1450046 0x16fa026c0210d76 0x8e011804107fe 0x8a020c1451325)) (q (w 0x8e00180b504c6 0x2d401181b304dd 0xd82001c1450006 0x5144154023828a) (w 0x15e0a28916809f 0x42043c14506dd 0x5140064011828a 0x1e0a28006801b))) (q (q (w 0x1d205ac1450781 0x5141e94075828a 0x30e0a284d48177 0x211205cc1450171) (w 0x51438040c5828a 0x5ee0a286fa818f 0x250a0aec14502b9 0x5142834263828a)) (q (w 0xcae0a288f284f7 0x168a198c1450831 0x5142ca4343828a 0xcf60a2833c868b) (w 0x2472172c14505c9 0x5144014359828a 0xd9e0a288c886c3 0x1d6a1b7c1450ec9))))) (q (q (q (q (w 0x51422943c1828a 0x7660a281d887a7 0x115a1f3c1451405 0x51424643eb828a) (w 0xefe0a283be87eb 0x165a187c145061d 0x5140c143f7828a 0x61e0a281868307)) (q (w 0x26a20a2c14504dd 0x2412137c1ed034e 0x1f32023c0470646 0xac1ae832389e2) (w 0xd7637784c50ff2 0x1e1445680fb0f01 0x1e2c47a835d0f12 0x6843eb860b008e))) (q (q (w 0x7ac33e81d1015e 0x11e13787890f0a 0x6b402381a91351 0x23c46882f8808f) (w 0x92414683e30622 0xbc120803900de 0x2fc51580c0811f 0x8741f1426f8556)) (q (w 0x13c438f42218442 0xf6421742218442 0x8740d686e902a6 0xbe6110872d0446) (w 0x20e439d84eb09bd 0x8740e8885911c6 0x1cb417c87330446 0xf0c07a421d8442)))) (q (q (q (w 0x63e14b818e8443 0xcda111c9470229 0xe7c26942f98626 0xaa188c21d0742) (w 0xd76121825b038e 0x27fc09280410f15 0x78c1c2439f8e82 0x10a4134814c83c7)) (q (w 0x11040a1414d8886 0x4cc41286ce8787 0x87412243f9825a 0x7944308114848b) (w 0x100e09386648803 0x7ac1b782a302ed 0x104e0658240881f 0x283409083e70f09))) (q (q (w 0x4c20984158d52 0xaf40e3441981c2 0x7442a283e8857b 0x80c426882087d3) (w 0x10641f482088837 0x107620287ae8833 0x8220fc1eb117d 0x7641fe44218356)) (q (w 0x10964ba81048847 0xc42214c2430c59 0x4442fc81d704d6 0x1f5c2ef81290286) (w 0x45420085650ac2 0x10b610e85388857 0x14fa000c21d0001 0x8741da4431843a)))))))) (q (q (q (q (q (q (q (w 0x8be10e822e876b 0x14ca21ac21d10d9 0x87429b4437843a 0x60610e81808873) (w 0x5aa17fc21d05fd 0x8741d8416b843a 0xebe10e83ae8763 0x145a0fec21d03f9)) (q (w 0x8742c9443b843a 0x37610e80dc887b 0xc6a21fc21d0991 0x874039431b843a) (w 0x9610e802480e7 0x8520b3c21d02cd 0x8740474215843a 0x87610e826e811f))) (q (q (w 0x246c137c3f30399 0x2c00144438042 0x112627589ac8007 0xbda225c49f0e05) (w 0x11429a42f783e6 0x196c1ed8780808b 0x11361dc814e87b7 0xd044e8444f877a)) (q (w 0xaa1a0c2990736 0xd04162824307c6 0x11414c839b05d6 0x1144ef89f2808b) (w 0xa661c880450276 0x66c0e184370869 0x1d04195419b83ca 0x1eb41e880fa8657)))) (q (q (q (w 0x1df40da87bb09ba 0xcc43e083551216 0x48c4ff876b0cd6 0x1d04195868b073e) (w 0x11740c2816a8657 0x1faa0b5c28512aa 0x30c1fe418587b2 0x12ac3ae434187fe)) (q (w 0xe460e481a103ea 0xc4e13382ab0625 0x24e40ce8039003e 0xcdc2a4812507be) (w 0xba1cfc1f51302 0xf3419b42bd857a 0xf6615f877a879b 0x9b400c83a10635))) (q (q (w 0x179406080bf0222 0x100401c858f0ab2 0xc6e092894b03ca 0x44400c80d90439) (w 0x1794060811507be 0x6609285590a92 0x3641d084ab036d 0x160c21b822f038a)) (q (w 0xc7405385510aa6 0x2fc138801b0116 0x22e0eb81250182 0xe84135819b087d) (w 0xf7c08880d9003a 0x156c2b085e9022a 0x79c0eb808b0aaa 0x18a42c785d30286))))) (q (q (q (q (w 0xd6c092831b0032 0x256c14b82988033 0x12140d9865e8117 0x69c4b4419b87da) (w 0x8340f441b783d6 0x3ec1c586b6838b 0x19d218ec05103af 0x90408e836703d6)) (q (w 0x227406580e70b82 0x6921d0c13703ae 0x9f433a81a58196 0x1cf41788351046a) (w 0x13c427480fb106a 0x75c09b88410746 0xc7441f83a10d8e 0x6944cc827c87bf))) (q (q (w 0xbc411a867503ae 0x20d4274873d0d8e 0x4dc18e883f09e2 0x4a20d2c3df0742) (w 0xd24477885d0c42 0x20d439e84c507f6 0x6941ce84f109d2 0x1b1c18e883f07be)) (q (w 0x4a609b80fb0742 0x8416a80a10041 0x69416482d4834b 0x4a42cf822502c6) (w 0x69609b82270042 0xc020ebc60d026d 0x8d608788ef07e2 0x194164c1ab0ca5)))) (q (q (q (w 0xc7609b81a503ae 0x194a076c0ed1139 0xb6c16e8735035e 0x21040eb81af834a) (w 0x4da16ec13701da 0x1f920d7c1d7035e 0x227406581170356 0x15240d78725028e)) (q (w 0xb7418e822903ea 0x7d208bc137034a 0xe220d7c24914a2 0xa140d7883502c6) (w 0xc740eb81290b3e 0x69409b8a3f0bce 0x1ada094c1170d8e 0x7d42a481290226))) (q (q (w 0x44e18e81170d8e 0xb02094c1c10801 0x197a0d2c06f049a 0x1a220ebc1ab034e) (w 0xd6c0e4424d824a 0xb76106861a8393 0x12140d8812505f9 0x24421042fd87da)) (q (w 0x19ec06d8177090a 0xb8e09283ed05c6 0xc1c2c080310d15 0x5dc1718239039a) (w 0xfb409282fd0d12 0x5660ac867c8063 0xf4c0ae8801125d 0xffc1fe836306ca)))))) (q (q (q (q (q (w 0x194a171c2b70c1a 0x56402082fd8246 0x22240d5864b0062 0x71632781c4863b) (w 0x44c1c587df0e09 0x3c009814902ee 0x7321b1c0410012 0x6c4010836307ba)) (q (w 0x50a1b1c31d0062 0x79c2c386211332 0x13c435281530882 0xc40ac811d0d5a) (w 0xc74010836311fe 0xc761b188ff124a 0xd8c18e81b51419 0xbf41e78360863b))) (q (q (w 0x1214325803102b2 0xc7424283fd063a 0x1abc0ea86a88063 0x756447803082b3) (w 0x84326815305b9 0x26e41a281ab0546 0x13c40bb81eb0362 0x4844d442dd8062)) (q (w 0xa7a17ec1b1117a 0x7ac018431d8766 0x3c009801486c3 0xc00a43638012) (w 0xb7449f80310162 0x6341e0400383aa 0x60c484804e8163 0x5404e801100b6)))) (q (q (q (w 0x42408680430162 0x75416e893f0062 0x38400a404386c2 0xca027c93f01ca) (w 0x512019c36b0166 0xd1c1818015138e 0xc02780c904ee 0xc405a836b0066)) (q (w 0x75416e8363127e 0x6440c340338086 0x41c0bb84490206 0xf5c13b8257068e) (w 0xc401a823706d6 0xd840ea82dd127e 0xd600180330086 0x13e0d9819b1351))) (q (q (w 0x1c34010809102ed 0x32c4d486f9034e 0x32401182b5020e 0xd449f804306c6) (w 0xb741b080310006 0x13743f8402383aa 0x1fe42ae405b9002 0x8c201805b02ee)) (q (w 0x57413a80bb009e 0x3240f7834906d6 0x24fc0188003006a 0xd840ea82dd06c6) (w 0x103c00240038086 0xf04019818d020e 0xc0ea82dd127e 0x3400a40038062))))) (q (q (q (q (w 0xd840274005800e 0x19aa003c1d505ba 0x4f2011c78b024e 0xc1c0bb40338762) (w 0x75416e84eb04ea 0x6a41b7846c806b 0x2a400280350822 0x24fc003850906c2)) (q (w 0xc400181d505ba 0x1e0c20d870c806b 0xb7427883da8087 0x7541b0886b03aa) (w 0x75c360844880b7 0x2b41b0800700b6 0xb7401a8023127e 0xe018800303aa))) (q (q (w 0x82003c0790041 0xb32011c05f050e 0x6c44cb403186ba 0x494341403583d6) (w 0x133c0194035806a 0x265c0d988368067 0x198c095868303d6 0x6cc4cb4035806a)) (q (w 0x13140f5805b8eb2 0x2bc31087b30f6a 0x265c261803e8123 0x2bc31081eb00b6) (w 0xfe27584f10122 0x16e21685b5051d 0x86201fc03f02ed 0x17a440589390196)))) (q (q (q (w 0xd402587b50bf2 0x24601f87630eea 0x1eca04ec2bf0e25 0x1d8c0488351041e) (w 0x1dd401a809d007e 0xd440f787b28123 0x12c3ca82a1013b 0x1d8c3ba8091006a)) (q (w 0x36c36840a9807e 0x24405487130382 0xfc3b180350eea 0x2a601a82408123) (w 0x2b621a85a104a5 0x2a4058c0cb062d 0x1d8a048c091006a 0x1d8a04ec03f013a))) (q (q (w 0xfe04e803f0122 0x1ecc1f684eb06a5 0x24601f868306b6 0x164402f8a1b03d1) (w 0x240204ec1cd005e 0x71a054c1ad0356 0x2443c886d3073e 0x13ac3b1803f0d06)) (q (w 0x36c0e0842a8123 0x1e4436980190636 0x2443d9835b006a 0xed2059c03f0d06) (w 0xc6413582ab0a1e 0x177c2e981430222 0x15942b082230fae 0x100431b8115087a))))))) (q (q (q (q (q (w 0x7243d940b586b6 0x2ee01f86830122 0x29c05f80af0aa9 0x1b4c036843b0aa2) (w 0xd6c0548021006a 0xfc34180910f66 0x6c10e40c981a6 0x177c06081e70222)) (q (w 0x15942b085570a8a 0x1334064401b86b6 0x4643da80bb099e 0x2cc05a80d70036) (w 0x2443d980a90042 0xfc34186d30f22 0x254084401b806a 0x6c51083c7047e))) (q (q (w 0xd43c880b50196 0x2443d980a90042 0x1a0c05987750d4e 0x22406e401b807e) (w 0xe403685590a92 0x10040f2894b0b1e 0x6c389890d0372 0x2a401080350da6)) (q (w 0x1a0c04887b306b6 0x2cc3ba86a7007e 0x68404682948037 0x143c2a98165014e) (w 0x5841da822f0066 0x50c13682ab0632 0x2fc06081110ba6 0xd6c2aa85df0c42)))) (q (q (q (w 0x1e443698379015e 0x1ecc0548021006a 0x74c01f86830122 0xe2c18840338036) (w 0x4442e9814304e2 0x177c31080c10bf2 0xcc3ba80af0aaa 0x1ecc1ad80350f22)) (q (w 0x74c01f86830122 0x643ba401b8036 0x2443d987910da6 0x243200cc03f0d06) (w 0x6c389801907d2 0x2943da40198d4e 0x1ecc1ad80350dfa 0xfc34180190122))) (q (q (w 0x7400f825c8033 0xec01e82ca8037 0xce0b68020803b 0x1e2201dc35507b1) (w 0xf1c34f403f849a 0x2361b480208113 0x18ac47786ef0ef9 0xaac17c40918b9e)) (q (w 0x2604133801f0072 0x71c120802f033a 0x1b143b7876d03ea 0x1af4189409587a2) (w 0x7c15e819d0e92 0xcdc120802f0072 0x1d1c19c81f51302 0x2960fa828d1302))))) (q (q (q (w 0x29605282bd0e99 0x14f2053c01f00e5 0x22cc01040a987a2 0x2d63ec876c8167) (w 0x4c113811308e1 0x1ce17480728177 0xf4205fc2e105e9 0x4400240c18692)) (q (w 0x1eac0478754800b 0x29605283510dbe 0x32620584310bdd 0x27e3b9809f0e21) (w 0x1dd206ec0d90c81 0x5f43f740e1804a 0xd74141810481cb 0x41e2788a048207))) (q (w 0x9a400f834d0159 0x29241f183d10236 0xe1c15481cd1016 0xc0417881f50bae) (w 0x3f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1761313),(2,1008905284121395233),(3,113809185431598),(6,12081004683),(8,12081004691),(10,8264798949741574537249),(12,15704342625),(13,517972787932028935),(14,58830448975883),(15,299616249887962148147464364058),(16,1425454),(17,11678113895),(18,37783101309057959738073122),(19,121509928083591),(20,103372308144013728939925592),(21,1753174),(22,9150517408498885935224),(23,262158),(24,127007485706328),(25,102815948431406),(26,128649974784033),(27,3154403342),(29,74961443997391345747755033),(31,1117015863091724321),(32,123709488119965),(33,8634085135073625366542),(34,14698537099),(35,128657894269024),(36,6107168787),(37,16980295867),(38,113261375782938),(39,1085490667579375649),(40,16980435131),(41,7505115550093174195750185911320626),(42,123709756735645),(43,1121520016837673154),(44,990887036314665105),(45,262470491963684835303855570950),(46,8117486221324723585168),(51,104584702257691367991533587),(57,2292152469156010857751703952900102),(58,75263934292251464387018867),(61,1035941726299480203),(66,127007485976711),(67,1013429226861772953),(68,9335061429124296605724),(69,129207382008015),(70,129205166882862),(71,34458186293667916167790624),(72,1069656364312529694070951043097),(73,927840490827931663),(74,8265123192968470781984),(75,10552573523844911292448),(76,9298276029016866521177),(78,8633913992243289931808),(79,86446682586606872579137583),(80,113262784274447),(81,990912328102273181),(82,5030607101831132010506663909580832),(83,193140106259071069617402273802),(84,103371644061222677013790807),(85,1044962122310926407),(87,413),(88,8080110801832988901403),(89,1058470170803527726),(90,1008926175781453851),(91,102816485367922),(92,12081062060),(93,1058470170333364358),(95,19109944599310705830059149447470858246),(96,119304729878615),(97,995414828553617550),(98,139103321997465),(99,873797295770296466),(100,34458297014635613919461382),(104,1099002567986659442),(110,2028466291749516060052333485318150),(112,4746623626894720582530777607430178),(114,1053963823470993606),(118,123709756563642),(119,7158178972145177116786),(120,15705333875),(121,38884340902553863061991737743418564634),(122,98968060182643),(123,14362001441),(124,114852565094406978030247963),(125,1892466),(127,9335169525961721217139),(128,12618117945200271351833),(129,127007485263898),(130,213006),(131,9150625515231645474874),(133,16980582587),(137,94018043199622),(139,986382336437338246),(140,19193397262),(141,19193348110),(148,63225878282266),(154,7158124910807975280774),(155,873792345753075846),(156,873796743799586950),(157,124804368777350),(159,76171182131329593450250374),(160,873797843311214726),(161,206716307046488),(163,1013430326775996573),(164,13087703212),(166,113652235457531251960594505),(167,8301953674156379865121),(168,120410684416114),(171,4612231017211802509372),(172,9298276037809067155484),(173,136895842115635),(175,4612203994514123972650),(179,14315123814493904920648),(181,60149737269758787654810196241998233606),(183,102815948316811),(187,1761394),(188,129205166907531),(189,12081029255),(191,468430991934480431),(192,63140865398124028221031242144504447048),(194,517972787999858726),(196,136354878636147),(197,119859250954272),(199,8670956121173276180594),(202,15436898419),(203,16980385949),(209,113812741644303),(210,1504258905692782599),(215,463918595677175822),(219,96217536266256),(226,1035951066040385583),(227,5906292806),(229,623994323983093688972834766890),(230,432),(231,56628003291174),(232,420),(236,123709890879630),(237,416),(238,1139534415481421978),(241,104579721240502737086144538),(250,428),(251,13893156896),(254,1823983689890152463),(255,562982392370036765),(256,517972787932512298),(257,424),(262,311),(263,2039922),(264,1486237360290619402),(265,932304503674585120),(266,37782879916581337239511074),(267,481935743771099215),(268,12550619250),(271,262473514573395310948597170186),(272,1139531664017473651),(278,12027736546106740891654),(281,1035948325181448397),(282,103367400765086945106993167),(284,837753100084658209),(285,8302021239149329752179),(286,981868288160776225),(288,262170),(290,2028456387322359838346022978994186),(291,74962034905763282190721176),(296,8670983144970533838963),(298,7600743172038122463310),(300,9003029042994028437618),(303,127007485706375),(304,9297807598024261525520),(305,12081029262),(311,38),(313,9298239943588489093232),(314,1117015862554853409),(316,136355549880545),(317,123708078530713),(318,4243165518152600313882),(320,2028466290842674116885172300431366),(323,6912598030),(324,13892640843),(325,12175256455500821782538),(326,56630755123279),(328,8670987648018593210524),(329,5301985312),(332,8670960626971927199878),(333,9298276029012705771609),(334,7158178958401281769586),(335,563016481593196636),(337,102816418185331),(338,9298240003512141242456),(342,8670987648569691291822),(345,927843788289073184),(348,9298212941231439978587),(351,6107389984),(352,1504245711217672206),(356,13087662096),(357,58830449360938),(362,56628003291150),(369,132506252402895),(370,102816082509938),(375,50583642456090),(379,981897978128588832),(381,544997684231807063),(382,1008905283047661601),(383,1842004685469474822),(384,517964540790104090),(386,12550750323),(388,104580127014836859749089308),(389,134702188085363),(390,43432655667217),(391,8670956122272788218050),(395,8080367511959618904096),(398,4612231017211466883101),(399,981904030141407378),(400,103372308143979643743690822),(401,9150593985084169961561),(402,63779392602162),(403,5111761502069724527681246530904114),(404,11585037213481465954351),(405,1135030814846713889),(406,481917599077490714),(407,981897980947316768),(408,136904298741917),(409,1080983769819512859),(410,120409073991837),(411,188022394642514),(412,188022394642502),(413,188022327492678),(414,8670983144970735247554),(415,102815948423283),(416,123708951249038),(417,981887535184969884),(418,12081004715),(421,911200040096166714914433204321),(428,1013431426891710658),(430,127007486173272),(431,102816485163122),(435,1474731),(438,114852565094406983399596124),(439,1400985),(440,102816485294194),(442,103375628089504463476801554),(443,481918149437284378),(445,1666451723256750181),(446,4612167953621134778447),(448,1558296054712647754),(449,139103322046492),(450,1558296054712582170),(451,1558295504352788506),(453,942139),(455,517973337956999210),(456,66528171720791),(460,70730646877534465519370282),(466,1135030266030686301),(467,9150593986729276547159),(469,108203325485551235583762470),(471,15053106169082507141192),(475,940906974040123966614305194044),(479,136904298946754),(480,11543978119),(481,1693419987928932440),(482,9298240006267967611082),(484,517972784979501082),(485,157235464585223),(486,5906292818),(488,63228026224727),(490,1171488),(493,1035951069261987887),(496,1008926173768138785),(497,5839142982),(498,517964540790104093),(499,123709756555417),(500,179),(501,9298217485518434066574),(503,131956429406383),(505,3547174),(506,1466539),(507,136904298823874),(508,1612415116274950179),(513,1080943082923106337),(515,102266662412346),(516,194621209362531),(518,233649375363086),(521,1269792),(522,8855423550362076708897),(524,1080984319642722416),(526,8855491060922825105507),(527,131952939311216),(528,1187886),(529,15101190286),(530,1080977167783157786),(532,123708951339079),(534,1787947744971800582),(536,1841990940500246534),(537,933974),(539,1751918947952836614),(540,1769933346462318598),(545,131956831797360),(546,1612355193965133865),(549,911200039874400415334211051617),(550,68010231800598452191232033),(551,8302030249096490647585),(561,981887534513750159),(567,20804591663),(571,124807925784691),(575,1558296054712582203),(577,9298240006267967332527),(578,123155504037921),(588,1080994218401956012),(590,9298240006267967209642),(599,4612231017211466883163),(603,1504245711217672239),(616,1139544862251368620),(622,66528037625944),(625,131955220553745),(646,12550750355),(649,1035951069798907937),(657,12618090917005437362255),(669,29058981935),(674,3449143),(675,3416427),(676,3514655),(677,3547451),(693,1135039061318140001),(694,1080987069697179706),(697,13208413754460270542855),(702,927827295346475041),(704,3547439),(712,3547447),(717,1080983771161567322),(727,1080944184179867760),(734,3514703),(735,131956429406352),(741,15235145881),(747,3514715),(757,15705358563),(762,1612398074918617126),(766,981863891188064346),(769,3481963),(771,104576695519583047935803407),(775,13893132430),(778,157236270161952),(779,3449203),(783,563003285842886688),(790,123708951339206),(791,1135030261869674529),(797,15101173917),(800,2028466291749516060052333485178886),(805,85772108693537),(806,102266662387770),(807,1035951066040360999),(856,1080977172750008378),(857,12987070831177165439005),(861,113259361722383),(874,1008919575893254240),(875,594245071879327059109264850984),(880,14020088509751603503133),(885,1080990368231374945),(886,927843788289327131),(888,1080966175620202523),(890,563013732679901276),(900,2539687),(929,856730677555863171585989828686),(993,1117024662808625249),(994,166029410254865),(997,9150621011627119288416),(1000,9150666047626010296409),(1001,120410617364555),(1005,16980386011),(1007,12550840490),(1008,1035947773545725979),(1009,130307229155533),(1012,13893189647),(1015,1053962173465329862),(1016,1080990364070625377),(1017,8855446074956612452486),(1018,3481959),(1020,68727597850712),(1021,224308023312483),(1026,1035947767102824487),(1029,3547423),(1031,166033168392234),(1033,12550750235),(1036,1035930179346415643),(1040,1360145915297783822),(1048,1058469622188753101),(1052,13208413754460270772294),(1054,927840490828726287),(1061,1139531116141191322),(1068,3449175),(1088,981870486713802769),(1091,579425459663930110096941596806),(1094,129207314800782),(1095,15101255833),(1098,1288149352678916128),(1099,1035907082286850064),(1101,15100256345),(1103,1035947225669820618),(1104,139103322202328),(1105,1058466323049865370),(1106,896344759624742151614636867626),(1110,1657391190910009447),(1112,9298194954321929101383),(1116,12550750259),(1119,131953476337776),(1122,12550840474),(1123,128654538793098),(1127,13355929156955920621615),(1130,9150548933144977547322),(1131,837755299107913761),(1134,113810661818503),(1136,8633913992245169733770),(1137,3449191),(1140,1117015867252736089),(1141,85771571437601),(1143,1540294300586934359),(1146,9298240005718076661856),(1147,7158178969948368552070),(1149,1058466322848465038),(1157,15101288605),(1158,120409074057373),(1159,986406529451647123),(1160,981897980947316763),(1162,3154460710),(1164,927843781712404495),(1173,1117016417008984216),(1174,157236001505294),(1178,129207314800838),(1180,157236001505306),(1183,123155772473377),(1184,1035913683047555097),(1186,119858848432218),(1193,837748700830187535),(1195,157234122457117),(1197,129207314800775),(1198,98966247841825),(1200,8670978641366073737294),(1203,1117012566838542363),(1205,76171182131347190535807180),(1208,157240565358624),(1211,20804689979),(1212,62569069307998211073687698),(1213,39879294322437406574149104038595362856),(1215,15235186860),(1216,3514711),(1218,981896331747737756),(1221,1135039063264878779),(1223,123157450194977),(1224,124807120519338),(1226,98967590469656),(1228,1843289),(1230,113261778665550),(1231,1035941169227751463),(1233,119859250954267),(1236,123157383315552),(1237,1417262),(1239,563012083009732650),(1241,9298240005716868702286),(1244,126455918198886),(1246,10552519497144875737120),(1248,10552573540341209940000),(1249,1117016417008943256),(1250,1630433370859986986),(1252,1974318),(1254,1008919572671488015),(1258,1040445325121503367),(1260,1135026965348057115),(1268,1053928084376207393),(1270,1035941171577012321),(1274,8117486226273532616848),(1276,76171477234211975232454808),(1278,981868291314892833),(1282,9150593984536695742522),(1284,157235464634385),(1290,98966516727841),(1292,9150666047630171045977),(1296,1139531116342124698),(1299,109412029908202684592807978),(1302,1843293),(1306,12765664862997775466522),(1309,93469629595694),(1311,129205704024239),(1312,107212048482320),(1313,12765664863547799822362),(1314,8634112156672665083962),(1315,199018785882147),(1316,157235464757274),(1318,1360145918250672175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a2056c0b10481 0xd4405640b183f6 0x40a086c02b0213 0x288434f41038196) (w 0xeec044411183ba 0x45613d86928113 0xb04153803d00b5 0xb3402f811a807b)) (q (w 0xdfc19d405b8486 0x3da08dc249035e 0x152095c003051a 0xe5417583370692) (w 0xef400180f70196 0x16e442c837480ab 0x34c17f803d0b8a 0xc07b8249021e))) (q (q (w 0x3dc1a8812a807b 0xb4c320412b8006 0xf141cb413d85b2 0x1b4c4d786e2828b) (w 0x1ca0aec12f0266 0xffa069c03901a6 0x3061c5870b0182 0xaca0b0c4f10056)) (q (w 0x6ac32c41659216 0x11c010416d8c2a 0x60e0d5865082fb 0xa4c03281878042) (w 0x6461c5818d805e 0x3ec0c8838b0e0d 0x66e0db86488323 0x6760c8825b03ed)))) (q (q (q (w 0x1c320d0c35d03ed 0x266401841a98716 0x644017805f0352 0xfb44bb8a048063) (w 0x6440e885450342 0xc62748031033a 0x3ea0c8c37306b1 0x10c43fd40318062)) (q (w 0x151c0b48a470596 0x9543aa419d83b6 0x25dc2c880908343 0x1a7413d867b06aa) (w 0x1c8c0e0877d03fe 0x4a40cb89a28123 0x2463bd876d0122 0x10e41080350085))) (q (q (w 0x41c094c7f90e35 0x28820d4c38b0e32 0xcdc46b82eb0206 0x6a41c581070e1a) (w 0xc07b81f51302 0x28b41b641038062 0x1c6438a87130e36 0x18c408187db0716)) (q (w 0xbc41d34103815e 0x41c1e841a987c6 0x7442a289770e16 0x6be018800301ee) (w 0x5643bb80f30ef9 0x9ec178839d1346 0xc841f183fd018a 0x7d44c08243044a))))) (q (q (q (q (w 0x1fba079c00301ee 0x40c0d780f30c5a 0x24d2079c0210062 0xffa081c10706ba) (w 0xc1288107861e 0x6dc1c58102836f 0x3cc01882ad0456 0x3dc06081ae81e7)) (q (w 0x13a407980310006 0x1c34093818281e7 0x3ce07980310716 0xffc3ed83490251) (w 0x13a4079838b0e32 0x7ac0d580048207 0x30407b4005834e 0x40c0b041298006))) (q (q (w 0x1e421140f381e6 0x9ec0f581488207 0x4543394149834e 0x1c143288123023e) (w 0x36c3918330822b 0x130c19241619346 0x3cc1c5856c835f 0x726002867681e7)) (q (w 0x3dc1ff83490721 0x7ac20341d38006 0x1c62091c1230ce6 0x30438281d3077e) (w 0x3dc079838b0183 0x1942079c0310006 0x75609381d3836a 0xc41c5870d01e6)))) (q (q (q (w 0xc07b838b0182 0xd43c140318062 0x16040878198806b 0x382060c169039a) (w 0xccc4ec80370ede 0x10a070c10f01b6 0x10e0e68581021e 0x1d5a018c03101f5)) (q (w 0x29240ae8749004a 0x7d42a480e1084a 0x6c40f5864c81e7 0x66611c81270ca2) (w 0x3840798a490e9d 0x15f2070c1f50a92 0x1e0a079c9a31492 0x8543d640198032))) (q (q (w 0x7a409681530f1a 0x75e0e885450382 0x12620eec3c70a41 0xf1c0ee866100b2) (w 0x54c42586a50f8a 0xf240f480cb019a 0x7442a281690382 0xc40eb81cd0b02)) (q (w 0x54c37540598032 0x1640e081e90c9e 0x16601881d10a8a 0xca40ebc80503d1) (w 0x15142a580590382 0x6401881d1039a 0x1e3401287ac80b3 0x110c0ae8a4d004b)))))) (q (q (q (q (q (w 0x840e685810032 0x7744e2839682bb 0x293435241f7878e 0x255c065815d03ee) (w 0xac00c81691272 0x1524010805902ee 0x151c0e6858103ea 0x1e9a0aec03103b6)) (q (w 0xb5401b8025804a 0x2934012403782d2 0xdc087832d0262 0xa2a012c1cd0b02) (w 0x16c40ce8375045a 0x10e452685c30b6a 0x4c40df8001085a 0x414196806d00d2))) (q (q (w 0x16040ae80c11492 0x7d40e685491302 0x641bc81770056 0x10ca000c02100b2) (w 0x29343f040379272 0x152401b81cd0b02 0x16400c803103ea 0x86a000c0010042)) (q (w 0x102409088cf08f2 0x17b42ce87810f4e 0x151c28481fd149a 0x4c40dd81bf0b02) (w 0x7340ed8025020a 0x4021832d06ee 0x64018802100b2 0xe7417081808003)))) (q (q (q (w 0x118420b827f072e 0x151c0578631135e 0x792012c47503b6 0x7442a2802503f6) (w 0x32c18b834f0212 0x941078098804b 0x32c02383170032 0x941078a18804b)) (q (w 0xe2c0bb802b062e 0x960658001008e 0xb6c0fc821108c1 0x18c42db83af076e) (w 0x1dbc0ed8547015e 0x1840b6404388ea 0xb9c02182ff005e 0x9419989d90d8a))) (q (q (w 0x11c00c80db01ae 0x9040fa85490002 0xc40d587f0804b 0x36c04780d28087) (w 0x56c0fb86ac80b3 0x7a421783e303f6 0x238c2a28155049e 0x32c0ed854703a2)) (q (w 0x4bc0fb868c80c3 0x42403080588183 0xe2c0bb802b125a 0x33406081f50a92) (w 0x1660ed85470196 0xe5c15881a70931 0x16437883c703ba 0x10e06581930086))))) (q (q (q (q (w 0x16619981ab0bf9 0x26e2021c0db0086 0x902030c1eb034e 0x11c00c80250086) (w 0x18428940258002 0x7b40d389948087 0x1401f406183de 0xc07b82fb00c2)) (q (w 0x69c20f403f824a 0x10c092803f0d0a 0xc40008025008e 0x51414b89ec8003) (w 0x963d380cb032a 0x1eac086818f13d9 0x6ba01fc031041e 0x2884021c51f05d6))) (q (q (w 0xfc0e08025078e 0x1f8440c87a70196 0x401887810062 0x17c44683ee804b) (w 0x36c02c8001005e 0xa5c0d586d4807f 0x1663c280cb028a 0x16404480430221)) (q (w 0x33406581950382 0x16602f89608087 0x5dc015892d011e 0x2d40fa85490086) (w 0x4018803f0d92 0x96120802501b6 0xfe149899f03d1 0x15140108001055a)))) (q (q (q (w 0xc40ca802503a2 0x36c0eb40438382 0xc40e885450042 0x9402182410382) (w 0x2260fd880e8087 0x17c446803f0e9a 0x7442a2802f0526 0xdc060c1cd0b02)) (q (w 0x7a2069c1f50a92 0x36c3f088050112 0x7342c081d10a8a 0x4cc06440898062) (w 0x34c04480368193 0x152401080010086 0x96018802503ea 0x10e01880c10111))) (q (q (w 0x1d42044c2db0391 0x1bac0448a19051a 0x226001812501ee 0x1f403c81510029) (w 0x56022888d1146 0x1e610780cb0112 0x30600182fb01ed 0x41402f888d0111)) (q (w 0x941c5820f00f2 0x1baa03cc0010062 0x2c416a40898062 0x54409d40b182a6) (w 0x11444688a300ee 0x2c43308089055a 0xe2c09380cb021e 0x7442a280210002))))))) (q (q (q (q (q (q (w 0x1de018802500f2 0x7442a2899f03cd 0x2260fa85491492 0x1dc082805f111a) (w 0xc400080790042 0xf4124857280ef 0x1d1a01ec00301ee 0x1164065803d002a)) (q (w 0x196a00ac6c906f2 0x17c4b082df0356 0x83c3c48015020a 0x560e888e30f02) (w 0x23ea01ec10f0161 0x1a44e680c90bea 0xf4082805f00da 0x840e2864f037e))) (q (q (w 0x1514471838b002a 0x1dc3c0878503a2 0x94018800108b2 0x8f400280208003) (w 0x43c06d87e10162 0x940e885450002 0x263c13140058062 0x56082805f0356)) (q (w 0x10dc0b384470285 0xcdc12182f303c6 0x83c3d58351038e 0x1e3436787a70ee6) (w 0x175c4c080af0c42 0x1a4036805f03ea 0x11bc00180f7020a 0x1400a80210112)))) (q (q (q (w 0xc40e885450716 0x196a002c0250002 0x79a00ac1ab0106 0x54010806d8c9e) (w 0x2d40e881050a8a 0x940188001000a 0x1eb2002c1ad0003 0x1e3440c821503ee)) (q (w 0x7a4096880502a6 0xf240e080cb01b6 0x151c0e8854502d2 0x19a200ac03103b6) (w 0x5dc0158109041e 0x152401789bd00c6 0x6d4010801503ea 0x560008019000a))) (q (q (w 0xfc0f482ad1009 0x36c0e885450042 0x5412081c1032a 0x1962012c031000a) (w 0x83c052403f836a 0x17c0158031111a 0xbc031803f005e 0x9401080db02ee)) (q (w 0x9040008015000a 0x842a2806c800b 0x14018804703a2 0xa4c02c802e802b) (w 0x2d400a81ad0042 0x1612080050002 0x151423781b50cc1 0x6b4010801583a2))))) (q (q (q (q (w 0x140008031024e 0x84106803c804b 0x943c08001035a 0x52002c031000a) (w 0x6b4010810500c6 0x60008031000a 0x70c03940058ada 0x64c35a8045013a)) (q (w 0xbc00d8a45003a 0x5615b87110e26 0x54385804900e5 0xbc00d8005056e) (w 0x1c4435a8a45003a 0x1c5401887130e1a 0x1c62002c1930002 0x5dc107802b05f6))) (q (q (w 0xc43868711000a 0x1612080010e2a 0x1400ac46f0041 0xc40e885450e22) (w 0x438681990002 0x15142378710800b 0x2724018800103a2 0x18c0e94005800a)) (q (w 0x760a9826e8037 0x1ca012c1ad0042 0xc438886b502aa 0x79c0c980010e1a) (w 0xe40e885450e2a 0x22343858049056e 0xbc02f8241000a 0x151438880150002)))) (q (q (q (w 0x15b4018800103a2 0x438681990002 0x8201fc1ad000b 0x4017803f0036) (w 0x1c3400281d5000a 0x235426e40018002 0xcc4020827b0e32 0xbc02f888d112a)) (q (w 0x152438887050002 0x61a002c03103ea 0x1438382931412 0x1638a81f50a92) (w 0x11ac45087e312d5 0xcf40c4401b852e 0xa5c076801b00ea 0x6e01881950002))) (q (q (w 0x10201fc1490315 0x406d89a30e46 0x11e002801b0482 0x41f682bf0121) (w 0x1640b0824080b3 0x1400080470056 0xf54446401b8036 0xfe000803f008f)) (q (w 0x259c33d803b09b9 0x90415f83330fc2 0x11c01f802b0077 0x140188177041e) (w 0x10c120401b8036 0x6e00d8021000a 0x270434c868d011d 0x3340bb802b1216)))))) (q (q (q (q (q (w 0xc40fa82410a92 0xfe1c5800106f2 0xaa021c38b0009 0x1c8c3628041011e) (w 0xafc4d187e11222 0x11e00080310482 0x1400d803f0086 0x6e4858000800b)) (q (w 0x1d343aa81a10785 0xee408340438ea2 0xa4c4e440598116 0x407680590e0e) (w 0x3b402c803f000a 0x23c219403f8002 0x6b401181d880b3 0x401887e107fa))) (q (q (w 0x8e002803f0482 0x1c1a036ca090305 0x1ce1c58023031a 0x1d6004800f0175) (w 0x11c01880250e21 0x1cc011803f000a 0x8e1158074800b 0x1400081b70251)) (q (w 0x9441fb8188804b 0xc400280030002 0x1c2c2918706807f 0x260401f838b0e22) (w 0x3dc018802503ea 0xc3a012c0050006 0x5201fc3ff0466 0x4540e681030b22)))) (q (q (q (w 0xc400280010e22 0x196413d8880802b 0x30c4fa404793fa 0xc13d83ff1256) (w 0x1cc0f5864a80e7 0x36c082805f04c6 0x69c081820f008e 0x1dca023c003007e)) (q (w 0xce423f805b007a 0x227c1a4839d04fe 0xc07b83ff07fa 0x175c2c880470042) (w 0x7d40e685491302 0x9400a8003007e 0x560188001000a 0xff404383bd0c95))) (q (q (w 0xd2419b82eb1062 0x3dc00081ab07fe 0x1400181f51302 0x292402a8818807f) (w 0xefc0218349051a 0x3dc00083e707fe 0x18840fa89810a92 0x11e0188003015e)) (q (w 0x14023803f0041 0x242c325403f802a 0x401f83e7036a 0x48c328403f800a) (w 0x7ac1a2849c80ab 0x197414040738b96 0xbbc23f806505da 0x9941ce81050796))))) (q (q (q (q (w 0xff406d806707f2 0x3dc4fe80431386 0x175c4c085490006 0x238c057862103ea) (w 0x65c039407583a2 0x17c0f5826280e7 0x1d403989a3020a 0x69c10781ab00aa)) (q (w 0xfc01280050002 0x27a012c0150062 0xffc0218349051a 0x18840fa854904f6) (w 0x268c0444055815e 0x1ce0188015007e 0x1cc02ac33100a9 0x5401f80f70002))) (q (q (w 0x1ce01880050006 0x9603980250041 0xf43854073835a 0x16443f089110236) (w 0x7d40e681051302 0x6d403980210d76 0xc400a803f004a 0x8c002800301ee)) (q (w 0x5608f86a4800b 0xbc02f870911c1 0x140e68591008a 0x8c03687068047) (w 0xd02011c1f50a92 0x96000802f00be 0x25c376868d00b1 0xde412089570716)))) (q (q (q (w 0x8c01881f50a92 0x53a011c0250036 0xff41dc83bd0356 0x108a011c0010046) (w 0x401ec02f00be 0x16c2378818807f 0xffc1a481c71216 0x152401f800301ee)) (q (w 0x40e6859103ea 0xfe01180210062 0x8c01081650001 0xfc0238059807e) (w 0xff2011c0230042 0x6d4325403f889a 0xf9c00d8059008f 0x1c6200dc0010046))) (q (q (w 0x8e388871509ba 0xcc413d8041048d 0x1400d800100b3 0x21c08e867a80db) (w 0x9fc15783850612 0xe740e38243058e 0x17c1ff83fd0692 0x3dc00d89a3020a)) (q (w 0x400181f50bae 0x8a012c06d004a 0xffc01583490076 0x6c020827b0662) (w 0x1082011c0310002 0xc4012801b00aa 0x4011800301ee 0x22fc16f899c8077)))))))) (q (q (q (q (q (q (q (w 0x2f40d3819b03d6 0x1aec05887e08083 0x7342c88021009a 0x104198807480ab) (w 0x8c01d86b100aa 0x94018801b0002 0xee00d818b0047 0x6ac01080e11231)) (q (w 0x10600289a3020a 0x10406280f30841 0x8c0fa8549004a 0x106000803b0036) (w 0x1340f581a71079 0xec08280410c96 0x6c01280231346 0xbc17b89528047))) (q (q (w 0x46c4884025865e 0xc07b810f0fc2 0x10635d89c88077 0x944fe803b020a) (w 0x6d402c81f51302 0x4002803104f6 0x227a012c0230036 0xff407281d90586)) (q (w 0x10201dc2e307fe 0xc401d8105036a 0x268c0118001000a 0xe4a002c01b004a) (w 0x3343918697077a 0x89c11480cb01b6 0x41402f860e8037 0x400287050036)))) (q (q (q (w 0x19416480208047 0x8c38e40259492 0x152400d8105004a 0x4002870503ea) (w 0xbac3e982ca8003 0x160e88617096a 0xff200dc32311d1 0x5d401040238322)) (q (w 0xee03e80208063 0x82020c19300fd 0x67c010404d82e6 0x16609a802080ab) (w 0x82036c0c70041 0xb94010407382f6 0x1de148802080eb 0x8203cc193118d))) (q (q (w 0x25e4010407d93aa 0x20e042802080ff 0x8203dc07b0041 0xfac01040858906) (w 0x22651f8020810f 0x82016c02d0041 0x184010408b91ee 0x86081802080c3)) (q (w 0x1d52047c00301ed 0x2463a387510182 0xefc1a487f90f65 0x25e3da873107fe) (w 0xa5c4ad83c50531 0x27e20e87a6813b 0x2a2052c47d0dad 0x2054c1f51302))))) (q (q (q (q (w 0xe3411040b183e6 0x410582070136 0xc40ca808508e2 0x5dc025409b8002) (w 0xdc44bf40b58002 0x404280311356 0x3fa04dc09b016a 0x134205dc0010066)) (q (w 0xcfc103850d0616 0x26c05dc0010176 0xe7413f80a2817b 0x1eb423a829f08c2) (w 0x14c00284050f56 0x180c073890d0372 0x40e886170406 0x243c01d8116800b))) (q (q (w 0x20e413f8243059e 0x80c3fa84050596 0x136000804d02c6 0x1343d684750639) (w 0x1eac0af87c0809b 0x28c026810c8147 0x5344bd404d82c6 0x11140de847b08fa)) (q (w 0x14c1c782730d66 0x1e9c3dc87bb013e 0x5f40028159009a 0x2bc31085df0032) (w 0x74430b82030fea 0xc0c4404d82c6 0x2292026c04d0187 0x80c301840505b6)))) (q (q (q (w 0xaec08c40c593da 0x3143a8809f0596 0x1ee2062c1cd1016 0x48406240a38146) (w 0x640be800502b2 0xe3a002c04d02c6 0x112a026c78111ea 0xeac0a58a3b000e)) (q (w 0x1b8419a8158800f 0x1c3d68475098a 0x14a062c001005a 0x18c430580c51172) (w 0x185c10187f5015e 0x2062c00103a2 0x11041a540c7866a 0x3264f680af0c16))) (q (q (w 0x6f437083570149 0xb4416b86b3088a 0x1eec04f805304e6 0x177c06487510f4e) (w 0x80c3fa80af0c62 0x4843e181d10c2e 0x5f406280c702b2 0x26c05e80050032)) (q (w 0x9fc3f4892c800b 0x84a029c02b0402 0x202c02987ad08ea 0x12c04d8019039a) (w 0x14e000800509d6 0x802030c12500c1 0x10643d385af0512 0x5f4030801900a6)))))) (q (q (q (q (q (w 0x400280450136 0x4409893880a7 0xac0298163013f 0x1840e6880b09d6) (w 0x16002809b02fa 0x16fa029c10b0001 0x2002c0050842 0x1343c140a58416)) (q (w 0x2de05b8000809b 0x205ec1710001 0x3bc00040318062 0x3260758000818b) (w 0x2066c0e90001 0x81400040d381ce 0x36e071800081af 0x206fc0df0001))) (q (q (w 0x82400040e1840e 0xce019800081c7 0x2072c8c50001 0x143400040e782f2) (w 0x3ae3ef800081d3 0x2076c9850001 0x264400040ef9316 0x1d603a800081e7)) (q (w 0x207bc29d0001 0xc1400040ff8686 0x41e15180008207 0x203bc0770001) (w 0x2cc000408d811a 0x42610c80008167 0x2085c4630001 0xdc4000410d86be)))) (q (q (q (w 0x1ee03d8000821f 0x2042c0850001 0x24340004087810e 0x12e02580008223) (w 0x2044c0890001 0x22c000402d805a 0x4560a380008117 0x5aa028c0510001)) (q (w 0x5bc00040b18162 0x1d606980748003 0x45e019810d0689 0xda08cc9390055) (w 0x202c08b80378196 0x237208dc005039a 0xee062807f0076 0x202c0bb809f0055))) (q (q (w 0x27e08d8005039a 0x23aa08dc0030095 0x27c00280750842 0x164e4809b02fa) (w 0xa6a03ac08d0175 0xc9a046c01b02be 0x28c07181b90842 0x2140b1804d0032)) (q (w 0xd12026c075032a 0x2343e8407583d6 0x58c05182a500ea 0x65404280330032) (w 0x1eb423a84ae811b 0x292003c0070ee6 0x1360528117009a 0x26e0b180310395))))) (q (q (q (q (w 0x23604680310175 0x1340e6880b006d 0x16c0e34037811a 0x23c0e6880b06a2) (w 0x16c210827480b7 0xde02680370196 0xea02dc4130099 0x100a01dc0e101d2)) (q (w 0x182c3fa8421000e 0x21400c80af0406 0xb400181950096 0x1ec01b805b0076) (w 0x289c3a84007800a 0x1d3200cc7a70eee 0x22c406087730c0e 0x7d42eb81c7020a))) (q (q (w 0x1d4201bc08f06a2 0x1f0c01b87a70256 0x16c001804b0196 0x1e0268005000e) (w 0x17c04388f51159 0x46c05781050c16 0x1e1402680cb00b6 0x1e00387810f12)) (q (w 0xbc436280bf0eed 0xb3400b824307c6 0x17c01c834f110e 0x734405892d012a) (w 0x5e0e8861706f6 0xde0e6880b0231 0xda01cc053000d 0x1ec275802b002e)))) (q (q (q (w 0x1c0028195010a 0x5e003820f0072 0x1eba01dc9b30731 0x6601d82db0032) (w 0xe0419d82bb014d 0xbc449680d501b2 0x4bc275802b1272 0x166c1d184e30032)) (q (w 0x26042eb86030ad6 0x7340fa82031016 0x5c1078195010a 0x18400380050072) (w 0x6540424005800e 0x5f4003820f00a6 0x2c2002c9c9000a 0x1e1428405034a))) (q (q (w 0xaa00bc3e901c5 0x7ac03940198642 0xee496802a8073 0x5a026c1f50a92) (w 0x26ac07940538826 0x46c4e480850062 0x30c029405b80a6 0x1ee4cc80a880c3)) (q (w 0x192a043c0610211 0x22c01cc4210072 0xfa046c0cd01a6 0x34c02980050842) (w 0x96402e403f810e 0x7840ef864b1256 0x35c210836703d6 0x38204ac0030066))))))) (q (q (q (q (q (q (w 0x3fa036c0df00da 0x254087806d1356 0x17ac0298005007e 0xfe043806100b6) (w 0xfc01981ed0689 0x12029c413014a 0x10a40e3405b87fe 0xefc1a480570152)) (q (w 0x23c002803f00b6 0x1601f820f00a6 0xc0451a82850571 0xac0d48338807f) (w 0xdb2029c1f51302 0x1440024057873a 0x14278803680b7 0x192a01bc0170196))) (q (q (w 0xc40be802100ea 0x16c0ac81210066 0x14041808b01be 0x8d403a867a80c3) (w 0x1b60478033024a 0x1d413c80ab0031 0xcc036809b00aa 0x414018800301e2)) (q (w 0x7d44c08051011a 0x32c002803700c2 0x1407d89c9002e 0x32409d80b28033) (w 0x41a018c297019a 0xce06f80db0282 0x3b403f8477059d 0x1dc07080e90216)))) (q (q (q (w 0x1403e80310066 0x15604080588063 0x334064813901c1 0x1bd202cc00500fa) (w 0x27a4332866b075a 0x47c010865904c2 0xcc0ac812102fa 0x16c016803100b2)) (q (w 0xdc00c800500fa 0x3cc0424021802e 0x6400280511356 0xcc0758072805b) (w 0x32421080548063 0x108432c4033819a 0x32c3a1811f007e 0x7d42eb808f0006))) (q (q (w 0xfc01c8032807f 0x14400c803102b2 0x5c01680370042 0x38200cc9c9000a) (w 0x6407d40218172 0x1600284e9000a 0x4200cc0f501c5 0x640058079017a)) (q (w 0x12005c0a5000a 0x3940054011803a 0x6620682028017 0x2672016c4130015) (w 0x32c00b40318362 0xde1f386768067 0x23ba018c1ed0061 0x1a2a01cc77d0132))))) (q (q (q (q (w 0xfe3be87c10202 0x14608883f5018d 0x1e243a380f91491 0x15631781590242) (w 0x1524274811b00a2 0xb4057863103ea 0xf9c3454059800a 0x1861f3868880b7)) (q (w 0x18407c8a49006d 0x1440ac811d00b6 0x152431880590fb6 0x1401681f5015e) (w 0xb4c122403789d2 0x1d1400f875480b3 0x185c1bd80331492 0xdc0fa81d10a92))) (q (q (w 0x109c016808f0006 0x24fa00fc4e9000a 0x25744d4403385fa 0x7b40f784850362) (w 0x16e0da893e806f 0x14402d83e7008d 0x263c0274047805a 0x3fa02dc1b5009f)) (q (w 0x6cc325806183d6 0x394065827c80db 0x1741ce83ff0692 0x18ec0f889fd03be) (w 0x16c0da806d04f6 0x23c02381b309d2 0x15200fc01f005a 0x152431880710062)))) (q (q (q (w 0x24fc0fa80af020a 0x10a023c0030096 0x414310807107ce 0x34c02383bf015e) (w 0x2c0658005011e 0x24a021c02d003e 0xc40d081eb0362 0x2a408286bb00e2)) (q (w 0x14016808f0086 0xc600f800b0196 0xf9c2be80710209 0x1ec065800501a6) (w 0x7c005803100b6 0xdb200fc02d011e 0x223401a815701fa 0x18c407c810500be))) (q (q (w 0x18bc09080af0f12 0xc025841502b2 0x14400f84e9005a 0xcac02b86888063) (w 0x564318811d07fa 0x8c0578097082a 0x6dc11d83ff00a2 0x12c00f84e90062)) (q (w 0x1e02018c02d0006 0x48432787890756 0x12c01a803702b2 0xd60e888e30006) (w 0x8c08e846f0d01 0xd41df83ff02b2 0x34c20a81cd0b22 0xc40ca800b013a)))))) (q (q (q (q (q (w 0xb400180050096 0x68c1c34023803e 0xc60fa85d7020a 0xf841d283e502b1) (w 0x17c12f4035811e 0x32c06f8105027e 0xc02580e7002e 0x11e06d80788087)) (q (w 0x7c02180170206 0xc02584e9006a 0xd6002802d0046 0x19640f581b11289) (w 0x90c01840438cf6 0x10c17880cf07c6 0xc6047811d023e 0xd2401f87f90051))) (q (q (w 0xc40ac83ff04f6 0xc0fa898109d2 0xd400f811b0046 0x1dea014c02d011e) (w 0x1dcc3bb876d0182 0x1f2c32781848063 0xc541d4821f0f02 0x28d411a8a1904d2)) (q (w 0xe401883d11486 0x175c4c0803700a6 0x74430b837b03ea 0x41403480030096) (w 0x20140f34031811e 0xf4444d8a42806b 0x2c0658031006a 0x7d40e685d70b22)))) (q (q (q (w 0x23c00280230052 0x8e00f82b7005a 0x9c0f5800d0081 0xff4002814f0c96) (w 0x9f4065800a801b 0x113c006827b13fa 0x6d41fe8349073a 0x6cc02d842307fe)) (q (w 0xb4047801f0046 0x5da006c20f0017 0x2c07d401f8016 0x9e00580b48047) (w 0x734149853b0e99 0x1dca014c023000a 0x1eb400d87810c3e 0x14ec05687808037))) (q (q (w 0x2c0bb802b11d2 0x8c0068005039a 0xb429d801a805b 0x340138005039a) (w 0x6e014803d0046 0x144a013c3e901c1 0x6c0028023003a 0x6c0288a14803b)) (q (w 0xc64a08680805b 0x2c0878163039d 0xb401ac00502a6 0x3ec00d80510062) (w 0x12c4fc402d8016 0x74006801b0006 0xb3c4cf4031805a 0x17c038824308d2))))) (q (q (q (q (w 0x640e3891501a2 0x1eac1aa83ff063e 0x43c01a81630d02 0x7c406f81e1016e) (w 0x3ec01680310212 0x23c001800b000a 0x66006801d0036 0xc40848047004d)) (q (w 0x6600c800b000a 0x7ac019401b8782 0x5e00b80d30032 0x7600c81b100c1) (w 0xa32013c0910e99 0x5fa016c7a71432 0xb416d87810f96 0x9c0478003000a))) (q (q (w 0xe011800d0052 0x7c01d400d836a 0x3435d81f50a92 0x13c0014027800a) (w 0x3da001c00d004e 0x6a006c00b12e2 0x114006801b8362 0x7d42a4802b0006)) (q (w 0xe00e8017003e 0x408680b901c5 0x4da000c00b01b6 0x31407180e101be) (w 0xc000801b0016 0x8c00887f08003 0x1401183db0002 0xdbc01040018002)))) (q (q (q (w 0x400c81b303d6 0x41f380188003 0x3600a86608007 0x400c827b0039) (w 0x3ec44b40038006 0x734026806307e6 0x64001888f000a 0x32005c00b0002)) (q (w 0x2c011827b08de 0x1400181cd0b22 0x24000c0190002 0x1611880008007) (w 0x2004c2290001 0x3c000400b844a 0x3e0098000801b 0x2008c2270001))) (q (q (w 0x1ca400040138d72 0xc0078112802b 0x3bc0004017801a 0x4142a480248033) (w 0x1c741cd80cb03ea 0x6e00480110002 0xc006800f0fe5 0x160028382803b)) (q (w 0xa141be8059096d 0x143a080190e62 0x16f406780d501b2 0x13c439081f5020a) (w 0x5400987230b5e 0xc007800d0002 0x6c38e80a1003a 0xc541e640058002))))))))) (q (q (q (w 0x92c12280dd042e 0xb0406c82d905a6 0x19c2de8285020a 0x7d42eb89810a92) (w 0x290200cc0150026 0x64032801f8842 0x22427887310e42 0x1c7400d8723000a)) (q (w 0x3400180010b5e 0x2841434005801e 0x6e00080050e5e 0x32c34b830d003d) (w 0xc000839b022a 0xba004c0110012 0x5da00cc019011e 0x23c3908049000e))) (q (q (w 0x76c2a381f50b7a 0x1e00080890e62 0x1c124813d07c5 0x1cc400c806b00de) (w 0x5400487230112 0x6c00e80010026 0x1439785af0e3a 0xc006800f0002)) (q (w 0x292406580a48007 0x5c38e81f50a92 0xb1400189c90002 0xb0022) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h11 h15 h27 h31 h40 h55 h59 h61 h79 h80 h94 h95 h96 h123 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1471 u31 31) u61 61),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3805⟩,⟨(R Z348 u79 79),Z1854,Z2767,Z3934⟩,⟨Z695,Z2102,(R u123 (R u92 Z3101 92) 123),Z4032⟩,⟨Z1076,(R Z2297 u61 61),Z3543,Z4135⟩⟩,⟨⟨(R u1 Z104 1),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨Z455,Z1901,(R u40 Z2871 40),Z3953⟩,⟨(R u15 Z781 15),(R u98 Z2148 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4082⟩,⟨(R u88 Z1158 88),Z2331,Z3620,Z4151⟩⟩,⟨⟨(R u65 Z221 65),(R u98 (R Z1745 u66 66) 98),Z2652,Z3883⟩,⟨(R (R Z590 u11 11) u28 28),(R Z1984 u55 55),(R Z2963 u125 125),Z3995⟩,⟨(R u82 Z903 82),(R u123 Z2210 123),Z3328,Z4102⟩,⟨(R u27 Z1248 27),Z2362,Z3699,Z4167⟩⟩,⟨⟨(R u15 Z305 15),Z1794,(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨Z651,(R u40 Z2025 40),Z3010,Z4014⟩,⟨(R u18 Z986 18),Z2253,Z3460,Z4118⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u63 Z2394 63),Z3759,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2512,Z3823⟩,⟨(R u1 Z411 1),Z1872,Z2781,Z3938⟩,⟨(R (R Z720 u80 80) u94 94),Z2112,Z3177,Z4054⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2307,Z3574,Z4139⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2615 u55 55) u59 59),Z3863⟩,⟨Z486,(R u34 Z1910 34),Z2912,Z3957⟩,⟨Z788,(R u98 Z2157 98),(R u63 Z3266 63),Z4089⟩,⟨(R u88 Z1212 88),Z2337,Z3637,Z4155⟩⟩,⟨⟨(R u65 Z233 65),Z1763,Z2665,Z3895⟩,⟨(R Z613 u80 80),(R (R Z2007 u104 104) u119 119),Z2969,Z3999⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2223,Z3337,Z4106⟩,⟨Z1268,Z2367,Z3718,Z1268⟩⟩,⟨⟨(R u15 Z314 15),(R u34 Z1801 34),Z2745,Z3916⟩,⟨Z663,(R u40 Z2031 40),(R u127 (R u123 Z3049 123) 127),Z4020⟩,⟨Z1038,Z2257,Z3465,Z4122⟩,⟨(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3764,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1507,Z2538,Z3830⟩,⟨(R u1 Z426 1),Z1880,Z2788,Z3943⟩,⟨(R u15 Z739 15),(R u34 Z2119 34),(R Z3198 u61 61),Z4059⟩,⟨(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),Z3579,Z4143⟩⟩,⟨⟨Z174,(R u98 Z1730 98),(R u123 Z2622 123),Z3873⟩,⟨Z542,(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),Z2170,(R u63 Z3272 63),Z4094⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2343,Z3644,Z4159⟩⟩,⟨⟨Z249,Z1768,Z2679,Z3902⟩,⟨Z628,(R u40 Z2013 40),Z2989,Z4006⟩,⟨(R u27 Z934 27),Z2229,Z3412,Z4110⟩,⟨(R Z1285 u91 91),Z2371,Z3733,(R Z1285 u91 91)⟩⟩,⟨⟨(R u15 Z320 15),(R u34 Z1815 34),(R (R Z2752 u119 119) u125 125),Z3922⟩,⟨(R Z667 u79 79),Z2076,(R u127 (R u123 Z3061 123) 127),Z4024⟩,⟨Z1058,Z2266,Z3495,Z4126⟩,⟨(R u92 (R (R Z1444 u84 84) u91 91) 92),Z2448,Z3784,(R u92 (R (R Z1444 u84 84) u91 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1519,(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨(R u65 Z447 65),Z1893,Z2802,Z3949⟩,⟨(R (R u15 (R Z749 u11 11) 15) u31 31),(R u34 Z2134 34),Z3220,Z4063⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R Z2327 u125 125),Z3595,Z4147⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1737 98),Z2636,Z3879⟩,⟨(R (R Z563 u79 79) u91 91),(R u40 Z1959 40),(R u123 Z2941 123),Z3990⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2195 u11 11) u59 59),Z3321,Z4098⟩,⟨Z1235,Z2357,Z3683,Z4163⟩⟩,⟨⟨Z287,Z1782,Z2700,Z3908⟩,⟨(R u15 Z633 15),(R u40 Z2017 40),Z2997,Z4010⟩,⟨Z962,Z2240,Z3437,Z4114⟩,⟨(R u18 Z1306 18),Z2380,Z3741,(R u18 Z1306 18)⟩⟩,⟨⟨Z336,(R u98 Z1839 98),Z2757,Z3929⟩,⟨Z674,Z2089,(R Z3092 u59 59),Z4028⟩,⟨Z1069,Z2276,Z3538,Z4130⟩,⟨Z1455,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3794,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1473 u31 31) u61 61),Z2488,Z3806⟩,⟨(R u40 Z362 40),Z1860,Z2768,Z3935⟩,⟨Z706,Z2103,(R u123 Z3105 123),Z4033⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3553,Z4136⟩⟩,⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3859⟩,⟨Z460,Z1903,(R (R Z2881 u24 24) u55 55),Z3954⟩,⟨(R u15 Z782 15),(R u98 Z2151 98),(R u63 Z3235 63),Z4084⟩,⟨(R u88 Z1161 88),Z2332,Z3632,Z4152⟩⟩,⟨⟨(R u65 Z225 65),Z1746,Z2655,Z3884⟩,⟨(R u92 Z594 92),Z1997,Z2965,Z3996⟩,⟨(R u82 Z910 82),(R u123 Z2212 123),Z3331,Z4103⟩,⟨(R u27 Z1251 27),Z2363,Z3703,(R u27 Z1251 27)⟩⟩,⟨⟨(R u15 Z308 15),Z1796,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨Z652,(R u40 Z2026 40),Z3013,Z4015⟩,⟨Z1023,Z2254,Z3462,Z4119⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u63 Z2396 63),Z3760,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2513,Z3826⟩,⟨(R u1 Z414 1),Z1874,Z2782,Z3939⟩,⟨(R (R Z721 u80 80) u94 94),Z2114,Z3190,Z4055⟩,⟨(R u82 Z1109 82),Z2309,Z3575,Z4140⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨Z492,(R u40 (R u34 Z1916 34) 40),Z2922,Z3958⟩,⟨Z795,(R u98 Z2160 98),(R u63 Z3267 63),Z4090⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2338,Z3639,Z4156⟩⟩,⟨⟨(R u65 Z237 65),Z1764,Z2670,Z3896⟩,⟨Z618,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2972,Z4000⟩,⟨Z917,Z2224,Z3339,Z4107⟩,⟨Z1280,Z2368,Z3719,Z1280⟩⟩,⟨⟨(R u15 Z315 15),(R u40 (R u34 Z1811 34) 40),(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨Z664,Z2064,(R u127 (R u123 Z3050 123) 127),Z4021⟩,⟨Z1044,Z2258,Z3467,Z4123⟩,⟨(R u96 (R u92 Z1432 92) 96),(R u63 (R u15 Z2402 15) 63),Z3765,(R u96 (R u92 Z1432 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1508,Z2539,Z3833⟩,⟨(R u65 Z440 65),Z1881,Z2793,Z3945⟩,⟨(R (R u15 (R Z745 u11 11) 15) u31 31),(R u34 Z2122 34),(R Z3199 u61 61),Z4060⟩,⟨Z1129,(R Z2324 u111 111),Z3589,Z4144⟩⟩,⟨⟨Z176,(R u98 Z1731 98),(R u123 Z2628 123),Z3874⟩,⟨Z547,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),Z2172,Z3317,Z4095⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2345,Z3661,Z4160⟩⟩,⟨⟨Z261,Z1769,Z2690,Z3905⟩,⟨(R u15 Z630 15),(R u40 Z2014 40),Z2990,Z4007⟩,⟨(R u27 Z935 27),Z2230,Z3417,Z4111⟩,⟨Z1288,Z2374,Z3735,Z1288⟩⟩,⟨⟨Z323,(R u98 Z1827 98),Z2753,Z3924⟩,⟨(R Z668 u79 79),Z2077,(R u123 (R Z3068 u91 91) 123),Z4025⟩,⟨Z1063,Z2267,Z3496,Z4127⟩,⟨Z1447,(R u40 Z2450 40),Z3787,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1526 u32 32),(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨(R u65 Z449 65),Z1894,Z2804,Z3950⟩,⟨(R (R u15 (R Z750 u11 11) 15) u31 31),(R u34 Z2135 34),(R (R Z3224 u125 125) u128 128),Z4064⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3596,Z4148⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1739 98),(R u123 Z2640 123),Z3880⟩,⟨(R (R Z564 u79 79) u91 91),(R u40 Z1962 40),(R u123 Z2942 123),Z3992⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2196 u11 11) u59 59),Z3323,Z4099⟩,⟨(R u27 Z1236 27),Z2358,Z3684,Z4164⟩⟩,⟨⟨Z293,Z1789,Z2707,Z3909⟩,⟨(R u15 Z634 15),(R u40 Z2019 40),Z2998,Z4011⟩,⟨(R (R Z964 u84 84) u91 91),Z2242,Z3439,Z4115⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u63 Z2385 63),Z3745,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨Z342,(R u98 Z1840 98),Z2761,Z3930⟩,⟨Z675,Z2091,(R (R Z3093 u28 28) u59 59),Z4029⟩,⟨Z1070,Z2281,Z3539,Z4131⟩,⟨Z1464,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3799,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1490,Z2499,Z3816⟩,⟨(R u88 Z382 88),Z1866,Z2776,Z3936⟩,⟨Z715,Z2109,(R u123 (R u92 Z3107 92) 123),Z4052⟩,⟨(R u18 Z1083 18),(R Z2300 u61 61),Z3560,Z4137⟩⟩,⟨⟨(R u65 Z126 65),(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨Z471,Z1905,(R u88 Z2898 88),Z3955⟩,⟨(R u15 Z784 15),(R u98 Z2152 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4086⟩,⟨(R (R Z1181 u95 95) u119 119),Z2333,Z3633,Z4153⟩⟩,⟨⟨(R u65 Z231 65),Z1751,Z2656,Z3885⟩,⟨Z595,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2966,Z3997⟩,⟨(R u82 Z912 82),(R u123 Z2216 123),Z3333,Z4104⟩,⟨Z1260,Z2364,Z3706,Z1260⟩⟩,⟨⟨(R u15 Z309 15),Z1799,Z2732,Z3914⟩,⟨Z653,(R u40 Z2027 40),Z3015,Z4016⟩,⟨Z1025,Z2255,Z3463,Z4120⟩,⟨(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3762,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1499 u95 95) u125 125),Z2525,Z3827⟩,⟨(R u1 Z423 1),Z1875,Z2783,Z3941⟩,⟨(R (R Z723 u80 80) u94 94),Z2115,Z3194,Z4056⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2311,Z3577,Z4141⟩⟩,⟨⟨Z158,(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨Z498,(R u40 (R u34 Z1917 34) 40),Z2932,Z3959⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2163 98),(R u63 Z3269 63),Z4091⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2339,Z3641,Z4157⟩⟩,⟨⟨(R u65 Z238 65),Z1765,Z2673,Z3899⟩,⟨(R u15 Z621 15),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2977,Z4002⟩,⟨(R u27 Z922 27),Z2226,Z3341,Z4108⟩,⟨(R Z1282 u91 91),Z2369,Z3722,(R Z1282 u91 91)⟩⟩,⟨⟨(R u15 Z317 15),(R u40 (R u34 Z1812 34) 40),(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨(R Z665 u79 79),Z2065,(R u127 (R u123 Z3055 123) 127),Z4022⟩,⟨Z1051,Z2261,Z3488,Z4124⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2435,Z3773,(R u96 (R u92 Z1433 92) 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1509,Z2541,Z3835⟩,⟨(R u65 Z441 65),Z1886,Z2794,Z3947⟩,⟨(R (R u15 (R Z747 u11 11) 15) u31 31),(R u34 Z2128 34),(R Z3200 u61 61),Z4061⟩,⟨Z1141,(R (R Z2325 u111 111) u125 125),Z3591,Z4145⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1735 98),(R u123 Z2634 123),Z3875⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2191 u59 59),Z3318,Z4096⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2354,Z3665,Z4161⟩⟩,⟨⟨Z275,Z1777,(R Z2697 u84 84),Z3906⟩,⟨(R u15 Z631 15),(R u40 Z2015 40),Z2991,Z4008⟩,⟨(R u27 Z937 27),Z2233,Z3432,Z4112⟩,⟨(R u18 Z1293 18),Z2375,Z3737,(R u18 Z1293 18)⟩⟩,⟨⟨Z330,(R u98 Z1828 98),Z2755,Z3927⟩,⟨(R Z670 u79 79),Z2080,Z3071,Z4026⟩,⟨Z1064,Z2268,Z3500,Z4128⟩,⟨Z1452,(R u40 Z2453 40),Z3789,Z1452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨(R u65 Z450 65),Z1898,Z2805,Z3951⟩,⟨(R u15 Z778 15),(R u34 Z2137 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4080⟩,⟨(R (R Z1155 u31 31) u55 55),Z2329,Z3603,Z4149⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1740 98),(R Z2643 u119 119),Z3881⟩,⟨Z565,(R u40 Z1965 40),(R u123 Z2952 123),Z3993⟩,⟨(R u18 (R Z900 u2 2) 18),(R u123 Z2199 123),Z3325,Z4100⟩,⟨(R u27 Z1239 27),Z2359,Z3686,Z4165⟩⟩,⟨⟨(R Z296 u66 66),Z1790,(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨Z643,(R u40 Z2020 40),Z3003,Z4012⟩,⟨(R (R Z967 u84 84) u91 91),Z2243,Z3445,Z4116⟩,⟨(R u82 Z1323 82),(R u63 Z2388 63),Z3756,(R u82 Z1323 82)⟩⟩,⟨⟨Z345,(R u98 Z1841 98),Z2762,Z3931⟩,⟨Z687,Z2094,(R (R Z3094 u28 28) u59 59),Z4030⟩,⟨Z1072,Z2285,Z3540,Z4132⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3801,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2511,Z3817⟩,⟨(R (R Z401 u80 80) u104 104),Z1867,Z2779,Z3937⟩,⟨(R (R Z718 u80 80) u94 94),Z2111,Z3111,Z4053⟩,⟨(R u18 Z1094 18),(R Z2302 u61 61),Z3572,Z4138⟩⟩,⟨⟨(R u65 Z127 65),(R u98 (R u65 Z1692 65) 98),Z2594,Z3861⟩,⟨(R Z484 u2 2),(R u40 (R u34 Z1906 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3956⟩,⟨(R u15 Z786 15),(R u98 Z2154 98),(R u63 Z3265 63),Z4088⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2335,Z3635,Z4154⟩⟩,⟨⟨(R u65 Z232 65),Z1754,Z2664,Z3886⟩,⟨Z600,(R (R Z2006 u104 104) u111 111),Z2968,Z3998⟩,⟨(R u82 Z914 82),(R Z2218 u111 111),Z3335,Z4105⟩,⟨Z1267,Z2365,Z3716,Z1267⟩⟩,⟨⟨Z310,(R u40 (R u34 Z1800 34) 40),Z2733,Z3915⟩,⟨Z654,(R u40 Z2028 40),(R u127 (R u123 Z3045 123) 127),Z4018⟩,⟨Z1037,Z2256,Z3464,Z4121⟩,⟨(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),(R u63 Z2399 63),Z3763,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1506,Z2537,Z3829⟩,⟨(R u1 Z424 1),Z1877,Z2787,Z3942⟩,⟨(R u15 Z726 15),Z2117,Z3196,Z4058⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2320,Z3578,Z4142⟩⟩,⟨⟨Z159,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R Z509 u66 66),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R u18 (R u1 Z836 1) 18),Z2166,(R u63 Z3270 63),Z4092⟩,⟨(R u88 Z1218 88),Z2341,Z3642,Z4158⟩⟩,⟨⟨(R u65 Z239 65),Z1766,Z2678,Z3900⟩,⟨(R u15 Z622 15),(R (R Z2010 u111 111) u119 119),Z2978,Z4005⟩,⟨(R u27 Z926 27),Z2228,Z3385,Z4109⟩,⟨(R Z1283 u91 91),Z2370,Z3724,(R Z1283 u91 91)⟩⟩,⟨⟨(R u15 Z318 15),(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3921⟩,⟨(R Z666 u79 79),Z2067,(R u127 (R u123 Z3056 123) 127),Z4023⟩,⟨Z1057,Z2262,Z3489,Z4125⟩,⟨(R u96 (R u92 Z1439 92) 96),(R u40 Z2446 40),Z3774,(R u96 (R u92 Z1439 92) 96)⟩⟩⟩,⟨⟨⟨Z88,Z1510,(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R u65 Z443 65),Z1892,Z2799,Z3948⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z2131 34),(R Z3201 u61 61),Z4062⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3594,Z4146⟩⟩,⟨⟨Z194,(R u98 Z1736 98),(R u123 Z2635 123),Z3876⟩,⟨(R (R Z561 u79 79) u91 91),Z1958,(R u123 Z2940 123),Z3986⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2193 u11 11) u59 59),Z3319,Z4097⟩,⟨(R u88 (R Z1231 u84 84) 88),Z2356,Z3670,Z4162⟩⟩,⟨⟨Z282,Z1778,(R Z2699 u84 84),Z3907⟩,⟨(R u15 Z632 15),(R u40 Z2016 40),Z2992,Z4009⟩,⟨Z940,Z2235,Z3434,Z4113⟩,⟨(R u18 Z1297 18),Z2376,Z3739,(R u18 Z1297 18)⟩⟩,⟨⟨Z333,(R u98 Z1829 98),Z2756,Z3928⟩,⟨Z671,Z2086,Z3085,Z4027⟩,⟨Z1065,Z2273,Z3524,Z4129⟩,⟨Z1453,Z2458,Z3791,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R u65 Z452 65),Z1900,Z2859,Z3952⟩,⟨(R u15 Z779 15),(R u98 Z2145 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4081⟩,⟨(R u88 Z1156 88),Z2330,Z3613,Z4150⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1742 98),Z2647,Z3882⟩,⟨(R (R Z588 u11 11) u28 28),Z1971,(R u123 Z2953 123),Z3994⟩,⟨(R u82 Z902 82),(R u123 Z2204 123),Z3327,Z4101⟩,⟨(R u27 Z1247 27),Z2361,Z3697,Z4166⟩⟩,⟨⟨Z300,Z1791,(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨Z650,(R u40 Z2021 40),Z3004,Z4013⟩,⟨(R u18 Z974 18),Z2250,Z3456,Z4117⟩,⟨(R u92 (R u82 Z1328 82) 92),(R u63 (R u15 Z2392 15) 63),Z3758,(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨(R Z347 u79 79),Z1852,Z2763,Z3933⟩,⟨Z694,Z2096,(R (R Z3096 u28 28) u59 59),Z4031⟩,⟨Z1074,Z2294,Z3542,Z4134⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3803,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
