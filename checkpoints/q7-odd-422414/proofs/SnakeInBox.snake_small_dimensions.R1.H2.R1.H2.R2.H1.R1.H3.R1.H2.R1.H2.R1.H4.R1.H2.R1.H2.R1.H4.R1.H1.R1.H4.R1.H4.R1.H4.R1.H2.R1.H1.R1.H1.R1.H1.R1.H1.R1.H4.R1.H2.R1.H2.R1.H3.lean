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
private def s2577496 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 8120639541) (lf 1612345848116068390) (lf 3506559)) (node (lf 12013707411) (lf 8486430125394151096454) (lf 16175169768) (lf 1753123)) (node (lf 1400995) (lf 63228026200147) (lf 8658067553) (lf 16913031292)) (node (lf 11879686285) (lf 53332555817045) (lf 3244363) (lf 138555109113976))) (node (node (lf 84122371432583) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 128652524994576)) (node (lf 6107144219) (lf 50033081294923) (lf 2007157) (lf 16644333688)) (node (lf 783718705347707014) (lf 14832804051) (lf 3547567) (lf 15436791910)) (node (lf 96218677297294) (lf 139103053766813) (lf 3309923) (lf 96218677297294))) (node (node (lf 10403045515) (lf 12416589985) (lf 130307900137643) (lf 1245285)) (node (lf 981886983751221386) (lf 8634058123378647646346) (lf 2040039) (lf 136351119769646)) (node (lf 12416524425) (lf 123709622509769) (lf 3359023) (lf 15369764960)) (node (lf 16174686381) (lf 778319) (lf 3178861) (lf 16174686381))) (node (node (lf 5301985295) (lf 1679555) (lf 139104396091627) (lf 123155772080156)) (node (lf 2214830097) (lf 13893189830) (lf 136905641238745) (lf 1753155)) (node (lf 102816082649227) (lf 50033349713947) (lf 3506491) (lf 16644874360)) (node (lf 1482805) (lf 133606435250403) (lf 3375481) (lf 1482805)))) (node (node (node (lf 1597575) (lf 12416524441) (lf 15504007367) (lf 9663963152)) (node (lf 945853788618653843) (lf 5973286983) (lf 132506990739632) (lf 15033172003)) (node (lf 1417385) (lf 133605361377491) (lf 3162371) (lf 13825253454)) (node (lf 25841409253391) (lf 68725718605853) (lf 3162451) (lf 25841409253391))) (node (node (lf 92919001391241) (lf 12550815898) (lf 132506789404841) (lf 138548129792016)) (node (lf 6107127819) (lf 58829174300683) (lf 68727329415221) (lf 11677491246)) (node (lf 3288670247) (lf 16443482325) (lf 3359007) (lf 16644751480)) (node (lf 26941189333009) (lf 123709890863261) (lf 3457383) (lf 26941189333009))) (node (node (lf 13624369291) (lf 1441952) (lf 129207784521898) (lf 16107372656)) (node (lf 121506840682651) (lf 893005) (lf 1892567) (lf 14362820666)) (node (lf 32438747504683) (lf 119311441666201) (lf 3506479) (lf 133055940280416)) (node (lf 8855234388183685070992) (lf 6510288929) (lf 3375473) (lf 8855234388183685070992))) (node (node (lf 113811198697611) (lf 1745101) (lf 139104127639725) (lf 128653330300956)) (node (lf 10805813401) (lf 113813011087502) (lf 14020102025498824900668) (lf 15033983072)) (node (lf 6862972516324592599178) (lf 12765570287405265141786) (lf 3350935) (lf 133056342933606)) (node (lf 7852204085) (lf 827491) (lf 3539321) (lf 7852204085)))) (node (node (node (lf 1335443) (lf 1531963) (lf 1908841) (lf 13087408144)) (node (lf 117110136316053) (lf 7047159881) (lf 1666395641519816786) (lf 15436374118)) (node (lf 1876141) (lf 8929206032956583854226) (lf 3260675) (lf 131955220676686)) (node (lf 1360112928808026126) (lf 123709890978005) (lf 3473755) (lf 1360112928808026126))) (node (node (lf 1006739467) (lf 33539064504349) (lf 9150634525732254580904) (lf 11678187566)) (node (lf 120407060603027) (lf 129206509478091) (lf 112434676557187076642734132) (lf 119858445107246)) (node (lf 7046897705) (lf 14430134471) (lf 3490079) (lf 15369715802)) (node (lf 11879702701) (lf 9298167940976811344076) (lf 3309929) (lf 11879702701))) (node (node (lf 918828892453707914) (lf 680003) (lf 68726792478797) (lf 10469269532)) (node (lf 990879889489084556) (lf 13758980237) (lf 66528306077785) (lf 15369453626)) (node (lf 58827026554891) (lf 136903762026649) (lf 3424567) (lf 15436914790)) (node (lf 63225878454323) (lf 123709823844512) (lf 3359091) (lf 63225878454323))) (node (node (lf 927837190347636870) (lf 1630279) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 123705863905425) (lf 6510206993) (lf 139104597410012) (lf 15436636262)) (node (lf 4094009387) (lf 120410684874907) (lf 3227973) (lf 133056611369066)) (node (lf 16443154611) (lf 1876195) (lf 3391869) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 32439015923739) (lf 66527500755017) (lf 123154966773776)) (node (lf 972878684850651272) (lf 15638143177) (lf 16443662547) (lf 16107462768)) (node (lf 3154452519) (lf 7852433491) (lf 3416479) (lf 14631485530)) (node (lf 792729753094504590) (lf 139103053766869) (lf 3408225) (lf 792729753094504590))) (node (node (lf 5033385995) (lf 68723570860061) (lf 1630362445917470762) (lf 13825671246)) (node (lf 120409073868947) (lf 129206509461643) (lf 139104664330421) (lf 126455514972206)) (node (lf 15637749927) (lf 66526963769417) (lf 3309861) (lf 133055537627226)) (node (lf 11879702673) (lf 6510338139) (lf 3441003) (lf 11879702673))) (node (node (lf 5301739535) (lf 1728707) (lf 68727060930605) (lf 10469531676)) (node (lf 221199) (lf 1695823) (lf 13872528070709319761976) (lf 133053390143546)) (node (lf 90068884532266470469812234) (lf 9150562459341049888920) (lf 3359035) (lf 16108003440)) (node (lf 133603213598867) (lf 63229100089443) (lf 3539315) (lf 133603213598867))) (node (node (lf 82208726765350394861289480) (lf 118210990497927) (lf 62129722695729) (lf 12483584058)) (node (lf 319523) (lf 7584096329) (lf 1056863) (lf 16107724912)) (node (lf 7315365933) (lf 120960977551514) (lf 3162439) (lf 136355548954736)) (node (lf 466983) (lf 1892455) (lf 3383707) (lf 466983))))) (node (node (node (node (lf 1138823) (lf 8120639529) (lf 1612345298024710182) (lf 3539327)) (node (lf 12013756563) (lf 8486466154191170060422) (lf 132506990739632) (lf 1753251)) (node (lf 1466531) (lf 1522266157712302146) (lf 8658034801) (lf 14362984526)) (node (lf 15906250925) (lf 53332555817037) (lf 3342667) (lf 15906250925))) (node (node (lf 110510650499207) (lf 102816351084699) (lf 108807751488355205353373736) (lf 131951059927056)) (node (lf 32437539397643) (lf 58829174317131) (lf 68727597867123) (lf 16912449571)) (node (lf 1035923583082487970) (lf 16443416787) (lf 3383707) (lf 15705227370)) (node (lf 1450033) (lf 139103322218709) (lf 3342691) (lf 1450033))) (node (node (lf 11476787339) (lf 12349472928) (lf 129758144512202) (lf 1876120)) (node (lf 1286173) (lf 1679437) (lf 2040023) (lf 138550143057966)) (node (lf 15637881001) (lf 136904298930391) (lf 3408175) (lf 126458870415456)) (node (lf 11879653521) (lf 1843297) (lf 3244397) (lf 11879653521))) (node (node (lf 113809185431691) (lf 1679561) (lf 132507057873101) (lf 10469810204)) (node (lf 6509830173) (lf 113813011087502) (lf 1121530463204868280) (lf 1753283)) (node (lf 129205167055019) (lf 12765570287955625001034) (lf 3522875) (lf 16913309820)) (node (lf 4094074931) (lf 8634112179769926238370) (lf 3408249) (lf 4094074931)))) (node (node (node (lf 1204363) (lf 16711622825) (lf 15504007335) (lf 10939924496)) (node (lf 86321931657363) (lf 7047028807) (lf 1990771) (lf 15033720928)) (node (lf 1482921) (lf 120410953375891) (lf 3187075) (lf 15369617486)) (node (lf 1360113478899417126) (lf 68725987057749) (lf 3277139) (lf 1360113478899417126))) (node (node (lf 900812294115631238) (lf 12550750362) (lf 136905372803273) (lf 10470227996)) (node (lf 6107389979) (lf 99739700883462732043010058) (lf 68727597867093) (lf 13087653934)) (node (lf 3825541159) (lf 119311441748167) (lf 3408159) (lf 16913186940)) (node (lf 62125695688745) (lf 139103322218653) (lf 3539303) (lf 62125695688745))) (node (node (lf 13624500363) (lf 12349472928) (lf 1941613) (lf 16241590386)) (node (lf 121506572230797) (lf 630797) (lf 136355684073686) (lf 119859250413626)) (node (lf 58827026571307) (lf 136903762043033) (lf 3522863) (lf 136354475212896)) (node (lf 1466419) (lf 106390194929471084095537184) (lf 3457393) (lf 1466419))) (node (node (lf 113811198697607) (lf 1876173) (lf 139104396091597) (lf 131951865233436)) (node (lf 10805813393) (lf 6510207053) (lf 14020102025498824769596) (lf 1876035)) (node (lf 8633859947400709554314) (lf 121510733439179) (lf 3547567) (lf 136354877866086)) (node (lf 7852236853) (lf 860261) (lf 3187075) (lf 7852236853)))) (node (node (node (lf 1597587) (lf 33539064487979) (lf 66528037642343) (lf 113259361976336)) (node (lf 828750302635262088) (lf 14564270279) (lf 1666395641519816754) (lf 15704342563)) (node (lf 1876149) (lf 1744981) (lf 3293443) (lf 133054732320846)) (node (lf 97318524510375) (lf 123709890977997) (lf 3490139) (lf 97318524510375))) (node (node (lf 2885804043) (lf 68723570860085) (lf 1925227) (lf 12483493946)) (node (lf 102814874558603) (lf 129207314784459) (lf 139104933028083) (lf 123156980039726)) (node (lf 11879653543) (lf 118761685926086) (lf 3522847) (lf 126458467762266)) (node (lf 132503030849709) (lf 8265136760400524181660) (lf 3342697) (lf 132503030849709))) (node (node (lf 1171471) (lf 811075) (lf 68726792478765) (lf 10940022812)) (node (lf 990879889489035404) (lf 15906611405) (lf 13872528070710125199448) (lf 126456320278586)) (node (lf 58827831861259) (lf 136904298930377) (lf 3473719) (lf 15704342629)) (node (lf 7718002739) (lf 15101296800) (lf 3391859) (lf 7718002739))) (node (node (lf 1187857) (lf 1468216364308684866) (lf 9298240007367613317292) (lf 11677319203)) (node (lf 15100813465) (lf 7583948817) (lf 16980541676) (lf 15704342595)) (node (lf 7315234859) (lf 120960977617098) (lf 3260741) (lf 136355146301546)) (node (lf 16443187381) (lf 1908965) (lf 3416479) (lf 16443187381)))) (node (node (node (lf 13355835527) (lf 1414163272303001642) (lf 66527500754985) (lf 9664503824)) (node (lf 1269787) (lf 14564270217) (lf 134706483585203) (lf 16241279011)) (node (lf 6912548903) (lf 7852466261) (lf 3449251) (lf 15034138720)) (node (lf 96768768688294) (lf 121510733455517) (lf 3440993) (lf 96768768688294))) (node (node (lf 5033517067) (lf 68723570810909) (lf 1630362445917274154) (lf 1753240)) (node (lf 120409073868939) (lf 129207314768011) (lf 9298276040563618513076) (lf 128654538260526)) (node (lf 12416589993) (lf 123709622509781) (lf 3326245) (lf 136354072559706)) (node (lf 16174686383) (lf 794719) (lf 3457387) (lf 16174686383))) (node (node (lf 43433863553039) (lf 1859779) (lf 110016382146554406048989228) (lf 13087506460)) (node (lf 778255) (lf 5302214671) (lf 16712114361) (lf 136351925076026)) (node (lf 102816082665643) (lf 1794139) (lf 3391803) (lf 16241279077)) (node (lf 837768498751226002) (lf 106993846205060452603936802) (lf 3178869) (lf 837768498751226002))) (node (node (lf 720655664502898824) (lf 127008023109831) (lf 7584161841) (lf 1597603)) (node (lf 352291) (lf 7584096273) (lf 25636634718) (lf 16241279043)) (node (lf 11879686315) (lf 990912328639266970) (lf 3211591) (lf 138554572243056)) (node (lf 417831) (lf 57731273482279) (lf 3408255) (lf 417831))))) (node (node (node (node (lf 1204359) (lf 12416622745) (lf 15638257891) (lf 10201726992)) (node (lf 14161240211) (lf 1646665) (lf 16175169712) (lf 14630469667)) (node (lf 1859747) (lf 1522279351851835458) (lf 8658034785) (lf 119860592590926)) (node (lf 15906218125) (lf 68725987057755) (lf 3490127) (lf 15906218125))) (node (node (lf 92919001325703) (lf 102816283967642) (lf 136905372803303) (lf 133050571571216)) (node (lf 50031738724379) (lf 58829979639883) (lf 66528306159701) (lf 16912769148)) (node (lf 1035920284480454790) (lf 14832836821) (lf 3490065) (lf 16107880560)) (node (lf 26941189365777) (lf 123709890928797) (lf 3359079) (lf 26941189365777))) (node (node (lf 13624270987) (lf 1507504) (lf 129758144512170) (lf 15436284006)) (node (lf 85837127663781805736280084) (lf 630859) (lf 1990887) (lf 13087752250)) (node (lf 15637749897) (lf 123709622509721) (lf 3440943) (lf 128657893703776)) (node (lf 16174686377) (lf 6510321753) (lf 3309933) (lf 16174686377))) (node (node (lf 113809185431687) (lf 1745097) (lf 132507057873069) (lf 15369207836)) (node (lf 6509830161) (lf 13893189774) (lf 2072701) (lf 14631329882)) (node (lf 129204361715851) (lf 12765570287955625000986) (lf 3178813) (lf 128658296356966)) (node (lf 7852171315) (lf 8929260084949279064226) (lf 3424633) (lf 7852171315)))) (node (node (node (lf 1335435) (lf 16711622809) (lf 15503777959) (lf 95667175669776)) (node (lf 99516339658901) (lf 729161) (lf 64329148555347) (lf 1876003)) (node (lf 1876137) (lf 8043744303020015894674) (lf 3195139) (lf 126457662455886)) (node (lf 1360113478899417102) (lf 68725987057741) (lf 3342675) (lf 1360113478899417102))) (node (node (lf 900812294652502150) (lf 102816283967642) (lf 136905372803241) (lf 1245219)) (node (lf 50031738707979) (lf 99740291179273090748661770) (lf 68727597867061) (lf 113261375242286)) (node (lf 3825606697) (lf 14564384979) (lf 3440927) (lf 123159932829786)) (node (lf 62125695688721) (lf 139103053717661) (lf 3178857) (lf 62125695688721))) (node (node (lf 95118293082253) (lf 581699) (lf 68727060930667) (lf 16644243576)) (node (lf 720662262378037388) (lf 14832738507) (lf 2039929) (lf 123157785346106)) (node (lf 32438747488267) (lf 136904298930389) (lf 3178801) (lf 138553498501216)) (node (lf 3959857203) (lf 123709890961569) (lf 3482023) (lf 3959857203))) (node (node (lf 783705509597364358) (lf 1876181) (lf 139104396091565) (lf 133051376877596)) (node (lf 15100813469) (lf 6510207049) (lf 14020102025498287898684) (lf 1876163)) (node (lf 8633913990596238000266) (lf 121510733439131) (lf 3178821) (lf 138553901154406)) (node (lf 12416622771) (lf 893029) (lf 3219847) (lf 12416622771)))) (node (node (node (lf 873787397950750854) (lf 33539064487963) (lf 62129454243913) (lf 14362476560)) (node (lf 972865490711117960) (lf 15638012103) (lf 1666395641519685682) (lf 15704809578)) (node (lf 1026919682631073954) (lf 5973385299) (lf 3326211) (lf 136353267253326)) (node (lf 97318524510351) (lf 139103322218715) (lf 3318163) (lf 97318524510351))) (node (node (lf 5033287691) (lf 33539064438813) (lf 59930565173291) (lf 1245251)) (node (lf 120407060603019) (lf 129207314800843) (lf 139104664576181) (lf 11677769774)) (node (lf 12416524455) (lf 1777753) (lf 3178789) (lf 128657491050586)) (node (lf 11879702697) (lf 9298154428528259072156) (lf 3359083) (lf 11879702697))) (node (node (lf 1140973579) (lf 1630403) (lf 59930564993069) (lf 95667980976156)) (node (lf 270363) (lf 14832738445) (lf 13872528070710125199416) (lf 128655343566906)) (node (lf 90067113590792198824411146) (lf 123709622395033) (lf 3506487) (lf 15705350250)) (node (lf 102816485367955) (lf 15101264032) (lf 3424627) (lf 102816485367955))) (node (node (lf 3288473613) (lf 118211393167559) (lf 1974385) (lf 11678277678)) (node (lf 15100813457) (lf 7584096333) (lf 16980541660) (lf 15705071722)) (node (lf 4094042157) (lf 990912328639266970) (lf 3293509) (lf 138554169589866)) (node (lf 3825623079) (lf 1941733) (lf 3539325) (lf 3825623079)))) (node (node (node (lf 13356032135) (lf 1414163272303001626) (lf 66528037642313) (lf 15369109520)) (node (lf 1946378251) (lf 15638012041) (lf 16309313715) (lf 16241680498)) (node (lf 6912598055) (lf 7852433429) (lf 3482023) (lf 1753189)) (node (lf 96768768688270) (lf 139103053766861) (lf 3490145) (lf 96768768688270))) (node (node (lf 10403029131) (lf 11658617006051033448476) (lf 1630361895557480490) (lf 14630977626)) (node (lf 837755303000948874) (lf 8043708269824413548682) (lf 9150688575524852891828) (lf 131953073193006)) (node (lf 11879653513) (lf 136903762043093) (lf 3162411) (lf 138553095848026)) (node (lf 132503030849681) (lf 6376087631) (lf 3506539) (lf 132503030849681))) (node (node (lf 3154239499) (lf 11953940565911115726914) (lf 110016824868412175078228012) (lf 14362574876)) (node (lf 1288081172622163982) (lf 12322848423038629232654) (lf 16712016057) (lf 138550948364346)) (node (lf 129204361732267) (lf 51133398278219) (lf 3440955) (lf 16242221170)) (node (lf 1089973376486105250) (lf 106994141352965631956762658) (lf 3309941) (lf 1089973376486105250))) (node (node (lf 792713258540826760) (lf 118211393151111) (lf 13577380161132188991536) (lf 13825064995)) (node (lf 811043) (lf 12396716463577138528272) (lf 8658067577) (lf 16241942642)) (node (lf 11611234445) (lf 120410617757850) (lf 3342663) (lf 136355683172466)) (node (lf 170428060811302) (lf 1612345848116297798) (lf 3441023) (lf 170428060811302))))) (node (node (node (node (lf 1335431) (lf 16711622837) (lf 128108608413863) (lf 85771570872336)) (node (lf 14161436819) (lf 598087) (lf 16175136944) (lf 14631067738)) (node (lf 10773348927599370633250) (lf 120410953392339) (lf 8657969249) (lf 123159127523406)) (node (lf 1433647) (lf 53332555816989) (lf 3244369) (lf 1433647))) (node (node (lf 110511187370119) (lf 12550815914) (lf 132506789404873) (lf 136349106503696)) (node (lf 3959644171) (lf 50033081278475) (lf 66528306159669) (lf 102266258800686)) (node (lf 1384489) (lf 16443449557) (lf 3490077) (lf 16242098290)) (node (lf 62125695688749) (lf 139103322218701) (lf 3424615) (lf 62125695688749))) (node (node (lf 11476885643) (lf 1507488) (lf 129758144315562) (lf 15704719466)) (node (lf 85837127663781805736280076) (lf 7315497035) (lf 1990871) (lf 113262180548666)) (node (lf 1400875) (lf 136903762043081) (lf 3457327) (lf 131956428636256)) (node (lf 16174686353) (lf 6510321697) (lf 3285391) (lf 16174686353))) (node (node (lf 113811198713999) (lf 1876169) (lf 139104127639757) (lf 126454307012636)) (node (lf 88521223381137) (lf 13893157006) (lf 14020102025498824900700) (lf 15033172035)) (node (lf 129205167022219) (lf 12765570287955624935450) (lf 3326269) (lf 131956831289446)) (node (lf 4094107701) (lf 8929278099347788546210) (lf 3449251) (lf 4094107701)))) (node (node (node (lf 1597579) (lf 1116994424494424216) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 117108525703317) (lf 860233) (lf 63228563054643) (lf 15435874339)) (node (lf 1482925) (lf 8929188018558074372242) (lf 3227907) (lf 128656685744206)) (node (lf 1360113478899384334) (lf 68725987057693) (lf 3391835) (lf 1360113478899384334))) (node (node (lf 1138699) (lf 102816283967642) (lf 132506789159081) (lf 1335448)) (node (lf 102814874558611) (lf 120410416455883) (lf 112434676543674628493180980) (lf 14362722350)) (node (lf 7046832169) (lf 14564384967) (lf 3473695) (lf 14630559834)) (node (lf 11216124826914660876304) (lf 139103053652125) (lf 3211625) (lf 11216124826914660876304))) (node (node (lf 112711552966797) (lf 614467) (lf 62129722712109) (lf 16912679036)) (node (lf 990879889489084564) (lf 15906480331) (lf 70926621122665) (lf 12483076154)) (node (lf 58827831894059) (lf 123709622493337) (lf 3408183) (lf 15435874405)) (node (lf 7717953587) (lf 15101296856) (lf 3539313) (lf 7717953587))) (node (node (lf 927820697673220230) (lf 1026937276964864194) (lf 8855504637150434525356) (lf 136349911810076)) (node (lf 10805780625) (lf 7584096335) (lf 139104664527069) (lf 15435874371)) (node (lf 3288703019) (lf 121510733373595) (lf 3195205) (lf 131957099724906)) (node (lf 12148170901) (lf 958565) (lf 3375485) (lf 12148170901)))) (node (node (node (lf 13355786375) (lf 33539064422427) (lf 62129454243881) (lf 119856431841296)) (node (lf 972878685320454292) (lf 13490512009) (lf 1666395090623021106) (lf 16107044899)) (node (lf 1368103) (lf 6241820755) (lf 3350935) (lf 138552290541646)) (node (lf 97318524477583) (lf 123709890977949) (lf 3375457) (lf 97318524477583))) (node (node (lf 2885902347) (lf 68723570860077) (lf 1630362445917470794) (lf 1597592)) (node (lf 120409073885339) (lf 120410416439435) (lf 139104933028021) (lf 15369355310)) (node (lf 11342766217) (lf 66526963769429) (lf 3195173) (lf 131956025983066)) (node (lf 132503030849705) (lf 9298167940976408625308) (lf 3391851) (lf 132503030849705))) (node (node (lf 3154255887) (lf 1663171) (lf 68727060930637) (lf 102265050841116)) (node (lf 270351) (lf 15906480269) (lf 13872528070710125068344) (lf 131953878499386)) (node (lf 90068884478223274941366282) (lf 136903761928345) (lf 3522871) (lf 16107044965)) (node (lf 133603213615283) (lf 1859683) (lf 3506547) (lf 133603213615283))) (node (node (lf 3288473609) (lf 127007486189767) (lf 7584194665) (lf 12482723875)) (node (lf 1008894837687255184) (lf 6510190609) (lf 16980476124) (lf 16107044931)) (node (lf 7315267629) (lf 120960977617050) (lf 3342661) (lf 133057014022256)) (node (lf 466995) (lf 2007269) (lf 3359103) (lf 466995)))) (node (node (node (lf 891803995215036551) (lf 1414163272302936090) (lf 66528037642281) (lf 126453501706256)) (node (lf 3959660571) (lf 1663051) (lf 1099011914909499570) (lf 16643981347)) (node (lf 96218610196615) (lf 14564368595) (lf 3514795) (lf 1876182)) (node (lf 96768768655502) (lf 121510733389981) (lf 3514795) (lf 96768768655502))) (node (node (lf 13624254603) (lf 11658900734476825231388) (lf 130307900334251) (lf 15033630816)) (node (lf 981870491076804746) (lf 8634004080183119200394) (lf 2040051) (lf 133052584837166)) (node (lf 15637815465) (lf 119311441764505) (lf 3309867) (lf 15033213024)) (node (lf 11879686289) (lf 778331) (lf 3539307) (lf 11879686289))) (node (node (lf 5301723147) (lf 1646787) (lf 110016824881924623227781164) (lf 119857237147676)) (node (lf 1318945) (lf 113813078204559) (lf 16711884985) (lf 13826023502)) (node (lf 129205167038635) (lf 51133398212635) (lf 3473723) (lf 16643981413)) (node (lf 1089970077883973778) (lf 106994141370980030466244642) (lf 3252619) (lf 1089970077883973778))) (node (node (lf 792721505079378056) (lf 127007486173319) (lf 132507057856689) (lf 13825761358)) (node (lf 1368227) (lf 1728595) (lf 8658067569) (lf 16644595832)) (node (lf 15906218155) (lf 1810525) (lf 3162443) (lf 138554706460786)) (node (lf 1515577) (lf 1612345848116297766) (lf 3473791) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5222ec3ed08b9 0x1de43a5878385de 0x3e407e83fe8f0b 0x1e2602b818c8f0f) (w 0x14a22d2c5f90b49 0x179c2a245298bf2 0x1e3602182e48f17 0x1e3e3a184130e95)) (q (w 0x8a23c8c04300d9 0x179c2f247938136 0x1e5605586cc8bcb 0x15023cbc34904dd) (w 0x104c26945418bf2 0x1ccc05586d28f33 0x148c2fb84fa8f37 0x1e7e02982e48f3b))) (q (q (w 0x165c2fbc5f90bed 0x16942f047a189f6 0x1e8e209879907fa 0x187a2acc5f90ab1) (w 0x14e23d2c76705f6 0x97408385750b2a 0x1ea628e85a88f4f 0x17dc2f047ab8806)) (q (w 0x1eb63cc84fb0bef 0xdca3d7c5e109a9 0x96c22147b1856a 0x9c417047b384ae) (w 0x1ede13d82e08f6b 0x17223dcc27d05c1 0x11417347bb8bf2 0x1efe02082e48f7b)))) (q (q (q (w 0xb923e0c2b706f2 0x148429947c38562 0x1f1603282e68a67 0x682292c59f0a49) (w 0x4740c547c782c6 0x1f2e0a3822a8f93 0x13ea2a0c5410b91 0x14c428f87cd8c02)) (q (w 0x151c2e6852e8f9f 0x1f4e05580dc8fa3 0x1f561dd83bf0e59 0x1cca3ebc14f0319) (w 0x10c23ecc71904f6 0x13a23edc295080e 0x1f7627e84ad0466 0x76a3e8c7d101b9))) (q (q (w 0x5fc27941db83da 0x1f8623084808fbf 0x110a3f1c0f307a5 0x81408a47e588c2) (w 0x1fa61aa83d48fcf 0x1fae37186830029 0x16723f6c5230bdd 0x714125459d8b3e)) (q (w 0x16162cf85848fdf 0x523f8c51b0aa1 0x156a3f9c0b1016a 0x1a1c00a47f58be6) (w 0x1c0400a46878dca 0x1ba400a47f78d4a 0x19e400a47f98d16 0x17f427d46798d8a))))) (q (q (q (q (w 0x1fee1d383d28bfb 0xf541aa834f04de 0xe9c1d1826e8ffb 0x13dc0c182488fff) (w 0x1f9e10487e69003 0x200e1ce82af06f1 0xf4a19fc33f0f2d 0x14742a34797872a)) (q (w 0x3c00980bc900b 0x20261e08702900f 0x202e12b825906e5 0x20361fa83f709e1) (w 0x151c407c5cd0bfd 0x20460c7854789f6 0x9222a5c5210a95 0xe7413748138362))) (q (q (w 0x205e2f985f0902b 0x45228fc51f0a61 0x1a0c08a48198362 0x15b412e46838e3e) (w 0x40408182269037 0xfd41fb84f2903b 0x207640e87e7103f 0x1a963b186a50229)) (q (w 0x20861028209103a 0x145e08385170a75 0x89a29dc1b51031 0x208e122881982f6) (w 0x163a412c1bb0489 0x9ec173458f8be6 0x20a613a82e6904f 0x20ae39284250e41)))) (q (q (q (w 0x20b628084fd0e95 0x20be28185070e95 0x1d04359853b0491 0x1e2c2a8453b8d16) (w 0x20c60e082488f17 0xb9c170804500d9 0x20d61df87189067 0x1cea41bc2b706e5)) (q (w 0x104c2004839877e 0x19d435580149077 0x1b7c33f80148ceb 0x20f61dd871a8cff) (w 0x1d1241fc3bb0e85 0xeec3a4884187b2 0x21161dd87409087 0x1daa423c3bb0d15))) (q (q (w 0x199a424c7430a0a 0x1802425c6d3013e 0x1de2298c5310b3e 0x180641787470a0a) (w 0x172a417c299090d 0xe24396451d8a3a 0x16d22e5c6610e9a 0x213e2f0884d8bf2)) (q (w 0x83a428c27f05cd 0x1b32429c109021e 0x21560e581d30452 0x215e13882ff0665) (w 0x77a42cc4870e8d 0x216e113822b0106 0x1e3c0c8854108f9 0x47402b844d035a)))))) (q (q (q (q (q (w 0x56c24286b30e8e 0x13e442d814702fe 0x17522a0c7430d16 0x124c2ae885d8bce) (w 0x217e11c81d3043a 0x19842a086cd013e 0x1a2c07482050fce 0x128c3a183d90e82)) (q (w 0x1506120874b0e92 0x1354208878f10b1 0x124c2e885230bc2 0x1d143a183d909f2) (w 0x21663a5874d0946 0x15043ea80b701ed 0x18fa2a0c74500e6 0x150430c886181de))) (q (q (w 0x72c0e986cd0452 0x13240ff824110b2 0x1d3438d84c70e92 0x1d1c0dd86b28a83) (w 0x13540fe878f023a 0x148c28c85e10a9e 0x124c42c85d10ba6 0x1d143a183d909f2)) (q (w 0x218e3a5874d0946 0x10e423e87bb0b69 0x6ec3a3844d0f1e 0x89c0a3804702d6) (w 0x1a2c27c81a30452 0xf6442982490e8a 0x15043a687450e86 0x218c0e986cd0396)))) (q (q (q (w 0x131c3a481ff0992 0x206412445b58e36 0x74c36685b50fce 0x1a2c0ff88630396) (w 0x131c3a484c90e82 0x17422a0c5410e36 0x50c24345b58bf2 0x1eee13e82e68bf3)) (q (w 0x185a00fc27d003d 0x95c17047e785f6 0x474399481984aa 0x219619f833290c7) (w 0xc2c1be82af05be 0x21a6414826e90cf 0x7f42e985f30a9d 0x89a435c1d30926))) (q (q (w 0xcc41be486d8396 0x1fb42e8486f85c2 0x15061dd85408fdb 0x1c92438c5e109b1) (w 0x1214392487385f6 0x1dda43ac44b089a 0x11c243bc725098e 0x131c3b4487987ea)) (q (w 0x1314393487b8992 0x8a243dc87b0e42 0x205c2f1487d83da 0x6443c581fc8bc7) (w 0x20f243fc1d3029e 0x14222a0c5410986 0x429a88818bd6 0x22160a88883820e))))) (q (q (q (q (w 0x5ac11348878296 0x1b3411480411046 0x1504345874910fe 0xeec0e5818700a6) (w 0x22261dd874490ff 0x131c41e487f90fe 0x1c6a43fc87f1117 0xfe442c888d8986)) (q (w 0x2164445874890b3 0x146c2a2818f0346 0x14c43f81fd0aa2 0x219c31f45518776) (w 0x1c1c37480b910b3 0x17cc2e9487f8782 0x21fc43586cc9117 0x1c1c03580690ff2))) (q (q (w 0x1d2c3a483c10946 0x210c1dd874d0d66 0x1f5442284c3098e 0x21622a8c551107a) (w 0x1ac3fc86e9108a 0x1acc1e0870700d2 0x47441e87d50776 0x217c36648598aa2)) (q (w 0x217e3f980b90cc2 0x1a43fc88590136 0xf04251870700d6 0x1d34359874b0e92) (w 0x131c42183bb0dd2 0x20f43ea88470986 0x20fa2a8c551023a 0x121242cc83d0992)))) (q (q (q (w 0x154442c486b8346 0x128c26087288aa3 0x216643d872b0e42 0x64243fc44b0901) (w 0x174c28c88870a86 0x1a2402981f70926 0x1fe20fbc73f0dce 0x26c34586e910be)) (q (w 0x1acc08e81f68d17 0xf64020868b00d6 0x9120fbc3c10e0e 0x150c0c7868b8346) (w 0x124a42fc5d30a32 0x1acc08e885f10aa 0x21563a283d900a6 0x215403580690ff1))) (q (q (w 0xf0438381f710ce 0x80c100863f0faa 0x1d2c3a187490946 0x20f426184c9098e) (w 0x1ba43a0874d0e8a 0x1ca20fbc5510a82 0x1c822a8c76b0992 0x154442ac4c10986)) (q (w 0x217e21684868aa3 0x12fc447c4c30e4d 0x1df426387289123 0xeec0fb48939122) (w 0x142c284800083ef 0x142e15b82e48a13 0x22560b5817b0489 0xb9a44bc1bb090d))))))) (q (q (q (q (q (q (w 0x128c24a4899803a 0x22760bd816c9137 0x156c44fc5f30a85 0x228644c81a08ab7) (w 0x22760d0889d033d 0x227407f81010341 0x48e07f8122913b 0x1b02451c1c50489)) (q (w 0x10f2452c6db029e 0x175428d85b90f96 0xa7c11481cb0926 0xcc417348a786fa) (w 0x1ba419f863e9153 0xf043dd87069157 0x229c05c80bb0ff2 0x1d24261874b0946))) (q (q (w 0xf0438388a9098e 0x1fcc13e8332914f 0x26c10e82390cc2 0x1d2436681d30dd2) (w 0x209435947f3898e 0x10f4226814f0e8e 0xdf41bf829f09ce 0xba2456c4f906ee)) (q (w 0x1fcc19788ab055e 0x17bc2ae85b9115a 0x17442ea85230a36 0x229c36681d30926) (w 0x128c1e087071152 0x1d343a2874b0e92 0x1f5426181f70a82 0x131c4218847108a)))) (q (q (q (w 0xeec41e84c9107e 0x146e0e9822083ef 0x158a291c11d0321 0x17d428d85218a42) (w 0x158e25184ea8a83 0xf922dcc11d0805 0x139a2e8c10507e2 0x12422445d5871e)) (q (w 0xad417445f5808e 0x1d2c25187488fe7 0x139a453c4c3098e 0x2e41bf86cd0a82) (w 0x9f419887f906e6 0x1d34453809b09f2 0x11240a385f50e92 0x1c1c15a84430896))) (q (q (w 0x131c2e887d50782 0x20f426483bb0dd2 0x1c1c15a82e103ee 0x1f541dd81f70782) (w 0x21be15a886e8a83 0x21bc453c3c10e0d 0xeec0fb87d50a82 0xbec38841f7907a)) (q (w 0x21c620988708a83 0x229a455c4610889 0x1f5415a88a78776 0x22be25084f0915b) (w 0x18fa458c46109e1 0x21cc30a48b38776 0x22de17d8614916b 0x22e6082825b07c9))))) (q (q (q (q (w 0xdf240ac3991029 0x9ba45dc0b90616 0x9d423383730732 0xba422182550662) (w 0x229c26484c71172 0x22b40fb883d108a 0x1ee445348bd8faa 0x1fe23dcc8ad107a)) (q (w 0x9d417048bf8776 0xe64461c26f1183 0x22fc009830b06e6 0x110c02184670f72) (w 0x132426388b90892 0x22f441e8845114e 0x1ee60fb88ad0faa 0x22b608784bd0fbd))) (q (q (w 0x219245cc3270979 0xb7c45988658026 0xc2c4538845055e 0x22f63ea88bf107a) (w 0xdcc1cc839d1185 0x22fc009830b117a 0x21143ea883d03ee 0x7c427a439d914e)) (q (w 0x216e113885b117b 0xb84157833f1165 0x9f400488450faa 0x22ce453839d107a) (w 0x148c461c89f0ba5 0x1acc0e9814f092e 0xeec3a287490d9a 0x80444348c59086)))) (q (q (q (w 0x148c0c781fd0352 0x174c28c85430a9e 0x89a0d4c11d092e 0x112c45748c7828e) (w 0x174c21c88af8922 0x148c2a185190b6e 0x72c114836d118e 0x1d2435986190352)) (q (w 0x1b9c39f87450e96 0x1f540fb83bb0d12 0x231403288430986 0x9f4459833305fe) (w 0x14c453839d00d6 0x20f426384c9107e 0x22b40b541a98f72 0xbfc11588c4873b))) (q (q (w 0x10c034804506fa 0x1ee402981a90082 0x20fc26388a70faa 0x216a0d4c83d0992) (w 0xba415b836b073a 0x131c2618331060e 0x174e1cc88688a33 0xdf41bb885b84ae)) (q (w 0xeec35948699006 0x2e43dd88be915b 0x229c0d4851910d2 0x20f43ea8845108e) (w 0xdda434c1f70f72 0x22fc1cc88b38172 0xabc13a827d04de 0x20f40fb82e505ce)))))) (q (q (q (q (q (w 0x6a445388450faa 0x2ec15b837c8733 0x1ee40fb851910d2 0x211c42287d5107a) (w 0x20da28cc1a9114e 0xba41988275102a 0x2052434c00f056e 0xba41b9825504ea)) (q (w 0x22fc157885a917f 0x7dc41e88450352 0x16ea42dc8a70faa 0x23262af88c58b9a) (w 0x1b340a7851b087a 0xddc04d83bb0e92 0x7dc45f829f10b6 0x210c45388450faa))) (q (q (w 0x6a426384c9107e 0x22b43dc8889107a 0x229c0d488a90a32 0x60c0ce4519907a) (w 0x67228dc4f702fe 0x5b4092883f8266 0xb9c1cc827d113a 0x21a426488470a36)) (q (w 0x6a428c88a904ae 0x20f43ea8845114e 0xabc2e981f70f72 0x211445381a904ae) (w 0xe660fb883d0faa 0xe641748331117d 0x1f5442288a70352 0x8720d4c1f7107a)))) (q (q (q (w 0x53c21d41f783a6 0x14662f985b68733 0x232421c451b8a9e 0xc8c18745d3843e) (w 0x15441ec88928f73 0x20f622584f68fab 0x1202421c5210435 0x45c2074845884e)) (q (w 0x16de44f85b6908f 0x121a42dc2fb0eed 0xca427b48698346 0x95c12c837c9113) (w 0x16262f58588913f 0x17ac2bf48a78ada 0x15fe12e82ab0ada 0xf3a454c4a30e2d))) (q (q (w 0xad41be48ad872a 0x232e22684ec9193 0x169a184c30906f9 0xe4c1e745a78bce) (w 0x23361c9826e8bcf 0x9ba467c39306e5 0x4fc21848d1864a 0x9ba09fc481090a)) (q (w 0x62a19dc33b0682 0xd4c137478b8f16 0xdac19d833291a7 0xcec1e748d5859a) (w 0x23661c888cc91af 0x10ea457c8af086d 0x18bc00a48db918a 0x68c125462f8c6e))))) (q (q (q (q (w 0x237e1a183d491bb 0x97400088810ad9 0x76e0ed82468adb 0x83a440c1cd1105) (w 0x238612482470276 0x98c134835907a9 0x239619384f091c7 0xf8a473c29907a9)) (q (w 0xad417043e387e2 0x23ae1ca84f491d3 0xdda476c1b90339 0xf4a477c37d059a) (w 0x17dc26b48f181ea 0x17de25184d789f6 0x17ea3d0c7a10795 0x23ce27d83630b1e))) (q (q (w 0xf9626384c907c9 0xa8615082a70ad9 0xddc1b98049057d 0x7c424d84bc854f) (w 0x11c616984708937 0x121a47ac44d086d 0x3a412348f7884a 0xd541a7826e91f3)) (q (w 0x234e1a688d2869f 0xa9447dc0a106cd 0x12040c1847091fb 0x17342c848ff890e) (w 0xa9421e83630b76 0x17360f882268b77 0x682480c38506cd 0x1243df483f907e)))) (q (q (q (w 0x13ec29880dc8f7f 0x12442cf85d68a63 0x15a42c145d78b26 0x240e00082ad0a2a) (w 0x1832482c4670885 0xbc4306490785f6 0x1af423086c29213 0xb8a485c50309fa)) (q (w 0xbbc35e42e380a6 0x243e0e1824a921b 0x1e822fdc5fb09f5 0x17cc2fd4911871e) (w 0x17ce27385f18be2 0x972489c3850f41 0x203c2d445778aee 0x104c1fe85a989f6))) (q (q (w 0x3cc3fe480f8d7a 0x245629086028ffb 0x1aba48bc4fb0442 0x15ac2ab4919898e) (w 0xb9400d82e08aaf 0x7142fc82448037 0x121c0a1824a8ad7 0x37c123491b838a)) (q (w 0x247e0798246923b 0x246a490c7ff09e9 0x3cc1ea491b81e6 0xb8400d82829247) (w 0x24961a183ce8507 0x1832493c2d3079d 0x104c1fe492985e6 0x15c62b8825c9257)))))))) (q (q (q (q (q (q (q (w 0x882496c0f30c61 0xacc467492f8156 0x24c60558366919f 0x13ea2bac57504b9) (w 0x229c12e45ff8bfe 0x24ce0e3860c914f 0x164a49ac4110901 0x245427d45938b3e)) (q (w 0x24de3d686bc922b 0x1ae2407c80f0d71 0x12c15e4937926e 0x87249cc4450886) (w 0x7fc1234915922a 0xf5249ec4d91277 0x91249fc3d3064a 0x16406e49418286))) (q (q (w 0x17424a2c0a11287 0x4141f145d184b6 0x48607f812087c7 0x12f2186c2590619) (w 0x4141f344bd87ee 0x77e08181de87cf 0x5a2188c2590621 0x4040b641698202)) (q (w 0x5ae080816a82db 0xc3a15ec2570579 0x3fc092430f84b2 0x1f6e1f987da824b) (w 0x12ea140c2550501 0x40c0ee44bb87ee 0xb0612b82c083bb 0xafa237c3f508dd)))) (q (q (q (w 0xfd423942bf84ae 0x10c61f9843088e7 0x22e23dcc2590f71 0xfdc24d48b987ee) (w 0xf9608283e48937 0x1e620abc0fb02ad 0xfac21047998a06 0x12be1f784ae8843)) (q (w 0xaaa156c24f0559 0x3ec0ac42ab849e 0x108e1f5842282b3 0x117a258c3ef0961) (w 0xfb422d445f87da 0xc0e128830288b7 0x552182c2510609 0x934139415581f6))) (q (q (w 0xf7607e83dc84e7 0xf7a1edc0fd07b5 0xee448043df81fa 0x1e8e28187a29203) (w 0x76a44ac1011129 0x93c48141db8206 0x221e07d88869207 0xa82433c89f10cd)) (q (w 0x95c46a424f849e 0x23561dc89128543 0x21cec1010739 0x145400045138a26) (w 0x143628680008a2b 0x2287c50f0001 0x14d408340018a22 0x14d629b81068a23))))) (q (q (q (q (w 0x972083c539020d 0x15cc12e45378ade 0x13ee30184fa84bb 0x15e2293c59f0a4d) (w 0x17ac29e45398bd6 0x14362f6850c8a7b 0x14da29ac5ed0a69 0x177c28745378bda)) (q (w 0x15be2ef85708a1f 0x972000c5c70001 0x1654289425d8b8e 0x15c62ca85748a27) (w 0x14522b3c5690acd 0x3fc00a45158ad2 0x416082801481ff 0x52080c1010029))) (q (q (w 0x1a4400a41038206 0x15ce34e80148ad3 0x522bac6990029 0x1a8400a45798ca6) (w 0x167e34a80148b2b 0x45200ac60b0029 0x3408a4007800e 0x460088114801b)) (q (w 0xf7208ac67b0229 0x94c1ed43dd84a6 0xf7e12983de87b7 0xf6a1eec3e907b9) (w 0xfa41ef43db87d2 0x171e12d83e287bf 0x1f6a1f3c3f107cd 0xc8c24d45df8272)))) (q (q (q (w 0xf9612d83e48937 0x452082c25b0209 0x1bc42b441158dda 0x15ce37e85728ad3) (w 0x15e22bac6f90ae9 0x1bfc2ca45798cb6 0x167e37a859e8b2b 0x235200ac6110029)) (q (w 0x10c424345eb8a02 0x17b643c81830212 0x1c0814603827e 0xea41e9460b801a) (w 0x19ee3fd86c28ca7 0x1e9a348c2a511e5 0x5aa34ac4190836 0x2141144699808e))) (q (q (w 0x1a8615782828d3b 0xb02376c46b027d 0xb9c1708045808a 0x121c0c188788de3) (w 0x23142ff47db8902 0x1fee35d86bd11ea 0x5aa46ac0f51251 0x1c33a49138086)) (q (w 0x7044a3c00d0022 0x91c1248209040a 0x14c06e49498d6e 0x25360ff82449297) (w 0x253e1de824f06cd 0x9bc4a8c92d127d 0x17ca4a9c6ab0d6e 0x82c4a349558896)))))) (q (q (q (q (q (w 0x11ca4abc6b7040e 0x110c224895982fe 0x25760d1894c92b7 0x16c24afc01901fd) (w 0x15c42e249618ae2 0x14c24b1c17908b6 0x213c47a453180b2 0x1e6625183d90f32)) (q (w 0xdc43df801b0ce9 0x116422b87a686e3 0x25960e58492909f 0x3d429989450c19) (w 0x19524a2c0df09f6 0x1ab41ea894501da 0x175c1b149458d62 0x259e0d182488baf))) (q (q (w 0x1af435d82a50f31 0xf9435c813f0886 0xb4c16686af0992 0x254c48c86bf0d6e) (w 0x19ec19a83d30d82 0x251435886ad12a6 0x10dc0b9845e8cf7 0x1adc4a34969887a)) (q (w 0x25ae1bf84f6928f 0x10824b6c4b5128d 0x123426b84d30262 0x25a42fe85e507b2) (w 0x14dc2b785af0b86 0x146415286910602 0xf6421b448d8bf6 0x112c23086bb054a)))) (q (q (q (w 0xeb41d7826e8b5f 0xbc44998484875b 0x170e19288e4875f 0x16bc472c4c90d71) (w 0xbb4175848c8b5f 0x24ce22684e6891b 0x116a4b4c461075d 0x5e627384eb02f2)) (q (w 0x39c32a80a1129d 0x19cc35a82f10c1a 0x13ac175896288b7 0x132409f494f89ce) (w 0x116c4a486bc92c7 0xbbc19c83370c62 0x116e36087cd0b26 0x21fa4b4c9690d85))) (q (q (w 0x21fe26984e70822 0x17f42f289690946 0x41a4b4c5fb102e 0x13ac0f3813108a6) (w 0x17dc2b884d309ce 0x1a4424683010946 0xbb417589690d76 0x17ec2f2881708b6)) (q (w 0x19cc35486b50bfa 0x4c617786bd0d82 0x124a22dc1c70491 0x16bc361448d87b6) (w 0x17ec28c86af075e 0xbbc35e8131070a 0xebe14a84808263 0x1afa2d7c1c7090d))))) (q (q (q (q (w 0x4c609889699232 0x134a4b7c4c70d7d 0x1b0427884a1126a 0x18c406f894889e3) (w 0x25c60758248926b 0x92a4b9c3030921 0x18340758975838e 0x7fc1c7865505e2)) (q (w 0x1afc17786bd0bee 0x25de35786c1098e 0x26c49a82db01b9 0xf6421b829f06f2) (w 0x118435d84c90d72 0x1abc1bf84f10896 0x17f42f284fb0a66 0x25dc36185fb0a32))) (q (q (w 0x25bc48681310d62 0x3a44a444f18d5e 0x13c61e284f09293 0x1af44b7c9350f41) (w 0x13ca4bbc4f105de 0x17140bc497988da 0x10cc4a741798ae2 0xcdc19c86a90d6a)) (q (w 0x25ca2e2c4a308ea 0xf64228894f914e 0x205c27385c50d76 0x1ae42fe85fb10ba) (w 0x1ad435f84a30992 0x131c19b83390d52 0x25dc09886af09e2 0xebc19944f18d82)))) (q (q (q (w 0x1adc35584f7102a 0x17141b584f68b8b 0x118426485d10886 0xa8c22a843686d7) (w 0xbac12e42a38a22 0x1aa435a89730b16 0xa8e151881a84bb 0x8bc225836d09ed)) (q (w 0xbc154839d086e 0x72c0e985090d4e 0xccc17f8307092e 0xffc138811b0546) (w 0x97426884a707fa 0x146426486b907b2 0x17f42fd85a710ba 0x1adc35f836b0d76))) (q (q (w 0xcd433986a90d6a 0x25dc35783370672 0x1b0c09886b10d82 0x4c635784c709e2) (w 0x243212ec4a31265 0xa643f041318262 0x59c059822a8547 0xde4042830e8553)) (q (w 0x13c607683d2873b 0x1a722e2c2990fb5 0x2436187869d810e 0x1124221815f08e5) (w 0x19ec1a083d49267 0x98c21387da8cf7 0x254c2f3894492ef 0xddc17f84948bcf))))))) (q (q (q (q (q (q (w 0x25ee49683d2928b 0x21fa4bec1310d66 0x19ea43fc8170bca 0x179c4be8393079a) (w 0x1acc35782d912a6 0x24b41ea43cd8262 0x1abc1e683410bcf 0x13da098c1310d66)) (q (w 0xafc1bc43cd88d6 0xa9c187800b010a 0x24e421385d0861f 0x13ca33dc4610fc2) (w 0x24a435e493992da 0xe7c1cd826e9253 0x112416989588737 0x83412349598886))) (q (q (w 0xbfc14f88ae92db 0x1202457c37706f2 0x118c221497d88c6 0xd1c19e826e88c7) (w 0xd5c1a8826e867b 0xd46106824a868f 0xdca4bfc4c30d5d 0xacc482439d873a)) (q (w 0x241625b84f48567 0x89c115808303bd 0x144429e81549303 0x17f442e84908a7b) (w 0x261620884009307 0x110a4c3c4b7128d 0xdfc1e749898ba2 0x4c64bf81309317)))) (q (q (q (w 0x263621b844b12d5 0x93a4c7c4c90d5d 0xd0c357424f8602 0x264e15882e09323) (w 0xe723dac29f0f69 0x15fa4cac7b1063e 0xa4c141457f8076 0xabc1ce499785c2)) (q (w 0x26660bf8168873b 0x9c435c83d907f9 0x19d24cdc2e10f6e 0x12c2031c06500c6) (w 0x796248849703ca 0xb824cec46909e5 0x26c4a5499f856e 0xdf404382289343))) (q (q (w 0x73c24949a38172 0x119c27b49a58952 0x21fc2cd49a784de 0xb240bc45998b32) (w 0x1e34224417989ce 0x118a43fc2b90f1b 0x22ec33a42b18562 0x5fc43f801b02d2)) (q (w 0x118e15a84430892 0xde41b8c08506e1 0x9ca4d4c2b50f62 0x12944d5c5370af6) (w 0x203c49b82f905ea 0x4c435486b50d7a 0x15ec17a8536935b 0x11f40b78438935f))))) (q (q (q (q (w 0x15c40958107089e 0x129425384d907fe 0x24dc20982f905ea 0x19cc35486b50d7a) (w 0x1e742f085c907b2 0x17ec28c85fd0b4e 0x26bc13949b18d72 0x1aa435a86bd101e)) (q (w 0x37c49e49af8262 0x104c3ce87a10bc2 0xeca49ec6b90d7a 0x22c44a4896304ca) (w 0x128c361863108c2 0x1b0435b84d30942 0x1b0c25185988767 0x17941d984110fc2))) (q (q (w 0xf2a1d9c6c10b36 0x1acc23183b3126a 0x24f435b83e50562 0x1afc4bf86c10992) (w 0xece09886ad0d66 0x13540f38203109d 0x118e25184eb09ce 0x241c2ccc0ef048d)) (q (w 0x26744a3459b83fe 0x18342cc8209040a 0x166c26a84a105f6 0x17842f784630d86) (w 0x19cc35486b50f3a 0x104c31883370672 0x118e26486b90d7a 0x1aa435a85ef02f1)))) (q (q (q (w 0x10cc251879d08ea 0x258a2cdc6c10d86 0xbfc47948b184ea 0x1ac414f88b10666) (w 0x166c230836b0886 0x118c19b8339066a 0x1afc4bf86c10766 0x1ab435b83e50d66)) (q (w 0x25bc49e436b8262 0xf644d743b38992 0x1ae41d983370672 0x46c1ff44638992) (w 0x7d426a441b8836 0x10e2458c3ff0b37 0x1044240844b118e 0x72c0e986a71162))) (q (q (w 0x17ec28c85e10926 0x17f442e85a708c6 0x132435c83d90f3a 0x1154162843688c7) (w 0x9cc2bd85370a6a 0x118c25384d107fa 0xecc19c83370836 0x17f42fd85a70a32)) (q (w 0x1ae41b586bb07b2 0x19cc35486b50992 0x25fc36086b30262 0x1184279436b8d7e) (w 0xdae1b586ae8767 0x91a22ac4050fc1 0xb34468446381d6 0x9240df882089a3)))))) (q (q (q (q (q (w 0xae41724535848e 0x120215cc0630cea 0x10ac3ed4537859e 0x170c137467584de) (w 0xb9a2e1c4610546 0x11613d87b7008a 0x17b2458c2750de1 0x14dc3ed45ed859e)) (q (w 0x17b62f6813e8a6f 0xdaa479c4610909 0xbe42bf436b9232 0x17ec3fd85190872) (w 0x4c435486b507b2 0x15fe35d86bd089a 0xabc1fe84110fb5 0x1fee17382e504e2))) (q (q (w 0x1ac4483c37f1351 0x1ab4359836b070a 0x15fc47249358262 0xe141c6838b126a) (w 0x1b0c35f86b306d6 0x241c1b5457f8d5e 0x19d2472c1310d5a 0xde41bb82af060e)) (q (w 0x1fec02980dd0136 0x25cc14788a68ceb 0x19d436084a309a6 0x178428f888b0b4e) (w 0x1e743e685fb0bfa 0x1aac26486b907b2 0xdfc35486b50d6e 0xe14358838d0716)))) (q (q (q (w 0x1aec36186b306d6 0xa3e09886ad0d5e 0x19d635b86ab0ce9 0x1b042518339129d) (w 0x147c44585a70cea 0xf643e685fb0bfa 0x1abc14784c90d72 0xe2c1bf86a90d6a)) (q (w 0xdac1c286b1071a 0x1b0c09886ad0d66 0x1afc2bf89350d76 0xa3e35784c70d86) (w 0x18e15c80630f75 0x18c404580e7019d 0xe1c32a837f00c6 0x183409886ad06d6))) (q (q (w 0x39e35986bd05f6 0x26c40f2835d1319 0x146435c84e507b2 0x15c42ee85fb1116) (w 0x1aa435a86bd05f2 0xdac35983830702 0x123c4d686c083cb 0xcc1b482210986)) (q (w 0x14c1728515053e 0x2bc04d86a701ba 0x79435d806301ce 0xbec17c860d0aee) (w 0x17ec28f85930fea 0x1aa435a86bd0f9a 0xe041c1828f0ce6 0x1acc1b583870caa))))) (q (q (q (q (w 0x18e09886ad0d5e 0x25aa073c46112d5 0xb920f2c6f108d6 0x10dc14f835f1296) (w 0xff420884810896 0x14642d381e504e2 0x1f342fd85fd0a3e 0x18c07386bb07b2)) (q (w 0x1ac435f898f0d72 0x4c4356836b051e 0xdac1e286b280c7 0x1784269406380c6) (w 0x796472806281cf 0x1af215cc1330241 0xff420884770902 0x10dc173844b04e2))) (q (q (w 0x147c28c85a71342 0xf643e685fb0bfa 0xddc3d8829f0d76 0x1ab41b5837f06e6) (w 0x263c35c80630262 0xdc4457435d8d7e 0xf642fd85191116 0xdfc1ae81e50d76)) (q (w 0x1ab4031828f06d6 0x1afc4c786b90262 0x9a423740639232 0x200c1b8837283cb) (w 0xf1c031428f855e 0x1aba031c6b306d6 0x24da1aec2e704f6 0xd3c318435f8946)))) (q (q (q (w 0xdc6278806286d7 0xf522bfc79d10e1 0xea435586b706d6 0x18c076806306e2) (w 0x1b0409f835e86e3 0x1ab4031834304f6 0xd7e19a86b70262 0x19ce36084c9126d)) (q (w 0x19d617082cf12c5 0x19cc33a895506bd 0xd0419d86c10946 0x4c435680630686) (w 0x1ac41c486ab0d6e 0xcd41b886550d86 0x130c360435f8d5e 0x205c22186bb04ba))) (q (q (w 0x1ac41c486bd0bf6 0x174449386550d86 0xed416687b70916 0x25441af83cf06e2) (w 0xe2609886ad00c6 0x1ab43db848b1311 0x16a44cd46738262 0x120420886730d76)) (q (w 0xed416689270712 0x25441af83cf06e2 0x1abc03181310d5a 0xdd43e789a086bf) (w 0xb8417280df0656 0xcec1c982af07a6 0x1adc09886ad00c6 0xdc61af86af0d56))))))))) (q (q (q (q (q (q (q (q (w 0xa8613a82a105c1 0x254c35b81310d5a 0xf3c35780630726 0xd7e031835f06e2) (w 0x25a21b8c3550c61 0x2644031435f86be 0xdc43ff89a686eb 0xd7c35586b712a2)) (q (w 0xf64407438980c6 0xb9c1ae82710d72 0x37402981310d5a 0x37c07686550142) (w 0x1aac35b87ff07a6 0x13ec299806306be 0x1bc21aec3750d82 0xd7413183758526))) (q (q (w 0x4c435683890d76 0xf321aec6bf0d62 0x1aac35b89530ffe 0x1bc21c4c06306be) (w 0x16a613182930546 0x4c4356835d0712 0x164c47d435d86be 0x9d4170829f0f9a)) (q (w 0x19543ff837f0d62 0x1adc1ae83cf0756 0x18c09886ad0d56 0xd7648c86af06be) (w 0xdd613185c306e9 0xe541e7828f06d5 0x1aac35b835f06ba 0x18e03181310d5a)))) (q (q (q (w 0x251a098c4e109e9 0x121c23681c5120a 0x13ca098c1310902 0xa64270826f05a6) (w 0xd7619286b70d56 0x1204235833d0d5d 0x1adc355813106ba 0x141c35e85050d82)) (q (w 0x138a19ec5010d86 0x7144ab8947096e 0xd7e240848708da 0x121427981c1130d) (w 0x11fc4ab82448713 0xd7c216838908da 0x1414360833d0713 0x140436185070d7a))) (q (q (w 0x2644360433d8d66 0x25fc360442d89fa 0x1386361806309fa 0xf541e983530ffd) (w 0x1adc35588d506a7 0x1b04270833d0d5a 0x170e35e80630a06 0xf3c3ff842b06bd)) (q (w 0xcf435b86ab1322 0xa643ff897a86bf 0xdaa215c6b70d56 0x1aac215848108d6) (w 0x12d4279436b8d6e 0x10bc0bd89388857 0x1f84223867b090a 0x23f414f86bb1216))))) (q (q (q (q (w 0x250c295858f06ce 0xe9c32a860d0142 0x3b407a837f0ffe 0xdac1ea83cf01be) (w 0x1adc355835f0d82 0x18c19e86ad0d62 0x120219ec5c309c2 0xdd41ae826f05a6)) (q (w 0x4c419286b70d56 0x140436185050d82 0x1b0c1c485070d7a 0x141c28086c10d7a) (w 0xd7e19e80630a0a 0xd7c1b5c9910d65 0x1abc1e6833a86eb 0x1af427086b70d56))) (q (q (w 0x18c1ba86c10a06 0x16a43ff835f0d66 0xdd436085030d7a 0xcf403186b70d56) (w 0x179c270835f0d66 0x242219ec35f0d66 0xd7428386bd0b5e 0x1af428286c10262)) (q (w 0xd7628086c30a0e 0x1184137831f054d 0xd7403142a788d6 0x4c4494435d8d5a) (w 0x1b0c1ca83d301ea 0x18c19e86ad085a 0x13da1afc35d0d66 0xe5435b86ab054e)))) (q (q (q (w 0x1b0428186bd06e2 0x1acc21686c306be 0xa9e19e806306ba 0x18c21aec50106d5) (w 0x1af4098881506ae 0x1b0c35b86ab0a0e 0xe5448c839c8263 0x1acc4698343069a)) (q (w 0x1aac1ae86c30262 0xa9c19e80630d6e 0x9bc19388ea8263 0x1adc3558395051e) (w 0x173405e8376869b 0x23ac44a84b50f72 0x90415b8005128e 0xb844198183038a))) (q (q (w 0xa64149882f0902 0x3b407a833b069a 0xe541e989a9051e 0x140c35986c30d7a) (w 0x4c4360850509fa 0x18c35b86ab054e 0xe243614131867a 0x141c28086c10d7a)) (q (w 0x24b4359428f8a0a 0x1acc1ea8063051e 0x18e0988063051e 0xd92098c18309e5) (w 0xf84224428f814a 0xcf611c84ec854f 0x213a1a6c1470339 0x14521abc41d083e)))))) (q (q (q (q (q (w 0x2a4289435d814e 0xea41d2826e86bf 0xdc61d184f686d7 0xae21bac0b70455) (w 0x8aa0cbc019032e 0x4940d042b982c6 0xad44ca4389907e 0x107619288cc874b)) (q (w 0x10b61bc808506e5 0x132a217c0df0491 0x89a270c3e3093e 0xb3c15e45a983ae) (w 0x92a2e1c449088a 0x91a2f3c1c30412 0x6fc124460d840a 0x19ce0ec82288cab))) (q (q (w 0x13da206c40d0249 0x4e409246758306 0x8ac04182268273 0x2841df80dc8d4f) (w 0x126419184bc8d53 0x12660dd84848647 0xdda355c27d0f89 0x17142f646ad902a)) (q (w 0x1ac60e984928b8b 0x63235ac1f103bd 0x23d43a646b78a96 0x1aee17986188d73) (w 0x68235ec1711105 0x1d12360c10101fe 0x86a361c6cd029e 0x110a2adc18d0ab6)))) (q (q (q (w 0x10ea3dcc4491332 0x1f3e0c687c58b6e 0x11223fdc2710805 0x9344d5480f856a) (w 0x21c644584949067 0x7f2453c54b0315 0xfa444148af83a6 0x70412248cd84a6)) (q (w 0x239608e83da91ab 0x1d0a2f1c5e309a9 0xa5417348fb823a 0x8cc10d49058fb6) (w 0xf4c0d44907839a 0x242e1ec84929213 0x246622282cf0891 0x249e3a382f10c45))) (q (q (w 0x24a603080570c25 0x642496c6bb0e0d 0x47440845478a8e 0x24d617787669023) (w 0x24de36b809f0cd5 0x111249cc38f0795 0x210c27d493d88ca 0x554289853e9087)) (q (w 0x25260dc862482ab 0x1d7400680070ae5 0x6d40d880069297 0x340038678929f) (w 0x3fc0cd49518da2 0x45400680070202 0x66c020895e81ff 0x444a84953833a))))) (q (q (q (q (w 0x2556353895292a3 0x8aa07fc01101fd 0x255e0ad895592aa 0x257e1b683210621) (w 0x13dc27983290979 0x25ae0bf848492d3 0x12f2186c3210619 0x9c04a43219112)) (q (w 0x11a62348444804f 0x12ea444c1ed044d 0xbc42a043218642 0x19ac17d86068977) (w 0xe141c386708a83 0x1c14177873692df 0x1b341c3865692e7 0x25fe230848292f7))) (q (q (w 0xf7628b85a307b9 0xafa4c3c2ef0c45 0x1dba4c4c37d11de 0x82c003498d85f6) (w 0x77c114498f840e 0x266617886209323 0x1cf24c8c87d1321 0x25be4b7865f071e)) (q (w 0x266e31484a30c49 0x11ba4cec4b309e5 0x13cc0b189a185a6 0x269e0f9888909ea) (w 0x91a2e1c1630b85 0x58c22449a99112 0x138626284e09357 0x1aee38386bb0e8d)))) (q (q (q (w 0x184a4d6c40f0995 0x1aec25dc4bb130e 0x98c13283b48d77 0x172e4b785ca876b) (w 0xf8a4c3c20b0495 0x1a9c24f8163098a 0xf8e0098673010a 0x19ce27989a109e9)) (q (w 0x269c12349a183e6 0xc361b6830c934f 0x11f21b6c49f098e 0x3d41ea449f8826) (w 0x26c634c887c935f 0xd9a4d9c20b0489 0x2dc1bb49b5854a 0x26e60a78438936f))) (q (q (w 0x20b43a685050f01 0xf643d585fe905b 0x1fb63f684e88f57 0x66a4ddc1b10489) (w 0xf524dec19f0086 0x98c48249bf869e 0x2706106891e920b 0x263c00680110b3d)) (q (w 0x270e10582070eaa 0x98c47f83a10de1 0x16bc4cc49c58532 0xddc2e549998532) (w 0xa5c01549c786fe 0x272e01f80509393 0x14524e6c39707a5 0x9ba4e7c57700ba))))))) (q (q (q (q (q (q (w 0x96c1f349d18972 0xf961f883e487cf 0x11c24afc08512bd 0x3a4306447187ea) (w 0x179e07785e693a7 0x1342206c01d0819 0xefc49844d184ae 0x182e008860a9263)) (q (w 0x232a2b1c4fd0ac5 0xef447e48cb89fe 0x250e1e0894291fb 0x23323e9c3bf0fa5) (w 0x130c4b148cd81fa 0x55607d815492c7 0x1eb24d3c10f134d 0x13f42fb47ad8a06))) (q (q (w 0x16ee1de85ba8bef 0x213a350c2630d41 0x97c33d43ed87da 0xd5e1f5835684bf) (w 0xc3a33dc3eb0d29 0x454305430f9016 0x7660ec83e28c17 0x1a4212ec50304b9)) (q (w 0x98c12f43e3877a 0x1a460bf846e84bf 0xb0234ac8530489 0x2542427c04906de) (w 0x1405e49518da2 0xf641ff49d58006 0x276615a82e493af 0x7600e84070271)))) (q (q (q (w 0x66c4de817f02d9 0x26f61318878880f 0x276e1f983f50905 0x10c2203c4070909) (w 0x12c17249bd937a 0x277e26883d293bb 0x27863b684130f01 0x5a24f1c06705cd)) (q (w 0x12e22284430096 0x5a6222891908e5 0x34221c0110d81 0x6c40da8115129e) (w 0x34008859488e7 0x1caa360c761000e 0x10f248cc7270946 0xad400d494f854a))) (q (q (w 0x279e236848493cb 0x142016c29d0059 0x19c03e405185ae 0xb5e34c8228853b) (w 0x1a66236832112f1 0x1d8a4bcc0f5048d 0x27a63b0875d0946 0x16543fb84a31295)) (q (w 0x27a4003800d0022 0x1894179871293d7 0x11124f6c77705e7 0x4408249ef82c6) (w 0xfc61f88007001a 0x27c63bd84a30eed 0x2fa29ec1710a79 0x126353822b0092))))) (q (q (q (q (w 0x265e4cb825505c1 0x13524f9c19505c9 0x98449949f58826 0x2282499c25b04ae) (w 0x27428a48a180d6 0x27e605b837893ef 0x26824fdc1bd0339 0x257c27a49a1821e)) (q (w 0x79425e449b8936 0x1220f2c67312d2 0x60c22249fd86de 0x26f424349ff82d2) (w 0xa7c1be49bd890a 0x10e02189dc9403 0x17c627e85f10ac5 0x121a4eec1c50909))) (q (q (w 0x2e44a94a038852 0x1fb63f6849292a7 0x18ea502c4c90c75 0x190c1c8826f0542) (w 0xa860d483930c6e 0xa841c8c3bf0c79 0x281e1e086388543 0x4431742a18542)) (q (w 0x190c0038643001a 0x34003859e9413 0x402505c7550022 0x19fa506c011000e) (w 0x1c2c008800d000e 0x284608e870c941f 0x1faa509c3191065 0x4c00780090986)))) (q (q (q (w 0x197e04f865e942b 0x1f5a50bc0dd0fa6 0x10e23e2c14f0f8a 0x6342a185190faa) (w 0x1d144cc870e8fab 0x53c11586c89333 0x24a44cc87d5028e 0x3dc06489c500c6)) (q (w 0x6a4192826f0526 0x130c1a388d309ea 0x1184235847f09c6 0x285427983f50896) (w 0x68c41284cd048e 0x62a1a3c245038e 0x4743eac4931186 0x13042b481d307b2))) (q (q (w 0x282c1138679029e 0x251c4a581011156 0x454008800d000e 0x12cc25b83f10c16) (w 0x20941a384a107ee 0x9140e081a31146 0xfcc1fa8480868f 0x230e1ec87329147)) (q (w 0x282232fc0ab0cbd 0x82c106820708da 0xd1c26d84f3068e 0x26e428d81fc868f) (w 0x146e0e983d9023a 0x108c163831912c1 0x125c249828b025e 0x62c1ff8403087a)))))) (q (q (q (q (q (w 0x20141ec814f0a36 0x222c2a988c50f52 0x4740e981fd0a9e 0x4400387f88a9f) (w 0x4743224553801a 0x25860068014928f 0x15a22a9c7410aa5 0x1d440068011000e)) (q (w 0x252e008894a9333 0x2716225829f0875 0x1daa453c8a709f5 0x131c3644a15823a) (w 0x286e27f85fe9433 0x63c0c580330d79 0x1e2e3c581fc8d7b 0x62a234c15f08d1))) (q (q (w 0x4743c54a1d828e 0x4ac0f481068f17 0x184383412b87de 0x288608c818e943f) (w 0x155c26a83fb115d 0xfee3ce84fb0bc2 0x19741d486e3069d 0x9221d4c3450e3e)) (q (w 0xc9c1ac4a238372 0x47e08f819e864f 0x18ea512c0ed07a9 0xa4c1ea8a2781e6) (w 0x1c7c37182e104de 0x28ae15a87029453 0x15da516c38d0cf5 0x11221c5c38d0716)))) (q (q (q (w 0x12b41ee42bb8576 0xbbc515438d8946 0xbd40b9845c87bb 0x80428b445d88fa) (w 0x246426a44ad8406 0x1c9c48c86b09457 0x19603288508d63 0x10e2517c0ab0605)) (q (w 0xad42164a31918a 0x28d63df87ea9467 0xb9251bc0a70a11 0x28c450d4a398882) (w 0x2ac4804a1b889a 0x28ee14f82b50e32 0x1b8c14182651451 0x6409c84868507))) (q (q (w 0x20d2514c19b033a 0x245251ec809056a 0x28fe38c88350156 0xb9a520c1bb0491) (w 0x51c0d0883f081a 0x14843e9821f00a6 0x224c27e84fb0a66 0x51c4764a438156)) (q (w 0x250c10f80530c2a 0x13ec29985210fa6 0x290c381889309fa 0x922476c0ab0916) (w 0x274c074805308e6 0x13ec299863b0fa6 0x197438f889309fa 0x20d424588ed0472))))) (q (q (q (q (w 0x6e445a48ed8e32 0x14c1a648b58376 0x1a0a1a6c0dd043e 0x3a41244a438412) (w 0x1974523c63b148b 0x14cc45a834d013e 0x13c2524c4fb0a42 0x27c278c65d072e)) (q (w 0x3cc30684729497 0x3741a6863b00a6 0x1484524871b1496 0xd3638f84fb0a66) (w 0x122c1a684fd1125 0x26fa1a6c6c911da 0x292631d89bf81e6 0x6a440484c50d42))) (q (q (w 0x23b4371871f069a 0x22d4523434d8d92 0x274c2394a4d8e36 0x374124863b00a6) (w 0x14cc5268a4b01da 0x1c7c44984fd09f6 0x1b2411c865d0916 0xe5c07689089127)) (q (w 0x197444981a9149b 0x1b24476834d0472 0x224e45a871a869b 0x18ec45ac0f306a1) (w 0x1c6c39487250376 0x28fc28084fd09fe 0x6d40d8868291db 0x197431d8a4513a6)))) (q (q (q (w 0x23b4528c239149f 0xbec38d48ed83a6 0x9a41c9839c94a7 0xe764048a4904d3) (w 0x13fc5298a4b122a 0x6ec0dc87250c2a 0x23b40e986e30e3e 0x293a524c6c90e4e)) (q (w 0x1c6c2808915013e 0x293e39381d30352 0x13f431d88b50e51 0x293c525839d122a) (w 0x74c371871f1492 0x2944364872711da 0x19721a6c34d0d92 0x1a0c070863b13a6))) (q (q (w 0x6d40dc81b10c2a 0x2ac5258718873b 0x37c1ce8248916b 0x294c30a434d869a) (w 0x23b62138486873b 0xc418e828d0ad9 0x3741e584eb0596 0x16742f780c7018a)) (q (w 0x15842ac85270a3e 0x8e404f838f043a 0x25c2018c5010776 0x7b434140c58372) (w 0x92412381b50362 0xb2e4e68834818f 0x33218ec1ed1049 0x131439043bb8302)))))))) (q (q (q (q (q (q (q (w 0x27361c3828e8a4f 0x2512258c3190961 0x17ec48a888b0136 0x45c0fe4945947e) (w 0x292e0e989149493 0x18ec527c205123d 0x6d4341889314a3 0x7cc27a48938362)) (q (w 0x27d252bc24514ab 0x289c1244a598a06 0x18544f3887294b7 0x81410480ef0d06) (w 0x1cac12482450c76 0x296c38d8893069a 0x270431d434d9126 0x1c94415848690e7))) (q (q (w 0x1e363c687b89057 0xa2c21147b9856a 0x106a211c3ff0806 0x144c28885a107be) (w 0xb4c1374a5b8a12 0x124a52ec485105e 0x168c08383db0952 0x22bc08c85150a26)) (q (w 0x71c30a44a983a6 0x2986101888294bf 0x13b408c81771105 0x14c1bf818d0322) (w 0x29c38c82e506f2 0x241c10f809b0156 0x298e340871d0dc2 0x1f741ff84ab1459)))) (q (q (q (w 0xf5c08e84e909da 0x111c22487210896 0x298c0a38149054e 0x140434086e11476) (w 0x64408e887a8957 0x73452d47dd8916 0x7f41008a60945b 0x13ec2ab811d145a)) (q (w 0x5240a685fd0b4e 0x1843ee8a5b90f6 0x1c7437084ab0e06 0x164c39486af0d02) (w 0x13ec290854b0f9a 0x17f42d3879d0bde 0x1cac38d85010352 0x1852255c4330916))) (q (q (w 0x6440d1805712e2 0x1abc390811d0316 0x29840fe47dd869a 0x1f7408e814d0426) (w 0x1c7437084c50e42 0x8dc1a686af0d02 0x1cac11c865d0466 0x68c52247dd8d92)) (q (w 0x80c08c81fc92e3 0xd343ee84aa948b 0x13ec2ab854b0e52 0x1cac38d85010352) (w 0x3640c844ab8d92 0x1314390811d0fbb 0x2986391814f043e 0x259e0a789670315))))) (q (q (q (q (w 0x152c3eb81a3148d 0x8e432e850109f6 0x259e08c8966948f 0x142430a851101d6) (w 0x1974523805d00ae 0x241c5308239046e 0x1b842558723029e 0xd3435786810e3a)) (q (w 0x140427d85210a96 0x1b240d4872b0e36 0x1f7408c88cc8957 0x245c10d80a7046e) (w 0x13ec290854b120e 0x17c41bf8944948f 0xfec10188cc928b 0x145c08c88ae87f7))) (q (q (w 0xfec1ed85a3095a 0x1c7421989450466 0x53427d85570d02 0xfee0e98a470292) (w 0x291c1fd814f0e45 0x1c9c48c86b103a6 0x1ca42fe885d0956 0x6a4364834d0d5e)) (q (w 0x12ae395871b0a02 0x1843818a3b05c9 0x4bc1ff494580a6 0x14242d1851107be) (w 0x62c0c8805d0a2a 0x7ec0c84a3b823a 0x14440d18a20948f 0x37c10685090486)))) (q (q (q (w 0x1c7437080dd0c76 0x28dc2884a218d02 0x241c3ee82370232 0x14842a589170436) (w 0x25c40c74a6189f6 0x7dc04f865d0a96 0x12324b8c4fb0a42 0xd7428985a30256)) (q (w 0x18ec4b8811d0952 0x1f342c981f7128a 0x217427d85210aae 0x1c8c0a4814d0bfa) (w 0x14040e98a61029e 0x4ae370871d0d02 0x185445780eb1275 0x197451080570312))) (q (q (w 0x4ac11c8233042e 0x155c530814d0292 0x1f3427d851f0a96 0x12ac25f872703a6) (w 0x1b840d4871b0a02 0xd3435786810e3a 0x1e32095c6c90e56 0x1abc291872107c2)) (q (w 0x202451e855f100a 0x1ca427e87f50bf6 0x28f43cf834d0e56 0x13f43fa85fb1012) (w 0x18520fbc72b0e52 0xe341bf81a511e2 0x21d42e984e909da 0x6340c881a30232)))))) (q (q (q (q (q (w 0x13f4340871d0a46 0x15642f7855f100a 0x2414392438d843e 0xf4c1bf841d1196) (w 0x15c30a80f507aa 0x7dc391838d00a6 0x17bc2fd8809106a 0x1c7c10f85590fea)) (q (w 0x22d41a686af0dc6 0x1ca427e86c90256 0x28ec43d41f78e56 0x1a0438e86e10866) (w 0x8cc11b848b0d5e 0x169c27d854b03ee 0x1cac39484fd0bfa 0x22021c6c6c9069a))) (q (q (w 0x1c8c523805d12ce 0x13ec48b854b071a 0x1abc340871d0dc2 0x1ca427e88b5069a) (w 0x8e432e80ed046e 0x4ac364872b03ee 0x8e432e80ed0596 0x4ac39586c903ee)) (q (w 0x1c743708a5a83ef 0x13f40a7848b0d02 0xa9c35082828597 0xb2c4048835147a) (w 0x7dc0a3814f0e46 0x1cac35786e30e52 0x7de364834d0256 0x6440d1811d1055)))) (q (q (q (w 0xe4c4694283831a 0xa9e07a83d51212 0xf52165c3df07fd 0x185407a87c311a6) (w 0x14c03080570e06 0x7da1c6c6e30e3e 0x21d439141f7897e 0x13a417f837f0f62)) (q (w 0x21742f784950ac6 0x86c0d1855d0ab2 0xf7e27e81d30ab6 0x36c1ef823909e1) (w 0x24645308809106a 0x1a0438e86e109fa 0x36e39381d30e56 0xa0e2af88050505))) (q (q (w 0x3d41ea89df05c9 0xe343818615120a 0xa0c029806100ae 0x1c7c39288b50442) (w 0x6b42ad428383a6 0x197430a823900ae 0x298441a8a4d054e 0x36c394828309fe)) (q (w 0x1a0438f871d0dc2 0x1c9c0e9872b0dc6 0xfec42e86b081b7 0x1cac27e87270bfa) (w 0x26541e842839232 0x8e432e80ed072e 0x112422583d70fda 0x202441a8a3d088e))))) (q (q (q (q (w 0x1cac27e89190506 0x1ca2141c72703a6 0x1c8c0a3828310e6 0x7dc35780db029e) (w 0x36e1a686c90256 0x1a0c095c207048d 0xa0e0a7884283ef 0xa9e24984b1092d)) (q (w 0x1c6421d83a11079 0x87a056c0ad0072 0xe3608e821f8fba 0xe340a681491459) (w 0xe36340871d0dc2 0x220a10fc14f043d 0x7f40a681490402 0x1c74370821b148a))) (q (q (w 0xe321e8c11d0d02 0x169c10f83d103a6 0x17f43fa854b0aae 0x87e08e85fb09f6) (w 0x124a1c6c5050a4e 0x168408383db094e 0x5340a4851307a3 0xa0c10d8a4507bf)) (q (w 0x155c1c6872703a6 0x17ec27d87f51116 0x1a0438e86e1043e 0x6a41a686af0d92) (w 0x87e38d87290a0a 0x104c39281c512fd 0x1184215438d8822 0x104c1c687250d06)))) (q (q (q (w 0x1c940e0897e871b 0xe362088413071a 0x1c74370805d1101 0xf7422443e18d02) (w 0x86c3918147147e 0x1c9c2e881d30506 0xfe42fd87f5097e 0x15441a387250a0e)) (q (w 0x1abc26681a90d92 0x1c6c06d821f069a 0xa0e02e8512843f 0xf760ba81490315) (w 0x13642ee8337095d 0x174097851309aa 0x62c0d1894d07c2 0x1b840e682130322))) (q (q (w 0x141424584e50d02 0xf742f2871b0e52 0xe3416541cd823a 0x245a109c48b0866) (w 0x1c8c0a782cb8fba 0x7f425685a30426 0x155c2d383dd039a 0x141427d85fd0a96)) (q (w 0x6a4340871d0e52 0x1b2425f811d0e36 0xd34357821f01b6 0x13ec2a582ca839b) (w 0x84c0a685088427 0x22bc52282010a22 0x13ec2a5855707ba 0x1c7437087290a0a))))))) (q (q (q (q (q (q (w 0x9ca165c1d30d02 0xbbc17c85c10a72 0xe36283840108ba 0x4741c684170d79) (w 0x84c0a7868b03ce 0x169c2e488af03fe 0x17f43ce854b0aae 0xd1c392850709f6)) (q (w 0x73439381d30596 0x1a0438e86e1023a 0x13941a686af0d92 0x87c38d81a901b6) (w 0x734165887a839b 0x1abc0d4871b043e 0x1972109c6c9069a 0x1972051c0a3015a))) (q (q (w 0x18ec441823511f2 0x144a056c1ff0402 0x6340ba83d1014e 0x1a0438e86e101b2) (w 0x13ec2a585fb1116 0x10cc28281d3122e 0x125419b8a2e8597 0x163428881eb09ae)) (q (w 0x1f5c28a850902ea 0x1a0438e86e101b2 0x13ec2a585fb1116 0x28c05681d30a0a) (w 0x1b8448b82cb0e46 0x17ec28c86810e3a 0x28e39381d30a0a 0xf7a056c4a70a2d)))) (q (q (q (w 0x1c9c0e980a3029e 0x222c10981190a4e 0x1b8439485050bf6 0x1abc36486810e3a) (w 0x1c6c0d480db069a 0x1c8426081cd043e 0xc9452e40a3839a 0x1c7c3fe863a82eb)) (q (w 0x28e05180db0dc6 0x13ca06dc3ab07a5 0x15c30a41cd83e6 0x87e25b86728427) (w 0x1f4a165c5b30845 0xa941cc434d80c2 0xe6612f87fe871b 0x1cea1eec0f107a5))) (q (q (w 0x67a1efc781070a 0xbc431243e180d6 0x13fc3a343fb8e26 0x107617787168803) (w 0x2832211c15f1279 0x2fa223c115001a 0x273a22ec011001a 0xd9c3548315058a)) (q (w 0x163c146853306ca 0xe1c2fd84fb0f42 0x1184310448d8142 0xb5c11344958c46) (w 0x129e3ae894a85af 0x185a254c1f9031d 0x8ba255c629070a 0x1aa2117c44708ba))))) (q (q (q (q (w 0xb141b3445d8a3e 0x12be1c185fb0b1e 0x8ba026c04d01a1 0x444b040d18c16) (w 0x7c4305422f800e 0xc00280c08963 0x30645287728007 0x182a25bc2ed0715)) (q (w 0x2bc3fc44d993ce 0xa404940b38166 0x13c617786d689db 0x93e1b3824f06c9) (w 0xd96387844d0e21 0x3400380110af1 0x13c627886c68a2f 0x3400380110ae9))) (q (q (w 0x1d5c37b87a68a47 0xbbc33f45278d2e 0x1566480823e8a73 0x111a2adc14f125d) (w 0x38c32b455d82f6 0x174e08e89d68b67 0x1dd43b783470ee5 0x1dbc4fa87728bbb)) (q (w 0x27d436d46818eca 0x181a354c6d30dae 0x19ca303c0e301ca 0x3bc12446b1821e) (w 0x141c280877a8d7b 0x1b5c0a7876e8d93 0x42c08781c88def 0x1e3603086c68e33)))) (q (q (q (w 0x3a4330809f1285 0x16c30a479f81be 0x1f5e07086608f4f 0x4400680070d0d) (w 0x18140df8a088fdb 0x38c31547f581ca 0x148e3ac85229057 0x89a41ec1c113cd)) (q (w 0x1cc43f64843888e 0x18e417886048fdb 0x220630e822e90eb 0x220e0e180eb130d) (w 0x1812452c0eb0495 0xd9438b48b581ca 0x24be23e82ef1213 0x12aa49dc1bf0485))) (q (q (w 0x3ac22d494585f6 0x24d649a870c9297 0x12a34cc10f0d31 0x9041dd496188c2) (w 0x1b74055873c8777 0x25c6075865492cf 0x25fe36e814f0ee9 0x19ca3c1c7830ef1)) (q (w 0x25ec36549cf8262 0x18744e9822e92f7 0x722117c0e50c0e 0x3a4121461d8306) (w 0x195c05086ca93bf 0x188c226849e93cf 0x242a506c6290c42 0x28863bb876f13e2)))))) (q (q (q (q (q (w 0x17ca516c2ef0e19 0x283430f4a2f889a 0x28fe08084489477 0x145a3e8c7d10319) (w 0x232c39b45178cca 0x213e166884e8ccb 0x142016c1450059 0xee44e64051830a)) (q (w 0x1a661a386989197 0x1752350c2610d41 0x140c24f45d58a02 0x14f607d853c893f) (w 0x8aa018c0e30061 0xf0429849cd93fa 0xee61dc848c8a63 0x5d2246c3bd1369))) (q (q (w 0x3cc3cf417593b6 0x93e1de824e8f3f 0x1d9a1dcc0e30771 0x111a1dec7791442) (w 0x182c42149b582fe 0x27f61ec85689087 0x205427a83cd13a1 0x5ec0b543cd8226)) (q (w 0x27462268744902b 0x1e2227c44f020d 0x2dc114407990d2 0x2886052867090d3) (w 0x2552523c807113d 0x1862499c1631266 0x18a303c6070fae 0x250c31147d79482)))) (q (q (q (w 0x250e06f80f5126e 0x14e62ba85390ff1 0xf3a520c4bd139d 0x6d41254a4d8746) (w 0x297608b89d694b7 0x28ea4a1c0ed1285 0xbec5064a3b85f6 0x1a4c37983ec941b)) (q (w 0xad44ac842c8de7 0x1fe0a0807e94c7 0xdda0b2c1650575 0x15417e42bb8742) (w 0x1ee029807a85fb 0x98c13582cf027d 0x262135c6f105c2 0x28fa532c293052e))) (q (q (w 0xf043824a3f9016 0x3b406d4705877e 0x299e1e6800681b7 0x1cca385c3c10e15) (w 0xefc39e4a69877e 0x1cc61df873094d7 0x1a1a1e0c3c10cfd 0x50403e467f877e)) (q (w 0x29b61df87368283 0x1ce2537c7990e4d 0xefc39a4a71877e 0x1e643da87a2877f) (w 0x1d743aa89e907b2 0x3c009867e8f33 0x43c45c88ea8cff 0x1e8c1d2846e8f47))))) (q (q (q (q (w 0x6a4134839509ee 0x265c51e85c4874b 0x1a8438f86e311a6 0xdca2e2c8350352) (w 0x14da350c2e10656 0x180a2f6c5ed07e6 0x4fc16987db07e6 0xf02169c26b04ea)) (q (w 0x18521e0c00f0026 0xf021f9c725035a 0xd1450343c18012 0x180e40481a9079e) (w 0x1ed60d480f3140d 0xcb619d832d119d 0xabe12b82af0675 0x20260d486a11146))) (q (q (w 0x1d643b187990ec1 0x6a419a82af0ea2 0x6a449286a10992 0x1a823a8c6031012) (w 0x6a43a8880d055e 0xcac3d842af8c06 0xf3c30182af11d2 0x3b44ea42af8352)) (q (w 0x784443432b8352 0x89c0e581df148a 0x10dc0a3825307d2 0x10d44b246a18876) (w 0x9040c68895044e 0x1a8422584850346 0x152c2ab884d0b6a 0x128c26985e90bc2)))) (w 0x1ac357887b09f2 0xfe4428841100a6 0x1cac19a85c50fb6 0x2e2c7eb0e46)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832650),(1,119859250946183),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,13893189767),(14,15637995687),(15,7933032288086968565895),(19,7969898751338826858631),(22,128103306305670),(24,309515236545801054768156917789),(33,13892935819),(34,8634116677871190270156),(36,981896331747737756),(37,8707921672960638042284),(38,8117346603139205382289),(40,130302598029450),(49,11677712430),(50,127007485730951),(60,673512227711312025688995889160),(61,720655664368648207),(63,6826088033726422458510),(81,1753274),(86,1012671526458540489583735668770),(89,8264983604474263158880),(96,9150639005139001606187),(98,11745337489),(99,117659758092448),(104,68916815340722098231640220),(109,16980385949),(115,15200693644017212915800),(127,8412526042313250930856),(128,873792345753075846),(129,873796743799586950),(130,124804368777350),(131,14905419600110310195234),(138,107214464712872),(143,792729753027199111),(144,95668787273862),(145,126455515512999),(146,126455112851590),(149,16711590048),(152,139104596926637),(156,128108541042822),(159,9150670557827942875336),(160,6826088033725415800972),(170,2435231451799768883210),(171,10994736874783114616842),(172,10994736881380184383498),(178,1058470171944280203),(180,9298240006267967209642),(181,1053937981860438154),(182,1053944578930204810),(186,1085489020795371696),(188,517250467903347459517702984790224400875586),(203,11879637135),(212,1835103),(230,139104060121269),(236,1099011912291967123),(237,102266595180690),(238,133053390684339),(239,133052988022930),(242,76473708765688922161709228),(251,1121513966503526560),(265,117657408233487),(271,9335174029561348661420),(279,6346436650215787995169),(295,7017998479299053705295269300813850),(302,114852565094406983399596124),(303,76473487400253688167121097),(308,8929237562002467578061),(309,74962293200719308108980422),(313,179225630408775),(320,1035941177416278150),(321,1823994136123162639),(327,104575551798932480008347677),(334,7637744776267170939016),(336,14832304223),(337,1139543212648243401),(339,921139219441970303187357696050),(340,129205166907531),(341,12175256455500821782538),(342,12175328513094859710474),(343,1089992070801317983),(344,1085496717980852429),(345,1139539913509396685),(348,129205167055002),(349,1139531116342124698),(350,981897982156300426),(351,1053955576194228362),(352,1053962173263995018),(357,1010267275345448851108805279782),(361,41875712501564385193265025757348552911),(363,1053945129088696492),(369,113813011087375),(377,1089984369185931377),(382,101553901269623918823596043),(385,185823505580115),(386,185825116192851),(388,1094495120404332698),(390,995413179554291858),(391,599233709292125307270466224332),(392,1089990970819895442),(398,132503299317935),(400,1117027414004564148),(401,136355885244596),(403,9150688561780017922200),(405,837758051779928159),(406,71032804631087402815512770),(413,8412728726839155589314),(414,114852675792881974466011165),(415,8412692696941886718105),(419,16980582641),(422,10551947481162623344672),(423,8412728726838417309849),(424,136901010129049),(425,9335174022963675021472),(427,2535600816102142132265419658395682),(430,1842008535437951003),(431,1824007881293578267),(434,8855491110951476633678),(437,8412728729037172129949),(438,73753441132047226266411154),(440,139104060448981),(442,120409073991837),(452,1035924132972314758),(453,123315045737123898500644930),(454,109411771653779054783848495),(456,14630977631),(460,42041744306580179925009874519949164738),(461,8412710713539151020189),(462,123159664787569),(466,5132063721132225676123079964221535),(468,1013431426757107740),(470,9335079443521531822237),(471,132506990485703),(473,139104597450987),(474,1135028616763613340),(476,316942876781625930256325296157),(477,6826092539524871831700),(478,7505115550093248009750285254524978),(479,128657491050591),(480,13826023519),(486,9335137989217176010933),(488,549957784193497929607120731413282958934050),(493,194620672491619),(494,123709823328401),(495,9298276025712023183453),(496,932341891634348167),(497,4722848418613416312911),(498,1859799),(499,16242262243),(502,2535581007851665260734022372622370),(504,124806650757288),(505,1080981567977168943),(509,1089984369185931361),(512,1080987064529297504),(515,8892384588107202551974),(518,13356040359),(525,1612355193965133865),(526,1135020364117450849),(528,13282160193960348811304),(529,1085496717980688557),(533,139104530301109),(534,120960977551507),(535,1441825),(536,1117020816129196200),(545,4624869764775942602002249773301894),(547,1026919682631098536),(551,1000289707918863523600560095266),(554,1139543212648358115),(557,16174547089),(558,1932094270068727822),(559,13429788193594314162220),(561,12349317265),(564,1139539913509134509),(567,1080994218401956012),(568,1135037413930541228),(569,1026919682966675598),(582,12765628834750780792858),(586,9335119933581074186256),(588,16175169711),(589,9335169527059689398427),(591,13577348635934797389872),(595,1089970077414260850),(596,1360118426768891918),(597,9298140877039728304144),(598,15089981642828732006434),(599,4722803383716654194714),(600,1103507265045233832),(603,123315045737123898500702274),(605,131955220938849),(606,1117027414004367540),(616,1026942225639629000),(619,4722911482202540408888),(620,76473450448188506404946088),(624,614092012926716688527108096178),(630,6789163015433339699345),(632,1080977172749623354),(637,28992077918),(644,213859441065994),(645,120410415939723),(646,216058464321546),(647,218257487577098),(648,14315123789751604543522),(649,222655534088202),(650,224854557343754),(651,810742502202245148),(652,3416427),(653,34760602292582298973306927),(654,3481969),(655,3514655),(656,3547451),(657,1080962878159519856),(658,3514641),(659,594245071879327059109264850984),(660,3383583),(664,576504185160417297),(665,3547423),(666,842261101517348988),(667,1135039612953886923),(668,8855446074956612452486),(669,1008905283315695662),(670,247606446115881703097323814922),(672,1080949682140356636),(675,4722789847075960176654),(677,3547439),(679,19940752691209069401735408180678557743),(680,983142),(681,1008905284121591904),(683,3547447),(684,57495520299320238845096499909224529946),(685,11585037213481465954351),(686,1026919682966642856),(689,14020088512500852293692),(691,3350845),(692,1035908187906162790),(693,1974441),(694,30226244885683271100547082),(695,14647165200672710262850),(696,14942313105852063088706),(697,1089951383434608754),(698,1080944184179867760),(699,15052993570294320398402),(700,702641815480746012),(703,38690090848697360352739384),(706,3514703),(708,3187027),(711,3416411),(713,3514715),(714,1116972981198831736),(716,12349284497),(717,113643749955257345633574951),(718,3514721),(719,1053922586415644778),(722,3383655),(723,3449191),(724,133603213615274),(727,16175136913),(729,837755299107913761),(730,3383667),(731,2973999),(732,1612345298024710191),(733,32342381650910976496230442),(737,71032730812578761746538634),(738,1544936613108165712305999736309343808201994501636137672778),(739,15705358563),(741,1135030266030686301),(742,134702725243050),(744,16242229475),(745,13208386729564038815791),(746,14020088509751603503133),(747,287236849347507371761057022026),(750,1053910490579599466),(751,136355079839911),(753,14056995511447220715576),(754,3449209),(755,11342651537),(757,563003285842886688),(758,76171477306278366437531848),(760,4612231017210527318076),(761,4722929496601989464156),(762,129207784136843),(763,4612231017210527285304),(764,132503567728809),(765,27918336094),(766,28186771550),(767,28455207006),(768,136355549806721),(769,14765637727),(771,123155772473377),(773,1026919683100868776),(774,12148015257),(782,8855504605810728960144),(791,83572682735750),(809,123708816752797),(810,11611144337),(815,119857236893723),(818,940906973449409311594649436220),(825,1139544862251368620),(826,139102986313901),(828,837749804301860922),(829,2454431560583041301546289728946210),(831,119859854753887),(832,7626800101776696917023053826572344),(833,117659825176744),(835,981864992377716826),(837,1507377),(840,1080994218401956011),(842,136351254421656),(844,139104463233197),(846,14161502355),(848,60153854955464076949913994549587951663),(850,1135006073687965820),(851,12550750355),(852,7626800101776549144912080545464376),(853,118211392708743),(854,76472970792326687394119834),(856,1139544862251368629),(858,134706416214162),(859,1950085030084952078),(860,896344759033901351275193958474),(861,131956429406352),(862,11812413585),(864,1116991675178483832),(865,8634085135073625366571),(868,138554572284001),(886,76473708761179824573751496),(888,1053962173465329862),(889,4746393366420488496021469271588904),(891,8855491099955487432747),(898,14631419999),(901,15369617503),(908,1080963428250927248),(920,15369715807),(961,1117024662808625249),(962,1117024664017289336),(963,196819561537571),(964,1360113478899417105),(965,3800281508254312685610),(966,927843781712404495),(967,9150621011627119288416),(968,783720353071489158),(969,12550815771),(970,1008908577555570715),(971,139103322202272),(973,1035947773545725979),(974,27717009502),(975,86444136643141245315014673),(976,4722803383716721393696),(977,76473708765680674818171053),(978,1080990364070625377),(979,963849490396471311),(980,3481959),(981,38689869460746878073749542),(982,4464634545523806421080),(983,15200693644017212915768),(985,15839617219),(986,13825744991),(987,127008023109834),(988,8670987648569691291822),(989,118211392684167),(990,113813078196363),(991,13892804747),(992,120960977592459),(993,129206509478030),(994,32644945066125572801159182),(995,1058448728514674830),(996,1360143715536330794),(997,12550619179),(998,28723642462),(999,32644945066119525420056590),(1000,28411527860067136100843534),(1001,1288079525166710798),(1002,287236849347309189185243791398),(1003,132501889335342),(1004,981898531575742554),(1006,1360112928808026139),(1007,139104596893867),(1008,139104396075240),(1009,15101296793),(1010,1139543212648317130),(1011,981863891188064346),(1012,123708548317337),(1013,117657543196806),(1014,981883686357368922),(1015,132503500562592),(1016,3449143),(1017,1058466322848465038),(1018,6641625096038661234721),(1019,1134987379708313724),(1020,1008886590141939808),(1021,1612398074918617126),(1022,1139536065151385753),(1023,9335079445721964413122),(1024,139102986281120),(1025,1139531116141191322),(1026,3481903),(1027,107214867234971),(1029,14765744323),(1030,16980418780),(1031,1058470171944542378),(1032,4722830405311532490766),(1033,11745468576),(1034,1053939631262097546),(1035,3416445),(1036,1695939),(1037,14315123807345938333762),(1038,1139513522478481561),(1039,2072805),(1040,842274846687830140),(1041,102816686686381),(1042,16174743727),(1043,127008023109774),(1044,118211393167502),(1045,85772108308513),(1046,138555109933185),(1047,132505715417264),(1048,16174653600),(1049,3689727159996663791687),(1050,14631485535),(1051,990912328639307915),(1052,136354072559711),(1053,13208413754460270542886),(1054,16980517037),(1055,96218677321870),(1056,8634085096041432768608),(1057,1026923531458674856),(1058,132506990731465),(1059,1044962122311188519),(1060,1117019166458519654),(1061,1035930179346415643),(1062,3383659),(1063,128657693171867),(1064,127007485706375),(1065,136351858401432),(1066,2039910),(1067,118761684885575),(1068,138552827355238),(1069,1090003058870198289),(1070,3449203),(1071,136905372336297),(1072,123156108025952),(1073,1035947767102824487),(1074,68916704763853643288092819),(1075,564566854535789587791952896143),(1076,120409074057373),(1077,16175169585),(1078,12550750259),(1079,1058466323385409690),(1080,1878064824006098994),(1081,16711950550),(1082,113259899388001),(1083,16107061360),(1084,1135037413930401964),(1085,933990),(1086,102816753819802),(1087,129207784562827),(1088,810742502202146832),(1089,136900540342417),(1090,2170465435547780508135757516701730),(1091,32342455320772238196957224),(1092,102816753819818),(1093,3416435),(1094,16711942240),(1095,16712089714),(1096,2039922),(1097,14362747055),(1099,16175136943),(1100,113810661818503),(1101,13651153631026661179442),(1102,8633913992245169733770),(1103,14698438810),(1104,113811198918791),(1105,1974501),(1106,101166882201745),(1107,4722789847626051567654),(1108,9298086821201158496334),(1109,1139543212648317098),(1110,139103322202328),(1111,1396179110363332646),(1112,8634058129426230116553),(1113,990912328639144083),(1114,83572548182049),(1115,117657408774241),(1117,986406529451647123),(1118,139102986346675),(1119,626466576730762746629197480078),(1120,118211393175753),(1121,8486484121854260568154),(1122,3481963),(1123,12550815787),(1124,1058466323049865370),(1125,12765583798204147130397),(1126,445884953365118986),(1128,8412710712439907877058),(1129,9187505493132019597506),(1130,16174743725),(1131,8412728728488423030978),(1132,8412728729038447247554),(1133,1914089222441615402),(1134,12349341745),(1135,136904298913952),(1136,136351522750616),(1137,9150598488137598763160),(1138,1594332548849590311),(1139,128108205777056),(1140,129207314800838),(1141,139104597319899),(1142,132506654941360),(1143,120410617782426),(1144,15101296785),(1145,139104396075184),(1146,13356005721448725102666),(1147,136905372786864),(1148,12349317273),(1149,1035951066040360999),(1150,12765628834750780792861),(1151,9298244509318241878237),(1152,12765709902292852490266),(1153,3911061066183835140106),(1154,9298244509316563935374),(1155,1414199006430928938),(1156,9298240005716868702286),(1157,13651113095330943262770),(1158,1089988771796639931),(1159,101166412464273),(1160,38690238350587407785787421),(1161,1053937981860438159),(1162,4722789854223926706202),(1163,4722789853673566847002),(1164,1135040161366614133),(1165,132506252026009),(1166,1507361),(1167,15101001881),(1168,9335151504965538218178),(1169,15101264025),(1171,1080987065535823951),(1172,113259361722383),(1173,13208413754460270772294),(1174,1008919575893254240),(1175,61149599567608198992587028488545640496),(1176,1558296054712582203),(1177,9298240006265349996719),(1178,1080990368231374945),(1179,1080966175620202523),(1180,871548477895258300936769241117),(1181,101166680899729),(1182,1085496717980573866),(1183,15101239456),(1184,15637807273),(1185,86447051553013548121456719),(1186,9298140877040802078813),(1187,126454038126631),(1188,1089968428347703312),(1189,16174522513),(1190,1441849),(1191,13355924648408021327914),(1192,837768498281513018),(1193,66195846802871445708161179),(1194,873801143859667114),(1195,873801143859667117),(1196,9298240006267967611082),(1197,9298240006267967471818),(1198,466993),(1199,133055739748507),(1200,76473450479738993033724076),(1201,1085497267870949576),(1203,1135026965348057115),(1204,1139547061408858292),(1205,132502963724459),(1206,16711418009),(1207,1135026963334570077),(1208,11611119761),(1209,1080983771161567322),(1210,132503500488849),(1211,1135039612953878729),(1212,15101001873),(1213,8265123232005697019962),(1214,132506923630797),(1215,9298212957725321977899),(1216,133053457793194),(1217,4722888963654916227154),(1218,1612416766616059942),(1219,136901010202784),(1220,8634062630277010899082),(1221,15101263965),(1222,1080992560543703057),(1223,1121521663957368967),(1224,1089973926577258642),(1225,129206509478086),(1226,599234011523580212577161568458),(1227,1035947225669820618),(1228,1035926881885814886),(1229,9298248963432396005392),(1230,139104933011692),(1231,120410416398475),(1232,1139542662825058485),(1233,120410080764051),(1234,1666400589322141749),(1235,9335133468024087371936),(1236,102816485294240),(1237,1058470170803527855),(1238,74962330085198056981577894),(1239,15101264017),(1240,70729060363004822636822699),(1241,16711549097),(1242,1067478468093370536),(1243,990912328639144093),(1244,13355929156955920621615),(1245,12349464749),(1246,623996742093032377854448730280),(1247,1026944423790395545),(1248,16711950489),(1249,1121524962492252266),(1250,1630433370859986986),(1251,9298167934925336166493),(1252,896308694488260742),(1253,918845935957803149),(1254,995407130629849244),(1255,1139544862251368625),(1256,8634085101539662078048),(1257,12147990681),(1259,13208386729564038815782),(1260,129207314800782),(1261,16175112368),(1262,16175169705),(1263,101166882201753),(1264,9298276032309361516649),(1265,113812742463633),(1266,129207314800775),(1267,981886983817609243),(1269,76171477310752275358351477),(1270,1090003065044598898),(1271,1062978719843836079),(1272,9298249016208954138736),(1273,932356185419800747),(1274,113643749955257346237980728),(1275,1842008533760188443),(1276,990912328102273181),(1277,1085463728873414798),(1278,69518621698681124309262435),(1279,9298240006267967250602),(1280,120410617364555),(1281,132506654736553),(1282,1892504),(1284,98967590600856),(1285,1053941280395296874),(1286,500937519657846347408922769385158903341104),(1287,927840490828922958),(1288,1035941169227751463),(1289,35364769946384300396576839),(1290,1117019159478525991),(1291,86446239585475346231984142),(1292,16308977722),(1293,4612194984015730294826),(1294,1360181098931675174),(1295,1008919572671488015),(1296,9297861642867312123931),(1297,11745362065),(1298,15101264029),(1299,15101247649),(1300,1085493965846077610),(1301,931007080798429660734693376056),(1302,1035941171577012321),(1303,38690238436166247341867100),(1304,1914089222441812010),(1305,1058466873409659027),(1306,963884130113831046),(1307,1751936542890541083),(1308,1067482318196007054),(1309,500937519657846373401418218439640974368816),(1310,129206979223647),(1311,581900130890490747562029564038),(1312,626472622208523650350869545137),(1313,963872037163860121),(1314,1396182408294162473),(1315,120409610993820),(1316,170435509944370),(1317,4722884448507866341402),(1318,139103322177749),(1319,15100977305),(1320,15101247669),(1321,123159664533521),(1322,139102986379445),(1323,139102986346672),(1324,13872496542763753201720),(1325,101166815191200),(1326,13208620921142909927527),(1327,132505513893904),(1328,21270183481375530474336862734947532834),(1329,76171182131347190535807123),(1330,905332938857717908),(1331,5132046385739660463315893341192327),(1332,126458467762271),(1333,138553095848031),(1334,131956025983071),(1335,4908873000203914869341479735328842),(1336,133055537627231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17242ab884d0d41 0xfcc208847d0b9e 0x1ac00c86af081e 0x13e4428806504fe) (w 0x1c8c392844d07ce 0x194537872080cb 0x1fac19585c50e4a 0x202c4698729066a)) (q (w 0x1c8c395871f04d2 0x20dc0d483d3055e 0xdcc14f83770c06 0x19615780a31166) (w 0x28c032831f1219 0x28f44ca4065855e 0x10a4533432b8c06 0x9fc00c840f084e))) (q (q (w 0x1e8c1f384cb10a2 0x234c1958065074a 0x1c7c0d482691016 0x28a1b9c603055e) (w 0x1f041b987eb1166 0x26b21b9c603055e 0xa4c41782e7032e 0xdcc18f83590532)) (q (w 0xcac1f38065074a 0x1c7c405834f11a6 0x6a430182af04d2 0xe42032c1a9079e) (w 0x20d40d483cf068a 0x3cc1c8406580ca 0x2433f42698352 0x1962638064855f)))) (q (q (q (w 0xf4c18fca270351 0xf52032c0650352 0x1c2c19d81a90f6a 0x1940d483930782) (w 0x6a41a282a08657 0xe4c4df82a086b3 0x3cc32143738352 0xd641ea881906e6)) (q (w 0xcae19581a900ca 0x6a4195831f07a9 0x6a41a782a0863f 0x1941c9871f063e) (w 0xa8619586e30352 0xb8218fc19500d9 0x124c14f81f50ff6 0x169442685b511ea))) (q (q (w 0xf6427c84e70bde 0x704223432b889a 0x21fc18f844886b3 0x1edc1668044863f) (w 0x20d403282d3008b 0xb4e15087310e0a 0xb4c13582750ffd 0x1cc438280650352)) (q (w 0xa8441a84c9055e 0x97419585e285a7 0x1941bf84f90946 0xcae20982a10e0a) (w 0x29ac3ff83a71161 0x20d403281a90656 0xefc15787310e0a 0x20e41698a6d0542))))) (q (q (q (q (w 0x20d42648a6914e2 0x12422442d38542 0x9a613483d48657 0x1cc41f282b10676) (w 0x6a43828835055e 0x134413443738542 0x1940d487ff12b2 0x19615082af0e62)) (q (w 0xdcc032834104d1 0x20d40d483e505a6 0xa8441a84c70542 0x19615088350986) (w 0x41a0d4c44d0de5 0x1943ce42698836 0x140c27e877a8543 0xb4e510873c855f))) (q (q (w 0x1de21b9c6650e69 0x18fa1c8c4fd09fe 0xbbc3664393916a 0xefe07a8248874b) (w 0xec613182650761 0x151a1e0c1c5130d 0x1e1a1f9c065023a 0xabc3c044278826)) (q (w 0x10a64e88746855f 0x25227cc20914b5 0x140c38845478116 0x140c3b745a58e2a) (w 0x141436045b58ee6 0x7140e085c58aa6 0x178e07080148b9f 0x53c06085050e89)))) (q (q (q (w 0x17a6032821100c6 0x180e39d85050e59 0x19963b585030ecd 0x19fe06f8a230725) (w 0xf52350c3410ffd 0xe4415746f3868a 0xe4603083f2855f 0x47a382c11d0c3d)) (q (w 0xe9436b411f836e 0xd9421c43a58d8e 0x1d321b2c7170e1e 0x8244ef44298852) (w 0x1cc60b081008e17 0x1d9a3a8c1a31439 0xe443b34763823a 0x1b24200874c8723))) (q (q (w 0x17f603285fc8803 0x1a523ccc3370a4d 0x207234ac673139e 0x1e7641281bb12ae) (w 0x182a1acc1c506b1 0x89c4aa81d7036a 0xf2a3d1c81f02c6 0x19406e43cb80ca)) (q (w 0xd9e032836681bb 0xda21b1c06506c5 0x19416e436980ca 0x1e8603287a085bb) (w 0x135a2fbc0650bed 0x19427d44d780ca 0x17ee03285fa89f7 0x17fa3d8c0650f99)))))) (q (q (q (q (q (w 0x1942eb45ff80ca 0x1ed603289168baf 0xa3a031c06500c5 0x1943d5428f80ca) (w 0x1f0603289828f57 0x17ca3d6c0650f59 0x19450b45f380ca 0x17c603285f08f9b)) (q (w 0x286a3edc0651229 0x19453047fb80ca 0x20d603288a69013 0x12ba408c0651021) (w 0x19452544af80ca 0x1f4603287d0906f 0x28ba2bfc0650afd 0x19449c483980ca))) (q (q (w 0x1f5e03287d6909b 0x1ec2032c0651221 0xd1c3bf445d88ba 0x214628385010eee) (w 0x42409d84710911 0x21ce26188728913 0x209244ac0190249 0x640ce896b131e)) (q (w 0x217c47b89db024a 0x3fc10388248033 0x217c00c819b12d6 0x82c10380fe8033) (w 0x217e26180a28417 0x2602453c4c3144d 0x2602458c245040e 0x56c34148b5821e)))) (q (q (q (w 0x9144d988b1040e 0x3c607886f29163 0x129a45cc09f01b9 0x90c467c209040a) (w 0x23448784a691a7 0xa44e984a6811b 0x233c04688cf0126 0x13b4253402992e2)) (q (w 0x1894014866c811b 0x192c06f80e501c6 0x13b629984fa8053 0x19b247ac2a10bdd) (w 0x6fc329862501c2 0x1d741a788cf01be 0x192c01487490dfa 0xf5448e80df0492))) (q (q (w 0xa6014874901be 0x1ed21aac355135d 0x6b43c44653829e 0x1414428877c8f13) (w 0x23de1ec877290a3 0x110a15ec2cd0579 0x142221c00d000e 0xfe172807d007e)) (q (w 0x10c16089f302d5 0x22244c0404382f6 0xb060d0806280fb 0x1f5608e81d30fa9) (w 0x1bd2187c395061d 0xe541cc47b38f66 0x3c00980148733 0x243e02b80dc921b))))) (q (q (q (q (w 0x13ea488c1b312ad 0x23d427449158aae 0x21c643885fa91eb 0x18ea48bc21301b9) (w 0x247606f8247040a 0x247434181c30491 0x17fa48ec0df0caa 0x39438d48db91b6)) (q (w 0xf4a492c91d0c2a 0x30c49280df0752 0x30e49280df07aa 0x185406180e10cb9) (w 0x2672061c63b123a 0x1a0c2ae89810306 0x13fc394872b040e 0x4ec051871f0a06))) (q (q (w 0x24761c283ca8753 0x24960ad81b112a9 0x17fa49cc2070489 0x13fc47a4957918a) (w 0x22540cd48f5889a 0x1ea42ff4895833a 0x25ae077863a92cb 0x247c38d4983848e)) (q (w 0x260c30a863b05f6 0x261e04381de9307 0x263e1ee83550ffd 0x20844cac0ef0ca9) (w 0xbec3fe871a933b 0x1c7c371899d0c2a 0x28c4c1863b09ca 0x47448a81fc933b)))) (q (q (q (w 0x9244b58614922b 0x1abc41a81a3035a 0x26b64ce872b09fe 0xe724d9c2051485) (w 0x20421cec0f301de 0x19540d189d18426 0x2756357839d0492 0x275439084c500f9)) (q (w 0x28c4ce872b09fe 0x26b24cec9831366 0x9224cec99d028e 0x131403e855d073a) (w 0x8244ce811d0e42 0x260c357871f040a 0xda21cec63b0146 0x123e152894f091e))) (q (q (w 0x253e12e89c10e51 0x204c4d389c103c9 0xdfc3f1498381e6 0x11d44c1872b129e) (w 0x288a3f1c48b0e46 0x1f8c529861501de 0x17bc1ce80a30c76 0xea412347e38542)) (q (w 0x1c6c39488b1114e 0x28c1ce85070a06 0x9121d4c48b0fc6 0x25ac51147e38412) (w 0x1c6a458c8b7073a 0xf4a45bc8b1144e 0x15740f981d906da 0x92411482270276))))))) (q (q (q (q (q (q (w 0x1c6c45b80c7048e 0x1c9c26285c71162 0x28c1ce871f0752 0x5a424e822686db) (w 0x24940b184750f46 0x28c371839d06da 0x14c29980dc8753 0x102c24987c70bb2)) (q (w 0xfe41eb80c310b2 0x89c0e582b90136 0x24940b1847502d2 0x24940b485d10dc6) (w 0xea40b187270dc6 0x28c23a839d06da 0x102e20587c6893b 0x10405f839514a5))) (q (q (w 0x27342058448817f 0x6e430a86a7017e 0xae406486e312aa 0x2fe0b18227018e) (w 0x2fc2e889cd0891 0x31c24e88bd0192 0xea415c82271302 0x28c1ce836d02c6)) (q (w 0x31e087821e817f 0x13ca10fc09b01b9 0x7344b4436d8b9a 0xea647687fe873b) (w 0x1c94371879d0c75 0x1542205c0a3017e 0xa843d7449d87f2 0x104441281ff0b8f)))) (q (q (q (w 0x13f448c8893090e 0x1cac05f8725093a 0x10442e3449d8816 0x6ec39584fd090e) (w 0x1e760dd8a288b9b 0x1c940dd894d0b99 0x9122e6c40b017e 0x6ec38f815b0416)) (q (w 0x173439487a38f3a 0x127405f87250146 0x1c943d180a28b9b 0x17342518729017e) (w 0x1c9c205872b093a 0x127620284808817 0x2fc392845507cd 0x127439244558ba2))) (q (q (w 0x245a24ec5d1017e 0x246424985d90a66 0x26c0e581c70e52 0x8ac11382450982) (w 0x1c94061843f00fa 0x102c3578727017e 0x11541f385d107ae 0x1c8221fc49d0146)) (q (w 0x26c48b4455908e 0x16c52f449d8186 0x51c2e6c1a3031a 0x2fc39288ab11e6) (w 0x1e8e20586af087e 0x7fc1038a2b0e51 0x10444a08683048a 0x17842e684870f5f))))) (q (q (q (q (w 0x57c27d854b0542 0x2fc39280a3028e 0x1abc27d854b0f46 0x1eba423c7030816) (w 0x204422a47af88fe 0xb7616e8271031e 0x68c16e85af0f4d 0x111414f87af090e)) (q (w 0x1e8c423893d0892 0x1ec42f0854b0b0a 0x2fc39282a109f6 0x102c3578703087e) (w 0x63c08c888685bb 0x1854341805b03c2 0x7040e381c50b9a 0x1c94370871d0346))) (q (q (w 0x1abc27d854b017e 0x5fc4c044558816 0x121c24287af021e 0x1c8c05f872508aa) (w 0x1c0c16e82a10bc2 0x26c410744558146 0x91440e807d0286 0x161634c8347090e)) (q (w 0x12760a3849d0455 0x11542c281c70b9a 0x152c05f87250146 0x1c0c16e84fb0a66) (w 0x28d216ec40b0d5e 0x244c22ac22b0d4e 0x28c29b82e50036 0x12040c182dd0816)))) (q (q (q (w 0x10cc05f8725090e 0x103c0cb82e68037 0xf340218454832f 0x132c0cb827704fe) (w 0x1b8c0e283470d06 0x28c2438183087e 0x2fc392848108d6 0x6e16e84330036)) (q (w 0x16bc26089d10e41 0x1c9424381a30d5e 0xb92021c40b017e 0x1fac3538441063e) (w 0x21fc265819704fe 0x6c39180430b5e 0x120416e843f0146 0x6e05f8725090e))) (q (q (w 0x1ca420889190b8d 0x6c12281ff084a 0x1612021c0bf0e4a 0x28c242804308c2) (w 0x10e20580bf0e4a 0x152c26a82130951 0x1ca415084fb0bc2 0x12842798918832f)) (q (w 0x68c23f81c7032e 0x104420586af0086 0x1c9400d84250e52 0x25942e94043817e) (w 0x22aa0cbc7270e46 0x1eba109c8f30ea2 0x1d44222427788ca 0x152c1098277090a)))))) (q (q (q (q (q (w 0x65c15084fb0bc2 0x10440218721023a 0x1abc05f87250036 0x7da00dc43f0816) (w 0x1c6c45388310782 0x10e27e85010e52 0x1ca42828a510e35 0x1c94021872b068e)) (q (w 0x26420cbc01b017e 0x5ac122800b008e 0x1a0c4c08461038a 0xd1c34c819712d2) (w 0x102c00d80430e56 0x6e05f87250146 0x2fc392856b0d05 0x2fc41e8724832f))) (q (q (w 0x13840ec830c83ef 0x13d4023846102d6 0x12d4113822909e6 0xd1c0fb819703ae) (w 0x6c05f87250dc6 0xa9446d40478146 0x7de4fb80dc832f 0x7f40e588c707e5)) (q (w 0x642109c11d0fe2 0x84c2a2852d093a 0x15c2628721023a 0x3bc48886150d5e) (w 0x10c00d86e31366 0x2fc39280470e56 0x91431d81ff0146 0x13b406e42138492)))) (q (q (q (w 0x21ec08e883484ef 0x1a0c0eb8227028e 0x6ec031427f8382 0x122c0e2827e85bb) (w 0x11c39580430036 0x68c05180bf0e4a 0x6e10988930d5e 0x15b2021c2051049)) (q (w 0xa3c4988315006a 0x147c06e8593095e 0x1e84146809f0f62 0x28e16282aa808f) (w 0x924123813b0ab9 0x84e19688ac817f 0x134213fc4a30be5 0xa3e17282e70526))) (q (q (w 0xaba149c0f30c91 0x1d6437c83430d42 0x1d1c39283d307aa 0x792149c7470526) (w 0xa3c1ea42ab9342 0xc7e4ab843c861b 0xcb639b80ab0dad 0x1802205c4c70e35)) (q (w 0x109625f882d107a 0x10fe41686990c01 0x1d0c22ac4c90e35 0x122c45a446587b2) (w 0x26e40e08428893b 0xc842fd84f30a32 0x1274366810f087e 0x1d14245818302f6))))) (q (q (q (q (w 0x102c3a44321911a 0x1d1a190c3210817 0x1f2421a849f0382 0x12fc262874b0e86) (w 0x147440284650e92 0x1acc19081a30bfe 0xf643a144a98e8a 0x109421f87490982)) (q (w 0x1acc3a283210952 0x25342a743218362 0xf6439f86e70ff6 0x136c1224425829e) (w 0x120c26e82448953 0x22540a387fb0e8e 0x13cc3a6842500c6 0x13043a183d9099a))) (q (q (w 0x1acc4a6851a884b 0x1094225817f112a 0x42426087430952 0x112c4dc86b2884b) (w 0x1d343ef84f30336 0x146424984a10946 0x74c08b84651116 0x155c12281ff115e)) (q (w 0x10fc3a585fb09f6 0x122c3a28321084a 0x109424e86cc884b 0xf642148438884b) (w 0x146422a8743090a 0x51c0bf89690bf6 0x122c446843f084a 0x102c1908745021e)))) (q (q (q (w 0x102e0e987b48643 0x109612489a70e31 0xe7403e813b1369 0xe761248247084a) (w 0x109602b81ad1021 0x22ac4b0817b11e5 0x10fe413872682f7 0x115627e88910ef9)) (q (w 0x1d24232c0f30c95 0x2e434e89888907 0x71425344a98016 0x15c3e844a78382) (w 0x67409987c6897f 0x10fc3b4413382c6 0x91c0f680be898b 0x25c14d88d089b7))) (q (q (w 0x6cc30544dd8126 0x146e23087b289c3 0x272a296c8410e85 0x6e425d42d185a2) (w 0x151607786448977 0x153e36e88b90ce1 0xef22aec4ed0fa5 0x17f428e885d1476)) (q (w 0x1414366451d8bfe 0x1b7a060c0c10bd2 0x74243456d9032 0x22f406489cc8b0b) (w 0x1a422e3c2270456 0xb9442784f7059e 0x67c23981f10452 0x173649281630ce6)))))))) (q (q (q (q (q (q (q (w 0x1b02259c4b3139d 0x1a92291c5230a06 0x1dfa2f4c6c109fa 0x27c25f445588aa) (w 0xc9e19384f4897f 0x1ab230ac4fd0e29 0x26d2183c265060e 0x1404426469187ea)) (q (w 0x1abe280891c8d43 0x23fa136c26d060d 0x228c09f43079146 0x50e0a18488827f) (w 0x20e208ac1150885 0x1404032444389fe 0x12262828a0c80cb 0x15fa28ec5050a39))) (q (q (w 0x13f413f457f8a06 0x1a062da868084ff 0x14721dcc5050771 0x81400344cd899a) (w 0x3a405f451d8412 0x214c41146b393a6 0x19bc04f86da8d83 0x188a381c9370a06)) (q (w 0x1cf238dc6270a06 0x189a38ec73b09fa 0x1b72390c62909fa 0x19ba394c6db09fa) (w 0x1c7405282d309fa 0x1cae40f884285a7 0x20041d18a410491 0x19bc281866a8ea3)))) (q (q (q (w 0x1b5c28186da8f47 0xa4e36482928f4f 0x1b2633884ff0cd5 0x182a3d7c0f512e9) (w 0x3a440947b3917a 0x6be17881ae8fa7 0x3720aec15d1129 0x1ba3e6c7cd13ce)) (q (w 0x11a3efc0050016 0xcfc2a34047870e 0x6de0db84e08a8f 0x181a270c06b0f75) (w 0x47416047bb93a6 0x12dc1e54801822e 0x9d43de88c0896f 0x204e264801a8f7b))) (q (q (w 0x15e240cc44b027d 0x2400780130bc6 0x208e261801a8bc7 0x20e626384bd09e5) (w 0x19d41d18183021e 0x20c438d41839046 0x197c4f343a38caa 0x72607a81c88cbf)) (q (w 0x19ac33787ad0ccd 0x20f641983fc8ceb 0x58c12d82570891 0xcec19789929083) (w 0x210e28085f2865f 0x211e36a83d90da5 0x24aa426c14f0f91 0x14fc0ac4287850e))))) (q (q (q (q (w 0xd561aa88d882b3 0x1d1c3a2852d0d71 0x17b62f682e48d73 0x188a429c8e70861) (w 0xe1413f485980ae 0xd9c18b830490ff 0x1ec4481859306d2 0x1772182c507095e)) (q (w 0x226a1b4c5050a02 0x11dc13f45dd85fe 0x11d42cc8540911b 0x12b22a0c62b03fe) (w 0x19443318657046e 0xf142fb866e895b 0xf422a0c6610a82 0x27d420f835703c6))) (q (q (w 0x1164251850309aa 0x12b4108823c83c7 0x15c42b381e303ce 0x217422c84570aee) (w 0x198c2fe85f104fe 0x110c28186590ca2 0xce415085e10946 0x19843378503066e)) (q (w 0x223407341e38a82 0x140c2a081e30542 0x1972073c66f0946 0x128c23a86750992) (w 0x248c31541e38cde 0x39e07381e3066a 0xcec1a0846b12c5 0x58c4ff893283c7)))) (q (q (q (w 0xf4640884c4847b 0x1dfc22bc7fd0c95 0xf4428384ff0e92 0x6b402b86fd0eba) (w 0x189435f82f307a3 0xbce002800b00da 0x253222cc3fb0905 0x1da2241c1d5094e)) (q (w 0x2144241843f122a 0x1ddc22c84650e92 0x2c03681cb05e6 0x192a179c6bf000a) (w 0x129c418824b119e 0x92a1e8c3d10eee 0xa6c015813d827a 0x27b214dc093012e))) (q (q (w 0x192c14d88cf1062 0x189403682f307a2 0x75400580050d7e 0x1954467406d8102) (w 0x232179c0ef0537 0x192c07782f31276 0x1b60ea808100da 0x63408c81a50a21)) (q (w 0x8ac28481470322 0x152c29980dd013a 0x1d6c37d869b09f6 0x15c336802910a2) (w 0x91c07780e90c4a 0x1afc3258a4f0e92 0x1b40ef81ed03c2 0xbce2cc864a811b)))))) (q (q (q (q (q (w 0xbcc31284ed121d 0x77c0f686bf10a2 0xa4046809b00da 0x1d24527864a811b) (w 0x1b603681df011a 0x14cc3be850309f5 0x68c3e4887a811b 0x1a6440e8147048a)) (q (w 0x201403686bf044e 0x13f427d42f38a5e 0x2343bb82f30efe 0x91a046c5330efa) (w 0xbce0778655119e 0x18921e8c0e1121d 0x23435f83d105e6 0x274c3598980811b))) (q (q (w 0x2363ae808d0cda 0x232112c6b30449 0x192c447806d0f26 0x1bf43ae845680db) (w 0x236428874908aa 0x1ce402b80290ab9 0x1b404686d90c4a 0xa41a642f38d7e)) (q (w 0x1b643d8851f069b 0x14c2ae44578e72 0xf544788029051e 0xbcc07a84570e26) (w 0x1b436c86bf0eba 0x1dda147c08d0e72 0x68c0e3884d060a 0x1bec34d80010b16)))) (q (q (q (w 0x10fc07787690492 0x152c029805d0c96 0x1c4c01484fb0aba 0x1d2404686bf0156) (w 0x1ce403686d9051e 0x39402b855c85e7 0x1b6435f82f30c4a 0x1d24046873900da)) (q (w 0x129c125428f851e 0x1b41a686d885e7 0xa3c3d8851f0e72 0xbca046c08d0d7e) (w 0x1ddc41889d3119e 0x22e433680e905de 0x192c01487b10a3e 0x1b436c885100c2))) (q (q (w 0x23641e9428f8d7e 0x1d7437e80f30fd2 0x23414787490c96 0x174420488e8851f) (w 0xe5447842f38f72 0xc16428874908aa 0x92a1a6c3f910f5 0x1da43e481a30536)) (q (w 0x13ec0a7854b069a 0x3bc18282f30ee2 0x1c4c03686d90d7e 0xa6e325808d051e) (w 0x1dc40a7805707e5 0x1afc3b485d10f72 0xa3c389806d0db2 0xd3414d8625011a))))) (q (q (q (q (w 0x1d243fe845480db 0x1d74325806d10a2 0x171c4d3406d8dfa 0x2360b189ab1302) (w 0xa3e0cf858505cd 0x252214dc05301b9 0xbce03681bb10b6 0x1892182c0e909f1)) (q (w 0xbbc17d871313c6 0x1d7400c434d80da 0xb4414e43f980da 0x103408481371106) (w 0x1c4c03382e5033e 0xfe43bb82ef069a 0x4de179806d0c4a 0x4dc17d80190eed))) (q (q (w 0x66179806d0eba 0xfec22d80ef0c95 0x4de38982ef0eee 0x20ec3b4827b0e4d) (w 0x9c42ef84870eee 0x19c0cf82e7022e 0x21442fe85a700da 0x4dc00c877d05e6)) (q (w 0x67c00e82e68033 0x4e62648138803b 0x19b405088670e71 0x66c0bf88d301d2) (w 0x26c242875d0272 0x1a42b980290536 0x1b4243801d00d6 0xbec3bb87270c96)))) (q (q (q (w 0xbcc09b80190c4a 0x6642887b10a3e 0xad413e806b05d1 0x1c9c1a2864a803b) (w 0xf52014c0190e92 0xa400c874908ca 0xf3c17383988033 0x1f841518195052a)) (q (w 0x1702014c8f31156 0x5dc23c845f0a12 0x275c0c88835006a 0x17fc3d484fb0a96) (w 0x1b61ec831f058e 0x18e43218637065d 0x1ea4143883c826f 0x104c3d685ff094a))) (q (q (w 0xb0c19a86410a06 0x193432186370676 0x19ea09cc0190686 0x13a421c81e702e2) (w 0x17842f788c509a6 0x1f0415085ff062e 0x128c27e85f704fe 0x1bb409f864f0896)) (q (w 0xb0c32186350c5a 0x9ee32283d90c9a 0xf6413d81390c91 0xcd432284c70032) (w 0x18dc19d83430682 0x4dc26486470c86 0x128c490864e826f 0xd0419a87ad0942))))))) (q (q (q (q (q (q (w 0x193432486430c6e 0x191426380190686 0x18dc0f181398992 0x16c408427b8c86) (w 0x9140d181bb0c62 0x135c0ff87af0c0a 0x13243228137066a 0x9ec32784fd0272)) (q (w 0x6209bc3430c9a 0xa1e2518139898e 0x193413d864f026e 0xa1c32641378686) (w 0xfcc0d2888484f7 0x18d4316805b1022 0x6963d786050c82 0x1ef4460816b1399))) (q (q (w 0xf5423880ed027e 0x18c40d28639079e 0x191c32784fd026e 0x193410082030c8a) (w 0x7fc41281ff11aa 0xa5636082d6834b 0x18c408e81fd0396 0x69426a8411112e)) (q (w 0x13ec15085570bc2 0x9ec322864d09fa 0x262c2f941a58c9e 0x644f784a30896) (w 0x13f409b84c707ca 0x4dc1e7427b8c9e 0x51c43587c8853b 0xdfc273844b088a)))) (q (q (q (w 0xa842a585ef053a 0x193c27e83e509f6 0x193413d86310c9a 0x694326864f050e) (w 0x289431541a58c8a 0x4dc1bf84eb0472 0x4dc15085ef079e 0x18cc326864f09fa)) (q (w 0x19343278287034a 0x23f20d2c4c90986 0x112c21b85bd0b26 0xeac315837f075e) (w 0xa9400c864507b2 0x131c3ff825f0c8e 0xf3c1ca863d0c72 0x69431b8643026e))) (q (q (w 0x3d43ef880084f7 0x133c0a387a907fe 0x175c2dd83e30b22 0xf6417f831106c6) (w 0x9ec19982a50032 0xf5431c825f0c8e 0x18f43ff837f0c8a 0x4dc1e784c7072a)) (q (w 0x19340d286370c86 0x2843e8425f8986 0x14c0a381a30c62 0x118422288f30052) (w 0x97c13a826b05ce 0xeac31e862b0986 0x37c1e787ff072a 0x18dc32181a507aa))))) (q (q (q (q (w 0x293426385d1026e 0xa62648137034a 0x124a0d2c98b04b9 0x193c34a84a10b36) (w 0x1ea442e89d7034a 0x17fc2fe85e10bde 0x4dc32383d90542 0x104c26380190a06)) (q (w 0x192432684c90c8a 0x84c31e41a58052 0x18c4315805708ba 0xe7404680df01da) (w 0x1cc28186370c86 0x192432684c707ca 0x18c2039c1a50052 0x694039823d084a))) (q (q (w 0x140c26483e50c8a 0x1ce01486490c9a 0x1812046c137135d 0x1ce261808d00e6) (w 0x23627f82390fb5 0x22e43ff80531051 0x13ec04685330c9e 0x1934281864303a6)) (q (w 0x27c06f83cf0986 0x18cc1ea80ed0c56 0x192431b813700e6 0x18e20d2c1390052) (w 0x181404f81a50a62 0x37c07680f50c56 0x130c326850307aa 0xa432480730c66)))) (q (q (q (w 0x112c1c64029826e 0x12342c888c509e6 0xe041c1881a826f 0x84e0a78808834b) (w 0x141c32683470c91 0x70c3fa425f8a0a 0x37c123824903e6 0x9ee4418a0884d7)) (q (w 0x193a143c3c90bed 0x282212fc50104be 0xa7644189710256 0x634317802300f5) (w 0x51c05783ad0196 0x68c43e84f50552 0x9ac31886731112 0x91c124829d11c2))) (q (q (w 0xe4c33f865508b6 0x18dc32180df1056 0x1f2c0c640238c7e 0x1ee48780570136) (w 0x6a065ca050c89 0x14143d0426b898e 0x18fa14ec6ff0dd2 0x3943a5425f84be)) (q (w 0xbec38242a38c4e 0x141c36142a98ec6 0x18c06083470dee 0xb0e3fe86468183) (w 0x191a168c50706d1 0x1bd416142f381e6 0xb0e16887450eaa 0x229c41889c3048d)))))) (q (q (q (q (q (w 0xb0c3ba84fd0ee6 0xb0e16887450ede 0xd4c16882f30e89 0x11d427f85b50eea) (w 0x1d5416887450586 0x14044bf42c38dea 0x53c0c380c10d9a 0xd3c31940c18586)) (q (w 0x1b141ea83d3074e 0xbce161814f0da2 0x75c09d81830e55 0x89c123824900fa) (w 0x75e0a382f30036 0xbce38084fd0dfd 0xcbe089810d0bd1 0x17a40e281430495))) (q (q (w 0x50e15788311352 0x75c0a184df048d 0x1c5a0a1c3d3028e 0x50c1ea424b8c2a) (w 0x18a427f86228287 0x1ca446f801a8683 0xb0c0a781d70286 0x154c28086a48287)) (q (w 0x20c41a383c10256 0x222409d872a83af 0x75c41682470492 0x12cc4c041d79062) (w 0x100430080c70492 0x51c0a180c103ae 0x75e41186008287 0x3cc1a1c0730c75)))) (q (q (q (w 0xd360a181d7068b 0x30606080f30c65 0x50c161814f069a 0x193c27e864c869b) (w 0xd4e41680f3069f 0x2122039c0f300e5 0x130c41643638992 0x299400b802a86d3)) (q (w 0xcfa00bc3330132 0x3dc00b8335053a 0x7bc1bf80c908d6 0x1cac3d9849b06da) (w 0x9140e281c7098e 0x8ac11380df11aa 0x1f204cc81f068e 0x1cc1b48099098e))) (q (q (w 0x51c0a1834d0036 0xb0c0a781430182 0x30616887448133 0x2122064c8231059) (w 0x132421c801907b2 0xd1c279844b098e 0x68c0c585430a32 0x3dc08e836281ef)) (q (w 0x26406080c9068e 0xd1c2e2801b03e2 0x3de0e281c10192 0x68c3e883430cbd) (w 0x23ac07680f301be 0x14c17389288287 0x50c02b86048317 0x12c20a1c0f3038e))))) (q (q (q (q (w 0x207c305429d87ee 0x2640a1824703da 0x7140e0829d01ee 0x13043c589988287) (w 0x2640ff81ed0bd2 0x7040e281a30396 0xb4645383528587 0x3dc0a182c3048e)) (q (w 0x50e014801a81ef 0xb0e15788730801 0x25e438c434d81ee 0x81e25981dd040e) (w 0x3d43d184bf0e35 0x12fa1a9c0df01da 0xeec1d187a301c2 0x4ec04180810a46))) (q (q (w 0xd4c12381db03da 0x2640c382070f4e 0x76e1a680f70346 0x91c47081831039) (w 0x7c426183450036 0x3dc0ed801b139e 0x2c40a4183869a 0x273c06389810d6a)) (q (w 0x31c0ee41db8966 0x60c30084b303b6 0x31e1a680f7030e 0x7b440f85f909b1) (w 0x3de0eb80c7048a 0x3dc0c1c0f30285 0x97a07bc0c70492 0x60c41681d7841a)))) (q (q (q (w 0x31c0edc249048a 0x13fc3b340c781ee 0xe541bb40f78eda 0x1b3428286da840f) (w 0x14843ee8220868b 0x21cc064434d8a96 0x1dd427e877286a7 0xda60c382d686c7)) (q (w 0xdb60ed81c1018e 0xc1e429830707a5 0xc1a1c1c26b0031 0x76c06482d1038a) (w 0xb4c246430786a6 0xdfc46c836b0e3a 0x150c2c783d305e6 0x68c168805b031a))) (q (q (w 0x1c840e0832f0132 0x1ca41b181db038e 0xc1c4bb835306da 0x183447142d38192) (w 0xf4c13788d9008a 0x25dc169824b127e 0xbcc19785e9060e 0x7140e082d106a6)) (q (w 0x18ea022c0c903b6 0x1ffc1ca86f104ea 0x32602283a7137e 0x15b41d389bf0c71) (w 0x228c022856d0192 0x11ac19d863a8193 0x20343fe83cf0902 0x76e064856d008a))))))))) (q (q (q (q (q (q (q (q (w 0xc9c1e7880d03c5 0x76c3fe83cf0532 0xd1c2b680c9101a 0x141437f40c9808a) (w 0xb1c50941db8dd2 0x124c24b83eb0516 0x174c2018439087a 0xd342d585bf0bb2)) (q (w 0x204c424811d07b2 0xb5a0f1c34703a6 0x78c1a2824b8d32 0x31c04c81870916) (w 0x32402283470182 0x280c42440c98706 0x6442db843883c7 0x78c14cc11d07b2))) (q (q (w 0x112c135801900c2 0x32404c81c513ba 0x78e02283470182 0x26442482990705) (w 0x204c02283470182 0xb5c3ea8344858f 0x21241ec84f30942 0x30406381871026)) (q (w 0x10ac00c80990346 0xb1c22581c10b8a 0xd1c0f180c900c2 0xb1c2258485008a) (w 0x83a060c0c900c2 0x9240f1c24501e6 0x3b405e42c7868e 0x1fb41ca879706f2)))) (q (q (q (w 0xafc02d87c5054a 0x44006888112a2 0x30205ec2d91416 0x11215fc045058e) (w 0x29409b42c794ae 0x196c0b582270d8a 0x61c00786f50dca 0x2960648045018e)) (q (w 0x11405581370c8d 0xa6209bc63d0192 0xb5c36a86d30f1a 0x2941d489bf026e) (w 0xdfc1ca83ab09de 0x31c04c8187058e 0x112c1fa80c905b2 0x304022846b08da))) (q (q (w 0x2961358019057e 0x48420782990ad1 0x95400780130dea 0x6404c81870012) (w 0xe3431e412187ce 0x146409089bf0c8e 0x264494818d0a86 0xfd406080c905b2)) (q (w 0x9ac022846b0896 0x2940e381a308fe 0xcec25c830e8243 0xe5440588eb079e) (w 0xa9402d87ce826f 0x48436a86cb0c1e 0x71c16b80bd026e 0x11b423580a50346))))) (q (q (q (q (w 0x2640c383f50896 0x32416c8045018e 0x116a052c26b0182 0x147c3e640bd81ea) (w 0x68c494818d0a92 0x734123824501be 0x13cc06d8395097a 0xd1c04c84f706e2)) (q (w 0x30405e80c905b2 0x61c06380450496 0x1162b5826b014a 0x153c45c84ff0dad) (w 0x100406f80ed0d92 0x6442a483430a3e 0x29602284010132 0x1d8a05ec0450525))) (q (q (w 0x6440c68705035a 0x91c0e482448183 0x326300852303e6 0x148a090c0570681) (w 0x4de089810d0222 0x19920e4c4b50d61 0x2640c8811d1026 0x23c20e6c0451046)) (q (w 0x14c03085a5061a 0xf4438d80f5039a 0x157c2b088050a3e 0x180404c87030442) (w 0xe0c3d381d3026e 0x26602288230f46 0x61c063810905ae 0x114411860101b6)))) (q (q (q (w 0x3240f9875081b7 0x9244e78601048e 0x36c1c1848b030e 0x262064c0451046) (w 0x32407980ed052a 0x31c0c388230c02 0x130407b4099808a 0x3d409080a5023a)) (q (w 0x264157840101e6 0x26405e40a5808a 0x13fc4b6864e817b 0x11404c82af017a) (w 0x74410e4045814a 0x7b412240998462 0x2f62818648814b 0xbcc281851b0df1))) (q (q (w 0x2582063c4330dfe 0x1140c383f10e56 0x2f605e864c8193 0x50c09b87fd055d) (w 0xcba06dc045018e 0x32207bc9bf0222 0x25f441880f7149e 0x31c07987e90862)) (q (w 0x36c48d8813008a 0x31e0a189c10286 0xb343f084050fc9 0x207c1d9832904de) (w 0x180423084f703b6 0x1140638823105a 0x1144168461108a 0x32606388230c02)))))) (q (q (q (q (q (w 0x26c1b783670c05 0x12c2a182290b1e 0x7040e287c9053a 0x23cc1d9837f0346) (w 0x2124230818709ee 0xa7c45581470192 0x208c41686010fca 0x173a025c045018e)) (q (w 0x12c2e888f30856 0x180441684610192 0x11602280c71046 0x11403184990c01) (w 0x1714021825e8097 0x1804022806308da 0x6ec41285f90096 0x12e02280630c02))) (q (q (w 0x31e02581830491 0x6d42918a4f0179 0x18c06381bb0362 0x12e411804b008a) (w 0x3cc12440bd869e 0xabc0dd882d017a 0x2f602280630096 0xb0a063c79d00c5)) (q (w 0x1143eb404b8096 0x18c0eb88248193 0x2f406488a7008a 0x14c1c440458096) (w 0x1efc45085948097 0x10ba05ec22b0d4e 0x80c1f640c98372 0x114030827681b7)))) (q (q (q (w 0x1c1402d8a1081e7 0x3de03086de80b7 0x48607780610c71 0x24a209bc9290256) (w 0x122c0ef41218242 0x7462458310839b 0x134a0ebc0450795 0x11426a41db808a)) (q (w 0x7ce02284e683bf 0x13a212fc04508f9 0x122c265426b808a 0x77624581dc84ef) (w 0x1742149c3090031 0x1143d042958916 0xa7602282a08533 0x17f2150c04509f5))) (q (q (w 0x1142fd42af808a 0xb0e02287b0857f 0x1ed2163c0450bfd 0x122c4af42d1808a) (w 0xb5e02287aa85a7 0x266a0ecc1d90031 0x122c4f842f38916 0xc2624589ea860f)) (q (w 0x792187c48b12d1 0x286400c41e58916 0xc9e02287da8623 0x20d2197c0451011) (w 0x114408433b808a 0x5e602281788683 0x26021a1c045095d 0x11435443458916))))) (q (q (q (q (w 0xd360228836868f 0xef21a7c48b0d31 0x11419e43538916 0xd8e02283f2867b) (w 0x1f21b5c0450721 0x122c35a407d8916 0xdc6022840a86db 0x65a18fc045063d)) (q (w 0x1140234197808a 0xe260228870808f 0x194a1c6c48b0999 0x11425b4391808a) (w 0xe76022892e8733 0x261a1d1c5a90031 0x11403643a78916 0x116022821280db))) (q (q (w 0x92a109c48b0555 0x72400c424b8916 0x7261aa83dc8033 0xc7a155c7f1055d) (w 0xd56264813913fa 0xea616383d91461 0x10e21d5c70d0e1e 0xb1c46281971186)) (q (w 0x1b5416b86d2832f 0xf0620989d6877b 0xf2636a85d30da5 0xe421e5c0e30cd1) (w 0xb4c09c43cf83a6 0x31403142d38666 0x7d60fa849287a3 0x22521eac0570681)))) (q (q (q (w 0x151a1eec10902b6 0x82400843e38026 0xf9e00984dd040a 0xfb610282090019) (w 0xfc63fc80e30af1 0x563fc80e50029 0x24007801307e1 0xfce272853487e3)) (q (w 0x144408c81ab031d 0x124a06bc0d70a12 0x79c0f588af11ca 0x53428980d70b42) (w 0xe441a683710292 0x152c2ab885d01aa 0x3560e982a1055e 0x1d2a012c0250125))) (q (q (w 0x247c32140d787be 0x4fc3ac41ab83fe 0x1d840d58a58827f 0xabc2f2813f1046) (w 0x132409c89990612 0x208c1fa82670e3e 0x13cc0898111021a 0xea209fc3f507ee)) (q (w 0x44c34141ab889a 0x99e2618111021a 0x158c42181e701b5 0x205c1e2833714b2) (w 0xabc15f87ad0bca 0x1a94375868d0612 0x44c088810d103e 0x228c3ac82f90ec2))))))) (q (q (q (q (q (q (w 0x1a0a06dc13f0e82 0x4344cc80db0272 0x36e13381130222 0x43406d84c90d05) (w 0x26da06dc1130222 0x68c1a0410d872e 0x44e0d683d48223 0x4fe40383971015)) (q (w 0x1c1447d82fb0ec5 0x99e10487ee835b 0x3fe06d87d301fd 0xcec150805b0d6d) (w 0x9be06d826e80b7 0x22fa184c0db067d 0x36c432433f81b6 0x4606d80108723))) (q (q (w 0x1a006c0db0019 0x36c1cd400781b6 0xe6e06d83ac872f 0x1ff21d6c0db0d59) (w 0x36c26843c581b6 0xf7e06d847287ab 0x111a068c0db01a1 0x36c1ac43f581b6)) (q (w 0x45606d811486b3 0x2fa105c0db0415 0x36c4c740bf81b6 0xfe606d84dc87ef) (w 0x17321fdc0db0d65 0x36c28e440181b6 0x6de06d81b6880b 0x892186c0db0619)))) (q (q (q (w 0x36c26d422581b6 0x72606d81c88813 0xf8a205c0db11ad 0x36c1f343e381b6) (w 0x36e06d83ec87cf 0x154a1f6c2050c7d 0x9221f6c3ed0642 0x4ee12383ed0276)) (q (w 0x17e42a980430c7d 0x10e19088250376 0xe0a1f6c5f91379 0x18fa206c20b0426) (w 0x7644aa8731080a 0x179452c84a10946 0x1d2c206874d055e 0x10c3a386e90416))) (q (q (w 0x4ec12081ff0e86 0x76609d824107ba 0x130c4cb4241848a 0x14f447a84a109c6) (w 0x1ae40d5829f0076 0x1d2c20884171122 0x10a424f825f0d76 0x1d0c108873f0e9a)) (q (w 0x146414e85c903c2 0xee3a28747057e 0x14b41e081f514b1 0x19cc00c874b0942) (w 0x169c42e803b1046 0x6e42a982af0bca 0x26ec12081a3036a 0x10c3a3818703b2))))) (q (q (q (q (w 0x6640987430e8a 0x23411a8269054d 0x74c04c834d0a5a 0x1d0c366873f0d12) (w 0x142428985db0272 0x22e40298055104e 0x3bc3308619013e 0x2174290863f01d2)) (q (w 0xabc150851f0b4e 0x37c37386890586 0x10c00c86cd0e8e 0x186201dc01b0276) (w 0x147c31f80ef0f3e 0xec38386cd0586 0xa3a00cc13b0032 0x274c07f403b80a6))) (q (q (w 0x1b82021c1bb060a 0x4e4370408d8992 0x100c0fd849681ff 0x93415785a710ba) (w 0x1bbc07f825104a6 0x2a406e408d811a 0x215c24b405f80be 0xcc419f40ff87fa)) (q (w 0x49209dc2b505d2 0x732099c7c70266 0xad414941d9917a 0x576084815c83eb) (w 0x17ac14c89450ef5 0x3cc01b85088483 0x5cc0aa424d811a 0xf641b0831f086e)))) (q (q (q (w 0x23405482bf0a32 0xff414481da82e7 0xbfc00b41db8832 0x9460b388aa802f) (w 0x188a129c14705a1 0xd1409c426981ca 0x188a144c9d307f6 0x38c070874707ee)) (q (w 0x1c92149c66b0c92 0x130c3bc43058992 0x144408d88af0406 0x22e401987250a12) (w 0x8e4118877b0526 0xdc428f87f1046a 0x74c16182af064e 0x26c3ab86970026))) (q (q (w 0x2c433580b90dae 0x8c643b808d0ece 0x3843a381c90c45 0x386335864901c6) (w 0x1dea0e4c3050461 0x6e449342318576 0x147c12382451286 0x442149c7110586)) (q (w 0x1d9c12382450242 0x7b414980630992 0x44643b872503ba 0x130c22584f306a5) (w 0x222c1be829f086e 0xb1c15f83d9118a 0x21dc0e584c90ece 0x72408888c90ede)))))) (q (q (q (q (q (w 0x1c92088c725010e 0x11411842938616 0x1b5c3ab8697126e 0x18c0e983cf011a) (w 0xa4c464876f10ee 0x772118c6d70392 0x44643b811103e2 0x724044808b0c91)) (q (w 0x22e2044c1110526 0xb4428f81470096 0x1b5c0e983050586 0x22407089370cd6) (w 0x8c443b8013000a 0xf643e5831e8097 0xa7c39284c90ece 0x23243b7804b06fa))) (q (q (w 0x12e43b81c90526 0xf4a044c3d90edd 0x17c17e40e1861a 0x6942b785090b0e) (w 0x221a02fc08d0702 0x2342874111811a 0x60468000834b 0x14520e4c08d0a25)) (q (w 0x23440d41dd811a 0xa4e04685768463 0x1432168c08d0a11 0x2341ab42fd811a) (w 0xc36046835e860b 0x55219fc08d06b9 0x2344fb4155811a 0xd76046838a86af)))) (q (q (q (w 0xcba018c08d0061 0x234141432f811a 0xd7e0468a368507 0xee20bcc08d02f1) (w 0x2340fb4361811a 0x11e046804683ef 0x1b21c0c08d0731 0x234022406d811a)) (q (w 0x23604680d4808b 0x20e2034c0690ae9 0x38c02340d58986 0xe2e23a8488808f) (w 0x1d0a020c0410a15 0x267a1ccc6190226 0x6c15b837d0662 0xf3c30740418082))) (q (q (w 0xb0c28f890f0c42 0x28cc51f42b780c6 0x10b402081050082 0xee62088a5c8663) (w 0x29621e9c2d10461 0xb4428843fd8946 0x20c4133822e881b 0x103e1e1839301be)) (q (w 0x18a036c06d0751 0x3de031836301ee 0x51c07b82e306c5 0x18c409856904aa) (w 0x40207bc10104ae 0x4e43f542e38ada 0x49409a82448833 0x184402981b9033e))))) (q (q (q (q (w 0x204c07b82e300b2 0x4fc44f41258202 0x202c1d08a46826b 0x1214236816c827f) (w 0x1be430887e5037a 0x95c08282ef05e2 0x4d43fc82e301ee 0x87c1bd41058202)) (q (w 0x15e20b6c37f078e 0x112c0b6833d018a 0x1be430881bd090a 0x95c12c82ef05e2) (w 0xa742f782c30a3e 0x49417181050fee 0x4d43fc80f70cf2 0x6f430841058202))) (q (q (w 0xbbc37c82f1090a 0x4d6420826110f2 0xa6419a83330fd5 0x202c1bf83a107e2) (w 0x95412c83c3026a 0x40407b810502b6 0x288c2f1413585c6 0x227c04d80dd01be)) (q (w 0x147c09a86e9021a 0x41409282590586 0xd52082c10101ee 0xb8c15287eb028e) (w 0x3dc08088410b3e 0x106207bc1050d0e 0x3dc33c80ab06e2 0x3de0a381050d0e)))) (q (q (q (w 0xd4180833907a5 0x24c446581d7058a 0x147c2c9859d01ba 0x7fc5244101870e) (w 0x8840a382450336 0x4360e985550ac2 0x93a092c4bb00c5 0xbb417780dd00be)) (q (w 0xb0c2c9851f05d6 0x6e40d8822e80bf 0x4d606f84f90492 0x5b618580b11191) (w 0x4aa0dec2ab115d 0x20ac1c9827b01be 0xf0c1c989710786 0x118c1c942219056))) (q (q (w 0x18a117c3c31056 0x18b4320808d0192 0x3261e181390726 0xe4c064894b0c91) (w 0x193a064c3c31056 0xa84143854b0046 0x8bc0ff80c90c66 0xf0c110864d0272)) (q (w 0xa6014863e8047 0x124c16883ef0a21 0x3ec0e98149029a 0xa0c08340c9919a) (w 0x8e01180288443 0x19aa117c2fd0af5 0x8a073c67101ce 0x6f2127c0df0de6)))))))) (q (q (q (q (q (q (q (w 0x18c0ff8951023a 0xfd451188f9068a 0x274c4b885e71332 0x8c06f84c90272) (w 0x145c0718552837b 0x8ee11d85f084b3 0x37c2f3865504b1 0x6f60de824f0046)) (q (w 0x6f212cc38f04fd 0x6f606f80230c1a 0x986011824f0f76 0x2400780130029) (w 0x1014012800684f7 0x940c08248804b 0x82409e80928507 0xf8c4e48390854b))) (q (q (w 0x2141528011009e 0x34c01e8283002a 0x181c01180df019e 0xf6130824f037a) (w 0x52027c2090279 0x21630380b50162 0x36a013c349004d 0xc2c12480150776)) (q (w 0xfe404a82970666 0xe7c1a48027010a 0x181c01180df072e 0xf412781bd04f6) (w 0x7440c283e6804f 0xccc066813901aa 0xd241d8829705a6 0xaa042c26304ca)))) (q (q (q (w 0x8c06f8085009e 0x98412781bd0c0e 0x154a015c027007a 0x4e2027c1c1081e) (w 0x6c43668063011a 0x1cfc2a980b30e8e 0xc2416a80cd0d12 0x181c01e827b012a)) (q (w 0x24c104842f009e 0x98401180df0056 0x1e92042c24f037a 0x1072046c7b70afe) (w 0x9a404681390bee 0xe6c217804f010a 0xcd41a483d50546 0x2540ff8209041a))) (q (q (w 0x8c06f802b0126 0x93c0de827b0c0e 0xa015c03d04c2 0x9c0c080cd0512) (w 0x181c06f8261004a 0x8c015824f037a 0x13a001c0df0492 0x3400a4025838a)) (q (w 0x942174007800e 0x3612781bd04c2 0x563a680e50c51 0x93c0de88f90c0d) (w 0xa1c09c40258046 0x940ff84c30546 0x27fa013c24f037a 0xf94190824907f6))))) (q (q (q (q (w 0x22c1048007004e 0x181c00684e504c2 0x9406f824f037a 0xe62003c0230006) (w 0x343a381bd0992 0x98406f853b049e 0x187406a4025849e 0x82401281350492)) (q (w 0x91c0478261001a 0x6f400380150c0e 0x8c00180df049e 0x1e0cc80628007) (w 0x282a006c06700c5 0x118c2f38205132a 0x23e432340158c8e 0x282c418898c8047))) (q (q (w 0x191c0118209040a 0xf2c06f80150c42 0x14fc5228156802b 0x8d416881c90a22) (w 0xdc41a680990066 0x8e0e988b9013e 0xc14012c20303bd 0xce419b81790352)) (q (w 0x128c03285d5071e 0x178400a87530d26 0xe3c11d829d0bde 0x1a044188a0a804f) (w 0xae07481ff0412 0x9c33489d311f2 0x17843b987750946 0x12840984027853a)))) (q (q (q (w 0x924104802b1416 0xae07489d311f2 0x20740f283590489 0xf6187834502fe) (w 0xbec03181bb0edd 0x3bc0d1862100f6 0xf4102860d048a 0xac33480230daa)) (q (w 0x152c00a87530d26 0xa8429085570a66 0x9c14e85e10ee6 0xd0200ac4c30992) (w 0x5409c402391ba 0xc7a00ac6470e46 0x18a013c0370072 0x56c031402b924a))) (q (q (w 0xf61d086608073 0x193a027c2b900c5 0x6c40ae40658bd6 0x1ee3ca872c80cf) (w 0x4c12b80f70891 0x22e1dc8486810b 0x642046c1b307b9 0x9aa047c0fb01f2)) (q (w 0x1ac034409383d2 0x55c0e4853e80d3 0xa4c19b8380812b 0xeaa058c2eb05da) (w 0x25ec1b340b3832e 0x276205ac6cb0cbe 0x5e2025c04b00d2 0xe142f583370672)))))) (q (q (q (q (q (w 0x19e2034c29d0bde 0x76020816d003a 0xdfc10a85dd06ed 0x26c251827f04d6) (w 0x75c14681788083 0x81c15d8660819f 0xf61ca803c81a7 0x187a06ac82904dd)) (q (w 0x36e3a1864507ee 0x17b2098c4e100c5 0x1d5c02f4135920a 0x25cc19687110d2e) (w 0x4f64ac837880bf 0x3f434987fb0d45 0x19431f40fd81f6 0x19619a834b0c7a))) (q (q (w 0x18b20abc01900c5 0x56e34b86510086 0x190431680310c55 0x10c32f40318c9e) (w 0x5b6250838882bb 0x2542061c0030185 0x25c40bcc9d30bce 0x16cc31980e50c1e)) (q (w 0x5600a874481cb 0x4743a780450ed9 0x74c1e787dd01f2 0x606150854b029e) (w 0x11ba0c2c3a109ed 0xe840c2861f009a 0x47440186670f12 0x1f7404d809f0ec6)))) (q (q (q (w 0xa842a5814f079e 0x187a026c8130302 0x474333878901d6 0xf3c3ee809f0ec6) (w 0x152c00a814f009a 0x24d2026c8130542 0xf3c3ee88fb023a 0xa842a5814f009a)) (q (w 0x1f72026c813002a 0x74c1e7855b10c6 0xa842a58521009a 0x13600a814f1026) (w 0xe840c289c506f1 0x18c02683828303 0x7ac20b840c809b 0x169c10e849301fe))) (q (q (w 0xa8429082af10ba 0x1134020855081ff 0xa742f788130eda 0xc0a020c2af10ba) (w 0x65e24b84930632 0xcfc2c6804107b2 0x74c05582af10ba 0x217c1a9404181fa)) (q (w 0xabc42e81d30082 0x10600a83831026 0xbbc10b80a30875 0x17bc2c1835d06e6) (w 0x1cbc15f8519053a 0x1a1417c833f089a 0x29c020832d12ce 0x13400c80150156))))) (q (q (q (q (w 0x128c20f80248083 0x1db411985110aa2 0x65c1ec87670e9e 0x54c16880010b16) (w 0x74c1b8817101f6 0x17841ad8139069a 0x6c157885d053a 0x4e42518550804b)) (q (w 0x1db43b383850886 0x35c14c40a38e66 0x144419a80650836 0xb441f781eb01fe) (w 0xf640b881530926 0x169c1a681d306e2 0x3f409c82af10ba 0x17a032c019002a))) (q (q (w 0x240414f813905ca 0x28c032877b0e6e 0x37400d8053004a 0x13400c80150082) (w 0x204c16185930a3e 0x212c06287a4804b 0x11dc41e40419026 0xa7c21b82ef0592)) (q (w 0xc641d6837d050a 0x125c24982ff07de 0x21742d381d307b2 0xe0c15f8519055e) (w 0x83a02fc09b027e 0x26ec3e983891122 0x11bc250810f0212 0xbfc27a8379059e)))) (q (q (q (w 0xaec1d081850432 0x10402f89370302 0x10604d82bf0a32 0xcb432f80c50fcd) (w 0x106055804100bf 0x1f4c07484f91331 0x4a412f406593a6 0x1444101841f115e)) (q (w 0x154403286670132 0xf6421a87670c8a 0x42c5819707d2 0x5c407d815305a2) (w 0x4e41a681d306e2 0x1fc414e85c906b6 0xa8429082af10ba 0x19433340998036))) (q (q (w 0x1a3c3998645008e 0x4040cb40658e9e 0x176c2c582a7047e 0x41f781eb0aca) (w 0x3ec0a9849305a2 0x74c1b883d902e2 0xb0c157885d069a 0x6c04c80650272)) (q (w 0x204c01284e50082 0x30c0268019002a 0x4f415a8a2c804b 0x1063b3809b052a) (w 0x204c00d81f51459 0x13d417f816c809b 0x1041d082bb00cb 0x1d9c04d804d03a6))))))) (q (w 0x1d0c409879b1096 0x1aea020c0251026 0x27c26180e7018a 0x26c09e82b50036) (w 0x1360128813052a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910933002),(1,1761313),(3,792727004046802990),(6,113809185431598),(8,98967590600851),(10,15705309290),(11,534855083523247073059648176211),(12,128657894269024),(13,214),(14,581898015085784929234203156538),(15,7933032288086968565895),(17,828750299278991374),(18,1080992568463278139),(19,58830448975883),(20,14429651040),(21,106665178669102),(22,128103306305670),(24,9297861658260877566002),(28,102815948431406),(29,1085481321462358031),(30,1139532216457232412),(31,71636492556932600411832456),(32,8855446063958542737435),(33,132502896484505),(34,37782879916581337239511074),(35,3689785713937504026653),(36,981896331747737756),(37,8855495621703433052272),(38,5111761499047004339455923147202587),(39,129205166882862),(40,130302598029450),(45,8486430094597690875946),(47,72543592795059632315514907),(49,1425454),(50,1139531666164703282),(51,129208052736173),(52,2535600817008947181953231597821984),(54,307043890308155357140560953378),(57,123709488062625),(60,673512227711312025688995889160),(61,1008926175781453851),(62,102816753729651),(63,6826088033726422458510),(66,1058470170333364358),(68,8855491060922825105507),(69,108207752978878190496604263),(70,1085493966584275117),(71,166029410197518),(73,14020088505350335438901),(74,3910916933401425756170),(81,623994323835492713129482960993),(82,12148170928),(86,1012671526458540489583735668770),(88,1010265462141227400649450840096),(89,579425459663894030720105799722),(90,104580348519897429308948538),(94,9150517408498885935224),(95,12080996512),(96,91282754853966965561966606),(97,33),(98,11745337489),(99,132506587578414),(100,7504776297393728206716530522914826),(101,1245286),(103,517287686287229437162144291390661566562336),(104,8043622688235273388188),(105,9335038905074483724316),(106,7933054828629255012494),(109,9335088435870802116624),(110,157232310468622),(112,123708950970510),(114,102261091418145),(115,9298276037809067155484),(120,123709487784081),(121,43433863675930),(123,94018043199622),(129,873796743799586950),(130,986382336437338246),(131,14905419600110310195234),(134,15791205656844778823706),(136,3948053620327037886504),(137,62129319567377),(138,810744151738220686),(143,1085463728806281351),(144,113260502573071),(145,126455515512999),(146,1080977172145643566),(149,16711590048),(152,118211392626734),(153,8671005645373866885254),(154,76171477306278366437564558),(155,1121509569060003855),(156,1761394),(157,9335110967620418527374),(158,76171182131347190535766170),(160,6826088033725415800972),(161,1843352),(170,261234070108069898),(171,128657893621806),(172,14905446625006609326090),(173,96214783909916),(174,8892312530513097334811),(178,1058470171944280203),(180,9298240006267967209642),(181,1053937981860438154),(185,284758551601751306941105553435),(186,1085489020795371696),(188,6862963500877792550970),(189,9335137998015013798062),(192,109417121713999877736587306),(193,1843361),(194,139104060399773),(197,108861315211279),(203,13652112894447615426610),(210,26642497546),(213,4612203994514123972650),(214,8855473106449846362151),(215,91882494798276926070161448),(219,1085466478256726191),(228,27179368458),(230,98968060182643),(236,1139531664017473651),(237,113652235457531251960594505),(238,27447803914),(239,1693419988130267192),(241,9150598469443954999457),(249,1711436585663037532),(251,15090724700481686577166),(261,1121498023853416620),(265,76473708756678421083684979),(271,157240564908046),(272,30225064163442769587879951),(274,842270997390508185),(279,21944877066),(280,1747451636638908488),(286,9298240006267967332527),(288,623994323392437524115768410144),(293,76473450475213952392740979),(294,14351922699558002638880),(296,9335137998015013806219),(297,94012204007450),(300,4612231017211466883101),(302,114852565094406983399596124),(307,132502493855897),(310,9335038907827223019674),(311,116561924391106),(313,179225630408775),(315,136354878636147),(319,563016481593196636),(320,1035941177416278150),(327,1085481321462358158),(329,1837523629186318408),(330,15436898419),(332,53332488683552),(333,157239759601690),(334,413),(336,432),(340,8855473062466227134503),(342,12175328513094859710474),(343,420),(344,1085496717980852429),(345,1139539913509396685),(347,70729023419956734390960154),(349,1139531116342124698),(350,995415378242396298),(351,416),(352,93469629595694),(353,428),(355,424),(357,1010267275345448851108805279782),(360,26105626634),(361,995414279334707355),(363,517972787932479526),(366,16174686254),(377,9297807598024261525520),(382,26374062090),(385,185823505580115),(387,9298239943588489093232),(388,977399330331181209),(390,222657211809819),(391,1139547061005746291),(392,12483182650),(398,132503299317935),(399,58830449360938),(401,136355885244596),(403,32989308665882),(405,8670987648018593169564),(406,1080983769819512859),(407,37782621477511772579905570),(408,8670960626971927199878),(413,26391433527334),(415,224854087581723),(416,56628070440974),(417,53332421484570),(418,102816418185331),(419,931005871798895159290219675704),(422,63225945612314),(423,139104395567219),(424,136901010129049),(425,7505115550093174195750185911320626),(427,224852409819163),(428,132503232192683),(431,213858971303963),(432,36573695829056469233582109),(433,56628003291150),(434,896344759624742151614636867626),(435,1558296054712582170),(436,1053945129088679983),(437,8855473044872833130538),(438,134702188085363),(440,63225878364186),(442,120409073991837),(449,114),(452,63779392602162),(453,7464550726651088202417856934846512),(454,41875550224955183330764771581166501936),(462,7464550728467797728579036809797680),(465,102816485294194),(466,1080987069697179706),(467,116010557792371),(468,517973337956999210),(469,70730646877534465519370282),(471,132506990485703),(473,139104597450987),(474,1135028616763613340),(478,70730646787462470421659686),(479,15100936337),(480,108203325485551235583762470),(482,139103321997465),(484,886435798775119739300476305455),(486,9335137989217176010933),(487,517972784979501082),(488,10537279534),(493,194620672491619),(495,98967926202510),(496,932341891634348167),(502,623996742093032377855052742828),(505,1139513520800604305),(506,98967590625448),(509,11476902041),(510,113643639274792354224857144),(512,5132043903511798943817614314750094),(514,101716369547399),(515,8892384588107202551974),(516,12013887648),(517,1013430876867494082),(518,3689583026114474033162),(525,1612355193965133865),(528,13282160193960348811304),(529,1085496717980688557),(531,1612355194636263459),(532,9298240005718076661856),(551,1000289707918863523600560095266),(561,12349317265),(564,1139539913509134509),(583,7343088965789655503642497999257626),(586,9335119933581074186256),(590,102815948423283),(596,1053962723153895571),(597,9298140877039728304144),(632,1080977172749623354),(648,14315123789751604543522),(652,3416427),(655,3514655),(656,3547451),(658,3514641),(659,594245071879327059109264850984),(660,3383583),(665,3547423),(667,1135039612953886923),(668,8855446074956612452486),(674,126454642909286),(677,3547439),(680,983142),(684,57495520299320238845096499909224529946),(692,1035908187906162790),(703,544997684231733304),(708,3187027),(713,3514715),(716,12349284497),(723,3449191),(727,16175136913),(732,1612345298024710191),(737,71032730812578761746538634),(739,9334966834837874622625),(741,1135030266030686301),(745,13208386729564038815791),(746,14020088509751603503133),(755,11342651537),(757,563003285842886688),(762,129207784136843),(763,563016481593032760),(815,119859250954267),(825,1139544862251368620),(837,1507377),(840,130304208887976),(846,14161502355),(848,12987070831177165439005),(850,1135006073687965820),(851,12550750355),(853,118211392708743),(855,12987070831177367224352),(856,1139544862251368629),(861,131956429406352),(862,11812413585),(889,123709487841433),(901,96768365928601),(908,1080963428250927248),(920,7158178969948368552070),(945,1080990361922691111),(961,1117024662808625249),(962,1117024664017289336),(963,196819561537571),(964,1360149213027319825),(966,927843781712404495),(967,9150621011627119288416),(968,783720353071489158),(972,39879294322437406574149104038595362856),(973,1035947773545725979),(980,3481959),(988,8670987648569691291822),(991,13892804747),(993,129206509478030),(995,1058448728514674830),(996,1360143715536330794),(998,10552519497145680920590),(1003,16174546990),(1004,981898531575742554),(1006,1360112928808026139),(1009,11812544665),(1010,1139543212648317130),(1016,3449143),(1017,1058466322848465038),(1026,3481903),(1031,1058470171944542378),(1033,231),(1034,1053939631262097546),(1035,3416445),(1036,1117025214175707245),(1038,1139513522478481561),(1040,842274846687830140),(1041,249),(1042,16174743727),(1047,132505715417264),(1048,16174653600),(1049,3689727159996663791687),(1053,13208413754460270542886),(1055,96218677321870),(1059,8634112156672665083962),(1061,1035930179346415643),(1063,128657693171867),(1066,2039910),(1068,1080943082922696719),(1070,3449203),(1071,2039994),(1072,123156108025952),(1073,1035947767102824487),(1076,120409074057373),(1078,12550750259),(1079,1058466323385409690),(1082,113259899388001),(1086,102816753819802),(1087,4612231017211466883163),(1092,102816753819818),(1093,3416435),(1100,113810661818503),(1101,13651153631026661179442),(1102,8633913992245169733770),(1103,14698438810),(1106,101166882201745),(1108,9298086821201158496334),(1109,1139543212648317098),(1111,1396179110363332646),(1113,990912328639144083),(1117,986406529451647123),(1122,3481963),(1126,445884953365118986),(1143,120410617782426),(1144,15101296785),(1145,139104396075184),(1147,9150638968851158327395),(1148,12349317273),(1149,1035951066040360999),(1152,12765709902292852490266),(1153,3911061066183835140106),(1155,1414199006430928938),(1156,9298240005716868702286),(1157,13651113095330943262770),(1158,107212048482320),(1159,1288055334098911249),(1172,113259361722383),(1173,13208413754460270772294),(1174,1008919575893254240),(1179,1080966175620202523),(1180,16711590064),(1187,126454038126631),(1189,16174522513),(1193,66195846802871445708161179),(1194,873801143859667114),(1196,9298240006267967611082),(1197,9298240006267967471818),(1198,466993),(1207,1135026963334570077),(1210,132503500488849),(1218,1612416766616059942),(1220,8634062630277010899082),(1228,1035926881885814886),(1233,120410080764051),(1234,1666400589322141749),(1235,9335133468024087371936),(1246,623996742093032377854448730280),(1251,9298167934925336166493),(1257,12147990681),(1259,13208386729564038815782),(1260,129207314800782),(1264,9298276032309361516649),(1266,129207314800775),(1276,990912328102273181),(1277,1085463728873414798),(1280,120410617364555),(1287,927840490828922958),(1288,1035941169227751463),(1290,1117019159478525991),(1295,1008919572671488015),(1297,11745362065),(1302,1035941171577012321),(1308,1067482318196007054),(1314,1396182408294162473),(1322,139102986379445),(1324,13872496542763753201720),(1329,76171182131347190535807123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x19c0b483fb0c79 0x197c4098295004a 0x1361c180ab009a 0xaec4e9832309e9) (w 0x266337864d0742 0x15fc18d82f50461 0x20ec1f481f914b2 0x15f42c68273032e)) (q (w 0xbbc3c382d1067e 0x27c04d80990826 0xa742f080a70156 0x74c157885d0b4e) (w 0x31417884948133 0x24dc02581850e22 0x9b413782850132 0x104219801b0986))) (q (q (w 0x134159809b113e 0x17c0128813052a 0x22ba025c3830156 0xd7c28881ff0236) (w 0x6e407582370486 0x51c49689070436 0x1d3409e8169056a 0x1d1c344873f0136)) (q (w 0x1360e9809f0cc2 0x13401e806501a5 0x26c033829503a6 0x148415787f1013e) (w 0x12c03d83830542 0xf602080251026 0x3ec01981710129 0x147c06e834d06e2)))) (q (q (q (w 0x61c21982c30067 0xf61c1803d004a 0x4b446682010f09 0xd8c1a088af0292) (w 0x16340cb83db023a 0x23c19f84c30b46 0x217421980a701b2 0x6c1ad82a10a96)) (q (w 0x74c01282950f72 0xf403182af0fe2 0x4dc38a40419026 0x14440df8a45141e) (w 0x179c0ff81e70486 0x52416888af01de 0x284431c861300ba 0xd341b8867d0e12))) (q (q (w 0x104079890f01ba 0x147c03180250f72 0xf415787f10586 0x1060e98813052a) (w 0x18f40ff80ef0045 0x44c457861701b2 0x2ac3cd832d10c6 0x204c15787f100c6)) (q (w 0x13652285108097 0xbd402382ad0ab1 0x11e3bc875f0e76 0x130c0238a450191) (w 0x22bc2b2858103ce 0x5240c482d1034a 0xdc402e801b01f6 0x12c07980dd069a))))) (q (q (q (q (w 0x9421981d30082 0xb0c2c9851f00c6 0xf4157885d0fe2 0x36401140258706) (w 0x1d1c089861910c2 0x23ec45781ff0e86 0x204c15787f100c6 0x1444522874a8047)) (q (w 0x79c0a482d10986 0x3741a6837100ba 0x74c457801b0046 0xabc3f882c30a3e) (w 0x9447d86890e7e 0xe0c409803d00c6 0x10c32240238186 0x16340cb83d91096))) (q (q (w 0x204c23a815b067e 0x2174055809f03a6 0x960118015055e 0x37402982530339) (w 0x74c012810d0a3e 0x18f2012c0230376 0x941c1403d82ba 0x1140c0876c804b)) (q (w 0x218c08e874f1096 0x26c05587dd01f2 0x152c0a783cf03a6 0x204c15f85190542) (w 0x9403183830083 0x101443a4025802a 0x22bc08b819f00de 0x594437882503fe)))) (q (q (q (w 0x8c00d803d0376 0x2ac04d802500ce 0x204c14a82af0fe2 0x288c0778030807b) (w 0xf447981d3018a 0xe0c01181bb004a 0x10cc019810c8063 0x8c0dd8187004a)) (q (w 0xc61c180310067 0xc0c18a83170531 0x4b408381e90712 0xd8c1a088af0292) (w 0x65c1f483db023a 0xcfc0e485a30b1a 0x2ac0e980d9011e 0xabc42e87f1014e))) (q (q (w 0x18c21982a10a96 0x189c30d804c807b 0x7fc0f38245038e 0x3741688189115e) (w 0x3ec0a68149121e 0xdc41a6851f0fe2 0x130c0e982c3055e 0xf401180630036)) (q (w 0x961c180250062 0x5400c804100c5 0xc6021863e8033 0x1114288844b0125) (w 0x85c0a488af025a 0x17bc3f88341028e 0xabc50f82d1065e 0x1ee447d874d053a)))))) (q (q (q (q (q (w 0x1984018806302f6 0x1cfc04f80a700f6 0x204c14a87430d12 0x8c012801903a6) (w 0x25d2019c0330063 0x198430c81ff01d2 0x1fc411c890f115e 0xabc193863f0a3e)) (q (w 0x5ec47d874d0586 0x64018803300c6 0x94011829503a6 0x6606183831026) (w 0xef44eb828b04e5 0x65a011c6d50da6 0x8c0fd849702e6 0x162c2bd83a505b2))) (q (q (w 0x1b4c33b800105fa 0x9c157885d0b4e 0x6440986d5108e 0x641884001830e) (w 0x1b6a000c0010047 0x1b5436983c10986 0xea40e4844e804b 0xf7c0a3802f03c2)) (q (w 0x46c0cf81a1113a 0x19dc3678025022e 0xabc2d386d50da6 0x374029801b0dae) (w 0x64161851f0002 0x600d81391026 0x1b6a012c22f04e5 0x169c36a83c110be)))) (q (q (q (w 0x204c369811d055e 0x1b5c00080630622 0x6436680e50032 0x9401382b68003) (w 0x1b5433b82d90b5e 0xa2c2088187108e 0xf24369811d077a 0xbe40982af0b4e)) (q (w 0x934097854d035d 0x1e341b183410296 0x19dc1e4802f0d8e 0x169c36a86cd0da6) (w 0x8c0008475055e 0x101a017c0191026 0xbc03181bb0116 0xabc2d386d50da6))) (q (q (w 0x6440980230002 0x7240ac40018186 0xd8c1a0803702de 0xbe4118402f81b2) (w 0x35436583130686 0x1e343e182d10f72 0xbc06e805300ba 0x19dc36786c5030e)) (q (w 0x421986cd0da6 0x147c36b8023052a 0x6400d88130586 0xbe4012883a8063) (w 0x195a019c2af0b4e 0x27400ec6cb003a 0x130c36d80330152 0x1b34369867705b2))))) (q (q (q (q (w 0x6400d86d71026 0xe94000803100c6 0x5e405a40378032 0x15401a87f30c1e) (w 0x1b6c41d803304e2 0x1b4c33b82d90986 0x169c2c986d70d9a 0x19c319801b055e)) (q (w 0x14c000803100c6 0xb0c28f803701ba 0x1b3427888130032 0x2a400e40338032) (w 0x183a00ec67706ae 0x14c02a819f0372 0xa4c168801d01ba 0x15fc18d82f50462))) (q (q (w 0x130c36d834705f2 0x1b3436986770d9e 0x147c14e85e10dae 0x18c00d88130586) (w 0x7e408b80010062 0x641d280190066 0x7600c86cd01ca 0x3743e6809b10dd)) (q (w 0x740dd80430076 0x6c161851f0002 0x240a018c0190c66 0x3741a1890100ba) (w 0x5ec01786cb0dba 0xb6401880630f72 0x10cc36686d30cee 0x7401182950002)))) (q (q (q (w 0x204c16185930a3e 0x2c436e40238032 0x7dc26188f30db6 0xc632b86770d9e) (w 0xc402c86bd0c1d 0x436681bb0086 0x147c14e8597003a 0x1b1c319801b0586)) (q (w 0x3ca00ec0190046 0x1b1c00e8063005e 0x204c36986770046 0x30c00084330032) (w 0x60c379801a8003 0x600080198286 0x21200ec82500c5 0x8e12d8009001e))) (q (q (w 0x242a018c337019d 0xbbc38687151152 0x280418f403386a6 0xabc42e849705fe) (w 0xee0dc8062806f 0x18a01ec1870245 0x1ac031404182c6 0x1160c387908087)) (q (w 0x5aa023c19b00c5 0x584031404b830e 0x1560da8062809b 0x18a02fc18700e1) (w 0x64c0314065832a 0x1ae41f806280cf 0x18a037c9a700c5 0x170c031407192aa))))))) (q (q (q (q (q (q (w 0x2163e3806280f7 0x18a045c9fb00c5 0xc74031409392a6 0x2660c38718812b) (w 0x18a04ec11500c5 0x61c40a409f8416 0x2a608f8062814f 0x18a055c40100c5)) (q (w 0x8f403140b5836e 0x3261f08062818b 0x18a067c1870495 0xa3c03140bd817a) (w 0x35e398806281a7 0x18a046c08d00c5 0xfa424940638266 0x256419840d987de))) (q (q (w 0x1d9a072c2b513ca 0x261429b40898112 0x3e617382e504e2 0x207dc4530a4d) (w 0x87c11540fd8422 0xdbc0ec40ff8002 0x411582270106 0x10414a80c50892)) (q (w 0x1aea080c3830002 0x19401d80670156 0x401c8213048a 0x1a9c1b6867280cf) (w 0x4033849d044e 0x27e2086c1010157 0x9fc21d837f053e 0xf643b5876d089a)))) (q (q (q (w 0x21a40e58353006e 0x217416388c5016e 0x41205bc001055e 0x9c417488bb0086) (w 0xf6418f892b053e 0x1340a382c70f52 0x113412c41158002 0x1e0208ac1150eda)) (q (w 0x6a08fc76b0356 0x4560a3811f022a 0x114422981db0f31 0xc1c350841b039e) (w 0x1dec04483530752 0x39c08a87670ef2 0x165c00a8157016e 0xb1c3d4829d0bc2))) (q (q (w 0x4560a382af10ba 0xe08a800304ed 0x23141ec82ef06c9 0x7da08aca2d058e) (w 0x224058831f05b6 0x1a5c3ab87110ef6 0x14cc14e8597022a 0x47c3bc40b18542)) (q (w 0x45407180b0822b 0x540ab80b701ce 0xea2001c003028e 0xe2a091c7430852) (w 0xb04023800d0346 0x39a006c3c1022e 0x113425185d506ea 0x405e800d0eda))))) (q (q (q (q (w 0x11c4368352808f 0x1ea414e85ef0b92 0x4157885d058e 0x4a61ba8000808f) (w 0x14c06e802702a9 0x45c0d1816f000e 0xf6420983c1073a 0xa84299829d0b92)) (q (w 0x28b407e82c70f52 0xcdc07d40078162 0x106c0e785d5004f 0xc1c17582ed0d42) (w 0x1d9c3bd808906a6 0x17bc2cb80070e22 0x217416387a9053a 0x38c3c18007855e))) (q (q (w 0x55c023812901ce 0x4040868003002a 0x8ac00040039046 0x38e0918744808f) (w 0x207dc1d50001 0x59c000410182be 0x1060208000821b 0x205dc0bb0001)) (q (w 0x88c00040b98172 0x2be05780008247 0x2094c2270001 0x8a4000412d845a) (w 0xe601c80008267 0x2026c04d0001 0x207400041379042 0x4fe43e8000827b)))) (q (q (q (w 0x20a1c69d0001 0x1a9c00041499166 0x1be0378000829b 0x2038c0710001) (w 0x214000407b80f6 0x53e4448000810b 0x2024c0490001 0x24c00041539346)) (q (w 0x34606880008127 0x203ec07d0001 0x13c0004155868a 0x5662548000809f) (w 0x2015c02b0001 0xcac000415b88d2 0x57e211800082bb 0x20b0c5c70001))) (q (q (w 0x89400041638746 0x316062800082cb 0x2067c0cf0001 0x2f4000407380e6) (w 0x59e1b48000817b 0x206bc0d70001 0xfcc000408d811a 0x18e031800082d7)) (q (w 0xba000c2510001 0x1ac04e402f81fa 0xe001838280d7 0x295204ec2dd1379) (w 0xb7400e882f05a6 0x2e408283cd04f2 0x3f60018277009a 0xfd4054c29b0151)))))) (q (q (q (q (q (w 0x14cc001808d01fa 0x13405c81050542 0x14cc05440fd8136 0x23407e809d0542) (w 0x13405c81050006 0xe0c09980410136 0xccc16f80d2813b 0x262405a827702ea)) (q (w 0x21c07d81530292 0x48c026800301ae 0x1daa026c041013a 0x2540e6408791ee) (w 0x274001804d000a 0xb74049404d8706 0x1360268003008e 0xc02680df0fad))) (q (q (w 0x226406440039046 0x13c05540438086 0x32c0d5864e809b 0x18a2049c70b009f) (w 0x97417d804f0bce 0x3ec1fa809312de 0xa742f7804301ae 0x5408a80e30072)) (q (w 0x4cc0e58353028e 0xa5406282af10ba 0x68c01d838c8087 0x45409981cb0086) (w 0x51c0718003002a 0x18a2021c295018a 0x10a049c4ab04ba 0x8241fa4043809a)))) (q (q (q (w 0x13c3244095840a 0x24a027c147012a 0xbdc013409585f6 0xb5c120811b03b6) (w 0x188c044877b0752 0x2543b38737060e 0xfd417381e104e2 0x91401d805500ca)) (q (w 0x178400a8115009e 0xb1c3d4829d0bde 0x3140a380e30072 0x113443f4027852a) (w 0xca01cc7330eda 0x21d2019c2af10ba 0x21d201dc0e901d6 0xcc0e5816507a2))) (q (q (w 0xa5406280b101ce 0x38c00a80c3022a 0x51c0218295018a 0x3401c4043809a) (w 0xe0c0218046801b 0x9c02080aa8073 0x9e06183830006 0x11240aa816100dd)) (q (w 0x20ca021c295018a 0x7ec20185eb062a 0x1dec1a181db0922 0x1cdc18383530112) (w 0x2ac00687570ece 0x2f416c809b002a 0x1ea414e85e10b92 0x10c157885d058e))))) (q (q (q (q (w 0x360018039004e 0x58c015829b00d5 0x26c00682a10a66 0x3606180270072) (w 0x7ec24783c10e6d 0x6c48480330146 0x19c00a81150166 0xb0c2c980390136)) (q (w 0xc16388c50f52 0x9e0208147001a 0x922015c5f500f5 0x1c073803b024a) (w 0x9c00a80ab0f06 0xe400682950056 0x1e06183830006 0x14c0ab813100c5))) (q (q (w 0xa8429980dd0036 0x30c00380390136 0x14c08b8084801b 0x14cc3d480dd07fe) (w 0xac1eb82a1058e 0x1e3c3a1809b02ae 0x1c00680c30e8e 0xe41180030072)) (q (w 0x31a003c9090755 0x1912006c0030082 0x4f422581470752 0x54122848500e2) (w 0x3404682dd0706 0xfb400e40278006 0x9c001808d05ba 0x27c00e400d801a)))) (q (q (q (w 0xc046800d05ba 0x1cf40d587348007 0x4fc122400d8e66 0x360068736803b) (w 0xa013c0a50399 0x51c02340038032 0xce08f87728057 0xe605c80bb0ad1)) (q (w 0x77a001c8130005 0x69c23d8293015a 0x285418982f505f2 0x6340c8826f0ec6) (w 0xb840298275011e 0x18fc12281ff05ca 0x49c00d85e70386 0xb1c402829d0bc2))) (q (q (w 0xc157885d01b2 0x10602282e48077 0xee0a380030076 0x1401d80f50081) (w 0x504122403b8006 0x10607581c300a2 0xb1c40289290181 0xec02f80410087)) (q (w 0x5fc025844108ce 0x51c001830f0d22 0x734261800b000a 0x4cc00d84090396) (w 0x1060e681328077 0x64402b809310b1 0x38c00a82a9022a 0xb1c402829d0bde)))))))) (q (q (q (q (q (q (q (w 0x13607580be808b 0x193431e862d06c1 0x179c31f804d01ce 0x72c06c81010022) (w 0x136157885d0266 0x134027c0f50811 0x14614a8a630266 0x6b419d895d03f9)) (q (w 0x4cc0e582af0fe2 0x1024039827680ab 0x51c028813300aa 0xf6412e876c80a3) (w 0x17bc05b8037138e 0x21741a98033053a 0x33201bc015055e 0x974351405581d6))) (q (q (w 0xdc00685cb06c2 0xa742f780e3002a 0x21741a9803301b2 0x15402780e7055e) (w 0x4cc0e583a70102 0x2c025817d028e 0x50c0e580368067 0x2fa01bc0450266)) (q (w 0x424019803703c6 0x2c02880a70096 0xec0a380030082 0x3ac03f88a48067) (w 0x70c002800b00be 0x51c02181010022 0xa04199801a8023 0x23bc1db832504ca)))) (q (q (q (w 0x44002804d0292 0x4cc1d381470086 0x1407a80be800b 0x51c01d80330086) (w 0x2ca002c0410006 0xd8c3b2876d089a 0x564003836b00c2 0xc0198041000a)) (q (w 0x11c411803b028e 0x1dd44f085d2800b 0xbc06e40078eda 0x23cc005804a8023) (w 0x4cc1a78359039a 0x2e0028003008e 0x1aac4a5802d007d 0x18a42f384850b5e))) (q (q (w 0xfa016c6a50e2e 0x121c24280d1028a 0x60c070402f9296 0xbc30b80690c32) (w 0xce219847513b2 0x24a450785e70c71 0xbcc019403780c2 0x276401786270c36)) (q (w 0x15c0d1802d006e 0xd8c3e4805300c2 0xac00182c7100a 0x1dc03c402d82be) (w 0x77c30f841100ea 0x6444a381f90bce 0x17841618525031a 0xce1638805053a))))) (q (q (q (q (w 0x1c3430f89d9005d 0xc029806100ae 0xca017c999038a 0x2664251802f0056) (w 0xc016876b0eda 0x9dc005829502be 0x23c008402d800a 0xb1c40282c30a3e)) (q (w 0x73c10081fc8023 0x106c1f58106805f 0x52c1ec85d30392 0x23c1b1801102a2) (w 0xbc16387a9100a 0x4615787f1023a 0xce16387a901f1 0xcec0bb867d0441))) (q (q (w 0xf6420d81110752 0x184019870f0e12 0x1ea4017801100a6 0x47415787f1058e) (w 0x77416540118006 0xd041b1812f02a2 0xb1c3d4811d07fe 0x15c2d78626806f)) (q (w 0x1dcc1ff8411006e 0x474008869f010e 0xc16387a908ea 0x162418683028023) (w 0xa4421085ad0b62 0x17dc0ef8389062a 0x178408c81f903f6 0x77a01bc4a3053a)))) (q (q (q (w 0x6440888203025e 0x37401b802f031e 0xa742f082c30a3e 0xabc3f882c7100a) (w 0x128c3b2874f0d1e 0x18409a870c805f 0x1dac3b6802f00a6 0x4623a80030022)) (q (w 0xc7c22980350819 0x42017c3630752 0x208c0058005005a 0x2e08e8032800b) (w 0x12008c111005d 0x1aac09040058186 0x68c04c8247031a 0xb60a3801b048a))) (q (q (w 0xb1c402868b0f91 0x3ec0168102805f 0x11c09f8133021a 0xc1638805000a) (w 0x59c0f886b0805b 0x68c1df4033821e 0x6ac3e48621002a 0xde1e0864c806b)) (q (w 0x60c04c801501de 0x3ec0f68247004e 0x44c01a8147025a 0xb1c3d48805000e) (w 0x4201ac11d0066 0x1dec044876f0836 0xd434b87570ef2 0xcc16387a903c2)))))) (q (q (q (q (q (w 0x21fc47880e28023 0x187c14f8379001a 0x231440287890876 0x9741bf844d058e) (w 0x17bc3b3876d0eca 0x443b5802b053a 0xac3e4400d8066 0x3bc32289390346)) (q (w 0x3409589390132 0x92006c2c7100a 0xb400640118516 0xcea006c0050006) (w 0x20140c6402d823a 0x5c44d4035858e 0x14ac322888b0612 0x5e30f8003121e))) (q (q (w 0x28433388f90c89 0x9dc4378733002e 0x1db409981cb0ed6 0x16c158802d10aa) (w 0x9c1d981a3038e 0x51c07d81ef03e2 0xc0238133027e 0x34002810b052a)) (q (w 0x9e51c8484802f 0x103201dc1a30039 0x63c0a581510232 0xfe1638805006a) (w 0x15c30f81c70039 0x1d3c34781e1007e 0x3400287650076 0xb2006c003002e)))) (q (q (q (w 0x14006803b0056 0x4fc123400d8006 0x16002800d01be 0x1aba006c9e50071) (w 0x14ac40b83850062 0x7ca00bc5290b2e 0x3b41bf83b51032 0x205c00b87430816)) (q (w 0x1d3c23a84330a56 0x5e39984c30eda 0x5c48785450c3d 0x81432240178006) (w 0x128c0068017048e 0x1c34158801b0aa2 0xa54001876d01e6 0x18ea006c0050136))) (q (q (w 0x62c0ae827d11f2 0x91409081c7101e 0x53c0a68103048e 0xb41a081470252) (w 0xc14a80050bea 0x3cc0138638802f 0x51c1b1801d80a6 0x68c122807d040a)) (q (w 0x26c001800d002e 0x1f8c00e400d800a 0x57c0aa835907ea 0x147c06e8295001a) (w 0x1404d80030586 0xc240488096801b 0x1f0c06a820501de 0x5e386861f0c8a))))) (q (q (q (q (w 0x193c00ec3fd0c99 0x9e0ff82050c92 0x43c0b48147005d 0x6c00b84c3004e) (w 0x3cc14e85e1052a 0x147c06e8053121e 0x1404d800d0586 0x23c43a140178006)) (q (w 0xa7c1b3890106fe 0x3943e1873312b6 0x9e3b6870d0c3e 0x7fc104801d0c91) (w 0x68c12282090c9e 0x51c08083f5005a 0x130c14e85e102aa 0x5c14a801b004e))) (q (q (w 0x14c487859301e6 0x34161851f01ba 0x3600180050136 0xebc17380530069) (w 0xaf419481a304de 0x13cc479836f059a 0x43f2814709ee 0xa5400188ab08c2)) (q (w 0x187c09b85988003 0x186200bc4e50c8a 0x20ec1e2827305f2 0xc42c86270c0a) (w 0x12200ec2c70f52 0x9e03e844908c6 0x18f4315864106c1 0x4f407580290c9a)))) (q (q (q (w 0xb40d182450492 0x15f400e8027028e 0x474261805d03ba 0x14c00d813b002e) (w 0x243c14a815b01ba 0x3cc00082c30a3e 0xc00680050136 0x1a7c2138696803b)) (q (w 0x1ea42618017003a 0x147c00d890f058e 0x26c00180010586 0xa54006815b000a) (w 0x5e077816a8003 0x243c00086130c72 0xc07982c30a3e 0x600680050136))) (q (q (w 0x99c41883511379 0x7a006c0ef038e 0x7601085e7007a 0xe405186f30e85) (w 0x1914077800d003a 0x3cc3b2870d0c3e 0x6c06e8053121e 0x26c00182c30a3e)) (q (w 0x2e0058002801b 0x174c16b84150049 0x7608e86210c12 0x2242dc801107fd) (w 0x47416387a90d2e 0x8601b8646803f 0x26941f584170221 0xf642e983c1022a))))))) (q (q (q (q (w 0x1c01080f1002a 0x2c00f801d0986 0x243c07982c70f52 0x17402982af10ba) (w 0xb0c28f801b01ba 0x4006811d0136 0xb5a003c003000a 0x1c3c33e85d30022)) (q (w 0x1ea4006811d000e 0x37402e80f3058e 0x26c00082c30a3e 0x199a003c003000a) (w 0x15a41b38387015e 0x1efc01c829f0fb2 0x36c35582e505ce 0x2e04d870d0c3e))) (q (q (w 0x91c42782e50241 0x20c0e681ed03b2 0x1b2006c053019e 0x5c0a386470c5a) (w 0x7c019801d02aa 0x139416387a9001a 0x14c005811d00ba 0x243c07980dd0036)) (q (w 0x164c15085330136 0x1400380030586 0x606188130002 0x11c0e6810f0095) (w 0x41c140038266 0x2002c0090003 0x3c000400784aa 0x2e00980008013)))) (q (q (w 0x3da006c2570001 0x3e00480050016 0x14004800b0a71 0x4e01180008023) (w 0x2432008c0190021 0xc09c40158116 0x1b8c079809b0026 0x2c00486df0186)) (q (w 0x147c07f40038002 0x2600780c30586 0x1b7c02980590029 0x3c00280010022) (w 0x3417080030012 0xe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h11 h15 h27 h31 h40 h55 h59 h61 h79 h94 h95 h96 h123 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u27 (R u15 (R u11 Z518 11) 15) 27)
  have u9 := (R u27 (R u15 (R u11 Z524 11) 15) 27)
  have u3 := (R u27 (R u15 (R u11 Z529 11) 15) 27)
  have u43 := (R u27 (R u15 (R u11 Z531 11) 15) 27)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u27 Z1398 27),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u65 Z440 65),Z1795,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3995 u43 43)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2070,(R u63 Z3267 63),Z4102⟩,⟨(R u82 Z1114 82),Z2330,Z3665,Z4167⟩⟩,⟨⟨Z172,(R (R Z1473 u31 31) u61 61),Z2670,Z3913⟩,⟨(R u15 Z622 15),Z1854,Z2965,Z4014⟩,⟨(R Z964 u91 91),(R u98 Z2148 98),Z3339,(R Z4118 u43 43)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2365,Z3773,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1649 96),Z2736,(R Z3932 u12 12)⟩,⟨(R Z670 u79 79),Z1903,(R u127 (R u123 Z3049 123) 127),Z4032⟩,⟨(R u82 Z1010 82),Z2254,Z3536,Z4134⟩,⟨(R u96 Z1223 96),(R u63 (R u15 Z2402 15) 63),Z3810,(R u96 Z1223 96)⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1731 98),Z2781,Z3952⟩,⟨(R u15 Z779 15),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3111,(R Z4081 u43 43)⟩,⟨Z1063,Z2294,Z3595,Z4150⟩,⟨Z1288,Z2525,Z3858,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1437 96),(R u123 Z2634 123),Z3898⟩,⟨(R Z455 u75 75),(R u34 Z1801 34),(R (R Z2911 u104 104) u128 128),Z3999⟩,⟨(R u82 Z906 82),Z2102,Z3317,Z4106⟩,⟨Z1141,Z2339,Z3697,Z1141⟩⟩,⟨⟨Z184,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2680,Z3917⟩,⟨(R u15 Z633 15),Z1868,Z2972,Z4020⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3460,(R Z4122 u43 43)⟩,⟨Z1188,Z2370,Z3789,Z1188⟩⟩,⟨⟨(R u65 Z238 65),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R Z2752 u119 119) u125 125),(R Z3936 u12 12)⟩,⟨Z701,(R u40 (R u34 Z1917 34) 40),(R u127 (R u123 Z3061 123) 127),(R Z4054 u43 43)⟩,⟨Z1025,Z2258,Z3542,Z4138⟩,⟨Z1231,(R u40 Z2453 40),Z3826,Z1231⟩⟩,⟨⟨Z342,(R u98 Z1739 98),Z2788,Z3956⟩,⟨(R u96 Z815 96),(R (R Z2010 u111 111) u119 119),(R Z3199 u61 61),Z4086⟩,⟨Z1070,(R Z2302 u61 61),Z3613,Z4155⟩,⟨(R u18 Z1303 18),(R u34 (R u18 Z2551 18) 34),Z3864,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,Z2647,Z3905⟩,⟨Z501,(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z4006⟩,⟨(R u82 Z912 82),Z2115,Z3323,Z4110⟩,⟨(R (R Z1155 u31 31) u55 55),Z2356,Z3738,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z195 1),Z1506,Z2697,(R Z3922 u12 12)⟩,⟨Z651,Z1881,Z2991,Z4024⟩,⟨(R u18 Z985 18),(R u123 Z2210 123),Z3465,Z4126⟩,⟨(R u96 Z1210 96),Z2376,Z3799,(R u96 Z1210 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R u1 Z1668 1) 34),Z2761,Z3941⟩,⟨(R Z721 u94 94),(R u98 Z1938 98),Z3085,Z4058⟩,⟨Z1039,Z2265,Z3575,Z4142⟩,⟨Z1242,(R (R Z2484 u111 111) u128 128),Z3833,Z1242⟩⟩,⟨⟨(R Z352 u79 79),Z1746,Z2804,Z3960⟩,⟨Z821,(R u40 Z2020 40),(R (R Z3224 u125 125) u128 128),Z4092⟩,⟨(R u18 Z1081 18),Z2320,Z3635,Z4159⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z3874,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1464,Z2655,Z3909⟩,⟨(R Z615 u75 75),(R u98 Z1839 98),(R u123 Z2941 123),Z4010⟩,⟨(R u27 Z922 27),(R u34 Z2125 34),Z3331,(R Z4114 u43 43)⟩,⟨(R Z1176 u95 95),Z2361,Z3759,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z212 1),Z1510,(R (R Z2722 u55 55) u61 61),(R Z3928 u12 12)⟩,⟨Z663,Z1894,Z3010,Z4028⟩,⟨(R u82 Z1000 82),Z2240,Z3495,Z4130⟩,⟨(R u96 Z1216 96),(R u63 Z2385 63),Z3805,(R u96 Z1216 96)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 (R u65 Z1694 65) 98),Z2768,Z3947⟩,⟨(R u15 (R u11 Z735 11) 15),Z1958,(R Z3096 u59 59),Z4062⟩,⟨Z1048,Z2273,Z3589,Z4146⟩,⟨Z1280,Z2499,Z3841,Z1280⟩⟩,⟨⟨Z374,Z1781,Z2872,Z3986⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2028 40),(R u63 Z3235 63),Z4096⟩,⟨(R u18 Z1094 18),(R (R Z2326 u111 111) u125 125),Z3642,Z4163⟩,⟨(R u27 (R u11 Z1349 11) 27),Z2594,Z3881,(R u27 (R u11 Z1349 11) 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1403 27),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R u65 Z449 65),Z1796,(R (R Z2907 u119 119) u128 128),(R Z3996 u43 43)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2086 u9 9) u43 43),(R u63 Z3269 63),(R Z4103 u43 43)⟩,⟨(R u82 Z1115 82),Z2331,Z3670,(R u82 Z1115 82)⟩⟩,⟨⟨Z174,Z1490,Z2673,Z3914⟩,⟨Z626,Z1855,Z2966,Z4015⟩,⟨(R Z965 u91 91),(R u98 Z2151 98),Z3341,(R Z4119 u43 43)⟩,⟨Z1182,Z2367,Z3774,Z1182⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R (R Z2747 u119 119) u125 125),(R Z3933 u12 12)⟩,⟨Z671,Z1905,(R u127 (R u123 Z3050 123) 127),Z4033⟩,⟨(R u82 Z1011 82),Z2255,Z3538,Z4135⟩,⟨(R u96 Z1225 96),Z2435,Z3813,(R u96 Z1225 96)⟩⟩,⟨⟨Z330,(R u98 Z1735 98),Z2782,Z3953⟩,⟨(R u15 Z781 15),(R (R Z2007 u104 104) u119 119),(R Z3123 u128 128),(R Z4082 u43 43)⟩,⟨Z1064,(R Z2297 u61 61),Z3596,Z4152⟩,⟨(R u18 Z1293 18),Z2537,Z3859,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1438 96),(R u123 Z2635 123),Z3899⟩,⟨Z486,(R u34 Z1802 34),Z2912,Z4000⟩,⟨(R u82 Z907 82),Z2103,Z3318,Z4107⟩,⟨(R (R Z1151 u31 31) u55 55),Z2341,Z3703,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2690,(R Z3918 u12 12)⟩,⟨(R u15 Z634 15),Z1874,Z2977,Z4021⟩,⟨(R u18 Z972 18),Z2198,Z3462,(R Z4123 u43 43)⟩,⟨Z1189,Z2371,Z3792,Z1189⟩⟩,⟨⟨(R u65 Z239 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2753,(R Z3937 u12 12)⟩,⟨Z706,(R u40 (R u34 Z1918 34) 40),(R u123 (R Z3068 u91 91) 123),Z4055⟩,⟨Z1027,Z2259,Z3543,Z4139⟩,⟨Z1235,Z2458,Z3829,Z1235⟩⟩,⟨⟨Z345,(R u98 Z1740 98),Z2793,Z3957⟩,⟨(R u96 Z817 96),(R u40 Z2013 40),(R Z3200 u61 61),Z4088⟩,⟨Z1072,Z2307,Z3620,Z4156⟩,⟨(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z3866,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1452,Z2652,Z3906⟩,⟨(R Z612 u75 75),(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),Z4007⟩,⟨(R u82 Z914 82),Z2117,Z3325,Z4111⟩,⟨Z1156,Z2357,Z3739,Z1156⟩⟩,⟨⟨(R u1 Z206 1),Z1507,Z2700,(R Z3924 u12 12)⟩,⟨Z652,Z1886,Z2992,Z4025⟩,⟨(R u82 Z997 82),(R (R Z2218 u75 75) u111 111),Z3467,Z4127⟩,⟨Z1212,Z2377,Z3800,Z1212⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),Z2762,Z3942⟩,⟨(R Z723 u94 94),(R u98 Z1948 98),(R Z3092 u59 59),Z4059⟩,⟨Z1043,Z2266,Z3577,Z4143⟩,⟨(R u27 Z1248 27),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3835,(R u27 Z1248 27)⟩⟩,⟨⟨Z353,(R (R Z1768 u3 3) u43 43),Z2805,Z3981⟩,⟨(R u96 Z822 96),(R u40 Z2021 40),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4093⟩,⟨(R u18 Z1083 18),(R (R Z2323 u111 111) u125 125),Z3637,Z4160⟩,⟨(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),Z3875,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1469 u31 31) u61 61),Z2656,Z3910⟩,⟨Z618,(R u98 Z1840 98),Z2948,Z4011⟩,⟨(R u27 Z926 27),(R u34 Z2131 34),Z3333,(R Z4115 u43 43)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2362,Z3760,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1519,(R (R Z2724 u55 55) u61 61),(R (R Z3929 u12 12) u43 43)⟩,⟨Z664,Z1898,Z3013,Z4029⟩,⟨(R u82 Z1007 82),Z2250,Z3496,Z4131⟩,⟨(R u96 Z1217 96),(R u63 (R u15 Z2392 15) 63),Z3806,(R u96 Z1217 96)⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1695 65) 98),Z2776,Z3948⟩,⟨(R u15 (R u11 Z742 11) 15),(R u40 Z1962 40),(R u123 Z3101 123),Z4063⟩,⟨Z1051,Z2276,Z3591,Z4147⟩,⟨(R Z1282 u91 91),Z2511,Z3842,(R Z1282 u91 91)⟩⟩,⟨⟨(R Z401 u104 104),Z1789,(R u40 Z2878 40),Z3992⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2031 40),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4097⟩,⟨(R u82 Z1103 82),(R Z2327 u125 125),Z3644,Z4164⟩,⟨(R u27 (R u11 Z1355 11) 27),Z2598,Z3882,(R u27 (R u11 Z1355 11) 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1432 96),(R u123 Z2622 123),(R Z3895 u12 12)⟩,⟨(R u65 Z450 65),Z1799,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3997⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2088 u9 9) u43 43),(R u63 Z3270 63),Z4104⟩,⟨(R u82 Z1121 82),Z2332,Z3686,(R u82 Z1121 82)⟩⟩,⟨⟨Z175,(R (R Z1494 u94 94) u95 95),Z2678,Z3915⟩,⟨Z628,Z1866,Z2968,Z4016⟩,⟨(R Z967 u91 91),(R u98 Z2154 98),Z3397,(R Z4120 u43 43)⟩,⟨Z1185,Z2368,Z3784,Z1185⟩⟩,⟨⟨(R u65 Z233 65),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R Z2748 u119 119) u125 125),(R Z3934 u12 12)⟩,⟨Z694,(R u40 (R u34 Z1906 34) 40),(R u127 (R u123 Z3055 123) 127),Z4052⟩,⟨(R u82 Z1012 82),Z2256,Z3539,Z4136⟩,⟨(R u96 Z1226 96),(R u40 Z2446 40),Z3816,(R u96 Z1226 96)⟩⟩,⟨⟨Z333,(R u98 Z1736 98),Z2783,Z3954⟩,⟨(R u15 Z786 15),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3177,Z4084⟩,⟨Z1065,(R Z2299 u61 61),Z3598,Z4153⟩,⟨(R u18 Z1297 18),Z2538,Z3860,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1439 96),(R u123 Z2640 123),Z3900⟩,⟨Z497,(R u40 (R u34 Z1810 34) 40),Z2920,Z4002⟩,⟨(R u82 Z909 82),Z2112,Z3319,Z4108⟩,⟨(R (R Z1153 u31 31) u55 55),Z2343,Z3706,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1498 u94 94) u125 125),Z2691,(R Z3920 u12 12)⟩,⟨Z638,Z1875,Z2978,Z4022⟩,⟨(R u18 Z981 18),(R u123 Z2199 123),Z3463,Z4124⟩,⟨Z1192,Z2374,Z3793,Z1192⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1663 1) 34),Z2755,(R Z3938 u12 12)⟩,⟨(R Z718 u94 94),(R u98 Z1936 98),Z3071,Z4056⟩,⟨Z1037,Z2261,Z3545,Z4140⟩,⟨(R u27 Z1236 27),Z2474,Z3830,(R u27 Z1236 27)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1742 98),Z2794,Z3958⟩,⟨(R u96 Z819 96),(R u40 Z2016 40),(R Z3201 u61 61),Z4090⟩,⟨Z1074,Z2309,Z3632,Z4157⟩,⟨(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3868,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1453,Z2653,(R Z3907 u43 43)⟩,⟨(R Z613 u75 75),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z4008⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2119 34),Z3327,Z4112⟩,⟨Z1158,Z2358,Z3756,Z1158⟩⟩,⟨⟨(R u1 Z207 1),Z1508,Z2707,(R Z3926 u12 12)⟩,⟨Z653,Z1892,Z2998,Z4026⟩,⟨(R u82 Z998 82),Z2223,Z3488,Z4128⟩,⟨(R u96 Z1213 96),Z2380,Z3801,(R u96 Z1213 96)⟩⟩,⟨⟨(R u15 Z302 15),(R u98 (R u65 Z1689 65) 98),Z2763,Z3943⟩,⟨(R u15 (R u11 Z725 11) 15),(R u98 Z1949 98),(R Z3093 u59 59),Z4060⟩,⟨Z1044,Z2267,Z3578,Z4144⟩,⟨Z1267,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3837,Z1267⟩⟩,⟨⟨(R u40 Z369 40),Z1777,Z2859,Z3982⟩,⟨(R u96 Z823 96),(R u40 Z2025 40),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4094⟩,⟨(R u18 Z1087 18),(R Z2324 u111 111),Z3639,Z4161⟩,⟨(R u27 Z1343 27),(R u98 (R u82 Z2586 82) 98),Z3879,(R u27 Z1343 27)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1470 u31 31) u61 61),Z2664,Z3911⟩,⟨(R u15 Z620 15),(R u98 Z1841 98),(R u123 Z2953 123),Z4012⟩,⟨(R u27 Z935 27),(R u34 Z2137 34),Z3335,(R Z4116 u43 43)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2363,Z3762,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1521 u32 32),(R (R Z2726 u55 55) u61 61),(R Z3930 u12 12)⟩,⟨(R Z665 u79 79),Z1900,Z3015,Z4030⟩,⟨(R u82 Z1008 82),Z2252,Z3517,Z4132⟩,⟨Z1218,(R u63 Z2396 63),Z3808,Z1218⟩⟩,⟨⟨(R u15 Z314 15),(R u34 (R Z1729 u2 2) 34),Z2778,(R Z3950 u43 43)⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1984 u55 55),(R u123 Z3106 123),Z4064⟩,⟨Z1053,Z2281,Z3593,Z4148⟩,⟨(R Z1283 u91 91),Z2512,Z3848,(R Z1283 u91 91)⟩⟩,⟨⟨(R Z402 u104 104),Z1790,(R Z2881 u55 55),Z3993⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2034 40),(R u63 Z3265 63),Z4098⟩,⟨(R u82 Z1108 82),(R (R Z2328 u111 111) u125 125),Z3651,Z4165⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3883,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1433 96),Z2630,Z3896⟩,⟨(R u65 Z452 65),(R u40 (R u34 Z1800 34) 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3998⟩,⟨(R u18 (R Z900 u2 2) 18),Z2091,(R u63 Z3272 63),Z4105⟩,⟨Z1129,Z2333,Z3691,Z1129⟩⟩,⟨⟨Z176,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2679,Z3916⟩,⟨(R u15 Z632 15),Z1867,Z2969,Z4018⟩,⟨Z970,(R u98 Z2157 98),Z3456,(R Z4121 u43 43)⟩,⟨Z1186,Z2369,Z3787,Z1186⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R Z2750 u119 119) u125 125),(R Z3935 u12 12)⟩,⟨Z695,(R u34 Z1911 34),(R u127 (R u123 Z3056 123) 127),Z4053⟩,⟨Z1023,Z2257,Z3540,Z4137⟩,⟨(R u96 Z1228 96),(R u40 Z2450 40),Z3823,(R u96 Z1228 96)⟩⟩,⟨⟨Z336,(R u98 Z1737 98),Z2787,Z3955⟩,⟨Z814,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3198 u61 61),Z4085⟩,⟨Z1069,(R Z2300 u61 61),Z3604,Z4154⟩,⟨(R u18 Z1299 18),Z2539,Z3861,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1444 u91 91),(R Z2643 u119 119),Z3902⟩,⟨Z498,(R u40 (R u34 Z1811 34) 40),Z2932,Z4005⟩,⟨(R u82 Z910 82),Z2114,Z3321,Z4109⟩,⟨(R (R Z1154 u31 31) u55 55),Z2345,Z3735,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z194,(R (R Z1499 u95 95) u125 125),Z2692,(R Z3921 u12 12)⟩,⟨Z650,Z1880,Z2990,(R Z4023 u43 43)⟩,⟨(R u18 Z983 18),(R u123 Z2204 123),Z3464,Z4125⟩,⟨(R Z1208 u32 32),Z2375,Z3794,(R Z1208 u32 32)⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1666 1) 34),Z2757,(R Z3939 u12 12)⟩,⟨(R Z720 u94 94),(R u98 Z1937 98),Z3082,Z4057⟩,⟨Z1038,Z2262,Z3574,Z4141⟩,⟨(R u27 Z1239 27),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3832,(R u27 Z1239 27)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 (R Z1745 u66 66) 98),Z2802,Z3959⟩,⟨(R u96 Z820 96),(R u40 Z2019 40),Z3220,Z4091⟩,⟨(R u18 Z1077 18),Z2311,Z3633,Z4158⟩,⟨(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),Z3873,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1455,Z2654,Z3908⟩,⟨(R Z614 u75 75),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z4009⟩,⟨Z917,(R u34 Z2122 34),Z3328,Z4113⟩,⟨Z1161,Z2359,Z3758,Z1161⟩⟩,⟨⟨(R u1 Z211 1),Z1509,(R (R Z2721 u55 55) u61 61),(R Z3927 u12 12)⟩,⟨Z654,Z1893,Z3004,Z4027⟩,⟨(R u82 Z999 82),Z2235,Z3489,Z4129⟩,⟨Z1215,Z2381,Z3803,Z1215⟩⟩,⟨⟨(R u15 Z308 15),(R u98 (R u65 Z1692 65) 98),Z2767,Z3945⟩,⟨(R u15 (R u11 Z729 11) 15),(R u98 Z1950 98),(R Z3094 u59 59),Z4061⟩,⟨Z1046,Z2269,Z3579,Z4145⟩,⟨Z1268,Z2488,Z3840,Z1268⟩⟩,⟨⟨(R u40 Z372 40),Z1778,(R u40 Z2871 40),Z3985⟩,⟨(R Z825 u79 79),(R u40 Z2026 40),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4095⟩,⟨(R u18 Z1089 18),(R (R Z2325 u111 111) u125 125),Z3641,Z4162⟩,⟨(R u27 (R u11 Z1344 11) 27),(R u98 (R u82 Z2587 82) 98),Z3880,(R u27 (R u11 Z1344 11) 27)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z1471 u31 31) u61 61),Z2665,Z3912⟩,⟨(R u15 Z621 15),Z1852,(R Z2963 u125 125),Z4013⟩,⟨Z949,(R u98 Z2145 98),Z3337,(R Z4117 u43 43)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2364,Z3763,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1526 u32 32),Z2733,(R Z3931 u12 12)⟩,⟨(R Z666 u79 79),Z1901,(R u127 (R u123 Z3045 123) 127),Z4031⟩,⟨(R u82 Z1009 82),Z2253,Z3524,Z4133⟩,⟨(R u96 Z1222 96),(R u63 (R u15 Z2398 15) 63),Z3809,(R u96 Z1222 96)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1730 98),Z2779,Z3951⟩,⟨Z777,Z1997,(R u123 Z3107 123),Z4080⟩,⟨Z1058,Z2285,Z3594,Z4149⟩,⟨(R Z1285 u91 91),Z2513,Z3854,(R Z1285 u91 91)⟩⟩,⟨⟨(R Z404 u104 104),Z1791,Z2898,Z3994⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,(R u63 Z3266 63),Z4100⟩,⟨(R u82 Z1109 82),Z2329,Z3661,Z4166⟩,⟨Z1394,(R (R Z2616 u55 55) u59 59),Z3884,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
