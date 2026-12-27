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
private def s2382270 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128655075131446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416622741) (lf 12617996333166656897094) (lf 3227913)) (node (node (lf 3422724115) (lf 15435874405) (lf 3422724115) (lf 3422724115)) (lf 4094009373) (lf 6510321741) (lf 3211591)) (node (lf 1368227) (lf 118211393167559) (lf 15638257831) (lf 3408249)) (node (lf 3020251149) (lf 5436465223) (lf 134706483716307) (lf 10469531676))) (node (node (node (lf 13745036271623) (lf 13826023502) (lf 13745036271623) (lf 13745036271623)) (lf 35737953558581) (lf 66526426882121) (lf 3178785)) (node (lf 1761463) (lf 516143) (lf 6510338135) (lf 3490135)) (node (lf 1368103) (lf 14564270279) (lf 1049465172316979368) (lf 3383707)) (node (lf 3154468903) (lf 5436416017) (lf 8121131061) (lf 12885426211))) (node (node (node (lf 15944059559947) (lf 16643981379) (lf 15944059559947) (lf 15944059559947)) (lf 94300641436780481776877608) (lf 119311441666201) (lf 3440943)) (node (lf 1794205) (lf 12953551032) (lf 15101296856) (lf 3228003)) (node (lf 8486322021408760414342) (lf 99739700883462732043010058) (lf 7315742765) (lf 117657408552976)) (node (lf 4362477585) (lf 63228026216531) (lf 136905641238713) (lf 15435874339))) (node (node (node (lf 5301985287) (lf 128657222615126) (lf 5301985287) (lf 5301985287)) (lf 9150449853405433594008) (lf 1558297154291458122) (lf 3506491)) (node (lf 35736342732817) (lf 1745091) (lf 958565) (lf 3375473)) (node (lf 1400875) (lf 6241755211) (lf 7315726385) (lf 13087473688)) (node (lf 92487031301390908245950482) (lf 7852433491) (lf 208914457788476) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 13087801408) (lf 1335435) (lf 1335435)) (lf 16443154581) (lf 119311441748167) (lf 3178773)) (node (node (lf 29139004497941) (lf 16241279077) (lf 29139004497941) (lf 29139004497941)) (lf 4362575917) (lf 123709890978005) (lf 3342667)) (node (lf 434221) (lf 7896134315035445444742) (lf 1908841) (lf 3506553)) (node (lf 90673421238059478307651596) (lf 14027448519) (lf 134156727894194) (lf 119857237147676))) (node (node (node (lf 84122371432583) (lf 14631329882) (lf 84122371432583) (lf 84122371432583)) (lf 66524816023607) (lf 53332287332377) (lf 3178789)) (node (lf 48932092911641) (lf 35738222010417) (lf 6376054863) (lf 3473755)) (node (lf 56628540203047) (lf 15638077641) (lf 59930564976683) (lf 3506559)) (node (lf 1450033) (lf 123709085573321) (lf 136905641074869) (lf 1597603))) (node (node (node (lf 95117487743115) (lf 123159127523406) (lf 95117487743115) (lf 95117487743115)) (lf 106115288719513) (lf 136903762026649) (lf 3359031)) (node (lf 1286173) (lf 1597507) (lf 63229100089443) (lf 3359079)) (node (lf 3825606697) (lf 113813212455051) (lf 7315497005) (lf 15369109520)) (node (lf 97318524493969) (lf 102158438002440724053245970) (lf 136905574121656) (lf 16241279011))) (node (node (node (lf 3288473613) (lf 14630559834) (lf 3288473613) (lf 3288473613)) (lf 4228358187) (lf 14832853195) (lf 3408193)) (node (lf 53328528744465) (lf 1745101) (lf 2007269) (lf 3482023)) (node (lf 7181017131) (lf 14027432139) (lf 202317388120112) (lf 123155503644696)) (node (lf 1482805) (lf 14564368595) (lf 3187075) (lf 133052584837166)))) (node (node (node (node (lf 319495) (lf 123158187999296) (lf 319495) (lf 319495)) (lf 1396149973103861810) (lf 118761685926086) (lf 3375385)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 106115557138589) (lf 123709890928797) (lf 3457359)) (node (lf 1482915) (lf 5436416071) (lf 66527500754985) (lf 3375485)) (node (lf 12685025453) (lf 5436465229) (lf 133605831098546) (lf 126454307012636))) (node (node (node (lf 900812294652502150) (lf 1597541) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737953542169) (lf 66526963769369) (lf 3309861)) (node (lf 10330573028833030774792) (lf 11806208975238779568176) (lf 53332555735073) (lf 3375457)) (node (lf 100617059377319) (lf 15638012041) (lf 1630361895557480490) (lf 9663963152)) (node (lf 3288719401) (lf 123709085524113) (lf 66528306077785) (lf 14362632278))) (node (node (node (lf 918828891648401546) (lf 128656685744206) (lf 918828891648401546) (lf 918828891648401546)) (lf 106115288703129) (lf 8265118743802991411352) (lf 3506487)) (node (lf 12684861581) (lf 811075) (lf 133606435250403) (lf 3506535)) (node (lf 12416524455) (lf 120410416439435) (lf 1925351) (lf 136349106503696)) (node (lf 864788446912544936) (lf 133605361361107) (lf 1121530463204868280) (lf 100067235512366))) (node (node (node (lf 82209907429036952849055752) (lf 133055537627226) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 172627486801962) (lf 53332555817045) (lf 3522881)) (node (lf 10625756950164750401552) (lf 1630279) (lf 1612345848116297798) (lf 3391859)) (node (lf 90068884478223274941366282) (lf 14832771277) (lf 64329148555347) (lf 128653061865496)) (node (lf 7852171315) (lf 16443449557) (lf 3350935) (lf 13087719478)))) (node (node (node (node (lf 11208302727) (lf 128655746220096) (lf 11208302727) (lf 11208302727)) (lf 12416639143) (lf 48934106603545) (lf 3490073)) (node (node (lf 1499289) (lf 136355146301546) (lf 1499289) (lf 1499289)) (lf 532543) (lf 1008927827197264028) (lf 3359063)) (node (lf 1482925) (lf 7047094345) (lf 108807751456828358694338600) (lf 3473789)) (node (lf 15906349229) (lf 5436465169) (lf 66528306159669) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 15704342595) (lf 5033517067) (lf 5033517067)) (lf 66524816023593) (lf 119311441764505) (lf 3326247)) (node (lf 119309428007061) (lf 11806208974138999439392) (lf 12986944728738600452128) (lf 3490145)) (node (lf 127005875364007) (lf 58829979623499) (lf 1062978719843958954) (lf 105562780467216)) (node (lf 4362477613) (lf 50033618231379) (lf 1693419988130267224) (lf 15033720928))) (node (node (node (lf 3154255879) (lf 123159664394326) (lf 3154255879) (lf 3154255879)) (lf 136902151184553) (lf 52233044189267) (lf 3359035)) (node (lf 990895282651824268) (lf 1859779) (lf 1876069) (lf 3457387)) (node (lf 11879653513) (lf 8634004080183119200394) (lf 1892527) (lf 95667712540696)) (node (lf 3557187603) (lf 1089990970819895490) (lf 7315628093) (lf 113261375242286))) (node (node (node (lf 114358941221000) (lf 126458870415456) (lf 114358941221000) (lf 114358941221000)) (lf 4362575917) (lf 6241869909) (lf 3227973)) (node (lf 319523) (lf 56630687948871) (lf 15638257891) (lf 3309941)) (node (lf 1053937981793255562) (lf 14832738445) (lf 1666395641519816786) (lf 10940022812)) (node (lf 12416622771) (lf 1761367) (lf 3514795) (lf 123157516910646))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 16443187381) (lf 1540282755513507922) (lf 3211535)) (node (node (lf 5570207763) (lf 15436914790) (lf 5570207763) (lf 5570207763)) (lf 499757) (lf 6510321693) (lf 3490121)) (node (lf 1400995) (lf 113812943986823) (lf 15504007367) (lf 3424633)) (node (lf 7315234859) (lf 5302214727) (lf 134706483716275) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 66524279136309) (lf 48934106505241) (lf 3244321)) (node (lf 14429905031) (lf 4228309039) (lf 6510338127) (lf 3359067)) (node (lf 30239724216359) (lf 15638012103) (lf 1117020815994978472) (lf 3408255)) (node (lf 11142112670088899674150) (lf 6510223377) (lf 112434528969722038816768052) (lf 12886237248))) (node (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 106115288719541) (lf 136903762043033) (lf 3457327)) (node (lf 14698127499) (lf 12953551024) (lf 15101296848) (lf 3260771)) (node (lf 1384489) (lf 99740291179273090748661770) (lf 7315742765) (lf 119856431841296)) (node (lf 106114751783085) (lf 50033618214931) (lf 136905641107641) (lf 15436374118))) (node (node (node (lf 1216014781417340934) (lf 133055269191766) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 9150418326558640242840) (lf 1558297154224275530) (lf 3522875)) (node (lf 53328528777233) (lf 1679561) (lf 1876195) (lf 3408241)) (node (lf 3154485291) (lf 6241787981) (lf 7315529777) (lf 113259898847256)) (node (lf 133602945179827) (lf 6241853525) (lf 778303) (lf 15369355310)))) (node (node (node (node (lf 1597579) (lf 113262583201856) (lf 1597579) (lf 1597579)) (lf 1499191) (lf 14564384979) (lf 3227925)) (node (node (lf 46731190542357) (lf 16242221170) (lf 46731190542357) (lf 46731190542357)) (lf 4362575901) (lf 123709890977997) (lf 3359055)) (node (lf 10773348927599370633250) (lf 8486430125394151096454) (lf 8121032807) (lf 3539321)) (node (lf 11879686315) (lf 114363102478534) (lf 134156727763122) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 31339772715033) (lf 66526426865689) (lf 3195173)) (node (lf 10330573015638421438472) (lf 35738222010401) (lf 1843297) (lf 3490139)) (node (lf 56628540137479) (lf 14027399305) (lf 1630362445917470794) (lf 3539327)) (node (lf 35737416622125) (lf 114912858284177) (lf 1103514964915290292) (lf 13825064995))) (node (node (node (lf 112709673787531) (lf 13825253454) (lf 112709673787531) (lf 112709673787531)) (lf 136902151184567) (lf 136904298930377) (lf 3408183)) (node (lf 10478020867438799912972) (lf 581699) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 7046832169) (lf 129207314784459) (lf 130307900154029) (lf 126453501706256)) (node (lf 106114751783057) (lf 102158438020455122562727954) (lf 136905573990584) (lf 16241680498))) (node (node (node (lf 5435957261) (lf 15369715802) (lf 5435957261) (lf 5435957261)) (lf 4094058539) (lf 14698569931) (lf 3440961)) (node (lf 53330676293657) (lf 1876173) (lf 1892455) (lf 3506545)) (node (lf 3154468875) (lf 14832738507) (lf 202317387923504) (lf 10201374744)) (node (lf 3825639475) (lf 14832804051) (lf 3195139) (lf 136351119769646)))) (node (node (node (node (lf 581639) (lf 12885729344) (lf 581639) (lf 581639)) (lf 1396149973103861798) (lf 1777753) (lf 3408153)) (node (node (lf 116560313385109) (lf 133056342933606) (lf 116560313385109) (lf 116560313385109)) (lf 106115557073053) (lf 123709890863261) (lf 3490127)) (node (lf 1417385) (lf 5973286983) (lf 8121032777) (lf 3391869)) (node (lf 11879686285) (lf 53331750412361) (lf 2007157) (lf 128653330300956))) (node (node (node (lf 1138699) (lf 1876163) (lf 1138699) (lf 1138699)) (lf 66524816023605) (lf 66526426767385) (lf 3326245)) (node (lf 12416393353) (lf 11806208975238779568160) (lf 53332287299617) (lf 3408225)) (node (lf 100616656707719) (lf 1663051) (lf 15906726115) (lf 10939924496)) (node (lf 35737416622097) (lf 1008921229322191048) (lf 66528306077753) (lf 14630469667))) (node (node (node (lf 918828892453707914) (lf 133054732320846) (lf 918828892453707914) (lf 918828892453707914)) (lf 136902151184565) (lf 9150562459341049888920) (lf 3522871)) (node (lf 14832607389) (lf 1630403) (lf 8634112179769926238370) (lf 3309929)) (node (lf 11342766217) (lf 129206509461643) (lf 1925327) (lf 85772107743256)) (node (lf 797232803100295312) (lf 133605361377491) (lf 7852630109) (lf 105564793733166))) (node (node (node (lf 114910844559501) (lf 136354072559706) (lf 114910844559501) (lf 114910844559501)) (lf 172627486720042) (lf 53332555817037) (lf 3547567)) (node (lf 10625756967207516209168) (lf 47834058006599) (lf 1612345848116297766) (lf 3424627)) (node (lf 96218878664843) (lf 15906513101) (lf 64329148555315) (lf 133051108442136)) (node (lf 4094107701) (lf 14564368533) (lf 3416479) (lf 113261912113206)))) (node (node (node (node (lf 13355786375) (lf 133053792796736) (lf 13355786375) (lf 13355786375)) (lf 12282388647) (lf 53332287348809) (lf 3522841)) (node (node (lf 1761433) (lf 136355683172466) (lf 1761433) (lf 1761433)) (lf 4362592311) (lf 995415378645057692) (lf 3408215)) (node (lf 1876141) (lf 7047159881) (lf 136904835915977) (lf 3506557)) (node (lf 1433647) (lf 6510223437) (lf 7852679253) (lf 11678277678))) (node (node (node (lf 1155211) (lf 15705071722) (lf 1155211) (lf 1155211)) (lf 66524816023577) (lf 123709622509769) (lf 3162411)) (node (lf 119309428007049) (lf 106115557171377) (lf 12986944728738332016672) (lf 3514795)) (node (lf 127005875298439) (lf 58829979639883) (lf 1941613) (lf 9664225296)) (node (lf 3288702993) (lf 63227757764691) (lf 1693419988130267192) (lf 1876003))) (node (node (node (lf 5301739527) (lf 14362124374) (lf 5301739527) (lf 5301739527)) (lf 136902151184537) (lf 51133398278219) (lf 3391803)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 827491) (lf 3506539)) (node (lf 15637815465) (lf 8634058123378647646346) (lf 1695919) (lf 100065759117336)) (node (lf 7717953587) (lf 1089990970954113218) (lf 208914994790492) (lf 117659421818926))) (node (node (node (lf 114361021636748) (lf 128657893703776) (lf 114361021636748) (lf 114361021636748)) (lf 4362575901) (lf 6241869901) (lf 3260741)) (node (lf 352291) (lf 47834057990151) (lf 128108608643271) (lf 3342709)) (node (lf 1417261) (lf 15906480269) (lf 1666395641519816754) (lf 95667980976156)) (node (lf 12685058227) (lf 52232775721043) (lf 3547567) (lf 12214640694))))) (node (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 12685058197) (lf 1540282755513507910) (lf 3457297)) (node (node (lf 5570453523) (lf 15704342629) (lf 5570453523) (lf 5570453523)) (lf 499741) (lf 6241820701) (lf 3162443)) (node (lf 1466531) (lf 127008023060679) (lf 15504007335) (lf 3449251)) (node (lf 4094042157) (lf 12322848423588720623686) (lf 134706483585203) (lf 113260167282716))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 35737953558569) (lf 66526426882073) (lf 3293473)) (node (lf 117659959230598) (lf 1581121) (lf 6376087639) (lf 3391835)) (node (lf 56628540153895) (lf 13490512009) (lf 1925227) (lf 3441023)) (node (lf 11879702695) (lf 123709085573325) (lf 136905641320661) (lf 1597475))) (node (node (node (lf 42333143965709) (lf 117661569302606) (lf 42333143965709) (lf 42333143965709)) (lf 136901614297269) (lf 136904298930389) (lf 3522863)) (node (lf 1794187) (lf 12953518256) (lf 15101264080) (lf 3309923)) (node (lf 3288670247) (lf 99740291233316286277107722) (lf 893005) (lf 123154966773776)) (node (lf 97318524526737) (lf 63227757748243) (lf 136904835801273) (lf 15704342563))) (node (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 9150449853405433495704) (lf 121510733439179) (lf 3350935)) (node (lf 53330676293661) (lf 1745097) (lf 1908965) (lf 3441009)) (node (lf 58827026571307) (lf 7315529805) (lf 7047094321) (lf 117657945423896)) (node (lf 100067639189666) (lf 7852466261) (lf 25636356158) (lf 126455514972206)))) (node (node (node (node (lf 106663500660870) (lf 117660629778496) (lf 106663500660870) (lf 106663500660870)) (lf 31339772796967) (lf 14564384967) (lf 3277077)) (node (node (lf 10182981059645284720658) (lf 16643981413) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094074909) (lf 123709890977949) (lf 3408207)) (node (lf 1384611) (lf 8486466154191170060422) (lf 7047274569) (lf 3187075)) (node (lf 12684992683) (lf 1712209) (lf 1099011914909499570) (lf 10469810204))) (node (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 66524279136297) (lf 66526963769417) (lf 3227941)) (node (lf 10330573028833030774804) (lf 35738221944865) (lf 53332555800657) (lf 3539291)) (node (lf 88858040197222780681601030) (lf 15638143177) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 3288719405) (lf 123709085573265) (lf 1117027413064843444) (lf 13825761358))) (node (node (node (lf 95118293082253) (lf 15369617486) (lf 95118293082253) (lf 95118293082253)) (lf 136901614297257) (lf 123709622395033) (lf 3424567)) (node (lf 10478164998020239958036) (lf 614467) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 7046897705) (lf 120410282221707) (lf 130307833233612) (lf 128652524994576)) (node (lf 106114751766673) (lf 120410953392339) (lf 1121530463204868280) (lf 16643981347))) (node (node (node (lf 3288604689) (lf 126458467762266) (lf 3288604689) (lf 3288604689)) (lf 1414164371881738282) (lf 120960977617098) (lf 3473729)) (node (lf 53330676293649) (lf 1876181) (lf 57731273482311) (lf 3539313)) (node (lf 7181033515) (lf 15906480331) (lf 202317119488048) (lf 15369175064)) (node (lf 4094074931) (lf 16443416787) (lf 3293443) (lf 105565330604086)))) (node (node (node (node (lf 4765048839) (lf 15369502784) (lf 4765048839) (lf 4765048839)) (lf 1396149973036711974) (lf 53332287348821) (lf 3424537)) (node (node (lf 116560313417877) (lf 136354877866086) (lf 116560313417877) (lf 116560313417877)) (lf 105565801316524) (lf 1008927827197329612) (lf 3162451)) (node (lf 1482921) (lf 7047028807) (lf 8121032745) (lf 3416479)) (node (lf 15906250925) (lf 5436465225) (lf 8121131123) (lf 133051376877596))) (node (node (node (lf 352267) (lf 15435874371) (lf 352267) (lf 352267)) (lf 66524279119897) (lf 123709622509781) (lf 3162407)) (node (lf 14563877001) (lf 11806208975238779502624) (lf 12986944728738600517712) (lf 3440993)) (node (lf 127005875314855) (lf 50033081294923) (lf 15906726091) (lf 95667175669776)) (node (lf 4362477615) (lf 941365585509941392) (lf 66528305946681) (lf 14631067738))) (node (node (node (lf 3154255883) (lf 136353267253326) (lf 3154255883) (lf 3154255883)) (lf 136901614280857) (lf 9150593986187708924056) (lf 3211577)) (node (lf 121508719730837) (lf 1663171) (lf 8929260084949279064226) (lf 3359083)) (node (lf 15637749927) (lf 129207314768011) (lf 1925295) (lf 10200834072)) (node (lf 1466419) (lf 981902380739748034) (lf 7852630077) (lf 11677491246))) (node (node (node (lf 114910844559497) (lf 15033213024) (lf 114910844559497) (lf 114910844559497)) (lf 1548349) (lf 6510321755) (lf 3178821)) (node (lf 10625756967207516176400) (lf 56630151028807) (lf 1612345848116068390) (lf 3178869)) (node (lf 783720904639398026) (lf 14027432077) (lf 64329148424243) (lf 136349643374616)) (node (lf 7852204085) (lf 16443482325) (lf 3449251) (lf 117659958689846)))) (node (node (node (node (lf 1368199) (lf 136352327729216) (lf 1368199) (lf 1368199)) (lf 101167352135846) (lf 66526963769431) (lf 3391773)) (node (lf 1499271) (lf 4362592303) (lf 1008927826794610844) (lf 3424599)) (node (lf 1876149) (lf 99135754527527676485877768) (lf 136904835915945) (lf 3539325)) (node (lf 3288719403) (lf 5436448785) (lf 7852679221) (lf 12214255651))) (node (node (node (lf 1400971) (lf 16241279043) (lf 1400971) (lf 1400971)) (lf 66524279021593) (lf 136904298930391) (lf 3457325)) (node (lf 972878684850651272) (lf 106115490054320) (lf 123709890961617) (lf 3539297)) (node (lf 6715398561535624495238) (lf 50033081278475) (lf 893035) (lf 13087408144)) (node (lf 4362477609) (lf 47834460741651) (lf 1693419988130136120) (lf 1335397))) (node (node (node (lf 5301985297) (lf 15369683030) (lf 5301985297) (lf 5301985297)) (lf 136901614182553) (lf 12765570287955625001034) (lf 3440955)) (node (lf 35736342732825) (lf 1646787) (lf 860261) (lf 3539307)) (node (lf 15637881001) (lf 1679437) (lf 128658297176238) (lf 105563317338136)) (node (lf 3691405331) (lf 1744981) (lf 208914994790460) (lf 119858445107246))) (node (node (node (lf 114361021636744) (lf 133055940280416) (lf 114361021636744) (lf 114361021636744)) (lf 532541) (lf 6241869853) (lf 3293509)) (node (lf 417827) (lf 56630687883271) (lf 128108608643239) (lf 3252619)) (node (lf 3288703019) (lf 1695823) (lf 1666395641519685682) (lf 100066027552796)) (node (lf 16443154611) (lf 48934106587207) (lf 3383707) (lf 15369420854))))) (node (node (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (lf 16443220149) (lf 1540282755446358086) (lf 3522833)) (node (node (lf 15944596496403) (lf 15705350250) (lf 15944596496403) (lf 15944596496403)) (lf 4362575925) (lf 6241755165) (lf 3244363)) (node (lf 1859747) (lf 127008023109831) (lf 1044962122311188646) (lf 3473785)) (node (lf 7315365933) (lf 14027448523) (lf 134156727894226) (lf 117658213859356))) (node (node (node (lf 9740205152083120300038) (lf 14630469699) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 35737953558553) (lf 66526963769429) (lf 3326241)) (node (lf 1253401) (lf 35738356228145) (lf 6376087631) (lf 3440987)) (node (lf 30239724199943) (lf 14564335817) (lf 59930565173291) (lf 3473791)) (node (lf 96768768688294) (lf 114912858316945) (lf 136905641320629) (lf 1335363))) (node (node (node (lf 86321394720907) (lf 119860592590926) (lf 86321394720907) (lf 86321394720907)) (lf 106115288719529) (lf 123709622493337) (lf 3162419)) (node (lf 14631010442) (lf 106115490054320) (lf 1859683) (lf 3342691)) (node (lf 3825541159) (lf 120410416455883) (lf 892973) (lf 9664503824)) (node (lf 106114751783081) (lf 102157552558725185994768402) (lf 136905574121688) (lf 15704809578))) (node (node (node (lf 1140957193) (lf 123159932829786) (lf 1140957193) (lf 1140957193)) (lf 9150449853405299277976) (lf 14832853203) (lf 3375425)) (node (lf 35736342700049) (lf 1876169) (lf 1941733) (lf 3457393)) (node (lf 3020251147) (lf 7315628109) (lf 202317388120144) (lf 119856968712216)) (node (lf 133052988022946) (lf 7852499029) (lf 3162371) (lf 128654538260526)))) (node (node (node (node (lf 1105927) (lf 119859653066816) (lf 1105927) (lf 1105927)) (lf 11437260579666835947558) (lf 14430134471) (lf 3293461)) (node (node (lf 10182981059645553156114) (lf 16644874360) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094009373) (lf 121510733389981) (lf 3440975)) (node (lf 1417379) (lf 1646665) (lf 7047274537) (lf 3219847)) (node (lf 11611234445) (lf 53331750412365) (lf 1099011914909499570) (lf 15369207836))) (node (node (node (lf 900812294115631238) (lf 1876035) (lf 900812294115631238) (lf 900812294115631238)) (lf 66524279136281) (lf 53332287234073) (lf 3260709)) (node (lf 10330573028832560971784) (lf 35737953509409) (lf 53332555800609) (lf 3318163)) (node (lf 88859811120682653817520134) (lf 14564270217) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 35737416622121) (lf 123709085556881) (lf 2039929) (lf 14362001443))) (node (node (node (lf 112710479126669) (lf 126457662455886) (lf 112710479126669) (lf 112710479126669)) (lf 136901614297241) (lf 136904298930329) (lf 3473719)) (node (lf 10478164998020239958028) (lf 680003) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 11879653543) (lf 129207314800843) (lf 130307430383788) (lf 133050571571216)) (node (lf 106114751733905) (lf 133605092925651) (lf 136904768684216) (lf 16644333688))) (node (node (node (lf 5436088337) (lf 128657491050586) (lf 5436088337) (lf 5436088337)) (lf 172627486801970) (lf 1810525) (lf 3506497)) (node (lf 10625612834976674545680) (lf 1026937276964864194) (lf 57731273482279) (lf 3359091)) (node (lf 7181000715) (lf 13758980237) (lf 1990771) (lf 126454038577176)) (node (lf 3557187605) (lf 14832836821) (lf 3326211) (lf 12214362166)))) (node (node (node (node (lf 1122439) (lf 126456722931776) (lf 1122439) (lf 1122439)) (lf 12416639155) (lf 66526426882133) (lf 3473689)) (node (node (lf 1253511) (lf 133056611369066) (lf 1253511) (lf 1253511)) (lf 103915929829532) (lf 1008927827197329564) (lf 3277139)) (node (lf 1876137) (lf 5973352521) (lf 7047028777) (lf 3441021)) (node (lf 12684992653) (lf 6510223439) (lf 66528306159701) (lf 136349911810076))) (node (node (node (lf 614411) (lf 15436636262) (lf 614411) (lf 614411)) (lf 35737953443865) (lf 136903762043093) (lf 3227943)) (node (lf 14564139161) (lf 11806208975238511067168) (lf 12986944728738600517664) (lf 3473761)) (node (lf 100617059360903) (lf 58829174317131) (lf 15772442827) (lf 100065222246416)) (node (lf 3288719377) (lf 1728595) (lf 66527500640313) (lf 15033172003))) (node (node (node (lf 5301739531) (lf 119861129461846) (lf 5301739531) (lf 5301739531)) (lf 106115288604825) (lf 1794139) (lf 3309881)) (node (lf 121508719730829) (lf 1728707) (lf 8929278099347788546210) (lf 3391851)) (node (lf 12416589993) (lf 8043708269824413548682) (lf 1892559) (lf 10939990040)) (node (lf 3691421747) (lf 1089988771796639938) (lf 7852499005) (lf 13087653934))) (node (node (node (lf 96766755176584) (lf 15369764960) (lf 96766755176584) (lf 96766755176584)) (lf 4362575925) (lf 53332555816989) (lf 3195205)) (node (lf 1335331) (lf 56630687899719) (lf 1612345298024710182) (lf 3277173)) (node (lf 1053936882281627786) (lf 15906611405) (lf 63228563054643) (lf 10469269532)) (node (lf 7852236853) (lf 14832803989) (lf 3482023) (lf 119858981978166)))) (node (node (node (node (lf 1630343) (lf 13825065027) (lf 1630343) (lf 1630343)) (lf 1515577) (lf 53332287348761) (lf 3522845)) (node (lf 1761415) (lf 516151) (lf 6510338139) (lf 3473751)) (node (lf 1026919682631073954) (lf 14027399367) (lf 136904835670185) (lf 3359103)) (node (lf 34637770743847) (lf 6510223433) (lf 8121131093) (lf 12215148598))) (node (node (node (lf 1663115) (lf 16241942642) (lf 1663115) (lf 1663115)) (lf 94298575369917379513745432) (lf 123709622509721) (lf 3408175)) (node (lf 1286283) (lf 106115490054320) (lf 123709823844560) (lf 3162467)) (node (lf 8486285992611741450374) (lf 58829174300683) (lf 7315742797) (lf 113259361976336)) (node (lf 3288670225) (lf 63228026200147) (lf 1693419987324829752) (lf 1876131))) (node (node (node (lf 5301985291) (lf 126458199326806) (lf 5301985291) (lf 5301985291)) (lf 7084382990303170461848) (lf 1558297154291458130) (lf 3473723)) (node (lf 53328528777241) (lf 1679555) (lf 893029) (lf 3285391)) (node (lf 15637749897) (lf 5436448843) (lf 7315726417) (lf 10201096216)) (node (lf 7717969971) (lf 5973385299) (lf 208914994659388) (lf 123156980039726))) (node (node (node (lf 936845489248239752) (lf 136354475212896) (lf 936845489248239752) (lf 936845489248239752)) (lf 499765) (lf 6510321749) (lf 3342661)) (node (lf 811043) (lf 98530627489893313900199942) (lf 15638257863) (lf 3375481)) (node (lf 4094009387) (lf 5436465227) (lf 1666395090623021106) (lf 105563585773596)) (node (lf 12685090997) (lf 52232775721031) (lf 3211529) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7a44ec3d30821 0x1f4a44fc745036e 0x1ce2450c1b70382 0x22864508735036a) (w 0x228e1cb84a30709 0x229616582d109e1 0x229e07c80ff09e5 0x15b2454c32705dd)) (q (w 0x1c8436448ab9142 0x22be3828640915b 0x22c643c850b10fd 0x199a459c4310edd) (w 0x17ec33848b58e42 0x225445988788ce3 0x22de38287029167 0x1c1437248b98cd6))) (q (q (w 0x70415b48bb8e06 0x110622082ee917b 0x22fe14e829b0fa1 0x1792460c50b0b71) (w 0x1bfa461c5fd0e3e 0x1c8435848c58e42 0x2326390871e918f 0x12ec465c5e50d62)) (q (w 0x233e3908658919b 0x18c2468c3a30e95 0xb6c085867d0d5e 0x23562fb86ce91a7) (w 0x1794464c8c90dfd 0x192246cc8c111af 0xda445448db918a 0x237e39086e091bb)))) (q (q (q (w 0x17942b688e18e3e 0xe9c1d582ee91c7 0x239e09481a291cb 0x1caa474c7290bc9) (w 0x12ea475c5e50bf6 0x1f4a476c3a301d2 0x128442b48ef8542 0x129443348f1893e)) (q (w 0x22aa478c8f110b2 0x16dc2b648ab8a16 0x23d6082800c91e7 0x18a4323c70d0c8d) (w 0xac247bc10b03c2 0x80c2d648f984fa 0x168413f85dc91f7 0x6c428a856891fb))) (q (q (w 0x240600c803091ff 0x159c46fc8df0d91 0x16fc45d85689207 0x792482c53d0a16) (w 0x233c333490783f2 0x182e37e860a9213 0x1312485c44f0179 0x1c54359490d889a)) (q (w 0x1ec4006490f8e26 0x17f43884911904a 0x245614c82b49227 0x1a4248bc6bb0d71) (w 0x113c2e849198dd2 0x1394274888f04b6 0x1a4e35d86929237 0x84c48ec5f50c99))))) (q (q (q (q (w 0x1c4c38a8668923f 0x1a8a491c2b51243 0x249e35889258e42 0x196a330c5f90cc1) (w 0x198435549298e2a 0x20a43da800c8cc3 0x24b649287109257 0x24be40487a30019)) (q (w 0x1ee63dc882d0019 0xb14498c191052d 0x17c433f49338582 0x122c1d482ee926b) (w 0x24e639285e4926f 0xb0a475c8eb0ca5 0x10e4220493b832a 0x129c25488568873))) (q (q (w 0x190e2fb86428883 0x24f625184a910b1 0x203249fc21f0425 0x1f4a4a0c8110942) (w 0xbba4a1c80b0ab6 0x20544058945874a 0x1fd425287f6928f 0x2174252886a9293)) (q (w 0x25363df800c9297 0x314006494f85de 0x20943d8885712a3 0x11b24a9c4a70952) (w 0x19224aac2d505ae 0x22e42de49578e42 0x256e4ab866692b3 0x754137495d8426)))) (q (q (q (w 0x2586382869c92bf 0x1bfc4b1c7210d31 0x324b3c40512cb 0x1c9a3cfc7f10f3e) (w 0x17ec32249698dd2 0x10144b0868e8c8b 0x25ae0e182c28d1f 0x20343fa822910c9)) (q (w 0x1fd420e880492db 0x1c54389496f8ff2 0x25ce0aa811e92e3 0x1fe4408822910fd) (w 0x25de0e1811e92eb 0x25e642e87b1023d 0x18ca4bdc67505b5 0x10122f8c10b0be2))) (q (q (w 0x71c4bb46338d32 0x13a42d3897292ef 0x25ce08085cb0b9e 0x25f627184e90b11) (w 0x9bc4bfc9290c95 0x244c3454981842a 0x261625084b89307 0x1a924c3c7210d15)) (q (w 0x262634d86a58e2a 0x96c485498b88be 0x22be457864c9217 0x47a4c6c21f0b95) (w 0x172c2e7820702b6 0xdac261498f8322 0x404082821c9323 0x113c48d898f1327)))))) (q (q (q (q (q (w 0x92416082c50b5e 0xfdc06a80949237 0xb4c1864095840a 0x8160fd821c81ab) (w 0x263e4c98977034a 0x264c09c820512ed 0x264e1e0886c840b 0x179415a88b50e3d)) (q (w 0x1e424cac28b116b 0x9ec3ca499784f6 0x203c1e0881a9333 0x2676145877a9337) (w 0x15b24cfc50b09e9 0x1f5c00648df91be 0x1eb400649a18f36 0x13a42c349a39042))) (q (q (w 0x40409f49a589c6 0x269e35d8728827f 0x26a627284e90b91 0x15b44d5c5f70dcd) (w 0x1f6c20e87ea935b 0x1e2c23e8866935f 0x139c1b9854e9363 0x1b5639086d49367)) (q (w 0x159c4dac8bb0b7d 0x17f432c8270936f 0x26ee0b682709373 0x45413049bd850a) (w 0x464131426184ca 0x1c1437942658226 0x26fe39086ee8de7 0x248415949c18cce)))) (q (q (q (w 0x21b24e2c5df1387 0x177a4e3c7f70252 0x1c5432549c99242 0x244c37749cb8de2) (w 0x244e0ff82968ddf 0x1bfa4e6c6ff0b7d 0x17d438b49cf919e 0x324e8c7030bbe)) (q (w 0x142c4db49d3813e 0x25c438049b78a7a 0x275e2dd85db13ab 0x219a4ecc9570e21) (w 0x179a4edc849094e 0x431489dd8e1a 0x1c5437849df8216 0x272e4e5821093c3))) (q (q (w 0x272a4f1c5e30af6 0x236c2de49cb8bc6 0x272c2be83fb0422 0x1c5436548db8bc6) (w 0x44414b46cb8de2 0x1bc600682c1021e 0x179e2f485e70001 0x1b8a2f4c09d0019)) (q (w 0x8bc46d49cb92e2 0x15f24f2c1df0b2a 0x27a60ef89e78b2a 0x18fa4f5c97f0429) (w 0x1dd24f6c65b0e2a 0x9c24f7c2270452 0x27c615989099212 0xafa4f9c5e304fa))))) (q (q (q (q (w 0x5b43f549f5852e 0x127c251884693ef 0x77c13949db93b6 0x17ec33149f98bc6) (w 0x198e2ca85de8bf7 0x27ee4a082270ec9 0x13524fec12909ed 0x202a26ac10709c6)) (q (w 0x233c38849ff84fa 0x236a501c26f1403 0x128442248db8b2a 0x6dc2b64a059092) (w 0x142c2df4a078746 0x1b9c2fb866c9413 0x26d64da856c9417 0x15fa506c22f0ec9))) (q (q (w 0x24f45024a0f83be 0xacc4ad8210927b 0x281637486d892b7 0x5b44fc85310cbe) (w 0x77c1374a1190fa 0x28560b6852e9427 0x268a36bc7150dad 0xf5a50bc7b90946)) (q (w 0x73c03b4a1987da 0x28462648a109437 0x9b250ec0970019 0x4a41074a1f8bf6) (w 0x21e424f886c9443 0x1a5638686949447 0x1c343424a258cea 0xb6c1a086750d0b)))) (q (q (q (w 0x289e421800c8683 0x131449bc489126d 0x22f2515c4c11453 0x6a42b548bd8bc6) (w 0x28be29e85e0945b 0x171a518c0c5125d 0x258c3704a338a12 0x28de117881c946b)) (q (w 0x1b3251cc53d0ad5 0xea44a34a3b8e0a 0xbba4a3c80b1012 0xa143bf4a3d8916) (w 0x29061f782ee947f 0x15a2345c8c50d15 0x149e0d184f30a4e 0x1302462c05d1015))) (q (q (w 0x10ec1774a4387e2 0x22bc0d14a45886a 0x112c17748af8426 0x17844e58568948f) (w 0x292e1f582ee9493 0x171c2e782030b55 0x68c277852c949b 0x1b8431f86d90ad2)) (q (w 0x197c2fe85f30bee 0x14f413886590cb6 0x17ce0b685e3050a 0x1a6a32dc4891479) (w 0x22842f946d98e2a 0x294621285bc949f 0x274a527ca4f0fa5 0x294e3d18809018a))))))) (q (q (q (q (q (q (w 0xc0420884650715 0x25fe4bf82108603 0x29563d1880913a5 0x173a52bc5930b8d) (w 0x149a52cc21f0a12 0x17dc37086410d9e 0x193432785fd0bea 0x8bc28582130c92)) (q (w 0x2042293c1290bc6 0x294c407849f098a 0x29141a4838a8bef 0x202c40a85f7081a) (w 0x20244e9849f1022 0x294c40784a70f46 0x172c0ae85208bef 0x149c40e864d8b8e))) (q (q (w 0x154c0db88171032 0x10441f689430aae 0x1d7405087ed102a 0x251c21a83a90136) (w 0x202c2fb83ad0e72 0x203c24f8811094e 0x56c2e747a394a6 0x149a52dc157128f)) (q (w 0xfd42604a5d836e 0x17dc1c487a294bf 0x294c40784a71016 0x1e8e1c384c28bef) (w 0x12a4405894108d2 0x17dc40684a5101e 0x2986502852e94a7 0xeb440b8a4f1031)))) (q (q (q (w 0x155c2ad85530efe 0x28c400f80c10716 0x1294529880f1016 0x17dc4a0880d0952) (w 0x250627785688bef 0x293e4a8801f0715 0x1f8c529c1b70be5 0x220c3a4878f110e)) (q (w 0x156c2a982ef14c7 0x293c1d483ad0aae 0x293e236848d0916 0x122c1c583a9129d) (w 0xea44a24a6588da 0x253c1908a64928b 0x251426184c50916 0x293c00280090f7e))) (q (q (w 0x1f5c529883a949f 0x155c2ad8553106e 0xeb439e80c10f06 0x11b2532c2d30716) (w 0x293e5328a4f0912 0x24ea533c3ad0715 0x26ce4d9893b8332 0x1fc43b08a5d1085)) (q (w 0x20ec050809b087a 0x155c2a98411106e 0x1cf42ad89a105a6 0x20a4252882514ce) (w 0x29a6003800b05a6 0x29ae49584a51221 0x1d5e3b087570019 0x149c536c1a90589))))) (q (q (q (q (w 0x4443e187c704c6 0x29a2537c5af021a 0x1042534c2d505ae 0x13041c4894507d6) (w 0x29bc3e7843d098a 0x1e7c534800d0f7e 0x156c2a989a10eae 0x24ac25389a30aae)) (q (w 0x1622537c09b0142 0x47427184e903ca 0xe941f582ef07b2 0x102c1c584c10752) (w 0xe242084a71881e 0x29744474a73898a 0x221c3f187fd1106 0xe2c4a287490eda))) (q (q (w 0x10f4206843514ce 0x154c01f8a7114e6 0x26c05085570ab6 0x21aa538c00b0012) (w 0x21ba53ac84d094e 0x15642aa886d136e 0x8bc53bc05d0fba 0x1fdc3b3874310e6)) (q (w 0x214253cc38d094e 0x15642aa884f136e 0x25fa53dc855071a 0x29f62f189f903be) (w 0x29fe0f285ad0b15 0x2a0616281ff0585 0x2a0e08a811903a6 0xa142ca89d90bbd)))) (q (q (q (w 0x214c0ef821108fa 0x8bc53d8a8314fe 0x1fcc3b188550f0a 0x178c05f8a79108e) (w 0x17824ecca750012 0x276253cc5fd0e22 0x104c04d80a1075e 0x29c453a82ef087a)) (q (w 0x10ec537800b086a 0x129c1cc8a7693b3 0x29ee018807894ef 0x19d253fc07b039e) (w 0x19d616d800113ba 0x22c04380250042 0x1d0a4eec0ad0162 0x1d9c439822f14ee))) (q (q (w 0x277253bc4a70fee 0x162c42949dd81b6 0x16f40ea85930b2a 0x17e432487090422) (w 0x277430886190bfa 0x1cfc42a8785045e 0x207c42587f30ec6 0xde453f8a770f56)) (q (w 0xd744ec84c30926 0x10f421a843b05de 0x26c05085e30826 0x29c453a80330016) (w 0x5b453e45f994de 0x214c53bc22f13b3 0x1d8c42a88510fb2 0x29dc4384a858fe6)))))) (q (q (q (q (q (w 0x1d9c439886f0fba 0x171c54284a70fee 0x140c27f83f50b0e 0xc2c17785510ab2) (w 0x1304208831f06e2 0x26c05085f9098a 0x29bc5388a750016 0x7940fd82c08a07)) (q (w 0x155426945f9920e 0x7744ef4a718ab2 0x237c2794a7783ae 0x16b246fc50b0252) (w 0x55c08f4a87840e 0xb0c16082650406 0x2fc24d4a89950e 0x215425388729517))) (q (q (w 0x7ec5388588951b 0xdc45454a8f9506 0x102c26284c107d6 0x1302281ca6f0a06) (w 0x4340064a6f87d6 0x24ac25389a2821b 0x119c20584c09517 0xb040ab82629523)) (q (w 0x6441624a938586 0x2a56549829704ca 0x2a5e2e384e91499 0x171a548ca910a05) (w 0xc2c17784ff09d2 0xc7c244848b05a6 0x1314260841114e6 0x3144a74a99887a)))) (q (q (q (w 0x1314208831f1537 0x254254ec48b0912 0x122c54e8a450f7e 0x16f44e7826e8f7f) (w 0xa1441f859503be 0x2a242fc822f0b16 0x26c20987f10ec2 0x210c3c184110142)) (q (w 0x1efc3d482d31066 0x2a642f18489091a 0x253a3dfc5031522 0xda401f8327086a) (w 0x255423684c30982 0x140e2818a910f7e 0x1efe3fb84a70fe5 0x273e3b184a70ecd))) (q (q (w 0x1302281c09f0a05 0x114c548c4c506e2 0x211254cc2e305d2 0x11062208847094a) (w 0xea426283210715 0x299c5298740953b 0x2fc3c38a9d061a 0x1ec4534800d007e)) (q (w 0x156c3ed855310c2 0x140c220855710be 0x29742228864953f 0x299c1c58741128a) (w 0x2a862208a691296 0x154c1ad83871321 0x57454e85209323 0xfd443285c70b96))))) (q (q (q (q (w 0x1d044a284c114ba 0x2644533838b1542 0x27404b89490eca 0x217c54f8003003e) (w 0x155c4a588610fb6 0x110453485530ab6 0x294c3c44a9f8a06 0x25141d684910e86)) (q (w 0x156c3ee84c50982 0x2a7c252886d10de 0x11042a98a690aae 0x872529c5031296) (w 0x13cc5048121043e 0x17d4364870303ce 0x132437086e50bfa 0x2974438856d1292))) (q (q (w 0x21cc2c381b70a16 0xfc454187430ece 0xeb4223844507d2 0x156c3ee838d128a) (w 0x1ed4269886d10de 0x29a42ab8a9f094a 0x140c4a584410aa6 0xe2a2faca530826)) (q (w 0x24ac01f8a9d061a 0x7c4c8838a861b 0x12942fa830d0006 0x11045348557153e) (w 0x12a4426430d8a06 0x12a448845f590ba 0x91c16046c99346 0x294e08f82970f6b)))) (q (q (q (w 0xb0252ec551109d 0x130254ec2c50322 0x5d254fc4c3064e 0x16042e18539153a) (w 0x2a740ad81d29543 0x2082551c2c50b92 0x293a552c8250952 0x2512553c46908ce)) (q (w 0xe1c52783e914c6 0x255426184c1075a 0x155c2ad8553154e 0x1b82527c30d0182) (w 0x5b42b58271119e 0x2182531c5e30a7a 0x1cfa553c8510952 0x2772554c7410952))) (q (q (w 0x19242fe861100aa 0x2a8c094821f0426 0x21442a88aa1109e 0x1fcc54a876314c6) (w 0x1e1404e8097050a 0x1eac40f884b0f5a 0x2a0c20985e31346 0x298e554805d036e)) (q (w 0x2a863ec84a90fb5 0xb12531c19b14c5 0x16242d385c312ee 0x25c53885f91532) (w 0x268c3d68977813a 0x254c3d889769557 0xf5c0628aab0952 0xc344aa83e905de)))))))) (q (q (q (q (q (q (q (w 0x17d426184c1064e 0x1eb24bbc503149e 0x287650e809712a6 0xf5c4bb8a631541) (w 0xebc1b9836908da 0xe3406082e906ba 0x293c4aa84c30982 0x25de281830d018a)) (q (w 0x1fd40ef81291301 0x217c431809d050a 0x178c25489530f0e 0x2744f287f294c7) (w 0x211442a876310a6 0x2a842c38a631346 0xd642a885550a6e 0x11141f483f108da))) (q (q (w 0xc9c50e897705de 0x3144aa84c30982 0x293c2fa830d0182 0x146c54b49778a06) (w 0x213c2a88a850896 0x1fcc0ef89810252 0x27404b82ef050a 0x268c410878510a6)) (q (w 0x17d406080c50bc6 0x122c2448503149e 0x28760cd830d12ee 0xcb4542c3290989) (w 0x154417784d70a0e 0x1ec4412801d003e 0x2874254895314c6 0x140c52785f50182)))) (q (q (q (w 0xc344bb848b0912 0xec402e8aa8943b 0x162c544844b098a 0x27404b82ef0bf2) (w 0x12a44a987b1104a 0x12242818a4f0bea 0xc344bb84670916 0x4a452e4a63943a)) (q (w 0x87c0b6821310a2 0x192432c85cf04e2 0x1c4426285fd0652 0x164c54485df0896) (w 0xa143f985f90b16 0x1e1404e809705de 0x298c4d187ad1042 0x30406285e3143a))) (q (q (w 0x11bc2818a4f0bea 0x25dc233848b0912 0x17e42c845fd861a 0x2084324c09d14e2) (w 0x192232cc9a30f5a 0x12a44a987b1104a 0x280a324c5f50cb2 0x1fd432cc5e103be)) (q (w 0x218c04e82850a7a 0x178c25489530f0e 0x14f432c87f28f5b 0x1e14429809d050a) (w 0x2a9c32487ad1346 0x119c2fe8aa10aaa 0x304527897708de 0x178c281830d018a))))) (q (q (q (q (w 0xb545328a68861b 0x217c252886c8a07 0x1f6c25287dc8bfb 0x1d9425287668c93) (w 0x14f423e85e08cb3 0x134e27184d28f5b 0xb608b802d05dd 0x1ec63ec84a30fbd)) (q (w 0x12624bbc3210611 0x12ea24bc49705d2 0x1aec37544998746 0x28761fa85869407) (w 0x16f2527c3af0985 0x1654464c5e51192 0x298e46584b694bb 0x1174532c6a50e45))) (q (q (w 0x127c23a8a698bca 0x8c11e80b09513 0xcd419e86749557 0x11b401f8358955b) (w 0x2abe14582b286b3 0x17924acc9590565 0x29e435148bf917e 0x14f429546a388ba)) (q (w 0x6c192803094f3 0xf0c1dc86748037 0x113422382ee864b 0x291e2228a469563) (w 0x12da559c47508c1 0x1ae2493c45f124e 0xe7c2b34a039406 0x23ac1084ab58a1a)))) (q (q (q (w 0x1f4c12c811e91d7 0x2ae61cb8566956f 0x2aee06f80bf0ef5 0x4fa55ec1cf0589) (w 0x269c3504abf829e 0x1c8c2f249a78bca 0x2b0e2418a629583 0x2b02319c7210c65)) (q (w 0x176c562c7130e2a 0x2b2623a8a62958f 0x2b2e38987150e45 0x101233fc67f05b5) (w 0x176c36cc7130db2 0x1ac2566c59308ea 0x25a436746338c66 0x25a628584f10bca))) (q (q (w 0x12fa567c9070b95 0x240c2784ad1871a 0x2b4e29985869207 0x2b5e2088ad587e2) (w 0x231e38f88c70969 0x1a8256cc5a515a5 0x2b2c2f04adb8d76 0x2b345694add8bca)) (q (w 0x2b3629d84a705f2 0x297a56fc7db135e 0x1f7c5698ae187e2 0xc2c56b8ad915be) (w 0x1f742a987d90fae 0x17ec3954ad78fca 0x2b7e2f2827315b3 0x2b8e3cd87d712a1)))))) (q (q (q (q (q (w 0x22ec2b34ad795ae 0x2b963f2850b1182 0x23aa329c6730ca5 0xa143bd4ae7845e) (w 0x2bae1428adc95d3 0x2b54576c01f0821 0x2bbe2a987d895ab 0x2b843ef4acd959a)) (q (w 0x1f6c56987e5159a 0x2b363ee8ad715aa 0x2b3e2d2879b159d 0x162c567824f0b95) (w 0x26bc20f85a50eb2 0x104c56b8ad50fb6 0x2b4c2098a5e959f 0x297e5668acf0fbe))) (q (q (w 0x2b2e2f28acb0bb9 0x2b4a566c28504dd 0x14d452f846d07ea 0x159c50184b48a6b) (w 0x2b3e10f82c494bf 0x17820aec15d0589 0x2b4e35c86bb0e36 0x130256ac38d0985)) (q (w 0x154429a4ad78826 0x2bc632982148a6b 0x12d428484130b9d 0x154c3ec83970ace) (w 0x2bce45f87d304b2 0xc2e576830b0821 0x1b40d4807b0e69 0xe5c25c806d8ad6)))) (q (q (q (w 0x1acc37185530fb2 0x164c2ed87130e2a 0x9342e74af58b0e 0x14ec2998af495ef) (w 0x11d424f837b06e6 0x1f8c3eb853505de 0x2be61cb856a95eb 0x1ca40fc88bf156d)) (q (w 0x1ae428486bb0b92 0x193420984b514be 0x297a55bc7e30f36 0x9342e484130a12) (w 0x10f43264afb8c9a 0x2bd426187de95fb 0x1f5c177837706e6 0x4fa57ac5350fc6))) (q (q (w 0x240a57fc21d003a 0x11b43ee49038a12 0xbbc1bb836d15ea 0xdb63f187d70a6a) (w 0x2bca29ac585156d 0x1c5439186b30dc6 0x169c2ed811f0e26 0x1c8e3f1879b0b26)) (q (w 0x1c8c29985350b11 0x14ec2a987d9072e 0x2bec08f453586da 0x12d2391c58503c6) (w 0x8744b986b30826 0x47c389824d0e2a 0x16242c985a70bb6 0x154c3ec83970e46))))) (q (q (q (q (w 0x14ec3f1879b0a66 0x152c23a853506da 0xfb43264533893e 0x1f8c29982ef07d2) (w 0x117a299c36d0fae 0x159c37386e90d52 0x127c2a987d9072e 0xdb41db853b08ea)) (q (w 0x1f7c29987eb0a16 0x28d420045338fca 0x14d61cb82f90ace 0x1ac4370806d0975) (w 0x128420086990e42 0x133c481406d872e 0x1abc12e86c50b9e 0xb6c2d3867d023e))) (q (q (w 0x107c20a864d0eb2 0xbe403684130836 0x1f542a987d9072e 0x1f8c3f0879b0f32) (w 0xedc29d85250ade 0xd742a587e506da 0xf4c3ed837306f6 0x1f741e882ef0fbe)) (q (w 0x1f8c3eb836d0a66 0x142c29a8aee80db 0x128403687eb135e 0x14cc3ee83d30fb6) (w 0xdb41db853b0fbe 0xdcc261406d8fca 0x23842f2425d86ee 0x97612e806c86f7)))) (q (q (q (w 0xbbc299c3e914dd 0xdb43eb87e304ba 0xb0c3e9406d80da 0xdb628584f084bb) (w 0x1b229ac2470439 0x26c3ac406d8aa2 0x169c0f185888a97 0x19e633c82da8d53)) (q (w 0x1b9e2b389cb0bb5 0x284389c29f0fa1 0x1aec39485e50e47 0x127c23a84b50d72) (w 0xe5c3eb830b0826 0x274a470c5530fb2 0x1792481c7d70f36 0x25424b9c4ab0f62))) (q (q (w 0x25cc14f87d10146 0x1aec39487d70f36 0xe5c20984b50d72 0x154c3ec87b10616) (w 0x1f741a5846d08de 0x1f5c17784ab11c2 0x154c18540a38fc6 0x28c3ef843d11c3)) (q (w 0x18cc25a40a38fae 0x1f6417c83970c67 0x12843f284130aa6 0xc9420349738fb6) (w 0x1b1426784f70256 0xcf416d867d0d5e 0x12d4451841b082a 0x1ac434e86cd0d22))))))) (q (q (q (q (q (q (w 0x1c9c39087050dd2 0xbe4250871f0e4a 0x12843194691872e 0x1482319c39705f2) (w 0x96c2e782c502b6 0x1f4c319841f0eb2 0x154c3ec8691117e 0x1f843cc87d512e6)) (q (w 0x1f5c177835d0a4a 0x12843e887e50fc6 0x1e2348c4750fb6 0x1d6439a89510052) (w 0x12d44c2841f01c6 0x1e6c38f87210d62 0xe5c2f284a10fae 0xdc43bd85530fb2))) (q (q (w 0x11b4237848f06f2 0x1a443ee834b053e 0x1f8c3eb82ef0942 0x1302247c7d10fb6) (w 0x104c548469188de 0x1a7417c84050d9b 0x1f942f287250e0a 0x1f8c3eb82ef0e3f)) (q (w 0x1f643e887db053e 0x123c3ef85531542 0x11b2247c0a30ade 0x1f7445fc34b0916) (w 0x5560aa852092a3 0x2643ac49738b9e 0x154c3ec8633083e 0x261623a87db0fca)))) (q (q (q (w 0x1f5c3cd80c50bd1 0x123c05189850fba 0x274e2098404930b 0x1a76382869d0809) (w 0x100251ac5930bbd 0x78c2c54a6f95ae 0x2a745294ab78b4e 0x1e6c14c87d30496)) (q (w 0x294e2498ab70fc6 0x9d42c986d90bbd 0x1f4c12582c11546 0x130c20983af0532) (w 0x17a236cca530982 0x1b6423e877b017e 0x123c177879b0e3e 0x154c3ec82f91542))) (q (q (w 0x1f8c3eb89850fbe 0x25443f280a30fb6 0x1f5c17789850fbe 0x19f416d40a38fc6) (w 0x13c435782f5091f 0x161c08584c70c62 0x164c2cf85a10292 0x1bac46085bf0ada)) (q (w 0x1ae435d87090da2 0x142c52f84b50a8e 0xd2c23645e9872e 0x17a423784750fba) (w 0x1f643d8830b0826 0x1e643ea87df0aa6 0xbbc1ae87e50fc2 0x28c3f587e30fae))))) (q (q (q (q (w 0x1ae611d87588cfb 0x161c2c881fd0b59 0xb6c49a86388db3 0x1c9414f85e48c73) (w 0x8bc2df87030e0a 0x142c25380a10fa2 0x1d644a887e50fd6 0x1f641858413087e)) (q (w 0x1f5c177867d0aa6 0x2bba33ec0a30fc6 0x1f544d784750bd2 0x1fac1ae87e10f32) (w 0x1c0e3ed84a50fca 0x1ba434f89d30fb5 0x1fac28584f10d9e 0x1f6417c8a910fca))) (q (q (w 0x129438187df0aa6 0x131c3f287d705de 0x1f6c3f180a30db2 0x26bc2f447038cfa) (w 0x154c3ef87d91542 0xd2c236846f0916 0x1f5433e87030fba 0xd743f287e10f32)) (q (w 0x1fac3f187d705de 0x26c22a40a38146 0x142c4b385b888ab 0x1c0e39385e48cfb) (w 0xb6a38fc8c70bc9 0x10dc4704725944a 0x11d431944378fae 0x1f6432684130c67)))) (q (q (q (w 0x16943f287e30aa6 0x112622485ca918f 0x1f6a355c6bb0d55 0x1932463c7df118e) (w 0x1f8c21b88c7148e 0x28c2d282e90fae 0x19341f7846c886f 0x2b642f248c78a6e)) (q (w 0x10dc46387dc926b 0x28c2d285870fc6 0x154c31987d8886f 0x1f5c47087db135e) (w 0x28c1f887e5086e 0x231e4b487e48c67 0x2302470c8d90fc9 0x1012345c8a30d16))) (q (q (w 0x1a2a4a8c6e90d3e 0xc2c3ed89af05f2 0x11b4199834f0fb2 0x1fac3eb86330fba) (w 0xfc42c987e5086e 0x1f7a319c0a307ea 0xfd41f886330982 0x151452f46338146)) (q (w 0x142c3ee84750bd2 0x1f5429b846d072e 0x154c3ec87e10f32 0x10dc3f584350fbe) (w 0xfbc20985870fca 0x1b3a2f4c6330146 0x1a2e28584f112a2 0x1f942a987d905f2)))))) (q (q (q (q (q (w 0x1f6c2098587098e 0x18cc21b87eb0bd2 0x1a2e34587e48bd3 0x25463ac80990e25) (w 0x1c9c2f2868b084a 0x142c27886cf0dd2 0x1fac3f287db05f2 0x154c3ec8587098e)) (q (w 0x10dc3eb85530616 0xc2a21bc5e90c66 0x1f5c3d88aa1086a 0x28c21b85530bd3) (w 0x10de49a826e8147 0x12e2319c36d0fc9 0x299422f468b9196 0xfbc26247278bca))) (q (q (w 0x231a49ac4c30f63 0xbe41c2496785f2 0x228e17c88a292d3 0x10424c2c18d02e9) (w 0x15440514307860e 0xf524e9c5330147 0x102c2624a258fae 0x122c512837114a7)) (q (w 0x1f8c3eb89d305de 0x102c0514a5f8146 0x274c5128a5f0982 0x1a7c53749d38146) (w 0xbe431986cf0dd2 0x274c1e987db1542 0x1f643f283b714be 0x18ce05184c70aa6)))) (q (q (q (w 0x1f4412582990fa5 0x17242f2869f853e 0x1ca436884f10a12 0xbe420086a10d76) (w 0x2bf420987db1542 0x160431987eb0c9a 0x28c1db87e3098e 0x18ce2a987d90fca)) (q (w 0xbba350c9650801 0x102c54846cf9522 0x2b7c14c825c8da3 0x7544c281750316) (w 0x97601e81610f36 0x872394c48b0981 0x23043f585c3003a 0x100434c87210dfe))) (q (q (w 0xa7c3e887290826 0x100234cc59305f2 0x1a643948413134e 0xf4006825d0b12) (w 0xbbc17c834b0a72 0xf4c1e887db1542 0x1f5c3f1879b13a6 0x1f9405183b700da)) (q (w 0x1b631985530fb2 0x22aa12ec24b0b95 0x1352319c38d075a 0x54c48044d585b2) (w 0x134e08384d28d33 0x4f20f3c10503cd 0xb5c1ea413d8202 0x16ae27485aa87ab))))) (q (q (q (q (w 0xc2226bc10709ad 0xb5c1ec430985a6 0x5d6081817487b3 0xd5a0bbc10302ed) (w 0xb5c1eb435785aa 0xf6e16b83da87af 0x7920a0c1010281 0x13a447d41e5820a)) (q (w 0x16b627485ac8e43 0xd6a0bcc10302f1 0xb5446e435b85aa 0x148627285208e53) (w 0x153a291c4e50a45 0x139c2a6454f89ce 0x1536082890689cf 0x28623cdc2a51141))) (q (q (w 0x41c53848dd85ae 0x2406169897691f7 0x5c2483c3f5150d 0xb341a2417181f6) (w 0xd0e1668342868b 0x168a28cc4dd0a31 0x3f40f045a389c2 0x4b607c812c83c3)) (q (w 0xf1a1e5c2cf0795 0xb3c1e443c7859e 0x4be07c812e8793 0x133217fc2cb05fd) (w 0x3fc26544cd81fe 0x133e07f84ce8997 0x23e24b2c49f1565 0x1f3c51348f98532)))) (q (q (q (w 0x41608285f88f9f 0x8122fcc0fd11ed 0x124426042058576 0x25de14f898091ef) (w 0x2b224c0c2cd1559 0xb3c1924985893e 0x249e24f8926864b 0x24d3c111151d)) (q (w 0x17bc00045ed8bda 0x62f580008bdf 0x42a2f5c6290215 0x18b408546298c56) (w 0x18b6317810a8c57 0x622085c6310215 0x19dc16d41898c7a 0xb6e33d82da8c5f))) (q (q (w 0x179218ec6830639 0x1c5430e45e58e56 0x185638286148c3b 0x622302c6e90c09) (w 0x1aec30c41898dd2 0xc7635d831c8c33 0x186a303c6730c0d 0x19cc30f461b8ce6)) (q (w 0x18c638686be8c3f 0x18ea31ac70d0c69 0x1c3c000463b8e1a 0x18a638786288003) (w 0x1b02317c70f0c5d 0x1bf4300463d8dfa 0x18de37e86368c03 0x19e2315c6fd0c55))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c36146738dfa 0x18b636f862c8cef 0x183a16dc6df05b5 0x1abc312460f8d5e) (w 0x17b635785ec8c4b 0x189a247c6af091d 0x19942f746278cca 0x406080800c8bdf)) (q (w 0x32088c1110019 0x3dc0064107820e 0x40e081800c81ef 0x32087c10f0019) (w 0x1ef400646658f4e 0x19ee3e1800c8cf3 0x32341c7cb0019 0x1f1c00646af8ef2))) (q (q (w 0x36399800c8d77 0x47a002c005023d 0x1ea408f40098012 0x133616884cc823f) (w 0x133a265c2d10995 0x136c26644cf85a2 0x132e26d84ca899b 0x2532267c4db099d)) (q (w 0xb6426946bf9066 0x135e27184d68d83 0x241a361c4e311f5 0xb6408346df89d2) (w 0x3de3d280f6820f 0x19e2164c2c90cc9 0x20cc08f46659062 0x19e641b867a823f)))) (q (q (q (w 0x1aba33dc83f0d05 0x20ec35d46838f06 0x3639e800c8d5f 0x26f235dc2bb131d) (w 0xb544c846e98542 0x1c1610389a68dfb 0x105e2108417091d 0x2302386c36b097d)) (q (w 0x1b1426746a18d42 0x1b62a8806c8e1f 0x1f6438ac33b12d1 0x134c57085868e57) (w 0x159a399c06d0fae 0xfa426047798a7a 0xbbc29987328f4f 0x1a32399c7d70fc6))) (q (q (w 0x1a3c38a468d8d4a 0x15323d4c2f90d1f 0x92c2a647bd842e 0x28042ee47c38b96) (w 0x6600c813e8f8f 0x1f2e004800511e9 0x1b43eb84d30b0d 0xba436883d491f7)) (q (w 0x1caa368c8fb0e66 0x124c261838d074a 0x24644948acd0ef6 0x1f6c32487031582) (w 0x1a94560472b887a 0x241e19d8a6891f7 0xf524a6ca910e65 0xc5c4694969887a))))) (q (q (q (q (w 0x130c1d2855c931f 0x238425387d89323 0x1f8c36c49a7874a 0x1ccc17487d709a6) (w 0xb043e949bd80da 0x275446049d38532 0x1f4c24989329433 0x2a4414c89910b86)) (q (w 0x1cac4a64a258b4e 0x134c2c881d5144a 0x1f7439987e50fae 0x1b444de806d0fce) (w 0x87404e8abe8e57 0x1f4c3e882c5137b 0x177a512c299053e 0x11bc2498a2795d2))) (q (q (w 0x25a43908a2494bf 0x161439982e9129a 0x199a2c2c6d10e56 0xbc41c54a259186) (w 0x29a61bd856a94cb 0x29be56086a508c5 0x9f448a8a0b0ad5 0x230c205864894e3)) (q (w 0x269c2618a5f0e22 0x164c3ee87330fd6 0x104c2c286d10e56 0x1cac4a68969129a) (w 0x26422c2c73305d2 0x1614399848b00da 0x1b461f58a1c8b0b 0x1cae2c483ed0b21)))) (q (q (q (w 0x1182399c98908c5 0x29e436d894d8d56 0x1b6e2ab87d90676 0xcec4a6c94d11d1) (w 0x26462ab87d892d3 0x1f7423786db0fcd 0xc1c3ec46db898e 0x1b6c50ec4a70c92)) (q (w 0x12241f586d10fba 0x85c08246db87de 0x1b8c2b581a9058a 0xe3429e8a790dae) (w 0x1f9c14c87d30986 0x1f5c3f182ef0db6 0x162a52fc58500da 0x1f7419d8a5f1486))) (q (q (w 0xbbc36d837d06b2 0x1f9c3eb85850fc6 0x281453c4a5f80da 0x131c547c703150f) (w 0xd643ee8a5f0676 0xbbc36d87e706fa 0x1b42c287d70fc6 0x2a3c3f34a5f898e)) (q (w 0x161452f8990951f 0x297c521858694bf 0x1f5c3f182ef0db6 0x29ba521c06d0b0a) (w 0x1e9c5214a5f8676 0x1f5c3f182ef0db6 0x1f723d3c06d0b0a 0x2a8425383cf06b2)))))) (q (q (q (q (q (w 0x1e9c2ab87d70fb2 0xbbc2c2806d0db6 0x17c236dc7d70fc6 0xe3426242898512) (w 0x178449684608f4f 0xb0a521c28508fa 0xdec2b34a6f8526 0x2ace54886da955b)) (q (w 0x161a55bc33b08c1 0x2b662c98ac987aa 0x1f9a570c4c70b21 0x11f42304af3956e) (w 0xcec29e8a4295eb 0x16142ab87d915f7 0x1f42580c06d0fce 0x2743e84b038132))) (q (q (w 0x2c1605f89a1053e 0x1dea583c0bf1205 0x2c065808b09960a 0x1b62585c493149d) (w 0x1f8c54784c707aa 0x1b422b86db05d2 0x11f44a64b0d9602 0x1b458087e70676)) (q (w 0x15ac4e585dc9603 0xb1455181a90b26 0x9d4149800504b2 0x2a8e541809301b2) (w 0x1f4c45080e714e1 0x1d6405f89a11546 0x29c639a87e3089e 0xdd45388b071619)))) (q (q (q (w 0x124c56a8b0b0986 0x1b6c1748b010ef6 0x1f9c19d853d1566 0x289415b406d80da) (w 0x1614036899094e3 0x17e60a485f880db 0x22e615b88b90b7d 0x2a8e00480051341)) (q (w 0xc92559c3b70b15 0xc942314b0185e6 0xe14009805705e6 0x23a419d86a50d26) (w 0xe9439a87d91582 0x1e643f0838d075e 0x2b82583c7e706ba 0x234a570c1d5076e))) (q (q (w 0x26454c4b0d82d2 0xa7c3e880a1161f 0x1f9c29e8adc9623 0x2c4e08a829695bb) (w 0x6441d78b0503a6 0xf4c5878712962b 0xb12587c48b08da 0x2c3c12589d3162a)) (q (w 0x1f4c261871306d2 0x100a4e9c48b0532 0x1b34587c8e915b6 0x1b6c03687dd13a6) (w 0x274e29e8a688d9b 0xedc1e986cd0fb5 0x1f74245836908da 0x130a366c6db00da))))) (q (q (q (q (w 0x1b6c03687dd0916 0x3043bd406d8d9a 0x29a61b4846c8d9b 0x2c563ee84a71321) (w 0x240a58bc5571541 0x2c5c1e9846d069a 0x1b6c0368b150916 0x1d405e406d8b0a)) (q (w 0x258c203434d858a 0xd3410f85bb0dfe 0xbe435084250eb2 0xd3628587d9076a) (w 0x14f42bc86ef0bb5 0xd322c2c5950992 0x16143f387e50aa6 0xd363f285950782))) (q (q (w 0xd343ed8a730615 0xfac1fb83ef08de 0x1f8c17784890fba 0xd3603687e90fae) (w 0xd342f48a730c91 0xbbc24483eb07de 0x230a1a6c7d70fc6 0x18cc2dd85e9054e)) (q (w 0x1c5c4d588b70ada 0x26742ef87110e32 0x1244237834d0fa6 0x1b43f4859507d6) (w 0xe343eb87e305de 0xb0a153c7e50a16 0x11721a6c1a904ea 0xa9c3f545858d1a)))) (q (q (q (w 0x1f8c3d882ee854f 0x24b422f45e98fae 0x117c4c484028c67 0xa9e15385e88d1b) (w 0xcec2ed892d08b9 0x155c3f387d90a7a 0x260c1c245e98aa2 0x1b6e29e833b0bb6)) (q (w 0x1b6c377c5510fcd 0xc1c20887d905e2 0x11bc2f483c10fb6 0x249422f46db871a) (w 0x260e56285de8f63 0x1f741f583ef0db5 0x1fa43f585950912 0x1f5c3f182ef00da))) (q (q (w 0xbbc1f784c5054e 0x1f7236dc7d70fc6 0x87c1604a1d943a 0xa9c50e86da962b) (w 0xbbc24483eb07de 0x1932153c7d70fc6 0x1f8c17783f507de 0x1baa36dc2a70fae)) (q (w 0xcec2b3845d0d56 0x155c3f387d90a7a 0xf041c6846f0aa2 0x14f419d86a2962f) (w 0x1f6c27f84108d47 0x171c2628509162e 0xfd41f583ef0db6 0x1f8c17784890fba))))))) (q (q (q (q (q (q (w 0xa9c03687e90fae 0x192450e8afc89ff 0xfac24483ef09fe 0x1f5c3f182ef07ea) (w 0x18cc2ef42a7854e 0xa144c144ff850a 0x1b6e14285de8c67 0xae638e86710571)) (q (w 0x177c566857508bd 0x1c4449486a5143b 0x2c5e14288c31582 0x268258cc5750bbd) (w 0xa9c2604b1b813a 0xbe42ca86a0963b 0x14540c288d28d43 0x15ac2ee88fd0a26))) (q (q (w 0x2c7e37087110ace 0x11ec58f892508c5 0xcec2ca853d0bd2 0x1a843f285510fce) (w 0x1e643ea87e10fb2 0x1f8c177841307ba 0x17a61c683c10fae 0x1f9c2ca853d15c9)) (q (w 0xe342f485530aae 0xa9c03687e90986 0xbbc21a87db0826 0x29722f4c7d70fc6) (w 0x2c3a350c7d30476 0x1f6c2098ae58782 0x2c742f487ea961f 0x27464e885bc8bd3)))) (q (q (q (w 0x1b4a58fc5930af1 0x15443f246d3891e 0x11b401f8b1a9643 0x2c741f4829f0fa2) (w 0xa9c3eb87e305de 0x2682591c5e90fba 0x11b401f8b2595da 0x2b2e29e8aca964f)) (q (w 0x2ca62ca855111c1 0x2743e881df15cd 0x2cae236803f1342 0x2c741f484470eb2) (w 0xbbc2f487dd1646 0x1fac15387d70fc6 0x5722f4c06d0fd2 0x2a820aec52302b6))) (q (q (w 0xfa4324846d0f46 0xbbc2f484c1086a 0xa9e15387d70fc6 0x100a27fc47d09fd) (w 0x1e8e3ed85e98782 0x2c8e2a3854511a5 0x16cc16281a90ad9 0x6440e94b2d843e)) (q (w 0x16fa597c2c50582 0x16e437086ff165a 0x9d41604b2d8dfe 0x8ec13e89589663) (w 0xa9c2228b1c9667 0x2c763eb87e305de 0xe141db833308d9 0x23a44b08693080e))))) (q (q (q (q (w 0x164c2e54b359272 0x1b9a59bc5df043e 0x9f445a4b398b26 0x287623e8a1c9677) (w 0xadc59eca0b0ad9 0xa2c49187ac967f 0x2cf415a47ad8bc6 0x2cf612585ce9247)) (q (w 0x3625a0ca911639 0xf0427f4b438126 0x2d163f485950fb6 0x1c9a588cb111639) (w 0x2cc43e94b4788de 0x25c410f823b0bbe 0x2d262ca8ac114ba 0x269c3ed8551160d))) (q (q (w 0x1dea4d3cb1d0826 0x269c2618493168a 0x1b43f48595163a 0x2c1e2378b48934f) (w 0x177423c854711a5 0x144c16082750bbe 0x25c410f823d046a 0x2b044618a5d165a)) (q (w 0x2c1c261838d0d42 0x16544d3843f0eb2 0xd743cc87d50fc2 0x1b43f487eb163a) (w 0x2d043ee8b110826 0x269e3f18aa28d43 0x1f6a1e4c7250791 0x116c2bc472595ca)))) (q (q (q (w 0x2b9648b84b49547 0x152a38fc3970e3d 0x2c464d78b078862 0x3ac1594b458fd6) (w 0x15b40a485ba9693 0xedc3934b4b8a2a 0x2d3e29e85da969b 0x2d463f58b110e3d)) (q (w 0xc145a9c3d90821 0x2d5e1db845e96ab 0x24e25acc251134d 0x101234ec2f90d3a) (w 0x11d45a84b5b85f6 0x2d76179840496a3 0x2d7e2b581850bb9 0x2d8620183b70b0d))) (q (q (w 0xf1a5b1c2f90809 0xf1e2bd8579010a 0xd161c280370689 0x1f74366c4830d99) (w 0x14aa5a8cb5116cb 0x2c9a1b3c36706c2 0x2d4438f4b2787a6 0x1276061849c96a3)) (q (w 0x12da5b3c3050821 0x2da62ef890f921e 0x28c17182e50939 0x2c445a8449d87a6) (w 0x16545a74b518fd6 0x2db610385ac96d7 0x22fa15bc667056d 0x13025b7c2e907ae)))))) (q (q (q (q (q (w 0x2cac3ac8b719562 0x2d443ef87e30fae 0x18cc3bd4b2b8fd6 0x1fac2ca846f091a) (w 0x2caa5b9cb510fbe 0xa9c1728b7307ae 0x1fa45a887df16de 0x2d4435087de9657)) (q (w 0x2d1c5a887df153e 0x1f6c59587dd0782 0xf5c2364b2b8fd2 0x2c741b482e916e7) (w 0x2d443ef8a9f0986 0x11bc2468a2696eb 0x16545a887df16ea 0x2b044b887eb0fd2))) (q (q (w 0x1f741e08a5e944f 0x1f6c59587e7144e 0x28b41614a278fd2 0x257e4af858a945b) (w 0x297e0de823911f1 0x2d443ef8a9f00d9 0x259e4b387e49657 0x123c36284cf0aa2)) (q (w 0x17842ef85450b3e 0x2b742928ac112e2 0x11bc246877b050a 0x1fac3ea87e11656) (w 0x1b4187856f0fb6 0x2cae5a887df144e 0x100422e8335082d 0x133c36286d9076e)))) (q (q (q (w 0x1f944b382f9098e 0x1f843f185250aa2 0x15bc3ed87eb0faa 0x1f7c513806d05ca) (w 0x258459587dd16a2 0x2bcc56086a51272 0x2b043528b2b0fba 0x25842378a9e92c3)) (q (w 0x2d443ef8a2700da 0x259e17c840092c3 0x28b235cc6b914b9 0x1f9c56e853d04ea) (w 0x1332513c7031356 0x14f43f34a2d8c62 0x1f942b5855115e7 0xe341d888ab1142))) (q (q (w 0x6f415848ab80da 0x16842cf8b230472 0x2f2595c5e10bbe 0x159a5bac2c1012a) (w 0x2de61c88b778a8a 0x1ae6209843f0d71 0x2d443ef89610982 0x2dee3f587e90fa6)) (q (w 0x11bc246899d1305 0x1f4c5a887df16f6 0x2df63f587e90b2a 0x2dfe172831f16a5) (w 0x13125aac2e516a9 0x124c1538b8196fe 0x1ae44b885df133a 0x2df45bd846f1582))))) (q (q (q (q (w 0x25843f587e90b2a 0xa9e3e98b510fbe 0x1fac262837b1155 0x2584153806d0876) (w 0x1f9a153cb510fbe 0x9d42ee853d1652 0x104c52e821f0582 0x2b044b885950982)) (q (w 0x1fac1538b510fbe 0x122c350437b8fd2 0x2d443ef8b1d06f6 0x1b1c26585788d43) (w 0x2c8c2f8850b07be 0x87c5a5856d14ba 0xb0c160838d0352 0x22dc3798595098a))) (q (q (w 0x151c38189ab1272 0x1f84246877b051a 0xc3c15387990faa 0x1f7c4b086a10876) (w 0x9d45b585db16a2 0x25c41bd846f0bbe 0x1fa43f585951582 0x2584350843b1702)) (q (w 0x1f72146cb510fbe 0x10441db83d3168e 0x10ec26084c5063e 0x1f7c4b0828d00da) (w 0xf04393428d96a2 0xdee1eb8358854f 0x2cd2350c5f10df5 0xe5c2a887e505f2)))) (q (q (q (w 0x25c57146b98fbe 0x11bc38f841f0eb2 0x2b8a35cc7df0d72 0x1ae635c87db013e) (w 0x22ae1a2868512f5 0x228c20d82f906c2 0x1f721f1c3e3072e 0x1b4c28c46b98d72)) (q (w 0x1b4e12582be8a33 0x12e2451c19700f5 0x245c3668961872e 0x12e24cec7dd11d2) (w 0x2b4e241828515a6 0x1f4a4cec99d0fbd 0x3043bd80e5144e 0x1f744ce83970d9a))) (q (q (w 0x5d235cc6b90fbe 0x105425a499d807a 0x96c1624a2788fe 0x2ca61fa8a4c95c7) (w 0x22a61f783711151 0x142459ac25b0b9d 0x2d4613e82b2968f 0x24525bdc14b0a31)) (q (w 0x86409e4b7d84fa 0x4f6283801d02a2 0x13525c0c5090acd 0xca45264b838aa2) (w 0x130435c4b8585ca 0x1f8c5c284c4970f 0x1f745c3848b163a 0x15e25c3c28d0d72)))))))) (q (q (q (q (q (q (q (w 0x130a5c4c9390de6 0x122c2228b730e52 0x1f743eb87e3148e 0x1ae41468b87087a) (w 0x1ae423a82a68d73 0x13d2153c7df0fd2 0x9142e54b878a12 0x2e3610385aa9717)) (q (w 0x2fc22f83b71649 0x23a458b86ab0ef6 0x1ae43f487db08ea 0xc2a153c7df054e) (w 0xbe42034b1796ae 0xb941748b1c964b 0x123c1798406971f 0x2c942654b918d8a))) (q (q (w 0x159c2e985791722 0x1f84237847915a2 0x117c5bc83c10faa 0x1b8456d86ab0de6) (w 0x142446188e91272 0xa3429287e3149a 0x1fa41e082a7171e 0xc8c5a04b258d72)) (q (w 0x115c5a987e3149a 0xa3459287db171e 0x2592592c6b9054e 0x2d0619d88e90d56) (w 0x11bc5684b538fce 0x241c2b885da95a3 0x1b84388856715a2 0xcec3f488c3151e)))) (q (q (q (w 0x1f9c29e82a70d72 0x1f8c5268509164a 0xa9e1538b8f051a 0x104c2b8c4750e3d) (w 0x293635c87df054e 0x2c3a4b3c3c112cd 0xa9c1468a4d087a 0x1042153c6b90fd2)) (q (w 0x2e2a35cc0a30646 0x9f44e24a4d8b4e 0x1f4c3ac80eb161f 0x2c9610f824b049e) (w 0x2ce235cc3d30d71 0xe5c27d85870a7a 0x1f5c28483230616 0x104423787e706fa))) (q (q (w 0x2ce623785e08647 0x15c620985710fbd 0x104c3ef86cd0e3d 0x1de22b8c5710fba) (w 0x2d745bd46cd872e 0x1c7c513856b0902 0xe5c29e86cd0d3a 0x2b6c46186e10d62)) (q (w 0xfa41ea4b5d91d2 0x1b8436686ee96f7 0x1bbe3ef85091186 0x75410b88eb0fa1) (w 0x2d5c153821f0b16 0x23a435587df08ea 0x2e2e14685710b96 0x6a415682c70fa5))))) (q (q (q (q (w 0x9d41cb856d0972 0xb1e2c985c10bbe 0x1f7c23a828d1716 0x230c38886e10d62) (w 0x11d45a645c18a12 0x2144754b8b8fbe 0xc3c22f83df0792 0x2c943e88b8b0146)) (q (w 0x1c7c29e85450fce 0x1aac2b787d50fc2 0x176c2e7821f11d2 0x15c42e085c70b26) (w 0x1f7c23a828d054e 0x123a051c8c30e22 0x117420d8415066a 0x161c36283b70802))) (q (q (w 0x131c2b78525099e 0x13c45a087e7058e 0x2b6c3558a3b05f2 0x1f9435886e10e22) (w 0x1bbc46188e91272 0xa9c3ea87e10a12 0xb1e3ef8475051a 0x17062b885c70519)) (q (w 0x13c4143850f1645 0x1b1412d84cf0fa6 0x106c20f848f0eb2 0xe5c38f8545144e) (w 0x1e643ea87e10b9e 0x1ac42b8828d0ade 0x14942ef89391476 0xa9c2a887e505f2)))) (q (q (q (w 0xb1c2e085930bb6 0x1f7c23a88c30e22 0x28e05187df16a6 0xf4c59386b90645) (w 0x2c9c24e89a0858f 0x28c3ee83d315da 0x176c57982a70ae2 0xa3416385c70b26)) (q (w 0x28c3ee85710fbe 0xb1e4618711054e 0xd14191c2f91641 0x289c20d86730d0e) (w 0x14941cb871f16f2 0x28c3ef87d50fc2 0x1a4c46186e10d62 0x142416387db11d2))) (q (q (w 0x127436687e6893b 0x230c37087df0a12 0x176c2a288aa893b 0x289c20d85c70b26) (w 0x1f543f083970e3e 0x28c2b887df051a 0x1a4c46187110d62 0x1274191852511d2)) (q (w 0x176a163c2c70fb6 0x15c4146853d14ae 0x1f9c24e88c30e22 0xf8c34e42c7858e) (w 0x1b343f385510fca 0x1b843ef87d50fc2 0x1f6c47486931186 0x1f74163846f164e)))))) (q (q (q (q (q (w 0x14242b882a70146 0x1a1c20d867287c7 0x14941918345080a 0x17c224ec7d50fc2) (w 0x17743e98185050e 0x171c2e7859304b6 0x107c33f814b0eb2 0x14f45ae831b0ad6)) (q (w 0xe5c24e87e70d9a 0x16bc3cc87d50fc2 0x1a4c46187110dc2 0x120423f88e915b6) (w 0x11bc59387db0fbe 0x28c3ee828d058e 0x28e1f18571054e 0x28c036844b1509))) (q (q (w 0x101a163c28d054e 0x11a429c43e3864a 0x15c618f84c4893b 0x112c2e0cb570821) (w 0x1aac3ee828d00da 0x15c405182a711d2 0x28c153806d0896 0x16c1f14571851a)) (q (w 0x1f8426283b10e6a 0xcf4036830f0f32 0x15c43ed8323070a 0x176c2a2853d0fce) (w 0x23a4388869315b6 0x171c2c987dd1186 0x28c036844b058e 0x2ba21f1c28d054e)))) (q (q (q (w 0x23aa2b8cb27091a 0x44315812d03da 0x133c27884f70a1e 0x154431e86370fca) (w 0x1f6c19183450d0e 0x151c29e87e70ae2 0x28ec2ed85df0a8a 0x23a449c87110d26)) (q (w 0x1f841f184571186 0x171c2c9856f0f32 0x112c16385cf043e 0xa3415380a300da) (w 0x1b422584c4825b 0xa3415380a3058f 0x112c348812d071a 0xa3405182a700da))) (q (q (w 0x2872096caef0147 0x2aec481428d850a 0x110c3ac8985054f 0xc8e20987250826) (w 0x14b42cd80390681 0xe6c54780398bb6 0x1f94264853d073e 0x1c4436b84b50aae)) (q (w 0xc8c4618ac10d62 0x28c3ec87d50fc2 0x4b43f387e90826 0xd0607487588647) (w 0x2dca191c3230fbd 0x51446943e3868e 0x5fc2cd859d0ae3 0x15a455a856706be))))) (q (q (q (q (w 0x2a3c279852d0bb6 0x1f9456e84c90a7a 0x1b5c2a985570fce 0x2b0437087111476) (w 0x1f543f088c31272 0x1fa405187d90f32 0x16a42e546378a12 0x176c2a98af28b53)) (q (w 0x28c3ec88c30e22 0x18de31b85c70b26 0x18da153c2a70a95 0xd0a191c7df0646) (w 0x26421a1c97b0d0a 0x107c201454b8146 0x18f619485c68c6f 0x1f84547853d0071))) (q (q (w 0x230c38880a30faa 0xe63f38ac10dae 0x1732339c35f1701 0x17422e6c593043e) (w 0x280c2b546878b26 0x5434082fe8d23 0xe6c2cb84f30c5e 0x231c470850b073e)) (q (w 0x1f9405187d50fc2 0x132425a89391476 0x1fac3f288c30d62 0x1fa43f58b0707f2) (w 0x15a40be852c802b 0x123c0a3810b0a82 0x165c2cc85bf09e6 0x2384285839f0736)))) (q (q (q (w 0x13243cc87d50fc2 0x28ec46186ff0dc2 0x1f9456086d71272 0x1ac400a89af096a) (w 0x1fa43f387eb1186 0xc8c3ef812d0a96 0x6e40de85f0802b 0x144409284f282fb)) (q (w 0xc8e12582c085ff 0x144624786f90b45 0x2b6c2ed859316c1 0x134c46188e90e22) (w 0x12dc15387db0aae 0x4b43f3853d1196 0x1f7c05187d90fae 0xdac52042a7802a))) (q (q (w 0x164c56d8b608a83 0x83a2cbc8e111d2 0x1a842d1462f843e 0x7dc1f285108d03) (w 0x18b234ec5e10bb6 0x15ac37b850f030a 0x7dc1cd85a30ace 0x2ad42ed869d07ca)) (q (w 0x230c56e86e10e22 0x1f9409687e70a7a 0x1e643ea87e10a96 0xa9c00a856f0fbe) (w 0xa9c2d78b10802b 0x114200ac0150fbe 0x7ec0f2412d87d2 0x1c8410382c0854f))))))) (q (q (q (q (q (w 0xdac525454b8b5a 0x1ae60e68b588d43 0x2d92377c16f0a61 0x1f7c00a86f988ea) (w 0x1c9637f85b8802b 0x15b2463c03f06b5 0xe8c24c88cb9406 0x1ae635c87589207)) (q (w 0x16fa4d7c3c10801 0x165447048d791ae 0x19863308270943b 0x1e8e209843d0f45) (w 0x5fc2cd83110ae1 0x13c4279856903ee 0x142456e85db0ace 0x1e8c25f8a9708de))) (q (q (w 0x25c44d583390a5a 0x2a3c56d8a3b0dae 0x23a449c8ac10e06 0x1f543f087e90992) (w 0x545c789450f32 0x155c3f287d70fc6 0x1f642a987e70a7a 0x2e3c4a282c70146)) (q (w 0x1f643eb87e3002a 0x2a3a0bfc7dd0146 0x13242ca8b6b1546 0x25c449c86f30fba) (w 0x1f940bf87eb1582 0x1f642a987e70aae 0x2b6447041f78146 0x134c5c784130876)))) (q (q (q (w 0x1f642a987d70aae 0x1b40bf87eb0146 0x131400a81f70fd2 0x1f8c00a8b8f128a) (w 0x5fe05187d90fae 0x291c21e848b16e5 0x7dc50e87ea83ef 0x2e3c3f187d70826)) (q (w 0x2a3c199817f002a 0x155c3f287e90992 0x28c3ec85530fce 0x2a5c339803883ef) (w 0x2dac58e87eb061e 0x7dc25f846f0916 0x1c0c54789711356 0x25143f484c91582))) (q (q (w 0x1f5c3f18015171e 0x1f9c29e85570fca 0x115c05187d90aa6 0x165c3ed403982fe) (w 0x104c225843b0fd6 0x154c3eb855709a6 0xe403680a30fb2 0x2e3c4a284c5002a)) (q (w 0x1f8c05187d9002a 0x75410e40158fae 0x28e204838a8073 0xfd4177417f88da) (w 0xcec2c2871483ef 0x10262fd8270858f 0x291a2b8c6530425 0x12242604585874a))))) (q (q (q (w 0x166e10182c08b2f 0xa7c3e885010439 0x64429089a703f6 0xcb416282c102b6) (w 0x6a415f45c58b8a 0x17162e280148ce7 0x5762e2832d02b9 0x17242e2c3f10b55)) (q (w 0xe8c34884988f47 0x238610385c88d23 0x2da250ec1e70439 0x2c24520c48301c6) (w 0x6444d381cf0e6a 0x23842e48593058a 0x1f7c00a82c104ea 0x5434f815d0826))) (q (q (w 0x254606f895082bb 0x1bac48b86f90969 0x1f941cb850b0ada 0x104c2a985510fb2) (w 0x1a42525c2c50352 0x1f4439a80990682 0xa444d3829f039e 0xd060c881a9002a)) (q (w 0x142c1cb89910fc9 0x1c644d585690ad6 0xd043bd84830bc2 0x6a452587e70a7a) (w 0xb0413a8413058a 0x1a0c7eb0fbe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(10,95663820357678),(12,1035923583082487945),(13,109412682498185),(22,7822338328240803946633),(28,101167352037427),(54,1094498417932353582),(74,14832607381),(81,8006855317922267128010),(106,1035945575462789254),(123,9262120995),(128,106663836205190),(129,106664104640646),(130,12953501875),(131,15234842758),(133,14905419600110310195234),(134,106663970422918),(135,106664238858374),(136,106664775729286),(143,107214464712872),(150,8265118743802924302488),(151,10847144912192706764806),(158,8560329705973257543854),(159,1035923583082487942),(160,1035927981128999046),(170,1049465172316979367),(174,75263897389742921693773870),(184,10994736874783114616842),(186,95669055742090),(187,128654404575370),(188,128654538793098),(190,15089887047994768236578),(191,66499000730108219992170698),(196,128452353101016640017219596),(240,11289920813158069854226),(242,12215287987),(243,16241819827),(251,9039931538342447481026),(258,69823878667341090608521391),(302,1121530462130938039),(304,1116998273120780440),(306,1116994424628682904),(324,123616354697178089397747746),(326,940939013525358918276846436381),(339,12685066419),(347,15200409884801068564512),(348,14056711751131564736544),(355,2170472871651972895427733620392015),(356,9262121027),(365,14794739153262386675778),(383,13208413748962376736809),(384,66801232180508277658476745),(387,1040450275608510671),(388,963883583378350214),(389,69521204589670402503540930),(390,15101075551),(398,129661131472797063147208712),(401,136902151209143),(402,2028466291749516060052333485178886),(416,614085967338203259468524535854),(417,2150183031385254387290908018622474),(418,6775141880085588885621298107613254),(422,12952510513),(427,981897982156300426),(428,70730278001252019864174786),(429,1053962173263995018),(435,1630361895557636173),(438,1612355193965133894),(445,4908922546521090517159659309727938),(483,916177787583101432530488442964),(484,2312442308819152052944432278290450),(485,12470512453668838203410),(490,119861130461395),(491,133055269994707),(492,133055538430163),(493,133055538446547),(497,73148129640483477639520461),(516,238048428654634),(523,122408203798455938494070850),(539,51681207746610),(540,8412692696941886718105),(544,119861130412127),(548,1121530461929537689),(554,9150593986187910349000),(583,14942313105852063088706),(587,123160135155868),(588,12986944728738331623441),(590,8707921672962987221162),(613,194620672491619),(614,194621209362531),(615,194621209395299),(617,128658297348290),(618,16242229475),(619,133056612294850),(627,15906717900),(639,522469239929061405),(641,123708951257183),(648,2434178864865468816033824912195636),(652,2434149150677748508063339809095720),(656,128108541313192),(657,136355079848104),(659,299613832073193869244570656793),(665,15101239507),(666,869295345343209638),(672,8412710712439840768194),(677,136355885252801),(678,12416630963),(679,15906472108),(696,1950092727270432806),(706,75264044999737504878420162),(715,123709756735701),(717,134703127953589),(721,13724918087124272185396),(724,1121515068766748853),(725,134706416484532),(726,136355885252788),(736,104580053358488043983175771),(738,134706416525492),(742,1121523865060548665),(754,28991799358),(755,14351864145614343323654),(756,12618090912057635045463),(757,14315123789751604543522),(758,14942159955973048975366),(759,15089733908562725388294),(760,15089887040847405711394),(761,3948067154765487136797),(762,125908444364895),(763,12885680192),(764,2312442300053332916468614301057042),(765,3547451),(766,1035947775424774239),(768,3252489),(770,3481873),(771,3547409),(773,3252501),(775,3318037),(778,3449113),(780,3514649),(781,3547417),(782,3416349),(783,3547421),(786,3318049),(787,3350817),(788,14499591230488700059682),(789,14647165183078376472610),(790,14794739135668052885538),(791,11437814525719537401894),(792,3187043),(793,522469239996006429),(794,3186983),(795,12618009847264073891865),(796,10884029409635961733186),(797,3186987),(798,1121530462131069129),(801,3481903),(802,3547439),(803,3186995),(804,981902378188660782),(806,9187577553475574890696),(809,3547447),(812,981902376712265752),(813,8412728729038447247554),(816,190769428660266),(817,1711434386572542012),(818,9262121061),(824,3547457),(825,106115490054193),(826,2028448957264014187361744988487686),(827,3285347),(828,126453099315302),(829,133050169081970),(830,36574286151890077722796102),(831,15052993570294320398402),(832,2434178864865468816020628893401122),(833,85771169087516),(834,3187019),(835,1121523865061097589),(837,3579091739247529934880),(838,3468402267056799146066),(839,2170472871651935988428787184951366),(840,32644576221332034076016657),(841,3514703),(842,3187027),(844,109962371203209),(846,63140763971218915807341201539184787522),(847,1121498023718281262),(848,8412710709141305884866),(849,32342234076958386819817532),(850,3416411),(852,1121529913046130869),(853,3514715),(855,128652122570858),(860,477900774514245083507443744792),(861,8412584596255769239727),(863,15369060486),(864,15705358563),(865,15235301551),(868,963883579217068127),(869,3039591),(870,1657383493724545103),(871,8412728726289198416066),(872,133605831188693),(873,1121502422705299632),(874,3383659),(875,3416427),(876,9150679560628882538706),(877,208914994659357),(879,136355885326525),(883,522476937382953040),(884,172630506594333),(887,1630361895557480459),(888,7158205996492928401542),(889,3449203),(892,95664021938222),(894,1013429776818987146),(897,28454928446),(898,73450656130690777185951888),(902,1013428677374484683),(903,222109000089699),(905,100067235586094),(906,826976288808761382545797021775),(911,3579091739248066945086),(912,136355885252793),(913,118209177444398),(914,1855549574715605080),(915,423388948615282750),(916,1026940026280878283),(917,133605831123122),(921,1544786355342164042),(939,83572145831960),(956,202317321011280),(973,95667175825457),(975,100064820248630),(977,9187568547375093317812),(979,15101263953),(980,264950301715324217337498435663),(982,32342270965928638678302749),(984,1860038329325281362),(986,106115490046121),(988,123154564431968),(990,1515699),(991,981897980679020598),(993,1121530462130938035),(995,173180866887740),(997,8412589094907325808808),(999,136348703965304),(1102,1094495120471548102),(1103,1008901983707070513),(1104,105564794388529),(1105,936852638154465425),(1106,196819561537603),(1107,196819561537571),(1108,1026942225639678146),(1109,3724368744495445259213762556098501381221564482),(1110,3383655),(1111,18740416487087378616631334),(1112,1117019166458323040),(1113,9150621011629736509529),(1114,3468280653922062172192),(1115,3449209),(1116,299612924825291731921409540128),(1117,3088753),(1118,11806344084876599492625),(1119,1058469622188753101),(1120,1693419988130259032),(1121,27716730942),(1122,927847080649941009),(1123,128657491853515),(1124,4464634535077439062072),(1125,194070782279728),(1126,3579091737048506679328),(1127,3383611),(1128,1035907085978312785),(1129,2028448957264014187371642338213922),(1130,3481959),(1131,4464580491881910616120),(1132,4464634540025644253246),(1133,36574249222369282846285874),(1134,134706416500947),(1135,36573806514018464341295151),(1136,1121523863249158325),(1137,468426043662254128),(1138,8412670175645416308881),(1139,91277699689437103546294314),(1140,28723363902),(1141,423372453591834674),(1142,12986944728738331566097),(1143,105564793733183),(1144,123159933796447),(1145,13577348622738778431536),(1146,106664641511558),(1147,123709555384477),(1148,175926222979120),(1149,23287545918),(1150,208915330334773),(1151,1657391190573965353),(1152,977398780709625990),(1153,31435650401717404901310481),(1154,4464594007628595003440),(1155,32342234076958386819817534),(1156,176475777499178),(1157,9187491964736656015496),(1158,123709018415257),(1159,14056855885013754511392),(1160,117657006293078),(1161,103916265373852),(1162,1441187618913386528),(1163,3514721),(1164,3481935),(1165,1121520015226888345),(1166,3449143),(1167,1896049531741986854),(1168,3121473),(1169,31435023081800216737087520),(1170,3383643),(1171,3579082731499056414752),(1172,3416379),(1173,119856029548634),(1174,3121499),(1175,105562378387520),(1176,103915929870492),(1177,106115221586076),(1178,15101239504),(1179,68917073748282960456048834),(1180,28186492990),(1181,15906381997),(1182,123159665295455),(1183,1396217593471623206),(1184,13577290083641479004199),(1185,105558351282222),(1186,8412728724089973891266),(1187,1121515066820534441),(1188,981902378725531702),(1189,125908712865887),(1190,423388948615217214),(1191,7822338331541016494214),(1192,6419903821452482453533),(1193,117656737538127),(1194,14765744323),(1195,3383607),(1196,299616551602750575809202159648),(1197,19647332235249631732580384),(1198,1445689569004937254),(1199,11585654290203432960060),(1200,12986944728738600443936),(1201,3383639),(1202,190222021910602),(1203,846785747288966696202599587919),(1204,3948026620722459303998),(1205,106115489980589),(1206,9150548936445525671993),(1207,9150593984536427307062),(1208,3416445),(1209,75264118800224048238756007),(1210,9150593972441799458873),(1211,32989040230438),(1212,963869287847886934),(1213,14315123807345938333762),(1214,16309330098),(1215,1418667971240714290),(1216,2028466290842674116885172300431366),(1217,522469239996006460),(1218,436899197540089888),(1219,3383631),(1220,2842967),(1221,1544786355409346642),(1222,136905573990457),(1223,16617155289764583561958767352223170594),(1224,127005270589486),(1225,8486484121853924925523),(1226,3468280653921256734749),(1227,1035913683047817277),(1228,1089956879381569597),(1229,8929206021953145167936),(1230,11678351531),(1231,1612355193964904486),(1232,95666773737518),(1233,113258959781966),(1234,16309330130),(1235,810743601982406702),(1236,16711983288),(1237,3481969),(1238,233653200879664),(1239,103367400751576146292432966),(1240,1008926173768187997),(1241,15906513089),(1242,4464580488582838812720),(1243,4464594007628595200056),(1244,227053312376874),(1245,1414189111027662895),(1246,8486331036855090684078),(1247,3383667),(1248,3039553),(1249,14056711752231344865312),(1250,35062243262501873290510368),(1251,8486484158686758821927),(1252,176479401639996),(1253,3121521),(1254,1855549573910167608),(1255,981897978665754648),(1256,4464634533977927417912),(1257,481936842544365616),(1258,3121529),(1259,4464634542775094444088),(1260,4243233074343886381103),(1261,123159933730911),(1262,381132868086438622484051445136945460682762),(1263,2028404384168011861222355525255174),(1264,3416435),(1265,35063091961366193306525746),(1266,4464630032027500339225),(1267,1666398390298755122),(1268,1666398390298755127),(1269,1418667971173564454),(1270,2580783),(1271,1116976274834137143),(1272,2398355985748245954592),(1273,427877702486540320),(1274,7121271973751182164124),(1275,1116988373153439787),(1276,1414193511288725546),(1277,554661822215434069496056717367),(1278,13208332681418425950255),(1279,113262583201853),(1280,3121467),(1281,3023201),(1282,3481963),(1283,1657381843986931729),(1284,1693419987257720888),(1285,3023169),(1286,7895891077217273716791),(1287,1666395090623021111),(1288,40213690417003474731288959295154479151),(1289,1414193509074174007),(1290,1630362445917274159),(1291,1008919575490773087),(1292,1715937986267111512),(1293,869287646546985096),(1294,1089972277175812262),(1295,1950092727538827306),(1296,93695551328666912121307183),(1297,1035951074228093023),(1298,21542715454),(1299,12986944728738264948816),(1300,68917073748282960925810882),(1301,8412728727938734350530),(1302,213862662848611),(1303,208914390679612),(1304,120409409241152),(1305,136905573990505),(1306,208923651702844),(1307,9150449786876590481433),(1308,202317320814640),(1309,3449191),(1310,68917073748282960657318082),(1311,105563585773629),(1312,35062427860561293230710801),(1313,486440442910031901),(1314,8412728726839155589314),(1315,9187505493132019597506),(1316,486445940535164976),(1318,1121529912375042229),(1319,123709823754385),(1320,13872496542762007986201),(1321,123709488259280),(1322,118210386018368),(1324,136903694032953),(1325,136903694622889),(1326,4464630031477811691576),(1327,175929981149225),(1328,1914089222441615402),(1329,3579091739248066805792),(1330,114363102478407),(1331,1013423729169449105),(1332,990912328639324365),(1333,981902375773061215),(1334,12953518129),(1335,106114684657821),(1336,3468280653921793736736),(1337,1013428677844287695),(1338,125908712800351),(1339,2028404385074964498368057458114566),(1340,199018786078794),(1341,62871522074278510919254150),(1342,517966187708473386),(1343,62871522186868501603516550),(1344,12953493680),(1345,106115020210320),(1347,233653402353738),(1348,436899197137535038),(1349,981897977726550111),(1350,1117012568180719711),(1352,15101264077),(1353,9150454358654328406168),(1354,9150454355355659108504),(1356,1117016417008984216),(1357,8080628779569395548294),(1358,12953518253),(1359,15101296841),(1360,963883581632667694),(1362,117661570195551),(1363,1053959974374162527),(1364,963883579619401744),(1365,84629271881429189285584913),(1366,486445940669546558),(1367,11806208975238510936093),(1368,8412728726838417309849),(1369,134156727500883),(1370,1657384043413250121),(1371,12765628835850359627855),(1372,1657384043480358991),(1374,106115221495953),(1375,1035925232752582790),(1376,27918057534),(1377,3579091737047298474013),(1378,25569247294),(1379,522476936711864382),(1380,9003105606939157643476),(1381,522476386955804732),(1382,172627486720029),(1383,12953452601),(1384,123709554401361),(1385,3984933620767533563933),(1386,15101296721),(1387,15101296729),(1389,3514711),(1391,51681207664682),(1392,133597307232307),(1393,136902151110809),(1394,15827743316089871466576),(1395,4464535438291236175897),(1397,486440442977042461),(1398,118761685926023),(1399,129204293845038),(1400,1950092727203282982),(1402,1558297154224209949),(1403,1121523865061089449),(1404,1657384043010449456),(1405,481936843282702365),(1406,75264635318071910108684488),(1407,8486331036855090659496),(1408,16617195862012035674647215093927985158),(1409,95667779715118),(1410,95668048224302),(1413,123708816728209),(1414,17780452892580513814275791073520713762),(1415,4280058992004623171616),(1417,103915392934044),(1418,12953550905),(1419,57493776306761535722335113252229054555),(1420,14020043460559512240179),(1421,100616992014382),(1422,1013422079767593006),(1423,1666466560019808338),(1424,129204294041646),(1425,269901154809080565501125787682),(1428,75264672265605452280864984),(1429,517282369294077038956905232487695014920226),(1430,15200986377992186560592),(1431,869295894830579856),(1432,12953518141),(1433,36574286084320138648354841),(1434,1121523865061171353),(1435,14020647011079904788537),(1436,208922041221180),(1437,423374103261872160),(1438,1121523865061171383),(1439,31435023081800216468652064),(1441,66498742345067553988214924),(1442,1116988371609788462),(1443,1121515067424317545),(1444,96717644530288698296041497),(1445,13873608934620693921833),(1446,950311204596441150),(1447,208914994782300),(1448,1441187619047669792),(1450,8929264583050610270409),(1453,12617996333166656872455),(1455,14021182884461054394413),(1457,12618036868861905264719),(1459,1040450275608510665),(1461,1711434386572664924),(1462,136355885252797),(1463,8929282601297611768013),(1464,8412728728487684751513),(1465,8929215044004330766538),(1466,8154433764214355206280),(1467,202317119488077),(1468,202317119479885),(1469,119861331804371),(1470,175926222913568),(1471,8929206035155875668169),(1473,16242270435),(1474,9187568545176003158217),(1475,1612416766616059942),(1476,4280162592940142247998),(1478,134706416484541),(1479,123709353738286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2382270,get4 s2382270 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2382270 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x362389c2430e25 0x12d43ac846f0172 0x64c39a83a311da 0x2e638989a7039a) (w 0x5416181570826 0x1dec24186da9497 0x1c244b889171496 0x104c2ca85bd0e02)) (q (w 0x142c59046db843e 0x292c35a88b70b7e 0x14b2525c21f0826 0x18c42f884cd02d2) (w 0x16842cf897b0cfe 0x16f428a85130736 0x26ac45b85690ad6 0x1ac435b86b50daa))) (q (q (w 0x14f43cc87d50fc2 0x1f9c05c8a57920a 0x6a410f84131496 0x1b6c00a82c302ae) (w 0x37c05b87588173 0x1c24525c917096e 0x2a1610f84130b7e 0x38c06f86b90e69)) (q (w 0x15443f38a57096e 0x120c542850b0fca 0x55c36d80b90ef6 0x87c20982c30352) (w 0xa7c12387d08173 0x1ae60ff8293134e 0x2a1236dc59513a1 0x292c38d4a858906)))) (q (q (q (w 0x15443f3853d0bc2 0x120c542850b0fca 0x2e413a86b90ef6 0x16fa05cc413002a) (w 0xd02525c5e10ac2 0x1f7c0ae87eb0172 0x16842cf8b228173 0x8b4581875882bb)) (q (w 0x16fc1cf8b23047a 0x1f543f0856d0ad2 0x14542df81490f32 0x145411e85be8683) (w 0xe7c289856c950b 0x2a3c1a0815c951f 0x172c3f585a10b3e 0x22dc2ef85e10b26))) (q (q (w 0x1acc35a89ab12e2 0x1e643ea87e10d6e 0xb0413a82c50352 0xa444a8877a8683) (w 0xe8c39a81cf134e 0x6441a084b7096a 0xd0600a82c1058a 0x172c1038947134d)) (q (w 0x2d1416082c50322 0x2e43ef86f90682 0xd0634f80148173 0x1f942a88a570fcd) (w 0x16fc2de850b0b2a 0x269a4a8c6b5116e 0xe8c39a81cd0e26 0xd043f58951096a))))) (q (q (q (q (w 0x5416181a902ae 0x22dc5254713843e 0x1acc35a895112e2 0x95c45189a68d67) (w 0x37c1c687350eb2 0x1acc25b84b501c6 0x1ae43bd869f0fd6 0x1c4c13a82bb03fe)) (q (w 0x1ace37c821f002a 0x2e435983411689 0x8ec40240b98fbe 0x1ace04d875a8683) (w 0x12ac402896f0862 0x1be651288f88d73 0x2c8a389c2850bc1 0x1e7a3bdc5130a2a))) (q (q (w 0x282c51c48a3817e 0xacc0fa85de92a3 0x6bc2f54a4b850e 0x24245be4a578356) (w 0x1244177490984fa 0x8c41594a8f8926 0x243cf423184ee 0x11dc4934a978ffa)) (q (w 0x2a5e0028a96924f 0x262a057c08f015d 0x28f24c5c9af0782 0x22dc2dc49af87de) (w 0x27364b189cc947b 0x1cce1e0873312cd 0x259e23189890801 0x130a4c4c7fd152d)))) (q (q (q (w 0x95c1624a97875a 0x9441604aa3839e 0x29ba56cc2911577 0xa441604add839a) (w 0x1ec0ac801a95d3 0xa444c4401b80f2 0x142c45c4af38526 0x2c1e02e87f29173)) (q (w 0x2622584c3990e6d 0x1da2588c25104ae 0x25d611389750886 0x28ba590c27504e1) (w 0x2c9614286e91402 0x15ea593cb290b8d 0x1b2c2bc4b2983be 0x178c113895a8d97))) (q (q (w 0x31404f8a1692b7 0x256a50bc9db127a 0x7544ad4b4184f6 0x2d1604f87b892b7) (w 0x7925a9c0c50f71 0x2d5e2c8858703fa 0xaca5acc5430bb9 0x178c13d822712ba)) (q (w 0x2d860d481a696bb 0xf4c2c381fd0b21 0x2d940f2859096cb 0x156c50b4b6587a6) (w 0x2e060dd810a96d3 0x2e2e0e0895116f9 0x276a5c8c09f1255 0x2d743c44b938aae)))))) (q (q (q (q (q (w 0x26c5c88767017e 0x2e5e0758766972b 0x23c4094809b172a 0x288c5b487dd10ce) (w 0x2844784b959726 0x67459082c29733 0x68a590c5e30352 0x154c590886f02da)) (q (w 0x192c32189290bc6 0x178c10f82130c9e 0x9c25cdc7dd0252 0x2e760d189ed93da) (w 0x154c4378b9f82da 0xb1416081a904ea 0x4a45ca85f71736 0x2e4c5118b990fee))) (q (q (w 0x276c5b485e30fba 0x154c5cf887a972b 0xb1416081a904ea 0x2da43ef89db0bc6) (w 0x68a5cdcb95093e 0x154c43d816d1642 0x193c32586431252 0x178c5cd821f0426)) (q (w 0x127c3ef812913b6 0x21ea327cb69172a 0x193c3fc49db8aa6 0x127c5c98a231732) (w 0x3745ae464f972a 0x2fc094878b16bb 0x2843dc87690ff2 0x1f7c478809f0136)))) (q (q (q (w 0x17dc5b48b95093e 0x193e5c98a230c9e 0x23c613d80e11229 0x22f24bac9750ff1) (w 0x178c4574a2381ce 0x193c04e8b52915f 0x4a42ab88789727 0x2e4c3fc8b690fbe)) (q (w 0x25c5ae8768972b 0x193c0608b530f16 0x285c5ca8b930ff2 0x2e562a98a1696bb) (w 0x2da43ef889f0be5 0x29f4117887e8be7 0xfa41f6887d0c9a 0xeac1d382ef0e56))) (q (q (w 0x5b441688770be6 0xe9e43c8b690fbe 0x17ce0ef89eb13f1 0x4a41d3859110fa) (w 0x155c082887909a6 0x1fe441685e30716 0x3043c58a171726 0x21ec5b487df02da)) (q (w 0x25c3b4801f172a 0x2d74408864f16a6 0x1644508887c874f 0x155c082887909a6) (w 0x1fe45b487df105a 0x2e5443d8a171726 0x20441d3846b0666 0x13da1d3c64f16ba))))) (q (q (q (q (w 0x9ec4f844d385e2 0x2c824f5c5e302da 0x5b432588af1252 0x27ac09485f70426) (w 0x154c2ab886110be 0x2da43ed893d0bc6 0x27ae1d380df0942 0x217c0b681291739)) (q (w 0x6a42a9855710c2 0x27ec16082c504ea 0x1f6c49e85e3043e 0x24f61d384a116d2) (w 0x24f44f580c10f0d 0x128432780970eca 0x244404e87f5074e 0xe9c250864f018a))) (q (q (w 0x5b42f9867a874f 0x1abc33c812916ca 0x1e7c08385530aae 0x2842f180c51342) (w 0x2da41d38a17013e 0x120c59243a78c9e 0x193e0ef857c8be7 0x223a49ec38d0715)) (q (w 0x104c2e349eb9352 0x27e64f0857c93e3 0x68a4fdc1b711bd 0x77c1074a118c8a) (w 0x29f62ab8882942f 0x2c8616884db13bd 0x27ca5aec05d0e89 0x9f415a4b6982c2)))) (q (q (q (w 0x2744884b938366 0x2e661c6856a972b 0x236a5cdc0030149 0x48401c48db83be) (w 0x19142fd81a304da 0x87404e88f48073 0x2e7e0948878973b 0x454089814f13e9)) (q (w 0x27d610e809d027e 0xa7c0eb827f04d9 0x131424889449743 0xe9c2278ba38982) (w 0x2e9e04b892a974b 0x5b45d4c55310dd 0x196411388af0882 0x22be0da84a5174e))) (q (q (w 0x22bc5d5c30d101d 0x1102457c4a5074e 0x22bc09485fd0aae 0x2e7400e892a915f) (w 0x129441488af0fee 0x5b4264852c915f 0x29ae04e8a6a975b 0x11025d7c59510e1)) (q (w 0x5b44844bb18aa6 0x19640738bb110de 0x12942f181b3174e 0x6c1c541b38bee) (w 0x2ece523836b06f2 0x2e9c26284c304c2 0xe9c0d98743075a 0x129441484411296))))))) (q (q (q (q (q (q (w 0xe9c1868a6b115e 0x13042c284c28367 0x77c5a04261874e 0x179c2a485ea915f) (w 0x8404480870ad6 0x277405880ad073a 0xd2406a838a8043 0x252c1d38a470896)) (q (w 0x17721a4c4410006 0xfd451945498a7a 0x13141c689450ada 0x104c212887304c2) (w 0x1294414894b074e 0x22f45d54a338882 0x8430c866f14d7 0x1ecc43483a71466))) (q (q (w 0x12940d98033104e 0x172a010c1b701b6 0x29aa5d3c58507ea 0xe9c01086ed0ce2) (w 0x2512010c0db094a 0xd242624a6b974e 0x9842ab8a6b074e 0xd26220894b074e)) (q (w 0xb1459781911625 0x21cc11d880f0582 0x20a4010821f0692 0x3240d9819b094a) (w 0x28cc058402180ca 0x19ac33686151356 0x6dc06d88f1046e 0x16fa1a4c0210046)))) (q (q (q (w 0x2aac28a86190e12 0x87c1258873084a 0xd244078b2f094a 0x36c01081431736) (w 0x6cc053819b00ca 0x6c5334021894a 0x843a183ad0693 0xe9c053803f0076)) (q (w 0x8622081b3094a 0x1314384c32101a9 0x2c945d448f18aae 0xe9455884c108de) (w 0x252c22083a71052 0x28cc478838a9467 0xe9c0108767007e 0x11040d98003094a))) (q (q (w 0x8405f87888043 0x1922010c4a50366 0x8622080210ab6 0x178c11d84251171) (w 0x10402189de8367 0x22e61cc856c8083 0x52478cb9f0ff1 0x120c25b4a219442)) (q (w 0x299e04f88f49467 0x15a41cb81b51015 0x287c2f24a6b8ace 0x19ea589c27d143f) (w 0x2e7e4458009000a 0x2e9e0e381c30009 0x2ea60e381c30f95 0x1e7a5d5c18d02ed))))) (q (q (q (q (w 0xa7c3fb4bb5853e 0x25c0628bb4976f 0xa7c15087d09773 0x15640a04bbb8492) (w 0x63404b8141834e 0xb0c5dd824904ae 0x2ef62ad83589777 0xa7c1248bbb1621)) (q (w 0x2c440e187d09777 0x2eec124829f0542 0x119c1f583d89777 0x11f415c8a2e87b3) (w 0x133a15cc28b01c2 0x244974bbf8c62 0x1c825e0c815000a 0x1fb25e1c5890e56))) (q (q (w 0x2eec04c8bc5853e 0x2f1e04b892e9777 0x2f2640b82f91019 0x69a5e5c3eb07a9) (w 0x2eea0a8c15702a2 0x1b0c2c44bbb8532 0x1e5c2188752979b 0x23be14c88ee979f)) (q (w 0x26225e2c2991789 0x27c5da4bd1853e 0x2f440e181a702e6 0x2845e2825304b2) (w 0x70c0b9814097a7 0x2f4c00e8bd1176a 0x2845e2825304b2 0x2f4c150869e97a7)))) (q (q (q (w 0x2f4e172849a8d3f 0x15b4370892515e9 0x1fcc19d850b0732 0x15642ad88010ffe) (w 0x6a40e587370aaa 0x3140a88141176e 0x228c5da877d007a 0x20145e285e3013e)) (q (w 0x28415087d10d3e 0x123c5c0469f853e 0x17c436384cc95eb 0x2ed619d83849703) (w 0x124c261837501b1 0x54401e817697ab 0x2f660a8814097af 0x2f6e12982590009))) (q (q (w 0x1cda4dfc9bf0af9 0x2c1c39b4bdd80ba 0x11d42418788960f 0x1d0c02e884697bf) (w 0x2f8e2ca885297c3 0x1cb25f2c5950e9d 0x2a4424d4be780ba 0x1a325f5c4c117d3)) (q (w 0x13243ff468d8bc6 0x2fbe2e4880497db 0x2fc619e83350649 0x13125f9c1c7023d) (w 0xe343474bf58826 0x204426084c30826 0xbe42f1846f08ee 0x2ace2c98ab28d1f)))))) (q (q (q (q (q (w 0xb1a1c1c3830a5d 0x2034407881b0782 0xb8c5e94bf78bc6 0x26c65ef89b097a7) (w 0xb125fccbd3153d 0x1dec4654bfb84b2 0x290434888ed0b3e 0x2b5a465c0db0746)) (q (w 0x119c5e54bfd88de 0xebc1d882ee97ff 0x172c19681549803 0xb944b94c038b92) (w 0x25ce60185ab07e2 0x5240f98363131d 0x17742ed8567030a 0x142c2b441498ad2))) (q (q (w 0x15fa602c1b5131f 0x164c4c14c078de6 0x1b2e36584f09813 0x148a556c53d1559) (w 0x5b44dc4c0b865a 0x30360b6852c9373 0x234a607c51b05dd 0x872608c0250046)) (q (w 0x89c5384c138496 0xa844a64a7181d6 0x2014212875a929b 0x2bcc4b58988982b) (w 0xca42e7825904a6 0x1fc43fe849105de 0x28e403480ce982f 0x155430f89ab1002)))) (q (q (q (w 0x9d42ef871d0e32 0x164c4c481c30586 0x171c06d825904a6 0xec419487370b9e) (w 0x305c3be846f071a 0x1a654884c50982 0xbbc1fa85590c99 0x1ff454884c100d2)) (q (w 0x6444c440698fe2 0xb04162820702b6 0x1fd434f85cb0b9e 0x104c03487f9083e) (w 0xa843e882990fda 0xca42914c17853e 0x306623384108a47 0xed260dc31f17a6))) (q (q (w 0x2bcc60d8c1d8ab6 0xb0416281c70396 0x1a7c54884c50982 0x305421887f50ff2) (w 0x1f443ad8c17100a 0xa8414c84130fda 0x8640d34c17853e 0x72c1da4c1b858a)) (q (w 0x156c60fc03d1836 0xb12610c0a1172a 0x10943e7824b0d76 0x156c60f87570d7e) (w 0x104c54884c5013a 0x1d5c21287ce983f 0xb0c0e58c1c9847 0x131460b8c21183e))))) (q (q (q (q (w 0x306a60ec4131522 0x1aec1604c1b82e6 0x30861738243183f 0x2e9c0048c2312f1) (w 0xb0416281911842 0x70c60d4c2585ce 0x308c4884c1b8012 0x3094121809d1836)) (q (w 0xb9c19480a1167a 0x305c20984c5183a 0x30960808b9c983b 0x6445d3811f0012) (w 0x172c16082c5040e 0x1da2613c24b1352 0x21fa614c41d084a 0x30ae6148775083e))) (q (q (w 0x1d92616c0a110c9 0x284617c8590862 0x309c616cc2b185a 0x307660b8413183a) (w 0x71c618c2470589 0x307660b8c1d1867 0x2bdc2d2851f0d9d 0x107c40e88110b96)) (q (w 0x2840f3880d084a 0x202440a8413043a 0x109440e451f822a 0x147c34f824d101a) (w 0xf542c8451f8262 0x1b0410b80c517ee 0x1a7c49785551032 0x7141da82e5102e)))) (q (q (q (w 0x69c2ad89430ab2 0xe3404e892f02e6 0x2a44260846f0432 0x20441228bc1098a) (w 0x2034212841f103a 0x7da61ac4130d3e 0x131454884c10652 0x20442e585cf03ef)) (q (w 0x2034212841f103a 0x1d7428f8c350142 0x104c60e88151012 0x147e60b82a10532) (w 0x307617282e90769 0x164261ac0c50201 0x178c5fb82c7076e 0x2192163c80f101a))) (q (q (w 0x21125fbcc2b185e 0x87261bc763083e 0x1b842b34c3983fa 0x21ec20f87709877) (w 0x1dcc20f887c987b 0x310605087da987f 0xca459e87eb084a 0x2e3c54884c505de)) (q (w 0x310e3f187d70826 0x310c3ef841f1881 0x305c28f88ef0eb2 0x2645e2451f8542) (w 0x81c2e586b8982f 0x104c04c87f91312 0xb140e181c70582 0xa845818c171776)))))))) (q (q (q (q (q (q (q (w 0xba620c51f053e 0x71c0e58c438656 0x131426082c516ea 0x305e5dd8097182e) (w 0xa842098c411606 0x1aba28fc51f053e 0x94c4438bdb0012 0xbcc28c4b0384b2)) (q (w 0x1e228cc4dd0596 0xe5c3f94c41865e 0x7340e78988988b 0x130c21a8944988f) (w 0x312e52284c49893 0x26ba626cc0103a5 0x1efc3fa8c4f8876 0x1ff43f8837d0952))) (q (q (w 0x25c3cf4c51874e 0x135e16c84d698a7 0x82361c2d90d85 0xc341d3402187f2) (w 0x31562058b7a861b 0x552281c503074d 0x2845ca415589ca 0x2c461248b10972b)) (q (w 0x1502614cc29185d 0xb5c350454185aa 0x30be04c8c528d43 0x1c522f4c4a50bd1) (w 0x12845134715894e 0x2dfe1938b7e944f 0x8c205cc3a70171 0xa944ba42318532)))) (q (q (q (w 0x2c8607f8b2092eb 0x1b62629c95506b1 0xb3c1e446d9934a 0x144627085108793) (w 0x24221a1c2cd0685 0xa745c949098532 0x22be06e88ae9727 0x7da5a0c0dd1681)) (q (w 0x26a460141f789ca 0x2ef62aa8bbc9807 0x1c1228cc2f90a31 0xc53f4705823a) (w 0x2d6e2548b5a94ff 0x1cca591c4df1645 0x12944b34733894e 0x1dee26e877a92cf))) (q (q (w 0x2cea0aec4df02b9 0xa645894b3b8532 0xa6e14d8a709627 0xe21bdc95506f5) (w 0x47c3e540398542 0x18de25086368f97 0x1c7a4b0c4a312c1 0x129c483471f8946)) (q (w 0x262e252898a920f 0x1fca15cc1c10571 0x15642ad87ff16c6 0xfc234835a94e3) (w 0x1cac2d6858898af 0x316614589c48b5b 0x15545d5cbab034d 0x1a7c0528b9b003a))))) (q (q (q (q (w 0x316e16282c31776 0x28e44004c5d978a 0x1f4462e81a90aaa 0x317e370829f0542) (w 0x183416d85170c59 0x33404183e1011a 0x1e743f7851f124e 0x71c5e881e90ff6)) (q (w 0x72c39b80e30386 0xa7c15087d1178a 0x20c5dc8bb68107 0x1adc30f89ab0ada) (w 0x151c2a284bb0d7a 0x29040718ad30906 0xb0413a8af30efa 0x147c2f180a71776))) (q (q (w 0x71c0e587370352 0x2f1414f82a10fa2 0x1df44658bee8107 0x9d415d8af3040e) (w 0x7a43fd879d0fde 0x1d6c0e181c717a2 0x1cdc2f1851f0352 0x2f1415087d10396)) (q (w 0x5742de408d853e 0x94c40285130a2a 0x142404682c1043e 0x1ad44d588b70ada) (w 0x3a447686910d6e 0x1cdc5e880830eb6 0x6a40e581c3038e 0x1f445e2851f0bc6)))) (q (q (q (w 0xa7c3ce87ef0542 0xa843e88bc518b6 0x20e14f87f9053e 0x130c4bd835d0769) (w 0x94237808b153e 0x187c03880cf0196 0x15aa046c0db0c0e 0xa0404686ed0a8e)) (q (w 0x1e743f785eb0082 0x72c39b81a90ff6 0x70c0e38bd103d2 0xa843e8837d178a) (w 0xb02020c083053e 0x2014129808d91c2 0x1c2c2b68a850a12 0x2f440d4851f0dda))) (q (q (w 0xa843e881c3038e 0x1a2140cbc5053e 0xc7417987f5087a 0x22c45c897b0dd6) (w 0x2ac022814d100a 0x186c03880b11556 0x10401182810c0e 0x1e743f7851f0bce)) (q (w 0x16c04181a90ff6 0x72c39b80db00ae 0xa7c15087d1178a 0xa0430d80aa8083) (w 0x72c39b851f0046 0xa7c15087d1178a 0x87c59880ca8047 0x187c05580ad00ce)))))) (q (q (q (q (q (w 0x90202dc0db0c36 0x121432a85df02ba 0x9d42a38b230c52 0x1fbc14c821f0582) (w 0x2f440f487fb0f3a 0xa843e881c3038e 0x32a034cbc5053e 0x2b4309861d050a)) (q (w 0x36c012806700d2 0x72c39b805b0e3a 0x2f1414f82a10fa2 0xef424740258a3e) (w 0x1fd440284030a26 0x147c2f1869f04a6 0x71c5e887fb0fde 0xa7c15087d10386))) (q (q (w 0xc5433f4067978a 0x28e423e8485068a 0x19c1608275019a 0x17ac08585f10d0a) (w 0x187403880450086 0x2ac30b86130c0a 0x1bb42b5856d004a 0x104043802300b6)) (q (w 0x1fbc28f85e301b6 0x258c4c387fb0f3a 0x72c39b81a918be 0x70c0e38bd103d2) (w 0xa7c15087d1178a 0x9653887f48047 0x147c2f188a3013e 0x10614f82a10fa2)))) (q (q (q (w 0x258c02080230ef9 0x8e14f875b18be 0x1f44011855b0fe5 0x92011c29f0542) (w 0x178c0118c17087e 0xa7c15087d10a3e 0x31740418c5f12c6 0x8e14f82a10fa2)) (q (w 0x31a012c5590ffd 0x72c58440418006 0x2f142ad87f318ba 0x8c14f82a10fa2) (w 0x10e523825c8047 0x13d2022c00b125d 0xda41ab405b85f2 0x1e1c569885880cf))) (q (q (w 0x92c2df87ea80d3 0x90c4d34071843e 0x92c1624083848e 0x2ae09c8c02810f) (w 0x78c5e08173021d 0x28440640cb808a 0x21e043802282e7 0x906004811f0201)) (q (w 0x203c19d868f08c1 0x178c05f80c50efe 0xbe4202869b0d4a 0x274050880d125e) (w 0x15642aa88171032 0x178c04388ef1286 0x8c14c851f0542 0xa0604e892e810f))))) (q (q (q (q (w 0xcec407829f818a 0x206415089430046 0xc7614c88ef0aaa 0xef60118299053d) (w 0xedc2c385930cf9 0x203c39989671036 0x207428f85e3077a 0x156440b82f90d86)) (q (w 0xa64150894311de 0xa640118173063a 0xc7606f877e82e7 0x69a1dec08702e5) (w 0x27342024517807a 0x19e42f182f90a16 0x2745ca89a30f9e 0x87c28b80230a3e))) (q (q (w 0x15641de8087058a 0x11bc56a45178ab6 0x181e2a084c28c0b 0x145c10c82c50779) (w 0x2d8c3ec45178046 0x11bc51787e70aa6 0x1f6c54c8b1d153e 0xb0c5dd869f04ea)) (q (w 0x258c1de85e3058a 0x16fc38089710dfe 0x21c28b87eb0a16 0xef405c851f0542) (w 0xef2306c2a10a2e 0x184e28b82a10172 0x19fc26683370a55 0x2a142f585f10c62)))) (q (q (q (w 0x1c4438b86d5116e 0x155c29e8a2f0fb2 0x16842cf85510fce 0x2a7c23789d10db6) (w 0x5ec54c8b1d061e 0x20c34f82750eb2 0x184c16282c31776 0x8c28f860d0fca)) (q (w 0x1f543f08799077a 0xa8404385170fd6 0x2cc2043c3bd159e 0x2e43e943bd843e) (w 0x12ac28bc2a10532 0x17ac516852c8c1b 0x178447e8b6b04d2 0x1b8437186d512e2))) (q (q (w 0x21c0d4853d1472 0x9a615087e10f32 0x1f9c13483991321 0x11bc3f584eb0aa2) (w 0x1a7c54c8b1d153e 0x1f4c011824b1776 0x1fac28a82a10532 0x73416087350496)) (q (w 0x8c043817b0322 0x18343ef82990fa6 0x14142c442698542 0x269c0fd821d0a0b) (w 0x1f641cc8735039e 0x112c36f80830aae 0x131404182c100da 0x1e2309c38d0986))))))) (q (q (q (q (q (q (w 0x114c39a832f0076 0x1f6439180990732 0x2e344d085c90aae 0xe342628613013a) (w 0x28bc38c89ab0ad6 0x21c0d487e70a7a 0x20c1608275171e 0xa8401182990fa6)) (q (w 0x53c50e46138aa2 0xb7c62681150c2f 0x130c54f806d163a 0x9a4041861308de) (w 0x21c30687df171e 0xa843f182990fa6 0x29fa134c5090046 0x184c196860d8076))) (q (q (w 0x21c49882c08c27 0x186e15082990fa6 0x1f4c011851f00e1 0x74a038c2a10532) (w 0x1314261846f0c26 0x2c6c04c800b189a 0x45408c8517171e 0xa643e980870c36)) (q (w 0x145e01182a10fc6 0x1cd44d588b91321 0x20c03881cd0e0e 0x1f4c04381a90a2e) (w 0xa8413480230532 0x27d2134c2a1160a 0x90c57482c103f6 0xbde17b83248a2f)))) (q (q (q (w 0x53c309c0bf1739 0x1f5c28b89a7052e 0x1f9a28bc2c10322 0x26ac48288b915de) (w 0x142c39a80710e0e 0x92c04187eb039a 0x8c28f8517043e 0xa643e980870352)) (q (w 0x1c615082690fca 0x20e5ce81370201 0xa64497809d0045 0xa641508942826f) (w 0x72c2ad873e84d3 0x21c1d1839704d2 0x274006451780e2 0x156c04e89a28c37))) (q (q (w 0x1c4011861b0732 0x186c0e582808c37 0x1c404380230532 0xc419784c48c37) (w 0xe6439c81c900f2 0xec04c855b1016 0xa644088003071a 0x1c428b80870046)) (q (w 0x148447084528c3b 0x71c1218c210582 0xe643a4462987de 0x15643148c1b109a) (w 0x130c05080990ab6 0x72c1c68023098a 0x1c430d861d038e 0x156c4244629810e))))) (q (q (q (q (w 0x72c31487450732 0x1c4043861b0c3a 0xe6442445178a2e 0xa14331461b8e8a) (w 0x169c055821c8c3b 0x28f4372462983c6 0x224c285889a8cab 0x224428588988cfb)) (q (w 0x147c32a856c8d0b 0x195628b80870352 0x70c5d380090cf1 0x147c4da4691838e) (w 0x1a6e28b80870352 0x220c40b82430d21 0x1400487ce8d6b 0x90c12586b7911e))) (q (q (w 0xb1a36dc1570386 0x3143bf880f0d1e 0x250c3618819017e 0x1ad409b82170aaa) (w 0x145c03882a10ab2 0xa64011869f101a 0x21c01186db010e 0x178c3d4413780e2)) (q (w 0x8a150c5170a3e 0x155440c42c78142 0x9a4163880d0542 0x9a614c880f00e2) (w 0xa641348559102d 0x114612426980e2 0x1140038082808b 0x8c14c8269018a)))) (q (q (q (w 0x1f3a022c13700e2 0x1ee2134c083000e 0x26a460f42a18986 0x4dc01180c504d2) (w 0xb1e0438071008a 0x1a3423784770541 0x19ec3418b950782 0x24ac1da862915d2)) (q (w 0xb7416f855b023e 0x147c1348083000e 0x70c0e581370046 0x21c0388045038e) (w 0x8141604269858e 0x26a4004808d0a42 0x21c0e382690386 0x8c0388045026e))) (q (q (w 0xb0419688e0811b 0x26a4004808d184e 0x71c0e181370046 0x9a40438071008a) (w 0xf042c5889a811b 0x7ec23e868d076e 0x2ba41608797040e 0xb1c43981370a3e)) (q (w 0x2401180a110ca 0x9a40e1808d111e 0x21c0388045038e 0x23619d8462808b) (w 0x4de02285af02e5 0x177c0b9c15d0bc1 0x21c0d28070840b 0xa862ca886284d3)))))) (q (q (q (q (q (w 0xbb435f80c51591 0xb040fd86bb03ce 0x164c10f821d0d86 0x1c404386550d36) (w 0x8c050809d008a 0x307a134c269026e 0xa642ac86b51106 0x21c03881370046)) (q (w 0x8e02282690a16 0xc2022c33b0a61 0xf042bc40718662 0x4de2498a44810f) (w 0x2c8a134c50b1171 0x165444542998742 0x16545cf42c7911e 0xb1c00280090f9e))) (q (q (w 0x1400481068663 0xe64429451789c6 0x11f4439451f8e9e 0x14242e846298f2e) (w 0x1a362ca88048cab 0x16ea347cc150fe9 0xf4c2c3469b8a16 0x1b8e1e98aec8d3f)) (q (w 0x28bc372c9cb1471 0x1c2e5c185388dd7 0x28e238bc38d00f5 0x5f433f47199406) (w 0x1cce1cc8a388e47 0x1cd619483270b9d 0x198a3ccc42511b1 0x2acc2ef47a9958a)))) (q (q (q (w 0x1aac38887d388be 0x2cf23ebc8e91186 0x1c4410247a38f46 0x13040ac8b748fbf) (w 0x77c10847e1858a 0x16ac1f68aec8fcb 0x6d452445ab8b8a 0x1d74285853d0516)) (q (w 0x154c18687710b8b 0x156c3a9876f0eb2 0x196452284930aae 0x11bc3b0876d139e) (w 0xc342e287588fcf 0x1dc4237876f0ab6 0x1d9425487630aa6 0x232e26283a68b8b))) (q (q (w 0x232c52385c50ee9 0x1db424687530aae 0x17161d3848b0ec2 0xbbc2e28a450601) (w 0x1d843b684890916 0x10f42624301874e 0xc0432c83a70b8b 0x1dd43f384c491df)) (q (w 0xc0618088ef074e 0x38414581c11245 0x29cc32c47e78bc6 0x251449b88a907d6) (w 0xe9c3b0876d0602 0x27c06287568603 0x12a44e7876511df 0x1d5a180c3010ec6))))) (q (q (q (q (w 0x2743ab4923813e 0x1db40048756924f 0x1aba4a1c76d000a 0x258e4438009000a) (w 0x16b24b3c0050205 0x261e12582470a2e 0x213400480051345 0x213c09487f29323)) (q (w 0x26d602e89a2934f 0x214a4e5c0230029 0x20024e6c74f00ba 0x143dc49d182da) (w 0x38c0064a038012 0x37c3964a2d8d06 0xec0284a3d81c6 0x8c50b405181b2))) (q (q (w 0x290621884b4942f 0x19e2501c8771405 0x29264418009000a 0x2252508ca110bc9) (w 0x2272539c8050252 0x1c0a542c31f064e 0x8c21b4ab38046 0x2b565ae8848886f)) (q (w 0x852390c3f10e41 0xf043274aef83ba 0x16ec2778a168c9f 0x230c2f286ff0ca6) (w 0x7dc2e744ef8046 0x2c2622785cb160b 0x2c6e27484e50b8d 0x206258ec1291121)))) (q (q (q (w 0x14f46064b3191f2 0x2e0e0e582c296c7 0xb6416b82e10db1 0x2e3e0e682c2971b) (w 0x251418186fd0715 0x1bf61cc89d28607 0x123a330c66108c1 0x8ec5a44bb788fe)) (q (w 0xa1e14382889773 0x25c144c0bf1221 0x2dde1cd8b7697df 0x19fa60ac17d0df5) (w 0x168a60bc48108fe 0x2eda60ac1f5182a 0x16845c04bb78902 0x440974c1b8b2a))) (q (q (w 0x88c2f840118346 0x16cc2ee412f845a 0x18d40084c1f8ad2 0xa845944c218bd6) (w 0x142c42f4b2990c6 0x316e0ae8566984f 0x1d9262eca050a59 0x8c4614c5f8132)) (q (w 0x318e22785ca98c3 0x319629e8c5d1565 0x1312204c4090bc9 0x12446004c67875a) (w 0x1314635c4c118d3 0x31be5858ab118db 0x1522638c1c11171 0x2f344b88c738b26))))))))) (q (q (q (q (q (q (q (q (w 0x8c41282b30cd2 0x1554430880d04fa 0x31de04b876498eb 0x3143c3891101ba) (w 0x164439583d50182 0x20342aa86c118ea 0xe9c2278b0498eb 0x14f42ee87111186)) (q (w 0x15545e688610b26 0x25b41138765104a 0x1fd40118c75043e 0xf52582c80d04fa) (w 0x2c1263ac5910e56 0x89c3f24b058ab2 0x197404b891d0eca 0x211421b826f12a6))) (q (q (w 0x203413e80230ab6 0x31e63fa886303be 0x31e263dc1210429 0x14a42304b05960a) (w 0x2fbc3c345298bc2 0x11d43eb4bef8eca 0x25c435287d298f3 0x31f614989788fa7)) (q (w 0x15545e68c7310c1 0x95c4bc4c73904a 0x2b6416182c50526 0x32065db810a98ff) (w 0xb0c5408bfb18f9 0x71c0e189789907 0xf8a63fcc7f15b2 0x31f21f1c2e90916)))) (q (q (q (w 0x120c3454c7d8522 0x32161d388590746 0xb040e588250e09 0x71c0e1897904a2) (w 0x2fdc4664c87960a 0x4b2644c859074e 0x172c2e4858b065a 0xe8c64485a704a6)) (q (w 0x2b14639412d90b2 0x31ce5828023061a 0x110445c89ab1565 0x2941778303108a) (w 0x1440608491017e 0x8044328a990a16 0xa14160878704a6 0x156442f8c7304ea))) (q (q (w 0x8c412885d025a 0x25e40e587410352 0x321c58281c70386 0x169c12985ca825b) (w 0x321e186843698e7 0x322e56c8787050a 0x3224646c25315d1 0x216464283a30f0e)) (q (w 0xbbc18184409913 0x2945cd849111d6 0x80454c80c100a2 0x31f4574821f04a6) (w 0x25e43fa882510ba 0x323e0ef84368607 0xc0c1868787050a 0x1d040118c8b1912))))) (q (q (q (q (w 0x71c0e189790396 0x4b443181df160a 0x2fdc531412d8fea 0x21842c98aca9913) (w 0x9d41868555179a 0x2b2e01188250586 0x321a648c12d160a 0x218c0ef82c304ea)) (q (w 0x4b458287f51922 0x2f34382859a825b 0x70c4bc81cb104a 0x21622cdcb05038e) (w 0x36c07487870606 0x77c64587410eca 0x70c4bc859b10c6 0x1fd401181c70396))) (q (q (w 0x2b2c096c12d160a 0x77c6434303960a 0xb0c13a830310c6 0x4b658287f5025a) (w 0x1312181c2270421 0xe94558459b9802 0x2c160ea84369597 0x3142ad8441086d)) (q (w 0x754412809711ea 0x321c1818764990f 0x8c137865d123a 0x9f409681d50fea) (w 0x7e44bc4303901a 0xb0c16081c70386 0x4b6181812d054e 0x117a153cbf71191)))) (q (q (q (w 0x8c45a430388ee 0xa9e1d382a6990f 0xe9a645c3f301b1 0x8c5094c918986) (w 0x130c2238c009427 0x2e6c0634c938982 0x325e6478862992b 0x1a2a64cc3a30d15)) (q (w 0x2cea64dc02308ee 0x3ac5f74c9d836a 0x15444304bef81ca 0x4a41094c9f90be) (w 0x149464f4ca18046 0x32960ee84369947 0x5ac0b1806113bd 0x1be40d182250442))) (q (q (w 0x329401185e50c8a 0x23e24efc27d0252 0x2fbc64e4ca7836a 0x1be410681a297df) (w 0x2c4c01185e50c8a 0xe9c5f788589953 0x2fbe406812d0fb6 0x4a4011895d11f1)) (q (w 0x25b40da8ca312bb 0x1fd409687db101a 0x32b62668c0c9957 0x8c47c89b90ccd) (w 0x6d4657c27d1373 0x1f6c4b68cab10c2 0x1d02655c12d101a 0x42c63385ed00b2)))))) (q (q (q (q (q (w 0x277c0b58163108a 0x216c4118ca51952 0x1f9a4efc27d0f5e 0x1d043c383f50caa) (w 0x21746338ba5128a 0x19561c6844f104a 0x1104244873505dd 0x131426089df0caa)) (q (w 0x89c3b2844f1522 0x257410f82250442 0x19560da882510ba 0x1d923f3c02304e1) (w 0x257610f82271612 0x19563fa86551945 0x21840da895d195d 0x20345f78cab0caa))) (q (q (w 0x4b43ed87f5104a 0x8b4091820e8cab 0x277e2458a4692bb 0x1b145d2c4cf09e5) (w 0x49c0918a7697df 0x12d2651c16302d6 0xdc53b4ca9885a 0x215c093812312ca)) (q (w 0x1e1c0d480c10346 0x9d414282830586 0x216c411827304e2 0x24a447486ab0f5e) (w 0xe9c2f286451582 0x31da4b2c02310b2 0x3141098911045e 0x10dc0ea8c7898ef)))) (q (q (q (w 0x18bc1604c798046 0x31e4317c27504d6 0x25940d08c7710ae 0x1fd401185e50ca6) (w 0xe9c32a812d0fb6 0x132a4b2c86510b2 0x17ac10f863109de 0x58c13a827f0582)) (q (w 0x257456f8a1302da 0x24a44f086531652 0xa840ef8ac10bca 0x216c432896510c6) (w 0x1f6c3fa80230f5e 0x13be1d38655025a 0x73453b80550e81 0x68c4bc81270246))) (q (q (w 0xb040d4825304b2 0xa1414187871906 0x208c56f827104ea 0x2b0449487af10b6) (w 0x257601185e50c8a 0x84c53b814d0ad9 0x154c4228061072e 0x1ebc42d8823086e)) (q (w 0x230c37085e50ca6 0x6740d0862f0046 0x5b40b5816310c2 0x8c2f2865312ba) (w 0x13bc42c83a70fea 0x67609687db0caa 0x13be011816d143d 0x1b1c00984cf09ed))))) (q (q (q (q (w 0x84c116812f14ee 0x21842a8885f0046 0x5b40b581631946 0x24a43298a3b04e2) (w 0x2b042f28939086e 0x8c3d7885b1046 0x4b43ed88650ade 0x24fc162462f8fea)) (q (w 0x18ba4b2c1a30352 0x1902317c655061a 0xc342f24641923e 0x68c135820f0ca6) (w 0x154442f81290c82 0x1fd458a87db0046 0x190613a82c30352 0x133453b80370a61))) (q (q (w 0x48c2f586310422 0x194c0d18129024e 0x2b042f286d70c8a 0xc3448fc16d0046) (w 0xb0c0d4864110c2 0x9d4141827f162a 0x1ebc42d88230c5e 0x1f6c32a856f0fea)) (q (w 0x143c5f7462f825a 0x10dc0308a770bda 0x194c4b2816b02c6 0x1794652864311aa) (w 0x154c18688451566 0x1ebc42d88230a4a 0x1906094856f0046 0x27b2138c92904e1)))) (q (q (q (w 0x9c432549ed8046 0x27b40b6802312ca 0x4a4320886102da 0x21840b6895c84e3) (w 0x9c6138885f0aa2 0x2514320ca470989 0x9c24aec4910926 0x1744224271861a)) (q (w 0x208c48f88610aa6 0x247e2b787af10b6 0x247a4b2c95d04c1 0x25e40e68741061a) (w 0x6a410f825304b2 0xa0c13f82c30582 0x28e2138c27104ea 0xebc3a0891f836e))) (q (q (w 0x13042618a47071a 0x26ac3888a2f08de 0x209442e865f119e 0x124c523465f8fb6) (w 0x18ba4f6c4c3098a 0x4b43ed87f504e2 0x4a44bb42718caa 0x18be3fa886303be)) (q (w 0x104c5588a0d0b79 0x11bc42b84c116de 0x1c442be866308b2 0x197446788b70de6) (w 0x209442e88611426 0x152222cc86303be 0x5b413688cf0e22 0x325a2a4c1df0046))))))) (q (q (q (q (q (q (w 0x1fd4431854908b2 0x1a6a22cc8650542 0x4a450b89570dfe 0x1b1c28a85f08a93) (w 0x2ca42dd816d0996 0x24a44f086ff04e6 0x216c50b864b12ae 0xa0c0ef80230f5e)) (q (w 0x9d458a854904fe 0x23aa139c8630542 0x15f643181df0046 0x15f44f189d90995) (w 0x9cc09185f10d8e 0xa0c13f8b150a92 0x2194150845904ea 0x218c0ef87af10b6))) (q (q (w 0x9c431742738fea 0x116664f812d0fb6 0x11640b6865f04d9 0x1fd443181df0046) (w 0x19540ce827104e6 0x211222cc12d0fb6 0x194c2f2805d12ca 0x8c412885d142e)) (q (w 0x327c18689d28a93 0x7343a085490252 0x9644f68979071a 0x1e1c0d4821f04a6) (w 0x9d414282c30582 0x9c4431827308b2 0x209442e8655033a 0x4b43ed87f50046)))) (q (q (q (w 0x67601189ba825b 0x42c26585990af5 0x58c0d142718d8a 0x11660118ade84e7) (w 0x9ba2a4c4ef10c1 0x96c631457d92fe 0x154426b85068b33 0x199c5dc8c5e8c5f)) (q (w 0x21641d380231186 0x192e432812d04fa 0x27c232ac0990259 0x2ae425d85930a12) (w 0x25c44d589170bba 0xe5c334866d0cde 0x197e62a858c8cbb 0x2bfa337c16d04d9))) (q (q (w 0x3ac62f495783c6 0x25de64e87da92cb 0xacc10f80bf0105 0xe5c29e865d00d2) (w 0x156c2aa884510c2 0x21641d38023104a 0x25dc096864b04fa 0x4b442c8965074e)) (q (w 0x192e2648c6480d3 0x25ca034c0691019 0x15fa32ecc0303fa 0x233c3f349658992) (w 0x321a4bfc9150cce 0x142c47149bb836a 0x1026011840891c7 0x27660fd81ff0439))))) (q (q (q (q (w 0x14f45be8a0b1809 0x2744a949e3836a 0x27c619d8a1492a7 0x25fa506c1311439) (w 0x26ec3ed497f82da 0x25fa4ddc27d0ab2 0x154c3ed8861036a 0x2ab24bfc4410ab6)) (q (w 0x15544308a2f0c0a 0x230c64e87110fb6 0x8c4dd885f0a16 0x2194406827d00d2) (w 0x217c4f188609377 0x156c2ab85530fb6 0x21144a9812c93c7 0x21944dd880d13c6))) (q (q (w 0x27b45238c6a92a7 0x7043a089bb9616 0x14f452187871676 0x155442288610676) (w 0x278e412885d0ab6 0x28561d78a470981 0x1a442b89e312ed 0x13124bbc953101a)) (q (w 0x165a4efc4c313be 0x277c1d78c01148e 0x278e02e85978e82 0x291a50fcb3b1019) (w 0x28542614adf875e 0x165e0e08596942b 0x209442e8977143e 0x25de4a98069101a)))) (q (q (q (w 0x277a4bfc27d12fd 0x15544308a39071a 0x21124efc82510ba 0x2174430855313c6) (w 0x26ac4ef87db104a 0x278e4bf8b7d0cda 0x1f6c4f1816d1211 0x2df433689ab13be)) (q (w 0x25dc4bf859712fe 0x2034412885d12a6 0x2d403c406980d2 0x1f6e1d8890c8b2f) (w 0x3743c380bf1729 0x203409686550eca 0x2e3c4bc406980d2 0x1a4121824718fa))) (q (q (w 0x73c63e4655825a 0x1a432a82c1058a 0x24262ca87948cab 0x101a4a9c47510e5) (w 0x177a4bbc2cb059e 0xbe44fe497f88ea 0xe8c1cb873e93bf 0x287e17c899093c7)) (q (w 0x260a58ac3a30971 0xd043ad498388ea 0x28dc3ae434193de 0x231439c49ef93de) (w 0x28de02e874e918b 0x259a594c1b51169 0x23324b3c11f0012 0x8a439b4bb9872e)))))) (q (q (q (q (q (w 0x6d457c4bef8ea2 0x24080821c95f3 0x11d43a14101800a 0x31de0da86ea98bf) (w 0xb3c41389071071 0x320e02e878498f3 0x4d450e4c878e5e 0x138426e85b8992f)) (q (w 0x1a941af8460993f 0x32962398ac10d16 0x2262080c7cb0201 0xc6428849f793ee) (w 0x32be3bd856c9957 0x16a654c3931951 0xbe427b405b8252 0x32c629e885089ef))) (q (q (w 0x32ce4c482290d6d 0x32d600480050d05 0x15fa4cac0e51329 0x234a65bc1df0782) (w 0x32e643487b3104e 0x6265dc0bf0d5d 0x11d4437401982a6 0x15362a6858882a7)) (q (w 0x19d265ec5a70b91 0xbdc20246758776 0x14f437342f78806 0x24b649685da8dcf) (w 0x31d265fc18b12cd 0x1743a54cc18f96 0x226437487969987 0x40608f8100998b)))) (q (q (q (w 0x331e08a811903a5 0x1ada664c1b70e7d 0xb040e681cf0486 0x145c6604ccb8586) (w 0x24002892a9983 0x3a43974ccd90d6 0x32d251eca3d0ea6 0x1e5a667c94301be)) (q (w 0x120c3c24cd18906 0x33560e78bfa99a7 0x1dba644c9b11911 0x37c3c24cd7883e) (w 0x11d43b34cd98ec6 0x317e62f80e919b7 0x336266eca5d173d 0x37c3c74cdf8e3e))) (q (q (w 0x2872667cccf1286 0x32c42f04ce193b2 0x219415085de99c7 0x33960e689e28543) (w 0x258a673c9eb0f95 0x16e2674c79314de 0x24e445b8ac70abe 0x90c3e5898699d7)) (q (w 0xb041488240930f 0x337435b4241953a 0x22644fb864a99bb 0x325a325c89b112a) (w 0x14f45d649f7822a 0x23025d6c74d0e9e 0x23463a888d117ca 0x30ea64bc50b11ad))))) (q (q (q (q (w 0x236438f88c30ba6 0x12d261dc3970a16 0x33ae474891719d6 0x33b656c829312c5) (w 0x240600f840d1201 0x1e520cac19503a5 0xc8a677c7970f52 0x14f41384cf1840e)) (q (w 0x8fc08488fd03b6 0x144c28a8bb70cae 0x1bfc38889e10b72 0x29744618ac119d6) (w 0x1d7c3b987750b2a 0x15aa084c76b0eaa 0x81c36941db995e 0x32643a8423f998e))) (q (q (w 0x25cc50e465799a2 0x142c50349e19352 0x2cbc30b82c4940f 0x73c4ab82968c2f) (w 0x255e16082c5153a 0x1d320f3c1e715fd 0x19cc4c74c9989de 0x230c27786e104ea)) (q (w 0x1f2c4b188830a7a 0x2bfc0ea81e319ce 0x13bc4484caf8336 0x33ce277889899d7) (w 0x2b1a481c1b71205 0x73403d4cf58a7a 0x32d63c78cb499ef 0x1bfc46683a311a1)))) (q (q (q (w 0x32143c348d19186 0x12ac468841d0e82 0xec03b4c858b5e 0x32262558c8899f3) (w 0x33ee3a5805d109d 0x1cba67ecb8d0c25 0x30f44304cff8746 0x114416e8612987b)) (q (w 0x2842e48b3d0b4a 0x56c255814f19fa 0x11460cd8b2f058a 0x184e4668ac319fd) (w 0x18ce256863319fd 0x33f63a9841f0f0d 0x164c319868b0906 0x28f430984130b96))) (q (q (w 0x184a319c4510142 0x33fe51e84ab17ee 0x11443198d018142 0x2ba430b44518046) (w 0xafa30bc4510336 0x27844fa8cc703f6 0x10c4503872c8c67 0x1c0c32b88b31356)) (q (w 0x66c2a8863311a2 0x185c51e84510956 0x1e8c11f85c88caf 0x2b0c481872e9a07) (w 0x8fc2808a1c9207 0x142448184130b96 0x8c51e819b1a06 0x184a11fc4510c2e)))))))) (q (q (q (q (q (q (q (w 0x12ac11f8c2d147a 0x2eb211fc6170046 0x22cc4d58a05140e 0x18cc468864b0e06) (w 0x28f40118657047e 0x12ac0cd84510c2e 0x114604e8c24847f 0xb1457481cf023d)) (q (w 0x185e54e80bf08a2 0x18ce25589b10e3d 0x3224319855719b1 0x18ce01184ab17ee) (w 0x2764103850513e9 0xb140e6829703c6 0x8fc30b819b0582 0x309409d8b9c8caf))) (q (q (w 0x3354574811e9167 0x90428348d1953a 0x16e433c850913ee 0x23443e7859511b2) (w 0xb4c20f8939116e 0x19ec0508c250caa 0x2fc01186bf020e 0x165446c48d1813a)) (q (w 0x2fc46887569207 0x234632b823f013a 0x81c4fa85010b91 0x73414b81fb13b2) (w 0x1ea2503c323058a 0x1a0c3e780230906 0x37c6774bad8cf6 0x26c45fb810914c6)))) (q (q (q (w 0x2eb406280230956 0x7ec4fa80a109d6 0xb1413a81cd052e 0x281c04e820b0582) (w 0xa9411f865711a2 0xa145d641098336 0x337c531423f8d06 0x42604c81088caf)) (q (w 0x92c08382171785 0x2fc04e810911a3 0x27d40118d0093eb 0x27d6084824b0492) (w 0x281e04e80bf11a1 0x234604e80c511a1 0x1dc03d832b0061 0x23441248632975b))) (q (q (w 0x284084824b140e 0x142c01188d68c67 0x2612503c6790f9e 0x333c6668bc38046) (w 0x2fc01d8bad039a 0x18cc0508bf7140e 0x12ac4fa809d11a2 0x92c1248243043e)) (q (w 0x2972319c109048e 0x19ec3e788d18046 0x274644c0bf13eb 0x2845fb802319fe) (w 0x92c124821f0956 0x2eb266fc6330212 0x30b46444cef832e 0x73466e4c2d813a))))) (q (q (q (q (w 0x2fdc11f803b175a 0x337c6168023013a 0x18cc2558243048e 0x42410f82490496) (w 0x17442a41098142 0xdac62b423f8ea2 0x1c60af807086d7 0x248a0afc19b1141)) (q (w 0x26449346338136 0x9be011826e9247 0x2b32136c02304d9 0x2c5ca49278046) (w 0x1a464418690959b 0xc0a5dac4a71769 0x95c3f04303893e 0x2e161738b848fc3))) (q (q (w 0x198260dc0ff1835 0x3f465146618046 0x29de07e8a76985b 0x1e8a250c4a11629) (w 0x8c14647a38496 0x2c560898bd6851b 0x19724b9c9a912e5 0x8c4af465d9352)) (q (w 0xbde25282f692bf 0x1f92252c4d10b0d 0x128c65447e58046 0x2ade2538ab68947) (w 0x2e12337c0230cdd 0x138460d4b85864e 0x127e24f898297af 0x260e65a8ccf1465)))) (q (q (q (w 0x28ce4278be31181 0x15a41d1853d0e99 0x37c3ab4c1b8ada 0x1744284c578d06) (w 0x73c6184ca38e9a 0x32a629e887a9863 0x12142dc877b0bb9 0x1ea411a88b712e2)) (q (w 0xa1452e89391582 0xa62667c5950046 0x15b42d0859f047a 0x8f62dc85bf0ad2) (w 0x15e214cc5fb0dd1 0x22dc37985b909da 0xf0422f898b0d4e 0x14b40cf84f289db))) (q (q (w 0xb5c2c3419f8992 0x1a9e0ea826e8af3 0x22b436a819f1185 0x67e29e898f0dc2) (w 0x1ee2456c9f7165d 0x27de3c5898b817e 0x2d4c43383c109fe 0x216443e8595013a)) (q (w 0x67a27fc10910fe 0x24d4229419f8a16 0x67c3574cdd898a 0xed466e4cdf8cf2) (w 0x2fc0864cff9532 0x130454f845305c2 0x217c0cf88609a03 0x2740698d00833f)))))) (q (q (q (q (q (w 0x2cbc0c88cc7052e 0x13fc04c82c1058a 0x1b945b54d018336 0x21bc21284ec8dcb) (w 0x165437288910ee2 0x130420988d089db 0x1022276c4ed08de 0x13b432546e5850a)) (q (w 0x2fe466e838d0336 0x1ea45fe8a5c89db 0x6a4161802304ea 0x2fc04e8cde91a3) (w 0x87c468819f09da 0x192c27f80991a02 0x154c1da44ed8336 0x26454c8bf919ba))) (q (q (w 0x1c2c2a9835699bf 0x74c0ca818b017e 0x109452e43578586 0x31f44a186b70046) (w 0x13b466f83570526 0x66c27f80991532 0x34041218247043e 0x1dc43d38a3886af)) (q (w 0x23244d58413084a 0x67c2ca80231566 0x67e0cd864b11a2 0x6540c584690e15) (w 0x66424e419583a6 0x6541618913031a 0x154c67f8a9f091a 0x13fc04c8357033e)))) (q (q (q (w 0x91c10f84d50336 0x19f446b41959a02 0x218c44d84250046 0x340410f81950ee6) (w 0x308c4fa41958132 0x87c04e8099018a 0x24420ccc19b115a 0x66604e8199018a)) (q (w 0xc7c19482190a0d 0x2fe46448413098a 0x135c0cc855719fe 0x22b410f809d0132) (w 0x8c39341998336 0x67e43986290782 0x13fc0ca85510331 0x4fc4ec81e6832b))) (q (q (w 0xb04618809d0336 0x2fc459413f832a 0x76a08fc297023e 0x2acc4e989ab1072) (w 0x102407d81998046 0x18a437588988433 0xf7413a85510432 0xe34063800b05de)) (q (w 0x7a45748bf919ba 0x30c409f811f023a 0x6a40ca80991532 0x13fc16082c50322) (w 0x19e4574811e827f 0x8c66788d90d06 0x308c07b82c90b2a 0x19ec48887570f9e))))) (q (q (q (q (w 0xb140c8813f018a 0x264618809d0582 0x1094464411f832a 0xcc435b89790046) (w 0x308c503413f9286 0xb265c7813e8433 0xaec04e8cef027d 0x47c10f82430592)) (q (w 0x47e0ca80991862 0x13020cac0c50221 0x4fa164c4911916 0x1ada1abc21f048e) (w 0x135e56e849d8522 0x1e8a276cab10989 0x90227fc11502b6 0x18a614b8a1d000a))) (q (q (w 0x81c2e4850113b1 0x64431481fb15fe 0xb1427f83231352 0x47e08f819b0496) (w 0xe3446c85b30ad9 0x33746118a070cf2 0xb7400588251086 0x21b2280c8c30dc2)) (q (w 0x16ce20285e905f2 0x2b52280c0070a01 0x8c46b88b10aae 0x21fc5018bf7039a) (w 0xd7c16886388c53 0x28e45b1852f0022 0xd7e011853d02da 0x258c2a88883130d)))) (q (q (q (w 0x142c289859f06be 0x190c50284dd0a2a 0x2acc46b88c91356 0x25e44a184250046) (w 0x87c08f820b0d6e 0xd7a31cc2490486 0x145428585130b3e 0x1b8446b88c9193e)) (q (w 0x2b0436b88c30dfe 0x274a1afc7030c86 0xd7c20984c5071a 0x14f44a08b628c87) (w 0x5b45088643112a 0x2b0436b88c30dc2 0x22442128c968c87 0x190e32188990ee2))) (q (q (w 0x2184325c53d131d 0x1b84321886510be 0x136c5c046439186 0x14f45b188ff11fa) (w 0x230c38886e10f47 0x3e42758ac10dae 0x8fa3d3c16d1422 0x123a3d3c7a70aae)) (q (w 0x144c08581db073a 0x235c2d0859f0a2a 0x1dc4442842514a2 0x21843a687c51072) (w 0x82c32187a71132 0xe7646186ff0dc2 0x1f04427839903b5 0x16842cf88350e96))))))) (q (q (q (w 0x1b8446b88c90a16 0x9a43b147a79186 0x2112456c72d0ede 0x10943a0885f04d2) (w 0x230c37088ad0f4e 0x15442a98269847e 0x5ec0e68023073a 0x18a40d4856f0c72)) (q (w 0xb0410f82430492 0x42408f87b50586 0x1e9e277887a8c53 0x1b8437f84250479) (w 0x230c3e288390ee2 0x33ac285802309de 0x326467981a90a92 0x53c29a81d51862))) (q (q (w 0x1f7a2a4c62904ea 0x13bc46187c51072 0xc3c54f846f0046 0x50c2a4855719fe) (w 0x7543d38c3119e6 0x18a413a814f0a6a 0x27622a4c0990212 0x258c0f182070a0a)) (w 0x1794657803902da 0x15240d482750046 0x47c31481910576 0xa0b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(8,6126015639875800311292665824362536),(10,95663820357678),(12,126455515504777),(13,936858134101762188),(16,14630510679),(17,63),(18,100067303014454),(22,7822338328240803946633),(28,130873009199294453656182826),(32,14631010439),(33,616567892451844588970341572791),(34,13355924648408021327914),(40,66498447197157976588845200),(45,108202698242195238399959087),(51,981899631557959818),(52,14362869846),(54,1094498417932353582),(56,128103306305670),(65,873799495061987466),(67,13651113095330339184727),(70,12765628835850292445263),(74,14832607381),(81,8006855317922267128010),(85,9187577528183787217063),(87,46528578015425499835378630977015398408),(92,123158255747118),(101,4929100957977402469016370397888576),(106,1035945575462789254),(123,9262120995),(128,8412544060560386654376),(129,106664104640646),(130,12953501875),(131,15234842758),(132,869295339906777135),(133,14905419600110310195234),(134,106663970422918),(135,106664238858374),(136,106664775729286),(143,8929188008110834040879),(150,14362787926),(151,123617129618052973334986786),(155,68917073748281861346967709),(158,8560329705973257543854),(159,5030636809368801341152670866194488),(160,6715407572583371309190),(164,517290344560659511102323449399971143950370),(168,101716571013289),(169,1053962166686457949),(170,128108541313191),(174,36574323072387726801436706),(175,105562780344367),(184,10994736874783114616842),(185,7707615266241616572059408075653154),(186,95669055742090),(187,128654404575370),(188,128654538793098),(190,15089887047994768236578),(191,66499000730108219992170698),(196,128452353101016640017219596),(202,120409543843974),(204,579392511859967543395374989346),(206,172630506700847),(207,74961444299150666482040919),(217,299612622852190326136582176793),(237,911160442019496553499058372642),(240,11289920813158069854226),(242,12215287987),(243,73148498417721920294600872),(251,1103510016911671490),(258,940871003257457556479508021282),(268,614087778328608226357380046904),(280,1441187618443493401),(286,62481180028238114666491172244628381713),(287,1117005966950203439),(288,68915892990001016466546822),(302,1121530462130938039),(304,9187505490382569357407),(306,1116994424628682904),(308,337598327631395504509150873444857921536047),(310,172627352502314),(311,21072674866),(312,549957784193497929607120731413282958934050),(313,11142112670088899698726),(320,105565398319168),(323,15089887047995372142626),(324,117658281361494),(326,114860719424482289828716573),(332,238051448447005),(333,3579091724402445123609),(335,120409409642560),(336,114857103538439095277240380),(339,614085967227338112803036184632),(347,15200409884801068564512),(348,3948013095077820997649),(355,136355684065397),(356,1013427026764472460),(365,14794739153262386675778),(379,56826586155609843855182518111602556934),(383,13208413748962376736809),(384,121506236194840),(385,1558298803491717149),(387,1040450275608510671),(388,963883583378350214),(389,69521204589670402503540930),(390,1581151),(398,7084252339176946802713),(401,136902151209143),(402,2028466291749516060052333485178886),(408,9150675030637351862389),(416,1116992773347090489),(417,262473514573395310948597170186),(418,6775141880085588885621298107613254),(420,68009752131213737992528012),(422,12952510513),(427,41210976742353150075319342589940007006),(428,70730278001252019864174786),(429,1053962173263995018),(431,2454436509623262859831171151691823),(435,1630361895557636173),(437,15705284811),(438,1612355193965133894),(445,599233709292125307270466224332),(449,13355929156954645651498),(462,185597008872299840346962927358048997574598833977286700),(467,1835103),(478,12952510521),(483,916177787583101432530488442964),(484,282280555275775397087943393298),(485,12470512453668838203410),(490,119861130461395),(491,133055269994707),(492,16242155731),(493,133055538446547),(497,8929237562002467578061),(516,6308724778),(523,122408203798455938494070850),(539,6308724786),(540,8412692696941886718105),(544,119861130412127),(548,1121530461929537689),(552,106664977424522),(554,9150593986187910349000),(556,6308642858),(583,14942313105852063088706),(587,123160135155868),(588,12986944728738331623441),(590,74960522110594359567294584),(591,522470889196339260),(592,12986944727638752886801),(593,12987052816778924777545),(594,1099011915513651410),(613,194620672491619),(614,194621209362531),(615,194621209395299),(617,1612398074918617126),(618,16242229475),(619,74960522110592159805743224),(627,15906717900),(630,8412728721890614984857),(631,481936841202090031),(635,13208332681419566997542),(639,9187568525932334817449),(640,5030607102133658978137307211087920),(641,13893132383),(642,614088989542071831049649504303),(648,297140974714950986839901093940),(651,124806650757288),(652,297137346941367964621597106216),(655,1089984369185931345),(656,128108541313192),(657,136355079921832),(659,299613832073193869244570656793),(660,940939005888312295069405642795),(665,15101239507),(666,869295345343209638),(672,1026942225639629000),(677,136355885252801),(678,1099011914909294774),(679,15906472108),(696,1950092727270432806),(700,134156727894211),(702,279256166004351026),(706,75264044999737504878420162),(715,977395478617530508),(716,1121530462734917785),(717,8412728726289198366865),(721,13724918087124272185396),(724,1121515068766748853),(725,1103514964042612871),(726,1117026313418735794),(729,846820508149126330986011484239),(736,104580053358488043983175771),(738,136904298914000),(742,1121523865060548665),(754,28991799358),(755,14351864145614343323654),(756,1540294300586934359),(757,14315123789751604543522),(758,14942159955973048975366),(759,15089733908562725388294),(760,15089887040847405711394),(761,58830382030877),(762,125908444364895),(763,12885680192),(764,2312442300053332916468614301057042),(765,3547451),(766,1035947775424774239),(768,3252489),(770,15100256337),(771,8412728726838685819080),(773,3252501),(774,7674746360701721387147),(775,3318037),(777,47153420064164612971937824),(778,3449113),(779,869295895434469521),(780,3514649),(781,1008919575893114961),(782,1711434386572541981),(783,3547421),(786,3318049),(787,3350817),(788,74961296891868650977083439),(789,14647165183078376472610),(790,14794739135668052885538),(791,1089998668676251814),(792,3187043),(793,14429536280),(794,3186983),(795,1540284404713799705),(796,41210408782888348253085748769746976815),(797,3186987),(798,1121530462131069129),(800,9187505493131415617730),(801,2765610947133104218813663219826047466093281327),(802,3547439),(803,3186995),(804,981902378188660782),(805,1657391190507315248),(806,9187577553475574890696),(807,13651113095329869389879),(809,3547447),(810,117658281451606),(811,510078449900788743051032592446),(812,981902376712265752),(813,8412728729038447247554),(814,9187568546273367056551),(815,9003105606939157668018),(816,3468402267055859400746),(817,1711434386572542012),(818,9262121061),(823,1414189110893363247),(824,3547457),(825,106115490054193),(826,156546505898354161178027518096747805097990),(827,3285347),(828,126453099315302),(829,133050169081970),(830,1117025763930816617),(831,15052993570294320398402),(832,2434178864865468816020628893401122),(833,85771169087516),(834,1117021365884239977),(835,1121523865061097589),(837,3579091739247529934880),(838,1116992770998689846),(839,9150548930945954291766),(840,8486371567602402451558),(841,3514703),(842,3187027),(844,109962371203209),(845,1693419988130259000),(846,63140763971218915807341201539184787522),(847,1099011914909573335),(848,1026942225236975816),(849,32342234076958386819817532),(850,3416411),(851,21073649724),(852,1121529913046130869),(853,3514715),(855,128652122570858),(857,118209714241560),(858,69520060747404500412448832),(859,1116991675178483832),(860,1116992769656299574),(861,8412584596255769239727),(863,15369060486),(864,15705358563),(865,1859759),(868,963883579217068127),(869,35063091988392191936053318),(870,1657383493724545103),(871,8412728726289198416066),(872,133605831188693),(873,1121502422705299632),(874,3383659),(875,3416427),(876,1117026313418997970),(877,7121276479000144109688),(879,136355885326525),(881,1094495120471548039),(882,6308577309),(883,522476387627139152),(884,172630506594333),(885,481935743032721456),(887,1630361895557480459),(888,7158205996492928401542),(889,3449203),(892,423374103261937712),(894,3948026613573687312401),(897,28454928446),(898,8965991424266109100176),(900,1035947225669755014),(901,1090000867967975594),(902,1013428677374484683),(903,222109000089699),(905,208914457788445),(906,100949254004974105169363023),(907,96766755176529),(908,194070983606320),(911,436899747296043070),(912,136355885293753),(913,2028448957264014187378789700739106),(914,1855549574715605080),(915,423388948615282750),(916,1026940026280878283),(917,133605831123122),(921,1657383492046422033),(922,136903225057464),(939,83572145831960),(956,202317321011280),(957,36574027906474746008993826),(972,36574286151890077655482393),(973,95667175825457),(975,100064820248630),(977,63145794622822810432645099555444326434),(980,4464630031478080127036),(982,32342270965928638678302749),(984,1860038329325281362),(988,123154564431968),(990,1515699),(991,981897980679020598),(993,1121530462130938035),(995,173180866887740),(997,1026919683100868776),(999,136348703965304),(1001,126039482614137331198419004),(1003,73448811005867911578894396),(1005,123708548259985),(1008,1013428676367556761),(1010,170432020283447),(1011,21072674858),(1102,1094495120471548102),(1103,1008901983707070513),(1104,105564794388529),(1105,100066095317046),(1106,196819561537603),(1107,196819561537571),(1108,1026942225639678146),(1109,3724368744495445259213762556098501381221564482),(1111,4243179014655616196633),(1112,1117019166458323040),(1113,1040438178900009098),(1114,3468280653922062172192),(1115,3449209),(1116,1657381842778980369),(1117,3088753),(1118,11806344084876599492625),(1119,1058469622188753101),(1120,1693419988130259032),(1121,27716730942),(1122,927847086018789423),(1123,128657491853515),(1124,4464634535077439062072),(1125,14497218655),(1126,3579091737048506679328),(1127,3383611),(1129,2028448957264014187371642338213922),(1130,3481959),(1131,4464580491881910616120),(1132,4464634540025644253246),(1133,4464630032027500347447),(1134,134706416500947),(1135,36573806514018464341295151),(1136,1121523863249158325),(1137,4464575988281746374704),(1138,8412670175645416308881),(1139,91277699689437103546294314),(1140,28723363902),(1141,423372453591834674),(1142,12986944728738331566097),(1143,120410952892440),(1144,8486511180284925698087),(1145,13577348622738778431536),(1146,106664641511558),(1147,123709555384477),(1148,175926222979120),(1149,23287545918),(1150,208915330334773),(1152,14564311239),(1153,4464630036426016882750),(1154,4464594007628595003440),(1155,3948017612972844769342),(1156,1089956879851757596),(1157,9187491964736656015496),(1158,123709018415257),(1159,14056855885013754511392),(1160,117657006293078),(1161,103916265373852),(1162,1441187618913386528),(1163,3514721),(1164,3481935),(1165,1121520015226888345),(1166,3449143),(1167,1657383492113522705),(1168,3121473),(1169,12282052632),(1170,3383643),(1171,21072592925),(1172,3416379),(1173,119856029548634),(1174,190773052932188),(1175,105562378387520),(1176,103915929870492),(1177,106115221586076),(1178,15101239504),(1179,68917073748282960456048834),(1180,28186492990),(1181,15906381997),(1182,113813011087441),(1183,1396217593471623206),(1184,13577290083641479004199),(1185,810742502202212376),(1186,8412728724089973891266),(1187,1121515066820534441),(1188,981902378725531702),(1189,125908712865887),(1190,423388948615217199),(1191,7822338331541016494214),(1192,176478797561904),(1193,1117012562409168989),(1194,14765744323),(1195,601708379448594630178835234961),(1196,299616551602750575809202159648),(1197,54102935601895625202073625),(1198,75264044999739703767351453),(1199,1414264439722098748),(1200,1585320401323024416),(1201,1053941280395296874),(1202,13651108587333000773682),(1203,1026919682631098536),(1204,3948026620722459303998),(1205,106115489980589),(1206,9150548936445525671993),(1207,9150593984536427307062),(1208,3416445),(1209,9187568546273367064743),(1210,67707852753721205614714937),(1211,188022797295683),(1212,963869287847886934),(1213,14315123807345938333762),(1214,16309330098),(1215,1711431636585504828),(1216,2028466290842674116885172300431366),(1217,7139853890889539778211328322945112),(1218,436899197540089888),(1219,73450656126182779109343400),(1220,819754099772031030),(1221,123155839500384),(1222,136905573990457),(1223,1657391190574424112),(1224,927840490828922958),(1225,8486484121853924925523),(1226,3579091724402914885661),(1227,1035913683047817277),(1228,1089956879381569597),(1229,8929206021953145167936),(1230,11678351531),(1231,1612355193964904486),(1232,95666773737518),(1233,113258959781966),(1234,16309330130),(1235,8486430115490425069607),(1236,16711983288),(1237,3481969),(1238,233653200879664),(1239,68917073748282960992862402),(1240,123159933321309),(1241,15906513089),(1242,927817398533611537),(1243,4464594007628595200056),(1244,3947895998738730450991),(1245,9187505493130475708561),(1246,8486331036855090684078),(1247,1860050425496617010),(1248,3039553),(1249,14056711752231344865312),(1250,35062243262501873290510368),(1251,8486484158686758821927),(1252,176479401639996),(1253,11677712430),(1254,1089984369185931311),(1255,981897978665754648),(1256,1053942371987087403),(1257,481936842544365616),(1258,3121529),(1259,4464634542775094444088),(1260,103916131229862),(1261,123159194714208),(1262,381132868086438622484051445136945460682762),(1263,108202661326189092844003375),(1264,9187568546273367089332),(1265,113259362132049),(1266,4464630032027500339225),(1267,1666398390298755122),(1268,1666398390298755127),(1269,15369437304),(1270,9187505493131415535773),(1271,1116998270905163831),(1272,13355929156955451023407),(1273,427877702486540320),(1275,123154295685148),(1276,1878064824006098994),(1277,36573806514018464341286929),(1278,13208332681418425950255),(1279,113262583201853),(1280,3121467),(1281,1008905284121591904),(1282,3481963),(1283,74961886939951337390669880),(1284,1693419987257720888),(1285,3023169),(1286,8929052894624254124201),(1287,1666395090623021111),(1288,3468267135425726201894),(1289,172631043571767),(1290,9187505493132220842129),(1291,1396179110161997862),(1292,1715937986267111512),(1293,869287646546985096),(1295,62266321312731439733334087),(1296,767575416430541658444316205106),(1297,11806344084876599435281),(1298,21542715454),(1299,1585320400987529296),(1300,68917073748282960925810882),(1301,8412728727938734350530),(1302,5756032745219017154593),(1303,208914390679612),(1304,120409409241152),(1305,113647956303847989959131214),(1306,208923651702844),(1307,1089950282311917615),(1308,202317320814640),(1309,3449191),(1310,702645114417979425),(1311,105563585773629),(1312,106389936675054052161749017),(1313,486440442910031901),(1314,8412728726839155589314),(1315,9187505493132019597506),(1316,1035926881885814886),(1317,114859759193963849717293088),(1318,1121529912375042229),(1319,123709823754385),(1320,13872496542762007986201),(1321,123709488259280),(1322,118210386018368),(1323,117269494144196338226946082),(1324,136903694032953),(1325,136903694622889),(1326,4464630031477811691576),(1327,175929981149225),(1328,1914089222441615402),(1329,3579091739248066805792),(1330,114363102478407),(1331,118210520572042),(1332,990912328639324365),(1333,111228776327854761471385647),(1334,12953518129),(1335,106114684657821),(1336,103369872980075242456801334),(1337,9150620988537844391975),(1338,125908712800351),(1339,247607957162471252242194317318),(1340,199018786078794),(1341,62871522074278510919254150),(1342,15369625702),(1343,62871522186868501603516555),(1344,12953493680),(1345,106115020210320),(1346,1094495120404390089),(1347,233653402353738),(1348,436899197137535038),(1349,981897977726550111),(1350,1117012568180719711),(1351,8412728729037172129949),(1352,15101264077),(1353,9150454358654328406168),(1354,9150454355355659108504),(1355,123709823770769),(1356,1117016417008984216),(1357,8080628779569395548294),(1358,12953518253),(1359,15101296841),(1360,963883581632667694),(1361,106114214731921),(1362,117661570195551),(1363,1053959974374162527),(1364,963883579619401744),(1365,84629271881429189285584913),(1366,481942341042176062),(1367,11806208975238510936093),(1368,8412728726838417309849),(1369,3473502),(1370,1657384043413250121),(1371,1558304301117038671),(1372,1657384043480358991),(1373,106115490029721),(1374,106115221495953),(1375,1035925232752582790),(1376,27918057534),(1377,3579091737047298474013),(1378,25569247294),(1379,522476936711864382),(1380,9003105606939157643476),(1381,68917073730263064254103705),(1382,13087727702),(1383,12953452601),(1384,123709554401361),(1385,3984933620767533563933),(1386,1008919575893114927),(1387,15101296729),(1388,106115020071065),(1389,3514711),(1390,106114483200145),(1391,75264044999737504878313617),(1392,133597307232307),(1393,136902151110809),(1394,15827743316089871466576),(1395,4464535438291236175897),(1396,106115221594269),(1397,486440442977042461),(1398,118761685926023),(1399,1396149973036613651),(1400,1950092727203282982),(1401,7121294492848293650486),(1402,16617053857906804222948496783427518481),(1403,1121523865061089449),(1404,13577290080341602082863),(1405,481936843282702365),(1406,75264635318071910108684488),(1407,8486331036855090659496),(1408,16617195862012035674647215093927985158),(1409,9187532497135450030186),(1410,12013256764),(1411,927841588460568623),(1412,1121520015294005401),(1413,123708816728209),(1414,17780452892580513814275791073520713762),(1415,4280058992004623171616),(1416,869296444452053046),(1417,51681408991274),(1418,128655277023401),(1419,57493776306761535722335113252229054555),(1420,14020043460559512240179),(1421,16711983320),(1422,8634112112688173015079),(1423,1666466560019808338),(1424,29922832695026112912244742),(1425,32946327961798488759795746),(1426,58830046486557),(1427,9187568547375831818456),(1428,3468280653922062164000),(1429,517282369294077038956905232487695014920226),(1430,15200986377992186560592),(1431,869295894830579856),(1432,11806970155047147995184),(1433,36574286084320138648354841),(1434,1121523865061171353),(1435,14020647011079904788537),(1436,208922041221180),(1437,51681408974880),(1438,1121523865061171383),(1439,31435023081800216468652064),(1440,3505174138220519333913),(1441,66498742345067553988214924),(1442,123159731847264),(1443,1121515067424317545),(1444,96717644530288698296041497),(1445,13873608934620693921833),(1446,950311204596441150),(1447,208914994782300),(1448,1441187619047669792),(1449,123160000249952),(1450,8929264583050610270409),(1451,133605831098550),(1452,1711431637256339501),(1453,1540279456911450119),(1454,1008885487811289135),(1455,14021182884461054394413),(1456,96218677297201),(1457,199018786078767),(1458,1094498968963571894),(1459,1040450275608510665),(1460,770167767445209120),(1461,1711434386572664924),(1462,136355885252797),(1463,8929282601297611768013),(1464,8412728728487684751513),(1465,8929215044004330766538),(1466,8154433764214355206280),(1467,202317119627341),(1468,202317119479885),(1469,119861331804371),(1470,175926222913568),(1471,1089990971021205705),(1472,282281160255261575416230772770),(1473,106115489980561),(1474,136905439715529),(1475,1612416766616059942),(1476,4280162592940142247998),(1477,481929144956092433),(1478,16644989123),(1479,106115489964177),(1480,119861196963930),(1481,1441187618040840209),(1482,12282052694),(1483,8043465016613079097377),(1484,202324166148144),(1485,117659959230603),(1486,873799495061913738),(1487,1089970077414260850),(1488,172627016982570),(1489,8412728726288862822557),(1490,108211921663782136115421222),(1491,8412584591307564245127),(1492,68915929924028158407221423),(1493,8633927503594411835530),(1494,6494010602255776055430),(1495,1089990964712218714),(1496,129207247749215),(1497,41376846315334957961766277215939657873),(1498,12322906976431257542726),(1499,14942313113000029519938),(1500,3579091737048439570464),(1501,12416393279),(1502,8117553796213009563823),(1503,213862662881379),(1504,864790096045736000),(1505,53332421574688),(1506,12886392895),(1507,105563385053248),(1508,8486466149785069477952),(1509,121510666354899),(1510,1099011912761753775),(1511,9150287705671201398812),(1512,819754099772031039),(1513,121510666248348),(1514,1013422628717961364),(1515,4464639043075850993704),(1516,6826115059173484216454),(1517,9187505475537685807239),(1518,819734302320672815),(1519,119857237205085),(1520,981897978128842799),(1521,1089984367642452046),(1522,1089950282781990928),(1523,684626313499500568),(1524,8302030248548211785884),(1525,1013429777423040668),(1526,8486321992267675230262),(1527,9150404794861318774800),(1528,2028466291749516073564784185065478),(1529,7195099482442733838508),(1530,15101198425),(1531,1117015867252736089),(1532,123709689503900),(1533,136902151110825),(1534,15100256345),(1535,14832812243),(1536,8412728724089973784721),(1537,1121530463070388391),(1538,13577348633185682464815),(1539,1896078671618916402),(1540,1103433591926800444),(1541,136355079987368),(1542,1630362445917470767),(1543,75264229494205887253414082),(1544,16617053857904990317674203731435069449),(1545,1121502422369714342),(1546,2434178864865468816027776591470626),(1547,15052993577442286829634),(1548,995415928669397190),(1549,13577857559734852001840),(1550,117112015798416),(1551,114861530212022954393804848),(1552,3367551376800435427685103380448792050972033058),(1553,9150269683578593550423),(1554,873799495061684358),(1555,1035945570160418902),(1556,1008923974476701785),(1557,1117015863091470423),(1558,30225580708309479234822183),(1559,10268786742),(1560,106115154387089),(1561,106115154436265),(1562,120409543729286),(1563,7896134288640320413774),(1564,1103483076057931942),(1565,36573806509522563510165566),(1566,8634085150470546735193),(1567,8929233021562488823895),(1568,977395481838755980),(1569,941344690761965702),(1570,927841585306673206),(1571,7121262966551994310710),(1572,68917073743778261719703746),(1573,8412728725739174199490),(1574,4624946526731039330177480918401192),(1575,68917073748282960992985282),(1576,8154438261760695328822),(1577,8634067138824709456076),(1578,14631510227),(1579,5756068774016036118561),(1580,35062243262501873021878301),(1581,7464226350998239284861906045960226),(1582,1914089222441812010),(1583,8043465042452072341537),(1584,3383390),(1585,1121530462734844057),(1586,58830449524778),(1587,123709555335313),(1588,68917073748277461890867345),(1589,68917073725759463754014865),(1590,8412728726287990104209),(1591,8412728714190879137937),(1592,1657381842779119633),(1593,1121529912375124149),(1594,1094498968896454834),(1595,3948017606924389810223),(1596,8634058061797673951294),(1597,1396207697866973234),(1598,7896075762190894997590),(1599,7896075754493575372886),(1600,2028481148842970340620963707944994),(1601,927827288299634705),(1602,40213812356588035273852681751800299552),(1603,927827294809350172),(1606,136902151151773),(1607,63228227321911),(1608,14765654111),(1609,8412728728487013326993),(1610,981902378726031512),(1611,4464575988282283245624),(1613,3579091738697773875229),(1614,51681408966688),(1615,206716307021912),(1616,1396172513092231215),(1617,1053955572166901807),(1618,3579091738697572794400),(1619,175926222979119),(1620,128657893728352),(1621,2434178864865653283477311055216692),(1622,109420847483397865003073583),(1624,128656685768782),(1625,74960116241692341310070841),(1626,810742502202245148),(1627,13651108582384393183287),(1628,539769061058762446553242501160),(1629,128653397639274),(1630,1121529913448792245),(1631,1026919682966642856),(1632,73450656238788712510881960),(1633,1035907085978165295),(1634,11585672299650516713519),(1635,99517682008208),(1636,927820693310414895),(1637,9150454358654395228280),(1638,981883686357368922),(1639,299616249592760186025130827801),(1640,1116978477548707933),(1641,927827291655610446),(1642,136902151053457),(1643,8486186877131357364311),(1644,7600761203479598972961),(1645,981868288160800792),(1646,9150598488137800417432),(1648,1089975026022015142),(1649,14020579451587936239676),(1650,7600927850414807457873),(1651,6789212565475876470904),(1652,70729281701412959832326172),(1654,70729281741940957694337130),(1655,57128239009920278980599942),(1656,1121531010343166133),(1658,522476386956050494),(1659,936854836976165004),(1660,96766755168392),(1661,1035941173657387055),(1662,7895909108658951888924),(1663,74961702814823761507975312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2382270 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8122a4c9771045 0x1e9e1878a9f08de 0x53c29a82751609 0x185c4ab45358c52) (w 0x14142a88535165e 0x18a408f819b0576 0x14d604e8bac8a0b 0x21fc43d8c2906bd)) (q (w 0xd7e011820b073a 0x21fc43d8c291209 0xe76011864310f2 0x185e27780fd0f45) (w 0x16842cf87170331 0x21843e2877114a2 0x1c4437f86e10c2e 0x8c56086d71186))) (q (q (w 0xd7c662839d09d6 0x87c2b781090416 0x18e4149819702f6 0x8c5608929048e) (w 0x14141628249023e 0x1c4a0ccc62904ea 0x144c3bd848f090e 0x16842cf88d70216)) (q (w 0x33a43b88a51084a 0x21843e28839110a 0x230c38886ff033a 0x6760118ac11252) (w 0x91c35b82931989 0x9d40d881ad033a 0x924123821f1502 0xb140118ac11252)))) (q (q (q (w 0x66628281990c52 0x67661488b111ad 0x20d43e0815d14a1 0x145428585130ede) (w 0x15b4613856b0ada 0x26ac37f807b071a 0xd7e0118ab31186 0x2c8c49381d91301)) (q (w 0x143c28680611156 0x24a42b683850a8a 0x26ac48c856b07ba 0xbe41c68c011582) (w 0x225442a807b1566 0x21943e6888d0f2e 0x9a41af887f1082 0x46c14981970046))) (q (q (w 0x91c10f81090c72 0x18a428282c50492 0x15445c685530a4a 0x33fa0ecc11f0332) (w 0x9a639d87310f4e 0x261c2128c971105 0x924123821f1286 0x42c243848e86bf)) (q (w 0x1e4447e8713073b 0x144c2b088350f82 0x2c8a287c4dd0a16 0x10942d0875f0eaa) (w 0x16fc2dd85670842 0xe3460083dd0a1e 0x46c149819700f6 0x92410f8a8106be))))) (q (q (q (q (w 0x1bfc55989ab058a 0xd7e01188c30e22 0x16ec1c6843318b5 0x1e9c2858cdd0b7e) (w 0x1d943d7882310be 0x1bfc388826906be 0x2acc461819d1356 0xb14124821f04ea)) (q (w 0x14d2134c023171a 0x9a435b8751032e 0x7640db81b1035a 0x9241238a810212) (w 0x154c3148505058a 0x47e08f81990aa2 0x66643084250ee1 0x25e400280090431))) (q (q (w 0x263c45d88c083b3 0x12841d1871884d3 0x21fc43288990ea2 0x14f42ca826886bf) (w 0x9a643e887b10f2 0x128643e890310f1 0x19f2282c64b0d21 0x1dba287c8d714ba)) (q (w 0x1dca29ac85f084a 0xa8230bc7530c3a 0x185c2128787050a 0x15b41c684bf08de) (w 0x142c46186e10e22 0x1e2a314c4130046 0x1edc43e8769199e 0x2fdc0118c851056)))) (q (q (q (w 0x25842a988548c73 0x8c46186b119a2 0x109414287528c87 0x192c14287868c97) (w 0x87c121813e8c97 0x9a209fc1c3038e 0x9a65fb8639147a 0x1e5c3ba80df06bd)) (q (w 0x9a6134887f19a2 0x8c2508a3d1909 0x21fc51e864286bf 0x72c0d4826906be) (w 0x9a62ac809917ee 0x21fc44c8cd1145d 0x155446187110a1e 0x15645fb802304ea))) (q (q (w 0xb0c162821f0492 0x8c46c426984d2 0xa4435b83310d22 0x9a45fb813f0582) (w 0xd7e2ac81c3038e 0x1a44011841d11b1 0x2b6450186b70662 0x70c2ac835f18fe)) (q (w 0xd5a1afc269038e 0xb1414983578492 0x9a41af8a810586 0x28ca134c11f0172) (w 0x1b8428588b90ab6 0x230c46c8be50dfe 0x15640d480230396 0x1e421afc11f1396)))))) (q (q (q (q (q (w 0x20d4449876f199e 0x272c2ac835f0f82 0x18a429a435f823e 0x15640d4826906be) (w 0x1f3a1afc11f1396 0x21940cf809d018a 0x1e621afc35f1136 0x250c35b83310046)) (q (w 0xd7c1488c7d0d22 0x70c0e3813f0582 0x4fe08f89cb0ab2 0xd7e2628c430179) (w 0x185a09fc099027d 0x11bc56282a1084a 0x8c28784130982 0xfa45de42a184ea))) (q (q (w 0x2a642608a9f08a6 0x155444c8a2f08de 0x8c0cf88c30e22 0xa8444d88651086) (w 0x272c13483570526 0xb0c13a8a81023e 0x4fc1628249043e 0x4fe08f89cb0ab2)) (q (w 0x72c0e386131405 0x8720cfc9cb0386 0x8c0cf81e3034a 0x47c09f8bf71396) (w 0x2ab45688a2e833f 0x142c0cc84130c96 0x18142b34269992e 0x25c44d58275145e)))) (q (q (q (w 0x6a438087070586 0x142c29e89050b7e 0x67e0cf82c48543 0x325c0ce8ac30f21) (w 0x2fdc011819f043e 0x21fc6688a62833f 0x67e5fb8023033e 0x280c348850b1835)) (q (w 0x71c0e581c30522 0xd5e16282c10352 0x2edc0ec817b0215 0x1f0441a888314c6) (w 0x6742d085150a26 0x91c15385bf192e 0x327c1ab821f0486 0x2fdc46186ff0dc2))) (q (q (w 0xe5c2ad8854854f 0x67c153887f119a 0x8c08f89cb0aaa 0x33bc4c1419f97ee) (w 0x30c4161809d1502 0x672153ca3d0396 0x6a4162887f043e 0x21ec458853d0ad2)) (q (w 0x7620cec8c30dc2 0x220c35a84a194de 0x90c1238c970c27 0x1b841528357043e) (w 0x135a1abcbf71186 0x23b43a88ccb1862 0x67415383570eea 0x230c358811f1396))))) (q (q (q (q (w 0x47c4e5855517ee 0xa5a0cec19f0046 0x72c0e185010e0a 0x8c16282c10352) (w 0x67409f811f1396 0x1c4c0bd839c833f 0x220c3c8815d03b2 0x16842cf87c1106a)) (q (w 0x16f464b85150a26 0x87c12182470b7e 0x1c4437f8c9f033e 0x114a0ecc0231186) (w 0x130454f895f07d2 0x1c4c2ee846f0b26 0x22643cb853d050a 0x87c1348534854f))) (q (q (w 0x1554153819f03b2 0x2b0449488c30e22 0x4fc08f89cb0046 0x14144b1413f833a) (w 0x6a40e381c30522 0x184a0cfc2c50582 0x91c121821f054a 0x13141c68aac83b3)) (q (w 0x142c64b84130332 0x272c0cf821f03b2 0x76646186e1023e 0xb040e381c30939) (w 0x1b6c2504269858a 0x9a410f8243048e 0x155409f81d9111e 0x674011811f1396)))) (q (q (q (w 0x676149896a827f 0xb14160811d0d75 0x26ac0cf41d98492 0x76435b82971566) (w 0xb1416081c70386 0x15542ac813f0492 0x47e050811f1396 0x292209fc1b70e95)) (q (w 0x67e19885bb0a16 0xd9c1f3859d11a5 0x76614287130bba 0x1312134c16d0071) (w 0xa9e21d8bf9150a 0xf4c45f8a450615 0xd9e0ea892686af 0xafa1cec1151419))) (q (q (w 0x52224ec2930386 0xf4c23641499646 0x135e5b382ee8943 0xb12280c47d0c39) (w 0x91c1ce45058492 0x184e0e382c4848f 0x280a30bc47710e5 0x8ec3ab461d95ba)) (q (w 0x2fc4d84629925e 0x86631482188c73 0x12d4202838d14c9 0x2fc5ef803f0cae) (w 0x230c47486b115b6 0x86406284ab17ee 0x28408f80690046 0x60c3f342198132))))))) (q (q (q (q (q (q (w 0x2fc04c87528307 0x86e10d81a68c87 0x2064407808d1015 0xf7c0f58722811b) (w 0x298c6528437073e 0x265464d83030566 0x230c333827b08ee 0x192e01188e90d56)) (q (w 0x21cc32580bf0f2d 0x31444688410f9a 0x192e10c811f103a 0x1f3a348c7210b19) (w 0x1f3a325c2190c96 0x3943cb86b5817e 0x47c10c881d0c96 0x192e17c88528433))) (q (q (w 0x224a35dc3c112c9 0x192e2f484050c96 0x41c08888f50b59 0x1c165e4880a8db7) (w 0x19d2383c4830efd 0x28ac1d34675878a 0x1c661a38a468e2f 0xfee1fd83ff0d95)) (q (w 0xffe43684a7109d 0x2eba365c4a70e85 0x279a390cbe3094e 0xd441c547239382) (w 0x99c229810d0642 0x27438b82030b86 0x1cac4a2830d0132 0x1b042c48503074e)))) (q (q (q (w 0x1cc461a821c8e63 0x23d2398c503013a 0x140c04e8731018a 0x1d7e06286be8e63) (w 0x268a398c09d0e62 0x31404e8b950952 0x1e642a987310f33 0xc3403447318142)) (q (w 0x315436c47998042 0x2cfa3d3c43d086a 0x1ebe2f1850b0476 0x1cc639880a10f31) (w 0x2c6a3dac1b51209 0x8ec58747df887a 0xb4c20848ad8bc6 0x31436442d385ae))) (q (q (w 0x6ce0d987628d93 0x22ee43284a910a9 0x99a364c09d0d91 0x4440868c250132) (w 0x255404e830d04cf 0xfec50c48c1818a 0x14f42ed850b0992 0x1abc33c867b0b2a)) (q (w 0x3141fdc9110f9e 0x11bc3988553013a 0x230636480a11182 0x12a442781b310a9) (w 0x230605088c08367 0x27435f850304c1 0x2d8a460c0c51182 0xa2c51787110daa))))) (q (q (q (q (w 0xc342ad85f71342 0x1a0c26485530d5e 0x154c35786790cf6 0x23461d3848d08de) (w 0x1cc404e88c1018a 0x23065c283b48e63 0x1e6405087310d91 0x1b2422047318142)) (q (w 0x1e1423e87128d93 0xb5438c48d3908e 0x1f6425387dc8e33 0x1b2e365873e8fb3) (w 0x1e223eeccb111a5 0x2cca469c785094e 0x28436448ed8bc6 0x23fe26083a68d93))) (q (q (w 0x1b2639885570d91 0x1cc62f189c30bb9 0x22fc37f83b7137d 0xe9c2098a450b7a) (w 0xd6653483589207 0x23e2482c21f0fc9 0x1c8e11481df0e46 0x250e16a83471489)) (q (w 0xbba391c1c10e45 0x10f421d888f1086 0x67c4ea8b6a92af 0x46c445888f110e) (w 0x1b9a0cfc11d022e 0xb1c44188870a16 0x26d400646e7911e 0x1c0058a8a92cb)))) (q (q (q (w 0x25de070872c92d7 0xffa4c1c0bf1515 0x19ac45b8a090aa2 0x104c2f180dd155e) (w 0xe9c21f89cf045e 0x261e54686c90f7e 0x26563648c510fe5 0x268614580dd12b1)) (q (w 0x26d62f182c70f1e 0x20fc34185951341 0x26d44d780070016 0xe9c24684130bc6) (w 0x2e344d289ae9343 0xc342fb49bf87a6 0x8bc4df89a11383 0x122c4ab843f0602))) (q (q (w 0x21ba4d0c3a7086a 0x32c429e89bf894e 0x178c63c881e9387 0x1dec51787c493ab) (w 0x25642d0859f13aa 0x11bc33489710bc2 0x19ac45b85bf0516 0x234c2f180dd155e)) (q (w 0xc342fb8a450926 0x8bc2098a7512d6 0x10fc18089a1151a 0x261c6488995074e) (w 0x124c469830d0bee 0xe9c53a896b148a 0x256664889951342 0x25424c3c9bf10a1)))))) (q (q (q (q (q (w 0x1e4c0e08a230732 0x26563c2872f0ea6 0x273a4acc9591195 0x2abc06e89bf8136) (w 0xa2c517871d0ce2 0xf44629471d8bc6 0x7040d949d585d2 0x283632d84c293eb)) (q (w 0xe9c50cc5f5154a 0x1e124acc9590882 0x10943b14a1d8182 0x374073872e9457) (w 0x1b0405186d89467 0x131449a836b0aae 0xe9c2618959074e 0x225c15c88708147))) (q (q (w 0xae6484859517ca 0x1e4429e850b13ad 0xae44e2828b0f26 0xd241d342b98bc6) (w 0xd2451982b88693 0xc04237849b06f2 0x2a3c4e086c90682 0x130c21f85570a82)) (q (w 0x140c1d384c5126a 0x2702484c0a312b2 0x1d4406d81b70f5a 0x156c3cb83490fd6) (w 0x15041808a8f06f2 0x1314261843f148a 0xe9c48488731132 0x67a3f5c9590a06)))) (q (q (q (w 0x10fc2378301045e 0x1ff42ab84c50986 0x1b241d387eb111e 0x1d4a051c0a312b2) (w 0x3164397419f92ee 0x28a3f5c5e317ca 0x5fa051c9590aa6 0x140c1d38943135e)) (q (w 0x5fe46580a312b2 0x5fc3fe89a10985 0x28c36483a71196 0x17dc4b687b48147) (w 0x154c18685fd10c2 0x25642ad86490aae 0x219436488cb0826 0x28320bfc0a30042))) (q (q (w 0x1ed60bf83a7171a 0x11bc003800b07f5 0xf8c66e84c31562 0xe9c2ab85530f6a) (w 0x5fc46580a312b2 0x114c04b875e87c7 0x232c0bf83e305da 0x129c43840a38146)) (q (w 0x10ec262417f90a6 0xe9c051844107c7 0x28c1f183a687f7 0x19240da852687c7) (w 0x219432c85fd10c2 0x24342fb83e31292 0x155c2a9855b061a 0x1b241d3802107f6))))) (q (q (q (q (w 0x70437543e38146 0x129e3f5875087f7 0x1e12293c1c10f5d 0x14a2fec7870952) (w 0x1e403e80538326 0x218c25488528c93 0x15440d9885e8cb3 0x15845178a09154e)) (q (w 0x25c445b85e10b7e 0xa2c55786690cd6 0xc0445d85fd01ba 0x104c21d846f091a) (w 0x17dc1a084c5153e 0xe9c2f1830d121a 0x6ce1f180a30d92 0xe2a3afc28b145d))) (q (q (w 0x2a7c0d983e308d2 0x28c1d384c50642 0x6ce2c989c48147 0x2b405880891821) (w 0x1fd425487f28113 0x12a43b243218d92 0x97c4d443e38ec6 0x1df2234c11d022e)) (q (w 0xc823d7c8010dd2 0x1eb42fb47b5915e 0x8442b830d1142 0xde41a4874101b6) (w 0x150452387870ab6 0x252c412886112ba 0x112c21e80210882 0x131422784c30602)))) (q (q (q (w 0x28621a4c0a3074e 0x28c262844b087a 0xc342344541874e 0x112c26186c90cb6) (w 0x28c1d384c5089e 0x2d5c46847ad8692 0x1c16b800b0aae 0x130c36487ad05b2)) (q (w 0xd261a48541074e 0x28c262843d1761 0x1502051c349074e 0x28e1a480a30aa6) (w 0x1f621a4c5e318b1 0xa2c185855918ee 0x2a3c17788d307d6 0x25ac53a8441071a))) (q (q (w 0xdc41d384bd08de 0x150618685f70146 0x273c3d6c9511445 0xec4365809b0382) (w 0xc342fb82290a82 0x1efc4c38441071a 0x2a3405183a70d92 0x28c1c685268fb3)) (q (w 0x15062a089868a4f 0x17dc2ed89211445 0x164c4e7830d1386 0x1b2c2e3809b043e) (w 0x15041d883290e6a 0xe9c23784bd0fb2 0x1eb22a0c4410146 0x144c65c47ad8382)))))))) (q (q (q (q (q (q (q (w 0x28e42b381bd0372 0x121c24285a11356 0x1c74398866d08fa 0x178c06e828b155e) (w 0x8bc22080a3071a 0x1eb2336c6c90f7e 0x260a38ec0a3071a 0x110433688d3013e)) (q (w 0x261c4e18a8d1382 0x1302336c441137e 0x1302398c3a7087e 0xe9c33687ad887a) (w 0x1c722a0c5410882 0x19b636480a70682 0x1cbc2c6828b12b5 0x2a3c1f583f51466))) (q (q (w 0x1b2439b8749128a 0x28c1d383a9075a 0x149c44847d98a06 0x19b6073866d1132) (w 0x1f662ab86c10fb2 0x16361f583f50b19 0x163424d80bf129d 0x1b043ec85f7020a)) (q (w 0xea41d286c90aae 0x28c1d3809f0a06 0xae444c458d8a82 0xd0451984a70e3a) (w 0xe9c2a083ad0d92 0x2a3c4e080a70146 0xe342c685570dce 0xe9c23785030752)))) (q (q (q (w 0xc0215cc5410146 0x23fa15cc2b90136 0xe9c05183a5148a 0x16362a082b90a06) (w 0x221c1178ad7136d 0x163444787fd14fa 0xe9c2a0838d0d92 0x29122c6c2b90146)) (q (w 0x163439884c10eda 0x140c1d380a3074a 0x1b2409682b90a82 0x2a3c26040218042) (w 0x28c1c689fa8573 0xfd41838afc8b1b 0xc1e21e8b1b07d6 0x140c58d89450982))) (q (q (w 0x10f42a080a30752 0x1d4a010c3a70042 0x22f415a82270516 0x178c51c86ed0ce2) (w 0x15060e080a3071a 0xd62010c0210f31 0x2a141e98b8d0cb6 0x1b9e01080a3074e)) (q (w 0x1dca376c31f0821 0x1e663a788970e3a 0x1c044b8827d0bb9 0x1c0629e85950b7a) (w 0x1c043a8871d0ee9 0x22623ecc6c90682 0x129c1a4871d0b2a 0xd0451989950f32))))) (q (q (q (q (w 0x1234600809b0602 0x1b241d3846f0912 0x129e37380210146 0x226c114809b0f31) (w 0x1c023f5c6c91006 0x1d32380c3a715ae 0x1c8e36488010e46 0x1cc636487310681)) (q (w 0x1c0639887010e45 0x1e5c391c0e11715 0x30438088990ea2 0xedc1e68c010fd6) (w 0xe341d384a706b2 0xd6637380210146 0xd6416984bd12a9 0xd6601080a3074e))) (q (q (w 0x1f3a1e6c0c50d5d 0xd644e044a7813e 0xb0c132891286b3 0x27c35f46e7858a) (w 0xd660108359018a 0xe942818a450e2d 0xd6401080a3074e 0x16342ad87e28a07)) (q (w 0x2e7c2ab88830992 0x1ff444387490d3e 0x45c274811b111e 0xeb4281811d09c6) (w 0x28c36483a706b2 0x2a145c243598042 0xb4c58d80a30cb6 0x1304281c3a7087a)))) (q (q (q (w 0x841d38359087a 0x270414583fa86b3 0x17d46008aa907f7 0x17f45538489154a) (w 0x841d3848d06b2 0x1636051838d08de 0x20ec00683fb0d05 0x11bc1c680070016)) (q (w 0x842c683ad091a 0x1e3a35fc0a3074e 0x24dc443874907f6 0x1234237838d0d7e) (w 0xe9c010858d075a 0x1c8c55443fb8146 0x236c32c89d51802 0x28c1c683a70452))) (q (q (w 0x2a9c1908aa50042 0x17f44e083590bea 0x8436480c1025a 0x16361ac88bb07f6) (w 0xea40b6855b00d9 0x1e6235fc0a3074e 0xe9c2c683ad11b6 0x1b241ac812d0146)) (q (w 0x3842a047018452 0x27ca2a0c72d0ea6 0x3042a08a330d7e 0x150605183a7075a) (w 0x1d343b885570cd9 0xe9c1d682290a82 0x1506010858d0146 0x200439b871d0eb5)))))) (q (q (q (q (q (w 0xc342fb83410a82 0xe9c2c683ad0d92 0x25c08345418146 0x1b244a283d116ae) (w 0xe9c4aa80c50146 0x28e450582b08cdb 0x178c11481c104fa 0x1ff42fb80a3071a)) (q (w 0x19b44438749061a 0xfec01086c90a82 0x28c1d3858d075a 0x17dc4f7871c8a83) (w 0x19b435fc775061a 0x201444788990ea2 0xfec01086c90a82 0x28c1d3858d075a))) (q (q (w 0x1a3c3ec88008a83 0x17dc1a087010f32 0xeb41ac86c9061a 0x150405183a70b1a) (w 0x25c2238a9a8a83 0xe941fd802111fe 0xe9c051858d0752 0xfec01089550a82)) (q (w 0x1b2435f8804888f 0xeb422387511132 0x25c05183a70b1a 0x8406284470f9e) (w 0x1506113871c888f 0x27522c6c65b13a9 0x1c745548c010912 0x2a9401080a3074e)))) (q (q (q (w 0xc8411385f5154e 0x1ed450e466d86b2 0x841f1866d0cb2 0x1b241ac812d0952) (w 0xb6416b8b5686b3 0x139412f85d08cdb 0x139608e811709d2 0x20ec3cd827d0dd5)) (q (w 0x122427289450ab6 0xe34364846f097a 0xeb415284470042 0x13961ac80a3074e) (w 0x221c3a485410ed9 0x13944aa82610ffa 0x28c3648359075a 0x861d384470042))) (q (q (w 0x2702130c0c11265 0xfec26040218042 0xe9c0108447089e 0xfd4252830a8043) (w 0x845fc849b07d6 0x28c1b883a7097a 0xffa1acc44112d6 0x1b2c2a880e70a4e)) (q (w 0xd6454783b107f7 0x29d401080a3074e 0x31a436543ff92d6 0x271406e80e711a6) (w 0x178c13e83ff0e42 0x29d423780a3074e 0x1b243df822f12d6 0x27d21ffca8d1382))))) (q (q (q (q (w 0x2aa4519812d0aa2 0x1b2432d8c01150a 0x122418080210146 0x2a92223c3a7091a) (w 0x129636482d916ca 0x138c274869f0be9 0x3062223c4a5088e 0x28c32d831f097a)) (q (w 0x1ed432c44a5874e 0x37445644e58bfa 0x149e44782c70f1e 0x1a0c2ca80dd0691) (w 0x1c0058843107e 0x111c2728527094a 0x123423786c90682 0xffe1d3830107fe))) (q (q (w 0x4b445d89e50cb1 0x2702223c6c90642 0x39c0d943ff87fe 0x89c13e86cb0b8e) (w 0x2a3c2fb83b10652 0x11bc2f18359061a 0x29d41d380a3097a 0x6ce36487bf12d6)) (q (w 0x263446982850af9 0x2dfc0ef81f7151e 0x1efc0d9817f164e 0x178c2208a7512d6) (w 0x28c1d384bd0d92 0x87c2c9834882ff 0xc3439a85c70bee 0x2aa406d80a30652)))) (q (q (q (w 0x17d42fe865b1802 0x12242468503154a 0x12f418083ff02fe 0x5fe05183a708de) (w 0xe9c21a8c0107f5 0x25ac53a80210146 0x1304220830d0bee 0x273c0bf8a8d074e)) (q (w 0x5fc1d384410f5a 0x291437186da8367 0xf4c1a58355134a 0x844aa83a70942) (w 0x11b429b858e83ef 0x2a6454f82ef07a2 0x17d40108955074e 0x2d0447681d50b26))) (q (q (w 0x22ec212832101ba 0x237c0e58aa08603 0x4142c784c7076a 0xfc40d4884f07a2) (w 0x154454c8a9f08a6 0xc042fb88ff0dce 0x84051838d074e 0x3042fe88bb0642)) (q (w 0x6cc0fb812d0952 0x7dc1f186c902fe 0x2da20fbc1b302fe 0x30041b9870b1466) (w 0x30421a8a450e52 0x255405183a70982 0x111c0bf81b30042 0xc06364834103ee))))))) (q (q (q (q (q (q (w 0x130420980c11369 0xe9c1a08301111e 0x5fc0d981f70d92 0x240c26043019382) (w 0x844aa83a70682 0x77c3ba85950eda 0x1dcc4e086c90eb6 0x6cc0fb830107c6)) (q (w 0x1eb41d341f782fe 0x27740b380888603 0xd744f9808b1552 0x111452380ad1802) (w 0x19ac30a84c10826 0x178c11380dd155e 0x17dc1d389550146 0x207c4258321061a))) (q (q (w 0x3042fe84a90f56 0xc0409683e30602 0x5fc364830d08d2 0xc2a044c1f70366) (w 0x154c010408b87d6 0x26c22040898112 0x26c04440a38112 0x28e06280a282cf)) (q (w 0x268a044c0970111 0x4b425480890146 0x842a986c902ce 0x226519819e8043) (w 0x1fb2051c0211185 0x2c943be416793de 0x28bc437417f9002 0x6ce1178770833f)))) (q (q (q (w 0x203c40c8afb1015 0x1f720fbc0210efe 0x24ba180c021158a 0x8c5a8430d817e) (w 0x27c05f89a28643 0xd2e1a68a2e8693 0x2cea1acc925156d 0x289419043a78042)) (q (w 0xfc6050897487c7 0xfee3b880dd0f25 0x1e221ffc02111f5 0x1c42220c76701ba) (w 0x1b921acca2f06b2 0x84428878502da 0x841428660888f 0x1df411788d688a7))) (q (q (w 0x11a601087970ea6 0x2baa252c33b08a5 0x8401187890a7a 0x13963558ab68953) (w 0x140e010802312d1 0x1dc2293cb97101d 0x67a29bc81901d6 0x1c6a2a0c80f04fa)) (q (w 0x842a0839715ca 0x178e04d87708afb 0x28e22fac02114c5 0x2d34185434b8696) (w 0x8c58287d68bef 0x5b425245fd8042 0x196635387d28c2b 0x198617182e50929))))) (q (q (q (q (w 0x19bc2988ae108b9 0x2494467833b02da 0x2e4222ec0210daa 0x26c293466b817e) (w 0x19a446786588a4f 0x1f0c2c546598cce 0x338a353c3eb07ea 0x206235fc80b04fa)) (q (w 0x1a942fe8ab704fa 0x1b2601080231582 0x221a365c5030f25 0x135a36acc010a06) (w 0x8435146db934a 0x17f436489fe8d47 0x2a3c1878b2a8d93 0x1b2623786c88dc7))) (q (q (w 0x1706262831f0b81 0x11bc4268301151e 0x840118ac10d4a 0x1b9614285fc8603) (w 0x10441db89071975 0x1b541da831f013e 0x12440118a91098a 0x11bc18086e50d96)) (q (w 0xe5c52085e28603 0x245c281887b1132 0xd24010802311d2 0xc062378301092e) (w 0x32e45eb833714f1 0x2ab44e981bf0a16 0x67c1c687430506 0x167c262830f0762)))) (q (q (q (w 0x2a3c36b89710b42 0x11bc2548ac119ea 0x21bc439886b0046 0x16c4556419f8042) (w 0x841cb871f19ea 0x21bc0cf8867066f 0x11bc180884710e6 0x1b8c3c2419f8046)) (q (w 0x2b04372867112e2 0x212c011846f0bca 0x9f442687ab103e 0xc0640588550042) (w 0x1dfc2f1c27d0bf9 0x2c8a36ac46f0dca 0x20d43e08a8f061e 0x133c1b646e39106))) (q (q (w 0x2cac2f882f50d8e 0x1b8c28588a7114a 0x137c011846f14be 0x2efc17f42f58a8e) (w 0xc3c0ae897b05ff 0x201c3f68817151e 0x154417a88150f42 0x137c2a285a10b3e)) (q (w 0x15bc23785e10bbe 0x25c42f286710a4a 0x8c49c8a3b1582 0x26c0b342f58042) (w 0x25ec17f85f08dc7 0x325c2dd83e50cfe 0x205c2858b790dc6 0x1fb4547830f0aa2)))))) (q (q (q (q (q (w 0x205440987a1100e 0xbd413e827f0506 0x67c18085250ade 0x28ec46186ff0dc2) (w 0x8436a80231272 0xec426242f58142 0xc062f1881c85ff 0x196217ac46f05ea)) (q (w 0x17545a545e38042 0x128c55c84271646 0x204428583970e3e 0x1e844058807102e) (w 0x1bfc2fe827d04fe 0x23a446189170dc2 0x154418080210046 0xbd60cf846f05ea))) (q (q (w 0x154418583eb17d1 0x16b2180c19f17a6 0x7942eac11d09c6 0x1a942e08a8f023a) (w 0x11bc08f8ac10602 0xbd601082f50046 0xc0611681250425 0x11bc01080230bed)) (q (w 0x67c17a85510cc2 0xec40458c0085eb 0x13142aa89cb17c2 0x22e2a8802110d6) (w 0x2c8c2ef81f30b75 0x133c279814502ba 0x15b4213897b0c62 0xe5c61d8ab90946)))) (q (q (q (w 0x28ec5bc808b10ce 0x25c448b86e10dfe 0x2b0447488c31272 0x1494011856f08de) (w 0x211c3d98869104e 0x67c2a8886d0a16 0x22e01082f510e6 0x124c58d8c0f0b8d)) (q (w 0x154436441458922 0x2bf431e89ec833f 0x193413e8a3485eb 0x2c6c2378bd30efe) (w 0x2b0435285c08947 0x128c54780210046 0x25c423786e51636 0x128e01080231582))) (q (q (w 0x2b04352846f162d 0x67c25186610046 0x1c420cfc0210116 0x4f222eca2f08ba) (w 0xc142c085cf0ab2 0x51454786db0a36 0x24b455b44a38926 0x6344ce45c18a7a)) (q (w 0x18f658d864c8bef 0xfd436884f90b8d 0x1cd42c0813c8c9b 0x1b6c0a2851b060a) (w 0x1564326849b05de 0x1a9c5f5413d9636 0xedc23787b0828b 0x14f4581451b8042))))) (q (q (q (q (w 0x43a2aec55d033a 0x15742aa8c4d017e 0x177c2ed82750586 0x104404f851b0e22) (w 0x1cd418f859304b2 0x5142488a8f05ea 0x11bc54884c5027a 0x4f6045819f1636)) (q (w 0x171c08284f90b11 0x170435742f584ba 0xbd42c980bf013e 0x125c23785510692) (w 0xd260108c6085eb 0x9642ae8cbf0a71 0x176c13a82c10586 0xddc1a487110bbe))) (q (q (w 0x164c24a85810d42 0xbd431e86a70616 0x4f424b8661191a 0x22c0cf8b1b08de) (w 0x171c27d8586827b 0x2f4c19489ec833f 0xbd658d8afd0b8e 0xdde12c894717f5)) (q (w 0xfac1fa819f0821 0x67c2518bea833f 0x67e09e886b0116 0x1c6c48b852712c1) (w 0x67c43385510a82 0x125609e884708de 0x11bc5e98c090c79 0x1254407827d0046)))) (q (q (q (w 0x1256010808b027a 0x7042c989c911f1 0x1cd43a185c7043e 0x2a3c2628c010652) (w 0x22c23784950922 0x4f4407827d10d6 0x84011868a892b 0xe5c23785270947)) (q (w 0x4f4423849510ce 0x4a42aa89ca892b 0x33d4329886f0426 0x2cf410f87f70bca) (w 0x2a3c26283290e6a 0x21b417a8593028a 0x21ac011846f033e 0x840458495027a))) (q (q (w 0x22c33584968117 0xfac367408b827a 0x84345413d8616 0xd042f188f8828b) (w 0x7dc050827d036a 0x10fc23785591396 0x840458551087a 0x19a44b88540833f)) (q (w 0x1e2411d80dd155e 0x67c4398767101e 0x10f4011846f0aa2 0x221a0cfc08b087e) (w 0x15441db827d0d46 0x21ac42689a5102a 0x22c237819f026e 0xbd636087a6833f))))))))) (q (q (q (q (q (q (q (q (w 0x272c1a081b50df1 0x8401185550142 0x13e6372877e892b 0x13e421f849505e9) (w 0x3741f142f5887a 0x1d9c40787890476 0x8c23782f510e6 0x67c045843d087e)) (q (w 0x8ec64b42f58042 0x223c40a88830eda 0x8c0cf82f5026e 0x22c21f843d0826) (w 0x1b94365419f8042 0xbd4254886e85eb 0x272c2378551088e 0x79217ac0210ab2))) (q (q (w 0x8408e85d5023e 0x1e44285846887c7 0x8c08f86e50f2e 0x8bc64b44478042) (w 0x1d9c436811f0fee 0x4dc17a844710e6 0x10f421f819f07c6 0x22c209802308de)) (q (w 0x198422a419f8042 0xbd60cf808b07de 0x1d8c35f80eb121d 0xf8e01088491016) (w 0x219a223c45d10f5 0x11bc1f186c90afa 0xbd4221819f0826 0x2843f943e38116)))) (q (q (q (w 0x1af43388b49044e 0x1d8c13e80eb096e 0x8401188491016 0x11a60108c9c88bb) (w 0x272c0da83f10df1 0x8401188110aaa 0x8c237871e87e3 0x110c22e83f10826)) (q (w 0xbd41f1846f0826 0x2b521f1c08b033e 0x9d416082590c3a 0x2fea1f8c849088e) (w 0x6745018447838e 0x115464683f11396 0x219c1f7846f0042 0x26421f8c661092e))) (q (q (w 0x1cfc66a845d95ba 0x32343b185f501d2 0x12a629e89f0892b 0x8c237871f0929) (w 0x110c1f884970826 0xf8c045819f05ea 0xfc61cb884685eb 0x87c0d1826b1441)) (q (w 0x9d416182c10352 0x179432286530bfa 0x219c01187f90252 0x155405080211396) (w 0x67c17a855110f2 0x264217ac3e308de 0xb04161825919ca 0x17f448b8275096a))))) (q (q (q (q (w 0x84209802311d2 0x335456e8a488887 0x1c7c2214495991a 0x110e64684130046) (w 0x8c221871f108d 0x198422a82f50826 0x22c1f7819f092e 0x184a045c3e308de)) (q (w 0xcec53c419f84ae 0xf8e010845e85eb 0xac2221c53710f5 0x2b343364455836a) (w 0x22d2045c3f90116 0x32c42ed445f8042 0x1d2c094873689f3 0x146e21f84c489f7))) (q (q (w 0x1d5a293c0210e4d 0x32c42964537817e 0xfd431e454190a2 0x15f601089388abb) (w 0x23aa2c0ca831525 0x280449345878042 0x4dc5aa45018a02 0x8420045d5951e)) (q (w 0x12ee01084ba8803 0x118225bc021096d 0x8425c44618042 0x12d601084b48973) (w 0x101a202c0210809 0x8420144078042 0x118e01084628807 0x12621c2c0210709)))) (q (q (q (w 0x8452e44998042 0x178e0108ae68bb7 0x17922fec0211191 0x8456045e58042) (w 0x187601088e88c27 0xd12326c0210e05 0x8422c43458042 0xa36010828c88b3)) (q (w 0x2b4a32cc0211485 0x8445546618042 0x5601080148cd3 0x2c4a335c0211199) (w 0x844a6468b8042 0x1a8e0108aac8d43 0xa6a353c0211711 0x84538429b8042))) (q (q (w 0x1afe01088d88d7b 0x272a364c021158d 0x843d446cb8042 0x10de01084368d9f) (w 0x1bf2368c0210fad 0x8455946d58042 0x1b8e0108c648db7 0x13ba294c0210a51)) (q (w 0x844e944ef8042 0x1be60108c9a8dd7 0x329237ec0211421 0x8420447018042) (w 0x1c0e0108b288813 0x42238bc021191d 0x8428741098042 0x1c6e0108c968a1f)))))) (q (q (q (q (q (w 0x30ea38ec02119e9 0x842d947218042 0x1c8e0108a068b67 0x2b0a393c02111ad) (w 0x8432b47318042 0x152601085488caf 0x23208fc021023d 0x84325408d8042)) (q (w 0x86601082188c97 0x238a3a4c0211771 0x27343f440218042 0x1e9e6468b9e8f33) (w 0x15e22d4c2530b51 0x2b6c202457985b2 0x1eb60f18ce68f53 0x19ba229c47d08a5))) (q (q (w 0x1ec640c877f050a 0x249a3dac2850f21 0x1e62356c6ad0bf6 0x1e6603285590aae) (w 0x17523dfc21f18c5 0x175641f888b091a 0x1f0e214842f0cfd 0x19ea12fc20304bd)) (q (w 0x21c23e9c0bf013e 0x120c23a87950182 0xea418389448faf 0x1f662ac8014860f) (w 0x1f761228c390b95 0x2fe402183af14fd 0xe3c23984b88fc7 0x30840a381a28fd7)))) (q (q (q (w 0x25c05f867a828f 0x1dcc403c7950feb 0x12d240ac0eb01ca 0x215e20e861d122e) (w 0x224a432c0970cf5 0x2286117871b0aae 0x1e9a452c71f10a6 0x229444d8cd5171e)) (q (w 0x218c61f88030ee6 0x1e9e01184ab0fa6 0xa440688a1b173d 0x1f5c3d388a58526) (w 0x206c33d809d002e 0x1dcc074874f102a 0x226a3d3c0bf10ca 0x1ec571838d10ae))) (q (q (w 0x22ae2a988968faf 0x8c38f88530be6 0x151420d85108be7 0x17842ef85f30b6a) (w 0x10dc2048c2d0426 0x7a441e888904ea 0x28c38885e50ca6 0x149c1dc8abb0046)) (q (w 0x7340e787e9173e 0x11dc01187d70396 0x218c06288710076 0x26404d88651006) (w 0x37c07187730e9e 0x205440d87a70f2a 0x95c1288b9e8b6b 0x2ba455e8b9e8be7))))) (q (q (q (q (w 0xee405747a795ba 0x14542898403004e 0x1c9c30c8adb03ba 0x10940f4861d0b0e) (w 0x200c452889b1526 0x27400b8bdb0046 0x218c438867b001e 0x1e9c10f87d30182)) (q (w 0x188c56e86010c16 0xa9444580f3017e 0x19406487730b6a 0x1ce03980d8815f) (w 0x28c2fe871102e5 0x182e0a180230c03 0xb0413a8293173e 0x1e9e3e4883d15d2))) (q (q (w 0x9d4148860b04c5 0x200c11787c9107a 0x1182305c89b0ee6 0x149c35587d797e2) (w 0x19ec00780230c3a 0x331c2ad80bf10a6 0x222430582c31526 0x8bc3d388710f92)) (q (w 0xc3c246811f1006 0x20fc4f6889b151e 0x2bc261846f1116 0x218c2da887d0ee6) (w 0x20fc44584c3026e 0x4de20985b510fa 0x6746468447173d 0xc9c2ad8cfe8c17)))) (q (q (q (w 0x16d443e860b0fa6 0x224a3d3c137015e 0xe3444d80210f32 0x1e9c3f481b7026e) (w 0x27323ccc0af0e9e 0x4dc2da887d0b0a 0x1e9c3f4888b107e 0x8c3cc4137815e)) (q (w 0x29444314137826e 0x145433e815d0baa 0x1f2441e856b1172 0x20fc4458a8f061e) (w 0x9d410245d59136 0x17540d481bf0586 0x226c08f8803045e 0x1c444e680150c16))) (q (q (w 0x20f405186e10dfe 0xc3c237874f0f92 0x21f441f888b151e 0xea401188530b6a) (w 0x13042628a8f071a 0x20fc44580af026e 0x2be3b985b510fa 0x18ec2f3806102e1)) (q (w 0x151c2d1833d0dea 0x1184204808503e2 0xf8c49387130bbe 0x1b84388834b050a) (w 0x179405186ab0bf6 0x20f42d780230c3a 0xf741c688530f92 0x1304244887108de))))))) (q (q (q (q (q (q (w 0x36c3a7883f1802 0x222c3b980af0f2a 0x57209bc5b510fa 0x16ec2b384330602) (w 0x20f4449867d0a1e 0x194c44d822f0f92 0x28c37f86e10bca 0xbcc17d87d6837f)) (q (w 0x6fa0f8c4050806 0x1c441a588970aa2 0x200c01180a30dc2 0x13042378137023e) (w 0x16d443e8773071a 0x15ac0d486e6826f 0x145428985a11646 0x28c39385fd0dc2))) (q (q (w 0x8c05787c9107a 0x1dcc08f8803045e 0x4dc20984451136 0x222c1c68c0107ba) (w 0x1d3c2da887d107e 0x1dcc057879501b6 0x123c1c8856a826f 0xa3c161810b0352)) (q (w 0x167c59185e104ea 0x1c4428a85130b42 0x28c39385fd0dc2 0x47c4018023045e) (w 0x1f2441e88891136 0x2b6c35581f0837f 0x122c43880230c3a 0x6fc21e8a4710c6)))) (q (q (q (w 0x1314261841308de 0x222441f888b026e 0x1e542da887d0f92 0x4de42980af0ee6) (w 0x47c40180231141 0x2ecc20987731136 0x4dc1d68c67152e 0x16d443e883f1116)) (q (w 0x2bc3ca80db0e9e 0x25c1af40af8ee6 0x167c3bd85e0826f 0x1c9c2fe81d70e22) (w 0x29da0dfc5870146 0x15543f481270246 0x1c44109834b112e 0x179405186530dc2))) (q (q (w 0x1314237838d0b0e 0x219405b80330982 0x87c5dd82491006 0x16d443e883d1112) (w 0x2de54e817b015e 0x3d411686250215 0x58c61680650426 0x20f444487e903a6)) (q (w 0x1c420f8c1d70f92 0x9262f082058146 0x1f9c137855503e1 0x16d415286530bf6) (w 0x2640118803014e 0x24cc08a85e5015e 0x8c13a82c5017e 0x219405b85f30582))))) (q (q (q (q (w 0x2ce426141f1815e 0x14f4051838d0e22 0x6a40f888970dd6 0x17cc1608275058a) (w 0x8c2da887d016e 0x4da0f8c89b015e 0x1f845ba809500ea 0x7c422784c1098a)) (q (w 0x2dc2f982c1058a 0x2562da887d015e 0x2caa057c3730e15 0x179405186710e22) (w 0x6fa05bc02304fa 0x4de05b82290842 0x1bec10f817d0561 0x4dc44d85a318c6))) (q (q (w 0x1c441dc85df0b26 0x179405185270ce2 0x200c011843703ae 0x26c43888630132) (w 0x1f2441e8889018a 0xa2c23785b510fa 0x25440d87f50f2a 0x28c333413790ca)) (q (w 0x20fc4458c92837f 0x4de09b85b510fa 0x4dc3a780e1100d 0x102209bc0951036) (w 0x19ec00e81a702c2 0x25440d82ad0352 0x7c40da87e883e3 0x23e20f8c0951036)))) (q (q (q (w 0x8c147c0a30cce 0x8ec04a881b0603 0x30044f6835f9136 0x21f441f888b0922) (w 0x1e54073874f0b6a 0x206c09b877301ba 0x291c1af4433812a 0x20fc44584330982)) (q (w 0x1d3c2da887d1616 0x1dcc06e879501ce 0x7c404a881b026e 0x1dcc06e8795017e) (w 0x25604a881b026e 0x1c0a09bc39710a5 0x300403d41f1853a 0x10ce0b6845886bf))) (q (q (w 0x17c22dac91b023d 0x154c1b545d5830a 0x4845b0436b8716 0x182e1e085268be7) (w 0x174237ac16f0649 0x61c0c1425584aa 0x59e1a081668307 0x20920c3cc010985)) (q (w 0x2c006470385a6 0xade05182b68e17 0xaca3ccc3c1080d 0x28c37047a7837e) (w 0x23ca403c56d0faf 0x205632682b71356 0x101a372c47d0dc9 0x8142ee486595b6)))))) (q (q (q (q (q (w 0x22960da82b69143 0x4b2456c9f90c25 0x1d940e580690a0a 0x4b408480df002a) (w 0x141632a87870046 0x81c01d80c50fc5 0xc8c12589331222 0x216408f85b5013a)) (q (w 0x209409686550a0a 0x1932282c06910ba 0xa243c345b594c2 0xc5ca812c8513) (w 0x1d9406d82888cab 0x195428287410132 0x11d425b4289825a 0x19560ff88e08a0b))) (q (q (w 0x74608a811903a1 0x173a3a0c2531979 0x193212fc5c704be 0x14f445047e3940a) (w 0x179242ec59310b3 0x12ea2b8c21f0ae2 0x2a7c17748a1872e 0x22be54b8a4f13aa)) (q (w 0x17f245ac6930c39 0x28c37f48bb845e 0x16d619d85b4917b 0x232461c4750289) (w 0x196c260408d9336 0x201450487fe9193 0x1c5645a87149197 0xe461ca83910cfd)))) (q (q (q (w 0xb0c1608157197d 0x2336241814482af 0x117a467c27b0811 0x9ec22f48d18382) (w 0x1ea430e48d381c2 0xe9a46cc2f911af 0x3043be48db8382 0x238e011866a91bf)) (q (w 0x1b22124c27d0491 0xc9420046c98b2a 0x23a623e87928803 0x1792298c7e30a61) (w 0x23ae09487e395e2 0x68a476c1df08b1 0x8bc3a848f3836a 0x14ac41c48fb8e5a))) (q (q (w 0x1482295c2cd05a2 0xf9c2d148ff865a 0x1c4413e82490bba 0x7045cc49038146) (w 0x24261cb86ea920f 0x1e62487c41f0e59 0xda4057479985f2 0x2446011861c815f)) (q (w 0x2bc1d947a98f52 0xece4f1861a815f 0x12600180491759 0x40230dc1cb0589) (w 0x4062d7824b13d6 0x21ec42486150f15 0x166a30ac9b110ce 0x25144f6459b9636))))) (q (q (q (q (w 0x2932490c7f10fe6 0x197e0f185a70cbe 0xc4618883150acd 0x1c22492c41f0809) (w 0x2174055440d881a 0x1554428821b1826 0x70c15f8275031a 0x86e08f824b0046)) (q (w 0x4c40558cf11321 0x86e10d811f0496 0x172419685590a41 0x71c5d487dd03fa) (w 0x304c410824b1352 0x92c10d82c5023e 0xb1210dc55b023e 0x47c1258557157e))) (q (q (w 0x1eb467042bf803a 0xb140e781cd0646 0x1c26609824b0b5e 0x19be13a866f13b5) (w 0x1f1a496c709023d 0x754084866f1952 0x47c2a982751826 0x161429e883a8cdf)) (q (w 0x177c2ee846f0986 0x17242c9866f040a 0xddc13a815b0aa6 0x24b419182c5165e) (w 0x47c12589a9057e 0x64467342bf802a 0xb140a78b2e8cdf 0x30c40fd866e8f8f)))) (q (q (q (w 0x92c2d78323058a 0x24e613a84368cdf 0x250e0ea811f0646 0x92c4a187c71825) (w 0x211a3e3c21b023e 0x2114237848b0c16 0x1aa421e8a4f10a6 0x195412e804309fa)) (q (w 0x6444de8991040e 0xb143848c310cde 0x208442487c70646 0x86c00a8109057e) (w 0x8c08f824b1352 0x304c19681548087 0x5560f18c730e82 0x78e12189d90581))) (q (q (w 0x43210dc41d096d 0x95c15e4243812e 0x25c1e642bf839e 0x13f621a8956896f) (w 0x239a321c6431245 0x11f4252466f8546 0x1aa60118aae894b 0x12214ec29d11e5)) (q (w 0xb4c18540498226 0x1f1e01188d28617 0x922422c0230bc9 0xb3c33a42498046) (w 0x234e3fe89208ceb 0x319a09ec2d30279 0xe2c2ab801f081a 0x240457b48e7875a)))))))) (q (q (q (q (q (q (w 0x147409a85570a0e 0x103600f840c8a3b 0x12287c5af0a1d 0x2d62002c25704a2) (w 0x40408f48f38506 0x19341c089ac8203 0x3134306490191ae 0x27ac48088251166)) (q (w 0x14240d4891b0b5e 0x10f4209832d0086 0x300c0558b2f088a 0x81c12e865503c6) (w 0x92c16281910202 0x2ae011811f0646 0x92c12ec0bf08a1 0x23646614323823e))) (q (q (w 0xc8a196c0430826 0x24cc618832d104a 0x147408a8c330d96 0x304c0ad85c90b06) (w 0x92c162814f09fe 0x47c0558377087a 0x92c54e40ab8046 0x1eb432e414f823e)) (q (w 0x47c12585af15fe 0xc8c09987b88647 0x2ac05c8109029e 0x20b408f824b173a) (w 0x4ce05580b90212 0x20b408f824b1739 0x53e05580b90212 0x4cc0a7813b0f71)))) (q (q (q (w 0x4ce05580b90212 0x23fc2e4413b8aaa 0x278412381fd0fba 0x304c09985590496) (w 0x2eac369414f823e 0x27ac09d8ba703fb 0x53c0aa824b0b5e 0x4ee08f81330ab2)) (q (w 0x2fca0fec1fd023d 0x155461281fd0386 0x92c0a781550276 0x4ee0998559023e) (w 0x53e1cb853d0cc1 0x554080849d1265 0x4ec098811f0496 0x25ca080c1330ab2))) (q (q (w 0x92c601810119e2 0x4cc09d811f0ab2 0x219c372878a8203 0x19ac4668cfc8263) (w 0xc0d28abe8267 0x2e40848b5c8277 0x304c38481e31752 0x27ac02182c50276)) (q (w 0x2ac08f824b0b5e 0x10a09dc1010016 0x2e4084892d16ba 0x10e09d85590156) (w 0x1ba20aac5510275 0x29b40d141a59252 0x21ec0b681a50c7e 0x8c120878b02aa))))) (q (q (q (q (w 0x47c12585af13d6 0x4d409081010006 0x10c09c80b90212 0x336a021c0ab0276) (w 0x2ae25d84b9083e 0x212443d8ca90b69 0x11d438e40b990ce 0x42611483208203)) (q (w 0x319a08fc475108d 0x2fe41d688e70c0e 0xe2c17884f4826b 0xe3433781290aca) (w 0x1a4021812c8273 0x4ee1db840280d3 0x15720aac3971015 0x41c2c841e387de))) (q (q (w 0xf4c576835511ea 0xb3433441fd8942 0x652120c38506c2 0x1e6c22f4195812e) (w 0x92e1fb80bc848f 0x2c2c6258a4518d5 0xcb60ef85008647 0x10c588868f1195)) (q (w 0xca42904355843e 0x73c016807c86c3 0x1e1413d880a805b 0x2361ff808c88a3) (w 0x1e4224ec16d0811 0x15aa250c7970d7e 0x148c26244b9836a 0x10c3bf44f59816)))) (q (q (q (w 0x13fe117823b0efa 0x140639c815f0e65 0x147642a874910fd 0x60404081ef0bf1) (w 0x33c06682b3056a 0x1d4a040c61f0ce2 0x9cc2f540cd89fe 0x33e110822514ae)) (q (w 0x1bf4333820d11f1 0x9f40b680a309de 0x7be2a685ca8303 0x1d4c3b480e50eb9) (w 0xad606e878a84e7 0x19ba291cbed1001 0x2a3c261454d82da 0x15963ed865a8abb))) (q (q (w 0x133c363812f0425 0x194c32688d509e6 0x30b420445838bca 0xbfc3a545f9886e) (w 0x291c514460780ba 0x183644188370916 0x291c3068607109d 0x220c41b865b0916)) (q (w 0x18362ca864e8c0f 0xa0230fc47510ad 0x57c51c42818086 0x193e11d871a8c7f) (w 0x21a4444808710b5 0xada043c4e109b6 0x2b6c20144db8f36 0x19860e087c68cbb)))))) (q (q (q (q (q (w 0x131464983791561 0x1b4e3ed88c88cd3 0x922334c66900f1 0x1c261d381450ac6) (w 0x1182399c0eb0c85 0x314341479b8d56 0x8c40a866a8f5b 0x109c38f47c7836a)) (q (w 0x15842ee47dd88fe 0x16dc0a448158562 0x1a0a0a4c2330472 0x2d7c0974825813a) (w 0x1c7c3ee8c170ef6 0x1c443708223072e 0x28c37f85b90a26 0x12d42af86c890b7))) (q (q (w 0x17c2434c0a30d62 0x157c2ee81f30506 0x22ce0a687770f1a 0x17742b581f30ba9) (w 0x1dec0f582708bab 0x22cc2ea853d0a8e 0x5342898c17176e 0x1ddc3c686bf0b72)) (q (w 0x1b8423f85950f02 0x1bcc05187110dfe 0x4bc3be41eb8afa 0x1dfc2a3812f8086) (w 0x305c0a48b4b0baa 0x1c440f5842d095a 0x1e3405186e10dfe 0x11fc2ca87810eee)))) (q (q (q (w 0xa0c097877e8293 0x4be3bb878d04fa 0x1df20f5c5db0f2d 0x17c402181ed0422) (w 0x1bac14381850efe 0x1bcc1e384cb10b2 0x14542f2857d0ca6 0x28c37f85bb0d36)) (q (w 0x2edc4bd86c50d2a 0x107421684ad182e 0x11fc240814903d6 0x1e043bb878d08ea) (w 0x5263c587970b2a 0x14543bd81ed04e1 0x151c2ca85bb0d36 0x151433f848f025e))) (q (q (w 0x15f436786c90de6 0x1c743c087770f1a 0x28c37f812f8b2a 0x1e2c3cb8427085a) (w 0x21a439241eb8292 0x1e2c0a481eb0146 0x135a0a4c7970b2a 0x1e243c388bf0872)) (q (w 0x1a9c1db83bf0776 0x17c41ee86c70996 0x1b240f985470ef6 0x1e343c1878f0d9e) (w 0x1c743c987810eee 0x16e40a680cd0b2a 0x22f42ca86bf0b7a 0x1e5c2ca81490942))))) (w 0x7ce15e877e83d7 0x15b410f81a90552 0x9d428983170b76 0x4e3)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(2,8412584594056007590023),(4,1026919682631073931),(6,79174099320848),(8,6126015639875800311292665824362536),(10,11677450286),(12,126455515504777),(13,936858134101762188),(16,544992185129877552),(17,63),(18,100067303014454),(22,64080743203950998997770385),(28,130873009199294453656182826),(32,14631010439),(33,1581239),(34,13355924648408021327914),(36,792728652374745227),(40,66498447197157976588845200),(41,918831641232777354),(45,108202698242195238399959087),(51,981899631557959818),(52,1753174),(54,1094498417932353582),(56,128103306305670),(57,66498631664601462463430801),(64,4828266520858411948027752340981924307522551837),(65,873799495061987466),(67,1666464917665529957),(68,702645114417717281),(69,1094496220117393614),(70,599233709218279772077454524478),(74,16241279009),(81,3383358),(85,106393515591103980252037152),(87,73148683065320937881141418),(91,36573695806528027011588130),(92,70730425570698803506823210),(101,4929100957977402469016370397888576),(102,702645112874147868),(103,64473683330876377829600467755867619362),(106,1035945575462789254),(123,9262120995),(128,522476387157368894),(129,106664104640646),(130,12953501875),(131,15234842758),(132,1441218405574565920),(133,14905419600110310195234),(134,106663970422918),(135,106664238858374),(136,106664775729286),(143,981897974974750798),(150,14362787926),(151,7626572284839534326906770780831772),(152,1094497869384351840),(153,64683287418134133270364192),(154,8412728727388374139025),(155,1089984367172526161),(156,7261850416460390495037289012781098),(157,188030649040983),(158,569521335145023207765188395208),(159,1035907085977919535),(160,6715407572583371309190),(162,436899746759032864),(163,3367551376800435435113348226649338853659590690),(164,9150593952646093586460),(167,481938491744452637),(168,101716571013289),(169,1053962166686457949),(170,927847082864812096),(171,1026926830530494635),(174,36574323072387726801436706),(175,105562780344367),(179,1116998272919207993),(184,10994736874783114616842),(185,7707615266241616572059408075653154),(186,95669055742090),(187,128654404575370),(188,128654538793098),(190,15089887047994768236578),(191,8633895967396333010991),(192,3947895999838174969903),(193,21073076269),(195,8412728728488221622417),(196,128452353101016640017219596),(202,120409543843993),(204,8634040080387332194393),(206,106114617548957),(207,106114617516185),(210,229255355424797),(217,8633760840166997958711),(223,2629694),(232,105565264421038),(236,34714700478037713882166367519380612268320157351965),(237,911160442019496553499058372642),(240,11289920813158069854226),(241,1121522765885251784),(242,12215287987),(243,73148498417721920294600872),(245,74959156718222546800459804),(247,9187577560622266253494),(248,35738154819616),(249,6936804530813720330268),(251,8634058124477420765248),(254,73450914502215694894686402),(258,3121214),(268,1117019163707097185),(269,12987052816778924843040),(280,1441187618443493401),(286,62481180028238114666491172244628381713),(287,1117005966950203439),(288,55497419007054343473973257905663180870),(289,106663970545802),(291,6420115491735554457632),(292,7248511041),(293,8154433775209471484040),(298,9187577554574280925337),(302,106664977424541),(303,75264192533143952200892568),(304,120409476759732),(306,1116994424628682904),(307,9150458864453045796998),(308,130873009199320292984750127),(310,172627352502314),(311,21072674866),(312,7627097181994513718789357705863196),(313,8265006121922442043416),(320,12282052672),(323,15089887047995372142626),(324,14362001441),(326,14021083914121373245469),(327,35738289111088),(332,238051448447005),(333,436884901674221593),(334,1360122824748253222),(335,120409409642560),(336,68009198341529728660996152),(339,1094498418939207836),(346,8264843959344669401113),(347,292768064398032928),(348,8412728726288393060509),(351,869298093518168209),(355,136355684065397),(356,1013427026764472460),(361,14497276099),(365,14794739153262386675778),(378,1630361895557619791),(379,56826586155609843855182518111602556934),(383,123709555286161),(384,4362534960),(385,1558298803491717149),(387,616563056637867657661196656834),(388,963883583378350214),(389,8486475169637500305608),(390,105563653455936),(392,202317387866183),(398,7084252339176946802713),(400,175926222979104),(401,8412728725738234290321),(402,2028466291749516060052333485178886),(406,544998782937784349),(408,9150675030637351862389),(411,4464594004330328743998),(416,1116992773347090489),(417,262473514573395310948597170186),(418,827043686533867342118183862342),(420,413),(421,14021182926792185053264),(422,12952510513),(426,931005871429888224074912858166),(427,40380067307745012927016967075641491650),(428,481935743771074620),(429,1053962173263995018),(431,68917073707736817699266700),(432,128108541386920),(435,21073649693),(437,121509995208902),(438,1612355193965133894),(443,136903694753961),(445,599233709292125307270466224332),(449,13355929156954645651498),(450,1504246261309063238),(456,15052993570294656000066),(462,1089972277175771305),(467,4362469408),(473,123159127916625),(478,12952510521),(484,282280555275775397087943393298),(485,12470512453668838203410),(486,128657558388842),(490,119861130461395),(491,133055269994707),(492,16242155731),(493,133055538446547),(497,190221686366290),(504,981897974974726225),(509,8633778871607937736737),(511,2842686),(512,465522895143708307142464802077541291606022),(513,188022394642514),(514,188022394642502),(515,188022327492678),(516,491562),(518,15436816583),(523,122408203798455938494070850),(537,7181058095),(539,491570),(544,8043483061248158343201),(545,8634085138375918829601),(547,136902151102633),(548,1121530461929537689),(552,927847086824210493),(553,50032745463837),(554,11806208975238779568175),(556,409642),(558,62266800964106156824993870),(559,292768064666468384),(560,190221686366282),(561,190221619183690),(564,4362461216),(583,14942313105852063088706),(586,9187514482735061278822),(587,123160135155868),(588,1585320401054203921),(590,7181140015),(591,522470889196339260),(593,53332488618016),(594,481935193209651229),(595,136353871380600),(596,1630361895087759407),(602,1585320401323098192),(603,128657558544490),(604,1657384041869484079),(605,1585320401054597152),(613,194620672491619),(614,194621209362531),(615,194621209395299),(617,1612398074918617126),(618,16242229475),(621,6420115491735554424864),(626,1932103070188789839),(627,15906717900),(630,8412728721890614984857),(631,58827899027503),(634,136355080052904),(635,13208332681419566997542),(636,14020579451589546967118),(637,8486322008206566809616),(638,1013429227600052344),(639,702628066148712473),(640,111228259602847364056350767),(641,58830046847055),(642,1585320401255989280),(647,8929260026116077764664),(648,297140974714950986839901093940),(651,124806650757288),(652,297137346941367964621597106216),(653,123709488234649),(654,74961665885259530552983584),(655,1089984369185931345),(656,128108541313192),(657,8634112154473641828406),(659,50583642456126),(660,114860718492224522377723947),(661,199027308986435),(664,481939041164967978),(665,15101239507),(666,8486466127797655748697),(667,86321864425496),(672,13356496664934795034666),(676,22952984643),(677,136355885252801),(678,11142315362309238030383),(679,15906472108),(686,8412728721890346549405),(690,68917073748282959448973457),(696,101708986769446),(700,16376553667),(702,3440702),(704,74960522106096257900675216),(705,164715609238867092016240096428032042254370),(706,75264044999737504878420162),(707,34088619008050),(710,4929204958542815210260297317679298),(715,977395478617530508),(716,1121530462734917785),(717,9187491977384999534737),(721,13724918087124272185396),(724,1121515068766822581),(725,1103514964042612871),(726,1117026313418735794),(729,103371644061172647422779471),(730,3984978655114472964138),(736,522476386821824591),(738,136904298914000),(742,1121523865060548665),(749,544998782736515128),(753,544969643463688217),(754,3539006),(755,14351864145614343323654),(756,1540294300586934359),(757,14315123789751604543522),(758,14942159955973048975366),(759,15089733908562725388294),(760,15089887040847405711394),(761,96218676338727),(762,436899747295903776),(763,12685000875),(764,3689646085306356981799),(765,3547451),(766,544999332492329016),(768,20106439635829598545578550536914141218),(770,15100256337),(771,75264118786715999410110511),(773,517964540790104126),(774,13651135613328006242359),(775,3318037),(777,3407934),(778,70730425570698807533633583),(779,9150566911255912357917),(780,3514649),(781,106115221545105),(782,3506238),(783,4464548965035184619582),(786,3318049),(787,3350817),(788,7084234347323124031545),(789,14647165183078376472610),(790,14794739135668052885538),(791,1089998668676251814),(792,3187043),(793,14429536280),(794,3186983),(795,1540284404713799705),(796,123159933182045),(797,3186987),(798,1121530463070650568),(799,13577668408550703628335),(800,9187505493131415617730),(801,12281151512),(802,3547439),(803,3186995),(804,7674764354758795935880),(805,103372086837123639960862807),(806,3473470),(807,4464575984982204858393),(809,3547447),(810,136904768463029),(811,62265435778904875726471230),(812,59379735412765),(813,8412728729038447247554),(814,235851150450770),(815,9187573047676252905653),(816,4362313745),(817,1711434386572542012),(818,9262121061),(820,68917073689722417646280840),(821,436897547735777312),(822,16309051574),(823,11142297321521979711530),(824,3547457),(825,106115490054193),(826,2332724718724998253256490438705158),(827,3285347),(828,126453099315302),(829,133050169081970),(830,1117025763930816617),(831,15052993570294320398402),(832,2434178864865468816020628893401122),(833,85771169087516),(834,1117021365884239977),(835,1121523865061097589),(837,4362485802),(838,1116992770998689846),(839,9150548930945954291766),(840,74962366951659658565591218),(841,3514703),(844,109962371203209),(845,1693419988130259000),(846,63140763971218915807341201539184787522),(847,1099011914909573335),(848,50583642390575),(849,58830852063294),(850,3416411),(851,522480785270915134),(852,1441187618644819997),(853,3514715),(854,23287185437),(855,128652122570858),(857,118209714241560),(858,136349979033720),(859,1116991675178483832),(860,1116992769656299574),(861,111829881547431942942285874),(862,12618392697762688458806),(863,544999333499174974),(864,15705358563),(865,1859759),(868,544998784078938174),(869,1425454),(870,1657383493724545103),(871,544998783004950588),(872,8965919311140156325948),(873,68917073739274110926790801),(874,481928594999083025),(875,3416427),(876,1117026313418997970),(877,424),(879,136355885326525),(881,7181451306),(882,16308199453),(883,9150454355355390673048),(884,172630506594333),(885,58829241303088),(886,972895731106586825),(887,1630361895557480459),(888,7158205996492928401542),(889,3449203),(890,17780452909914999316148471765338963974),(892,436899197002973213),(894,279249568330498086),(896,436899196801892384),(897,14497112150),(898,8486466157489234174016),(899,864776896872423488),(900,436899745752399904),(901,107212048482320),(902,1013428677374484683),(903,222109000089699),(905,208914457788445),(906,32342566113845914806902846),(907,7718010935),(908,75264044999738604926918859),(909,544992185666748472),(910,63778855813182),(911,436899747296043070),(912,4464575989931550826558),(913,9150620964349528440888),(915,544992735422562360),(916,1026940026280878283),(917,133605831123122),(920,436897546527571997),(921,824212062485094428),(922,136903225057464),(928,1121529913448865973),(932,436897547668668448),(939,83572145831960),(943,1711426688447422493),(956,202317321011280),(957,36574027906474746008993826),(972,12618090917005437362255),(973,235851418918986),(975,100064820248630),(977,63145794622822810432645099555444326434),(979,292768064666533920),(980,5906292806),(982,120406993322012),(983,11585609220668430663727),(984,94909310780751780942069807),(986,126454307012669),(988,123154564431968),(990,1515699),(991,1121530462734590009),(993,123314123386405014953541657),(995,4464548958986394001440),(997,1026919683100868776),(999,136348703965304),(1001,133055336652914),(1003,3022910),(1004,15502655534),(1005,123708548259985),(1006,544988886930677822),(1007,136904567431383),(1008,1013428676367556761),(1009,34088551858214),(1010,170432020283447),(1011,21072674858),(1013,12986944727088460570656),(1018,133051444306034),(1027,57179973861424),(1034,940931148202575718057089925176),(1042,100615784054812),(1058,432),(1067,4464548965584940433470),(1068,63778855567420),(1069,164715941424154244928501735724557483302946),(1070,134697355558972),(1074,235851083300934),(1102,1094495120471548102),(1103,1008901983707070513),(1104,1585320401054588960),(1105,100066095317046),(1106,292768064398024736),(1107,196819561537571),(1108,1026942225639678146),(1109,133054799429738),(1110,522480784197009458),(1111,601709589665870997896386068625),(1112,1117019166458323040),(1114,2744382),(1115,3449209),(1116,1657381842778980369),(1117,4464634531777159290905),(1119,1058469622188753101),(1120,9187568534729971564688),(1121,436899197003218976),(1122,927847086018789423),(1123,128657491853515),(1125,113648177664763678119362614),(1126,436893148481060893),(1127,4362420253),(1128,292768064666337297),(1129,75263934260707022521090102),(1130,3481959),(1131,48384350666814),(1132,463919145969901630),(1133,4362338321),(1134,134706416500947),(1135,120408737497116),(1136,1121523863249158325),(1137,53332220182560),(1138,8412670175645416308881),(1139,123708951314577),(1140,1053928081825964123),(1141,463904850171019311),(1142,7717969962),(1143,120410952892440),(1144,8486511180284925698087),(1145,208914994782253),(1146,106664641511558),(1147,123709555384477),(1148,175926222979120),(1149,9150269686871960772624),(1150,208915330334773),(1153,112434528956207939050782772),(1154,170436718387255),(1155,1657439569085734929),(1156,481938491744698416),(1157,9187491964736656015496),(1158,123709018415257),(1159,5608458770086332391440),(1160,428),(1161,103916265373852),(1162,1441187618913386528),(1163,3514721),(1164,3481935),(1166,3449143),(1167,1657383492113522705),(1169,12282052632),(1170,1540284404713701401),(1171,21072592925),(1172,3416379),(1173,119856029548634),(1175,105562378387520),(1176,103915929870492),(1177,106115221586076),(1178,15101239504),(1179,68917073748282960456048834),(1180,1548338),(1181,15906381997),(1182,113813011087441),(1183,1396217593471623206),(1184,13577290083641479004199),(1186,8412728724089973891266),(1193,1117012562409168989),(1198,75264044999739703767351453),(1199,1414264439722098748),(1200,1585320401323024416),(1201,1053941280395296874),(1202,927820697337643055),(1203,1026919682631098536),(1207,9150593984536427307062),(1208,3416445),(1212,963869287847886934),(1214,16309330098),(1215,1711431636585504828),(1216,2028466290842674116885172300431366),(1218,436899197540089888),(1220,819754099772031030),(1221,123155839500384),(1223,1657391190574424112),(1224,927840490828922958),(1225,8486484121853924925523),(1227,1035913683047817277),(1228,1089956879381569597),(1230,11678351531),(1231,1612355193964904486),(1233,113258959781966),(1235,8486430115490425069607),(1236,16711983288),(1237,3481969),(1240,123159933321309),(1241,15906513089),(1244,3947895998738730450991),(1245,9187505493130475708561),(1246,8486331036855090684078),(1251,8486484158686758821927),(1254,1089984369185931311),(1256,1053942371987087403),(1263,108202661326189092844003375),(1264,9187568546273367089332),(1267,1666398390298755122),(1268,1666398390298755127),(1269,15369437304),(1270,9187505493131415535773),(1272,13355929156955451023407),(1275,123154295685148),(1278,13208332681418425950255),(1281,1008905284121591904),(1282,3481963),(1284,1693419987257720888),(1287,1666395090623021111),(1289,172631043571767),(1290,9187505493132220842129),(1291,1396179110161997862),(1294,120410348306460),(1295,62266321312731439733334087),(1299,1585320400987529296),(1301,7600743172038122463310),(1302,5756032745219017154593),(1303,208914390679612),(1304,120409409241152),(1307,1089950282311917615),(1308,202317320814640),(1309,3449191),(1310,702645114417979425),(1311,105563585773629),(1314,8412728726839155589314),(1315,9187505493132019597506),(1316,1035926881885814886),(1317,114859759193963849717293088),(1319,123709823754385),(1320,13872496542762007986201),(1321,123709488259280),(1322,118210386018368),(1324,136903694032953),(1325,136903694622889),(1327,175929981149225),(1331,118210520572042),(1333,111228776327854761471385647),(1334,12953518129),(1337,9150620988537844391975),(1339,247607957162471252242194317318),(1341,62871522074278510919254150),(1342,15369625702),(1343,62871522186868501603516555),(1344,12953493680),(1345,106115020210320),(1346,1094495120404390089),(1347,233653402353738),(1348,436899197137535038),(1351,8412728729037172129949),(1352,15101264077),(1353,9150454358654328406168),(1354,9150454355355659108504),(1355,123709823770769),(1356,1117016417008984216),(1357,8080628779569395548294),(1358,12953518253),(1359,15101296841),(1361,106114214731921),(1365,84629271881429189285584913),(1367,11806208975238510936093),(1368,8412728726838417309849),(1370,1657384043413250121),(1371,1558304301117038671),(1372,1657384043480358991),(1373,106115490029721),(1380,9003105606939157643476),(1381,68917073730263064254103705),(1382,13087727702),(1383,12953452601),(1386,1008919575893114927),(1387,15101296729),(1388,106115020071065),(1389,3514711),(1390,106114483200145),(1391,75264044999737504878313617),(1393,136902151110809),(1396,106115221594269),(1399,1396149973036613651),(1401,7121294492848293650486),(1402,16617053857906804222948496783427518481),(1404,13577290080341602082863),(1408,16617195862012035674647215093927985158),(1409,9187532497135450030186),(1411,927841588460568623),(1412,1121520015294005401),(1413,123708816728209),(1414,17780452892580513814275791073520713762),(1416,869296444452053046),(1418,128655277023401),(1420,14020043460559512240179),(1421,16711983320),(1422,8634112112688173015079),(1423,1666466560019808338),(1424,29922832695026112912244742),(1425,32946327961798488759795746),(1429,517282369294077038956905232487695014920226),(1430,15200986377992186560592),(1431,869295894830579856),(1432,11806970155047147995184),(1434,1121523865061171353),(1435,14020647011079904788537),(1441,66498742345067553988214924),(1442,123159731847264),(1443,1121515067424317545),(1445,13873608934620693921833),(1447,208914994782300),(1448,1441187619047669792),(1449,123160000249952),(1451,133605831098550),(1453,1540279456911450119),(1457,199018786078767),(1458,1094498968963571894),(1462,136355885252797),(1463,8929282601297611768013),(1464,8412728728487684751513),(1465,8929215044004330766538),(1466,8154433764214355206280),(1467,202317119627341),(1468,202317119479885),(1469,119861331804371),(1470,175926222913568),(1471,1089990971021205705),(1472,282281160255261575416230772770),(1473,106115489980561),(1474,136905439715529),(1475,1612416766616059942),(1478,16644989123),(1479,106115489964177),(1480,119861196963930),(1481,1441187618040840209),(1485,117659959230603),(1487,1089970077414260850),(1488,172627016982570),(1489,8412728726288862822557),(1490,108211921663782136115421222),(1494,6494010602255776055430),(1498,12322906976431257542726),(1499,14942313113000029519938),(1503,213862662881379),(1504,864790096045736000),(1505,53332421574688),(1506,12886392895),(1507,105563385053248),(1509,121510666354899),(1510,1099011912761753775),(1511,9150287705671201398812),(1512,819754099772031039),(1513,121510666248348),(1514,1013422628717961364),(1515,4464639043075850993704),(1516,6826115059173484216454),(1517,9187505475537685807239),(1518,819734302320672815),(1519,119857237205085),(1520,981897978128842799),(1523,684626313499500568),(1525,1013429777423040668),(1527,9150404794861318774800),(1528,2028466291749516073564784185065478),(1530,15101198425),(1531,1117015867252736089),(1532,123709689503900),(1533,136902151110825),(1534,15100256345),(1535,14832812243),(1536,8412728724089973784721),(1538,13577348633185682464815),(1539,1896078671618916402),(1542,1630362445917470767),(1546,2434178864865468816027776591470626),(1547,15052993577442286829634),(1550,117112015798416),(1551,114861530212022954393804848),(1553,9150269683578593550423),(1554,873799495061684358),(1557,1117015863091470423),(1558,30225580708309479234822183),(1559,10268786742),(1563,7896134288640320413774),(1566,8634085150470546735193),(1567,8929233021562488823895),(1568,977395481838755980),(1570,927841585306673206),(1571,7121262966551994310710),(1572,68917073743778261719703746),(1573,8412728725739174199490),(1574,4624946526731039330177480918401192),(1575,68917073748282960992985282),(1578,14631510227),(1579,5756068774016036118561),(1582,1914089222441812010),(1583,8043465042452072341537),(1587,123709555335313),(1590,8412728726287990104209),(1591,8412728714190879137937),(1592,1657381842779119633),(1593,1121529912375124149),(1594,1094498968896454834),(1597,1396207697866973234),(1600,2028481148842970340620963707944994),(1601,927827288299634705),(1603,927827294809350172),(1606,136902151151773),(1609,8412728728487013326993),(1610,981902378726031512),(1615,206716307021912),(1616,1396172513092231215),(1617,1053955572166901807),(1619,175926222979119),(1620,128657893728352),(1621,2434178864865653283477311055216692),(1622,109420847483397865003073583),(1624,128656685768782),(1625,74960116241692341310070841),(1626,810742502202245148),(1627,13651108582384393183287),(1629,128653397639274),(1632,73450656238788712510881960),(1633,1035907085978165295),(1635,99517682008208),(1636,927820693310414895),(1638,981883686357368922),(1640,1116978477548707933),(1641,927827291655610446),(1642,136902151053457),(1643,8486186877131357364311),(1644,7600761203479598972961),(1646,9150598488137800417432),(1649,14020579451587936239676),(1654,70729281741940957694337130),(1655,57128239009920278980599942),(1659,936854836976165004),(1660,96766755168392),(1661,1035941173657387055),(1663,74961702814823761507975312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2382270 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c410f81a903e5 0x132c285869b0ada 0x2d2c3c285eb0c62 0x1b4c1c689450e5e) (w 0x1e0c3c784c517d6 0x1a9c0f687770f1a 0x10ac1ef8753115a 0x151c138812f07ba)) (q (w 0x1b2437086ff04ea 0x7ac20980a30d9e 0x5243cb85950e3a 0x130c483872e825f) (w 0x17643c1878f1926 0x7ae05186e108de 0x8cc3c484790ef5 0x10fc2ed85b916de))) (q (q (w 0x1e4c26084131562 0x1e3c0f588590bba 0x15bc3c087770f06 0x28c38886ff08de) (w 0x1e5c2ca8149025e 0x11e45b7878883d7 0x1ddc29e877b0f26 0x9d433941f38f02)) (q (w 0x88c0f985dd0ad6 0xe342ed85b9043e 0x130c2098ab1087e 0x15bc3c1878f0982) (w 0x1c4437f86e108de 0x10c3be85950146 0x4bc0a481eb0efe 0x2b5c2ed41eb8f2e)))) (q (q (q (w 0x5243cb81eb019a 0x1302097c12f08de 0x15320a4c4c31596 0x70440c41eb8352) (w 0x3a400641f38e9a 0xc2a138c09f0c66 0x1142a042a98dda 0x27c0628106857b)) (q (w 0xefe234892e862f 0x230a1e3ccd710f1 0x1bec48143df8046 0x1a2c0be85730857) (w 0x281429e8ba10a5a 0x21642f285fb0db6 0x10aa21cc02304fa 0x15a2215c02302fa))) (q (q (w 0x1a2c21c85731956 0x28144d58ba10a5a 0xf9c2f285fb0db6 0xd8c011827d10b2) (w 0x2c3221cc53d0492 0x8941b184390632 0x26ac47c86eb0ad2 0xf9c2f286710db6)) (q (w 0x924011827d10b2 0x284c21542498a7a 0x223442087cd0492 0x8c13e85e50bf6) (w 0x84218cc8990a7a 0x194c18c822103ae 0x76a18cc0230bca 0x144c57a43638fae))))) (q (q (q (q (w 0x128622787e08873 0x17b40c186c51959 0x15422c81dd14ee 0x1bf42a681270246) (w 0x200c444883d0f92 0x17ec322816d0086 0x8c3268a05108a 0x132e13a849c895b)) (q (w 0x151e0d484d78586 0x60c5904573895a 0x214c2da804500be 0x7a422c81dd0aae) (w 0x2e7c09381231126 0x73c0e686fd0a9a 0x15cc3a784d70352 0x5b443880431006))) (q (q (w 0x281442285fb0c8a 0x84a22cc0230c9a 0xb1413a821f0bf2 0x154c4e644d78586) (w 0x15ce3f48459112e 0x135e2f2865309ad 0x8b43b98b091135 0x29dc109821f0456)) (q (w 0x102421b85f902c6 0x200c2f28653107e 0x20f444480230086 0x1e54030805f050a) (w 0x9c00085fe8b6b 0x2c428985150786 0x87c43187270806 0x1f4c209889b0ee6)))) (q (q (q (w 0x323456c8ae9012a 0x17c0e78b9f18da 0x20f43e484d700c2 0x200c41f888b1112) (w 0x2b6c30c80650086 0x16d4011861d15ba 0x154c429402790e2 0x225c2b980270163)) (q (w 0x2e7a013c7e908b2 0x1744288815b03d2 0x25fc2f0859306ca 0x96c16082750322) (w 0x107420a889b15c6 0x25c4209841b187e 0x20f43098985028a 0xd9643e84750046))) (q (q (w 0x116604a802710e2 0xf222b9c8ab10a5 0xc0c380843303ba 0x8c30e86ab1112) (w 0x16d63e987948793 0x200c21784290792 0x2543b988630086 0x11dc2da43c990e2)) (q (w 0x8c2b983c90bea 0x21c4431809b012a 0x9c43e87e908b2 0x1a841bf86f88793) (w 0x2543e9879508ee 0x2541b2437f90c6 0x9c43e83c906fe 0x1e52013c7e910e2)))))) (q (q (q (q (q (w 0x9c04a80c1119a 0x225a1b2c3970046 0x10fc0db8b6f095a 0x130454f874f076a) (w 0x222c41f84c31926 0x196c3ed89cc86ff 0x222c41f837d06fe 0x6a406086e686ff)) (q (w 0x22ec2d0859f06c6 0x130c260838d0826 0x226c011883d0f92 0xdfc3b980431006) (w 0x1fa4013836510fa 0x57409182128793 0x1e5414287130bbe 0x11bc32d848d061e))) (q (q (w 0x194c41e87c90792 0x8c30989710bca 0x226c117888b107e 0xdfc3b980431006) (w 0x1fa4013836510fa 0x291c17f89cc86ff 0x222c41f848b0cb6 0xf2450a8a368793)) (q (w 0xdf441f888b06fe 0x1fa4013836510fa 0x6943ca40b18162 0x225c01180c10c26) (w 0x9e01387e90162 0x19ac23883930cfd 0x245c3f587c30bea 0x8dc15b40b18c3a)))) (q (q (q (w 0xe9c40d41a5835e 0x8de01188a4835f 0x199c0138b7d1035 0x6d404a80230146) (w 0x9e013881b0fd2 0xade17c841d0809 0x84a1b2c555004d 0x1564013437f845e)) (q (w 0x10a61cb88cc8793 0x19ea217c4250809 0x1fd43b940c38186 0x11c604a83de88b3) (w 0xa1c42c81f50f4d 0x16ac06141f582fa 0x173c61f820310c6 0x104c2558b350b8e))) (q (q (w 0x23343ca847110e2 0x305c0fa881b0a12 0x20f40a2866b0636 0x1b8451c86a30296) (w 0x8c04a88970146 0x1162061c7c91112 0x1e54061889b0862 0x254011866b119a)) (q (w 0x156c09b40c386ca 0x6ba061c0c3004e 0x155c1da4137812a 0x10c37341af9896) (w 0x222c5478998850f 0x1166061887d107e 0x225c01181a90dd5 0x23644294471871a))))) (q (q (q (q (w 0x226c21e858510c6 0x20fc44584130a1e 0x87c1e488930046 0x12b6061887d058a) (w 0x12b4260846f145d 0xb0c13a80a30e22 0x225c061887d0046 0x894340447188e2)) (q (w 0x1e9c1ee85430452 0xbbc52585df0bc2 0x1304548846f08b2 0x20fc44588890f92) (w 0x225c061887d012a 0x28c38886671036 0x2b7c3a744598046 0x1bac3bc81c10cfa))) (q (q (w 0x21f4011883f1116 0x11641c683c90186 0x28c370881b112e 0x21f222cc02308e2) (w 0x147a238c0c3098a 0x206c5c1834b0ab6 0x1c44517875f04ea 0x2a3c3ca80a30dc2)) (q (w 0x8c41f888b08de 0x225c061887d004e 0x1164061887d0986 0x8bc5fa871a88b3) (w 0x224c061887d0046 0x13b43b9889b0792 0x30c43e845905c6 0x11c2256c88b107e)))) (q (q (q (w 0x116417184ad148e 0x222c41f80c310fa 0x1a8c5c2867c895b 0x225c1e484ad071a) (w 0xd961b2802308b2 0x2ac444d864f0ee5 0x8c41f888b148e 0xf2444980c310fa)) (q (w 0xd9440180431036 0x20413744598826 0x2544448999119e 0x10c2f285fb1036) (w 0x1e5401183651006 0x30c261887c8103 0x11642498080895b 0x30c43e84ad08de))) (q (q (w 0xebc46d874e8103 0x30c43e809508b2 0xd9440180431036 0x10c09b40818102) (w 0x11c209bc3651006 0x121c3af44598102 0x23dc28687950cfe 0xe3460086a307ba)) (q (w 0x1d3c44b81f508b2 0x4dc0e081bd0aaa 0x206c04080a30e22 0x224c1b288030086) (w 0x254061887d0792 0x222c41f8023004e 0x9e3e4883d1112 0x1d8a040c4250f51))))))) (q (q (q (q (q (q (w 0xb143ae40958aa6 0x6a42ad8015036a 0x14f438d8569043e 0x104c05186e10a16) (w 0x1dbc3b887630046 0x1d8c2ab843d0eea 0x2f9c0364095812a 0xd5c0458555149e)) (q (w 0x1db43b08a450876 0x1afa036c09506fa 0x9c061c5950046 0x1dbc209806d0eea) (w 0x257a036c551087a 0x164c2ca802707a6 0x17ec21e877510b2 0x1b43b880230bca))) (q (q (w 0x6a45408092826f 0xc8c5ea872d0daa 0xa1413e87530eba 0x10d4522813704ea) (w 0x8c0368771012a 0x1b3a09bc76d0ec2 0x1743ec4365850a 0x19643a983230e5a)) (q (w 0x4dc3b3833b0a7a 0x1b43b887610eda 0x216209bc023012a 0x22c52743c98b2a) (w 0xe642c9872d0d3e 0x291420986a30d7e 0x1dc41be876d0ec2 0x142c03686c1012a)))) (q (q (q (w 0x4dc3b7843d0eea 0x104c061406d8046 0x1b4013843d0eea 0x1304036c1370ede) (w 0xfd41f5858a812b 0x4de03684c48187 0x1d8a1f5c8b51769 0x2a1432d445980ba)) (q (w 0x12b6372802688e3 0x1d9c3a9827b0e2e 0x1d743ad80c5017e 0xc8228fc6330142) (w 0xbd22b9c27d166e 0x11c404545ab8992 0x1db42dac4c108e3 0x23022eac06d0ec2))) (q (q (w 0xa1438b45d986e2 0x2542ec83230ea6 0x1d843b685d5004e 0x131428f80430eb6) (w 0xc1c260409580da 0x1d843b68095026e 0xeb40d7409580da 0x1d843b683a9074a)) (q (w 0x196c1968766826f 0xb9447b87530982 0x1d6c03687610eda 0x2543ba851f0086) (w 0xca463d862e835f 0x2a441da4307863e 0x194c0d78c01060e 0x1db401381df0bca))))) (q (q (q (q (w 0x1d6c011806d0ec2 0x16d409b851f0086 0x1b43b0876d026e 0x30c1b38752826f) (w 0x11c41d48945151e 0x1db42f285fb0982 0x6be011806d0ec2 0x2a3c3b3832d0ea5)) (q (w 0x1d843b683a9126e 0x2543ba80430eb6 0x1b426081af004e 0xedc4f343078a3e) (w 0x1bcc01381df0552 0x10c3ad81af0afa 0x4dc01180950eea 0x1314183851f00da))) (q (q (w 0x2fc081406d80da 0x12cc5f88384812b 0xbe446c84070836 0x3c30e8adb0d26) (w 0x1d5405f87570046 0x1da415282730ed6 0x6be04f8536826f 0xa9413981370eca)) (q (w 0xa940d78272826f 0x11cc1c784b48553 0x17c2ac8758860f 0xbec1fe8307064a) (w 0xbee3b5875505e6 0xcf41c284b108c1 0x12cc5ad8400860f 0xc7e1c28393071e)))) (q (q (q (w 0xcec192c5510ee1 0x1aac17d8307063e 0x1874358869315b6 0x1dac3aa80230146) (w 0x1d9409b876f0ed2 0x27429b41378552 0x6bc20187648553 0x18742938adb095e)) (q (w 0xa9413981370046 0x6d42a641378ed2 0x155c3b887590ede 0x179432285530ab6) (w 0x8c3ad81370ec6 0x4de15282730552 0x1d9c15280c104e5 0x6a44034273826e))) (q (q (w 0x1c403c8077071a 0x1dc2154c0230a12 0x6c1c680af07d6 0x8c31782f1060a) (w 0x2adc19240af8ec6 0x48410a86510d56 0x8c2ab8763015e 0x9c0ef876908ee)) (q (w 0x1d62057c0430eb6 0x10c3ad855511d6 0x1dc43568ab685f7 0x1d6c0ef847705f6) (w 0x10cc3b843058086 0x1d8c2ad875905f6 0x8c057876f060a 0x9c15481df007a)))))) (q (q (q (q (q (w 0x27c01d80430eb6 0x1d5c3b386e50ed2 0x9cc3ae8753013e 0x10c2c040af91de) (w 0x1d9c21288728553 0xbee20284070782 0x9a182c0431929 0x163401343078b22)) (q (w 0x131c2bb8306863f 0x196c0204325876e 0x33bc1614041814a 0x1164396433d839a) (w 0xe3e46a805a86cf 0x10c3f98c4717b9 0xbac176849a8727 0x2c621d2c135152e))) (q (q (w 0x28c21b85270e22 0x15b4157872687fb 0x28c3708513072a 0x8e45918c1e872b) (w 0x19fc0be82b10466 0x9ce139875c8473 0x2d0a200c1cb15c5 0xb02203c1930322)) (q (w 0x22044c0445996da 0x9941aa44618f82 0x11f41ac42658086 0x77c0d087e288e7) (w 0x269a29bc2a311da 0x10ca2bbc4fb00ba 0x5b437e812314ee 0x1d1c39d874d0b03)))) (q (q (q (w 0x6a402e805f00c2 0xe4c15181cd02f6 0xa8c2c0458d8232 0x164428884b103e) (w 0x6a42c6873f00aa 0x4641c981cd02f6 0x15dc2b882c080ab 0x15415181910aa2)) (q (w 0x10c0e681190726 0x15c66468cd880ab 0x10f42d487030b35 0x2e1c2e743f987f2) (w 0xf4e1e980268b03 0x9a2c6c5a7004d 0x162c01345898b12 0x163e2c780268b17))) (q (q (w 0x9a268c4d1004d 0xf4401343cf879e 0xf5e2b783d687a3 0x9a1edc56f07b5) (w 0x15bc46e45918b4a 0x13562b784d48b4b 0x9a2d3c6d9004d 0x227401345a98e56)) (q (w 0xdee2b7837a8b6b 0x2e122e7c56f16e5 0x15bc5bf45d58ade 0x17fe56480268bdb) (w 0x9a317c56f16dd 0x15bc1ec464f96ca 0x19465e6802687b3 0x9a2d6c5ad004d))))) (q (q (q (q (w 0x1a7c01340cb8196 0xb1e2b782c68cd7 0x9a198c56f0661 0x2d5c0134673971a) (w 0x19f636880268cf7 0x143a340cc75004d 0x15bc4f0450f8ade 0x79e2b781e68d2b)) (q (w 0x9a1abc357004d 0x15bc1ce42a7854e 0x192e2b7864a873b 0x9a348c691004d) (w 0x19b4013408b8116 0x1a7e66080268cdb 0x9a2bcc579004d 0x22bc01346a798e6))) (q (q (w 0x1b463a080268d5b 0x9a098c131004d 0x197c01346d392fa 0x2362b7808c8cbf) (w 0x21a0fec1fd004d 0x7bc01340878ade 0x30e061802683df 0x1762013c471004d)) (q (w 0x159464944718ade 0x15be23488108acb 0x18722ecc61710fd 0x1396011847d09ca) (w 0x1e9a1ffc3ff08c5 0x14a43f34617844e 0x1dfa294c47d050a 0x1aac4948529017e)))) (q (q (q (w 0x28c30e86130e22 0x28c440c880f178a 0x71400446d98006 0x1b6452a41c98392) (w 0x26c28f46d98aa2 0x1b961cb88068a3f 0x1df2376c1df0b0d 0x2fc37dc7f7051a)) (q (w 0x132462e4701818a 0x12943bf47038c9a 0x1e5a252c8191016 0x1872181c87f0606) (w 0x1c961e0865d8cba 0x4da32ec4130cb9 0x27c4c5413781d6 0x1cee0ef84328e57))) (q (q (w 0x1d0605f809f0f3d 0x1d3e2c585930bf9 0xdae1b585570819 0x1cda398c0df0e61) (w 0x1dea3a9c0db149e 0x17742dc8485046a 0xa1434683650bb6 0x1df420987ef0f3a)) (q (w 0x1c4437f88050046 0x10f421f806d0692 0x8c2098730890b 0x12163be84850ff2) (w 0x1aca3abc48306c9 0x3143cf4485890a 0x1d663ad80970d67 0xfa42e7476581be)))))))) (q (q (q (q (q (q (q (w 0xbcc3f943e988da 0x5bc007855b0cea 0x1ebc3f3879f002a 0x20043ce87fb0e02) (w 0xd74317877d050a 0x1c443f887fd148e 0x17942fd86ab0146 0x2b6c2f487f70806)) (q (w 0x8c20988d70c3a 0x1d622e7c485025a 0x1fdc2e787f90e62 0x2b6c3be84130bd2) (w 0x8c242812d0c3a 0x18bc1e488008b9f 0x17a6331847d0fee 0x201401187570ef9))) (q (q (w 0x17a4558462f8b9e 0x28c38887f10ffa 0x1fe43be8485050a 0x173c01188050c5e) (w 0x8d40c185f08bd3 0x121c33f85e90eb6 0x1fec14286630bba 0x1c443be87ef0f3a)) (q (w 0x176c0a685e50bf6 0x20142dc88d7062a 0x173c34680a30dfe 0x187456d84030776) (w 0x121409684130046 0xc5606087f6829b 0x228c04f87250259 0x53401180c10fee)))) (q (q (q (w 0x2bcc16143bb8826 0x121607587ed19aa 0x163a2e7c0550fa1 0xe4c3e845e9898e) (w 0x142c01280148727 0x8c37586a3036e 0x142c3ff85511002 0x113c40280a3165a)) (q (w 0x1cdc209875b071a 0x61c54887530986 0xba401187f10ffa 0xa3425640258efa) (w 0x1aac05187110c5f 0x8c2f285fb0c3a 0x19d604b86b30fee 0x943fc80df0eb6))) (q (q (w 0x19d43be40258efa 0x1ff450a86e68ceb 0x1d6c06f87f90fe2 0xd8a346c77d0cea) (w 0x1a340d48c4703d2 0x28541ee838d100a 0x37c3fc81870986 0x1fbc3ce86750eb6)) (q (w 0x1df401187f10ffa 0x1d6c5b887f88ceb 0x19d439b80db01c6 0x943be87f10ffa) (w 0x1fe43b28496804b 0x242a24bc77d004a 0x2f233acae300ea 0x1a360e680751622))))) (q (q (q (q (w 0xf8c2d0808503c1 0x9d42ef86cf086e 0x19d4402868d0586 0x28c30e87110d56) (w 0x13b455882ef07ee 0x1fdc3ed846f0046 0x191c3fe87f10aca 0x19405380f50c42)) (q (w 0x1fa042c2a50956 0xd8a05dc2c50176 0x9d42ef859f0722 0x6a462381e91576) (w 0x28c40287110176 0xdc41bc8a91089e 0xe9431387f3010a 0x1fec053856501ea))) (q (q (w 0x1fc43fe87ef0f3a 0x9423782a50046 0x21603284970956 0x1f44290855102fd) (w 0x73c62381cb0da2 0x22c54c82e308de 0x122c1d28a910776 0xd7c24b8085004a)) (q (w 0x1fc43fe82e906f2 0x18f205dc497004a 0x12406340f58aa2 0x2fec1d889890cb6) (w 0x943f887fd0c82 0x2a0405d8085092e 0x1c4428981728093 0x1a3c0518b2d0bfa)))) (q (q (q (w 0x24d41c686cf004e 0x1ff43f7879d0936 0x9423780230fe2 0x9d410f80bb092e) (w 0x98c0a188050586 0xb140428a810092 0x12241d8802c82e7 0xe940b9402d8cb6)) (q (w 0x2a040248263005a 0x943f887fd058a 0xb605d8085092e 0xf7449a838d06c5) (w 0x8c3f7879d0936 0x6a405d8497004a 0x20140168c4703d2 0xec40298c408093))) (q (q (w 0x12432d80c505fe 0x125c01287f10ffa 0x102024c02d0176 0x12432083f90762) (w 0x21405d802d188e 0x125c01287f10ffa 0xcac04b802e805b 0x113c12d84c516ea)) (q (w 0x15443ff40418942 0x70c3e8802102fe 0x9423780230352 0xed42a9817e8093) (w 0x2c440248bd90fa2 0xdc43f0802f16ea 0x1fc43fe838d1152 0x25c020880508de)))))) (q (q (q (q (q (w 0x30bc0628bd3007a 0xb439b80db0eb6 0xbe3be8025092e 0x1ffc024c5511001) (w 0x104c3f988d909ca 0x1fdc01784c506d6 0x26c0968c2f018a 0x1cdc06d875b0046)) (q (w 0x1df40128497005a 0xb60df82b0804b 0xa2c10f80230352 0xbe3be80250fda) (w 0x3743ad8cf9185d 0x943f680e10e6e 0x1d6c059802f0efa 0x1df401287ed01ba))) (q (q (w 0x1ffc0108804805f 0x20040da855101ea 0xf40a083590fa2 0x24d41c68075185e) (w 0xa2c01183ef07ea 0x1fdc649846f0fb6 0x1fc42b281350fe6 0xac3fe80e50ff2)) (q (w 0x1d6c07087370052 0x1df401287ed01ba 0xac05a8bea8057 0x1fc407287f90aca) (w 0x1d6c3fe80e10e6e 0x1df401287ed01ba 0x22a41258c008057 0x324c017802b0cd2)))) (q (q (q (w 0x3843fc875b0e6e 0x943f680e501ba 0x963f887fd0efa 0x162a015cc2f017e) (w 0x5c451402f83aa 0x12e43ec4053804a 0x1b8428a87ff02ba 0x28c393871b0bfa)) (q (w 0x1e743f68167072a 0x104c01580230fde 0x20141d687f3071a 0x943fe87f11376) (w 0x200425487d080eb 0x1fdc1aa85510ab2 0xb0c06082c50526 0x1bfc03a83ad0fe6))) (q (q (w 0x8c3268a050146 0x1ff43f883231376 0x14e029807d004a 0xfcc03981910529) (w 0x14c62381870986 0x14e01287f10ffa 0x59c47c82ad1655 0x1fbc3ce87fb0fda)) (q (w 0x1ce402802b0046 0x311c03f80d71525 0x28c333871100e6 0x22a4187844b065e) (w 0x1ff4029846f151e 0xac01280230fe2 0x2a3c187860080a7 0x1ff43f7879d08de))))) (q (q (q (q (w 0x104c01280230fe2 0x232a039c8050286 0x1bfc370834b0092 0xe3420980498e22) (w 0x23f421c40758986 0x200429e87791472 0x11ec23c88cb0aa2 0x1b8437f871100ea)) (q (w 0x104c3f7879d0ff6 0x3043fb80e70fda 0xe344028143004a 0x28c015875b0986) (w 0x2bcc10f8bfb00e6 0x8c16182c504ea 0x1d6c39b80e70fda 0x1baa039c0250056))) (q (q (w 0x1be03780758046 0xe84370815d0ad1 0x1afc010850b0146 0x1bc40085510ffe) (w 0x20145498af30286 0x104c01187ef0f3a 0x1fb403981a9004a 0x1d6c029873701ce)) (q (w 0x71c1c940218056 0x161454784071312 0x8422589ed088a 0x1cdc07387ed00e6) (w 0x943f887fd00a6 0xae2010c02b0eb6 0x6742e740538baa 0xd84260825f12ba)))) (q (q (q (w 0xac3f88551098a 0x8452d89890ffa 0x1b54469406f804a 0x6a4011806f1002) (w 0x26240c981910592 0x94636873714b6 0x1be01087fd0fe2 0x39c3f680d31525)) (q (w 0x1bc63684c10e6e 0x1d6c01287f10ffa 0x122037c0210056 0x87c045868f0146) (w 0xb0c13a82c50d9e 0xec439b80e70fda 0x2a3c246838d0752 0x1ff426084c508de))) (q (q (w 0x1d6c01280230fe2 0x1bc01088050056 0xb0c5fd8af28093 0x31b439b80e70fda) (w 0x1d6c01287f10ffa 0x8403780490056 0x12c40d68a388043 0x57440085e10f46)) (q (w 0x1c4450285510a26 0x176c39385fd0dc2 0x15643e880a30c9a 0x1fbc3ce871b0ffe) (w 0x20143a08bf70046 0x50c162821f04ea 0x311c2428a9315e6 0x3ac3f680e90e6e))))))) (q (q (q (q (q (q (w 0xac3ad80210ff2 0xeec6364021804a 0x39c07587370ff2 0x1d6c01287f10ffa) (w 0x1a3c2ed40498056 0x1314547848d0bda 0x8c3f887fd0982 0x94c402821f0056)) (q (w 0x1fb401282910582 0x1be1dd80210092 0x1bc3fc84310bb5 0xb0410f8253100a) (w 0x8c02487ed0522 0x84015875b004a 0x1fcc2ab87fe8093 0x8c23a871f0e36))) (q (q (w 0x3234402874117ee 0x940108ae9043e 0xac3ad80eb0fda 0x9406087f70ff2) (w 0x18ac0b2880080df 0x145432280110aa2 0x1c9c2f286350ffe 0x1a3c31086230e36)) (q (w 0x72c3a080f30fa2 0x8c3ce87fb00ca 0x12ac0f4802b0192 0x323440282a50352) (w 0x940108ae9043e 0x1fc4328401180de 0x2ba410181f90092 0x162a039c021004a)))) (q (q (q (w 0x1cc6268c4b1796 0x2f5400880510922 0x2ba40fc82030402 0x943f887fd0522) (w 0x1240108119022a 0x59c147401180de 0x1fb407387371376 0x1fc43fe81a90022)) (q (w 0xac3ad80250046 0x11ec595401180de 0x23e415685130472 0x199c37087110b3e) (w 0x59c39380a30bfa 0xc8c4dd868f100a 0x1fec3f680e70e6e 0x1fc43fe87ef0f3a))) (q (q (w 0xac3ad80250046 0x1fdc037802103d2 0x30401080111502 0x2cb40b34011804a) (w 0x20143ff88cb0a16 0x8601180a30dfe 0x1fda012c4a90fb1 0x15444008025063e)) (q (w 0x1ff436d8a050042 0x1fcc1dd80230fe2 0xe341938c01075a 0xc8c4dd8c6f0d1e) (w 0x863fe87f118da 0x1ffc012c02311b1 0xac2a987f28057 0xae096868f0aa2))))) (q (q (q (q (w 0xd6c47385030fe5 0x1fdc01588011736 0x84261846f091a 0x31bc19189bb1616) (w 0x2d42010c7fd0fe2 0xae00887ed02ce 0x182432381e1086d 0x17f405685a1011e)) (q (w 0x12605186110022 0x76c11e855f183d 0x87c11a82c50352 0x3243f7879d0092) (w 0x28c38886ff0dc2 0x183c04780ac8093 0xa0c160810b043e 0xf0c024827504fe))) (q (q (w 0x1c9455584030772 0x324008879d0ff6 0x187456d80a30c22 0x1d6c402802b0093) (w 0x28c333868f025a 0xc5401087370046 0x14662484c08057 0x2a3c24983a91895)) (q (w 0x1ff4015805180a2 0x15543e8402b8fe2 0x2b6c35e406f80ba 0x228c04f861d025a) (w 0x104c02e87d10046 0xac3f980210e6e 0x12405b87ec8057 0x228c04f812d0d1e)))) (q (q (q (w 0x8c3f7879d0ff6 0x11bc40280210e6e 0x2a3c24687f7061e 0x1d6c3fe87f10982) (w 0x1ce04b88a28093 0x1cc01540498092 0x2c04202402b8092 0x187456d80570806)) (q (w 0x3c011879d0ff6 0xd74469812d1146 0x104c21e8a47088a 0x1fdc01580210e6e) (w 0x1263fe87f10182 0x11bc2a885c11001 0x124446980c10fee 0x2a3c19485c70b26))) (q (q (w 0x1ff43f889ed0982 0x200202bc02b0092 0x1ffa037c71500de 0x22c096806f00ae) (w 0x130424888d312ba 0xe3406087f70092 0x1ff43f8802b13da 0x8601180210e6e)) (q (w 0x27b401083bb00a5 0x863f887fd0056 0xae4f685851745 0x1932024c48d0115) (w 0x3743b0405391aa 0x21e202bc8090f06 0x14c279406f8a9a 0x1ce181887280a7)))))) (q (q (q (q (q (w 0x12d203ec41303dd 0xa405e407f8736 0x2fc52a4005800a 0x6c19784108053) (w 0x3ac15a401b80f2 0x21418e8810810b 0x3743c7408584e6 0x36c3b340b58eda)) (q (w 0x2d4a05dc7430f12 0x2f6416240bd813e 0x36c3c540d38396 0x164c01740d78ed2) (w 0x2e601180b8805f 0x6a432a85090dc9 0x3ce1298a810582 0x443f987490ff1))) (q (q (w 0x4d6379857c81eb 0x1d120b2cc371091 0x254c43f4173921e 0x6fe432861c8327) (w 0x24ca0e7c5590d95 0x28fa0f0c2c1040e 0x175c45641ef84fa 0x77c1e087170c16)) (q (w 0x8061028a2e83f3 0x1c0a101c72510d5 0x8c10142058a7a 0x45c08e811b12f2) (w 0x138c2ff8b1b0826 0x17fa101c2ed09d2 0x8d617684e909c6 0x9f411ec0230791)))) (q (q (q (w 0x45c08d82351782 0x80e101888f023a 0x79c333821f08a9 0x15542a880a3002a) (w 0x46c08e81171782 0x9f410188870046 0x47408d82351782 0x32ca0f3c0a1022e)) (q (w 0x45c08e821f1352 0x9f438b42038236 0x45c5e082350497 0x79c3fe811b023a) (w 0x4740f2858e846b 0x502129c4e909c6 0x6d400a809f012a 0x20cc13e802d0352))) (q (q (w 0x45c5e082030046 0x8d40f3811b023a 0x2f041018aae812b 0x19c408d811d022e) (w 0x1e3c01181e70bca 0x26c05a4141812a 0x2f0411a80950282 0x25608e81170236)) (q (w 0x2d636981d5086d 0x1b4c0ea827d086d 0x47408d81171782 0x12343af878e8283) (w 0x221c0a0837b08de 0xbb4175855b0aaa 0x8c30989711782 0x25408e811b022e))))) (q (q (q (q (w 0x1b4c0ea85868283 0x156444141e78ffa 0x22dc5e082030d36 0x19ac19880230afa) (w 0x46c08e84e309d2 0x1f7c4478117012a 0x5060a080a10282 0x540da8203051d)) (q (w 0x45c5e080230282 0x2a6a0a0c11b023a 0xbb417582e7013a 0x2560a080951066) (w 0x50608e81e50da5 0x796011849d0029 0x305a101c7170ff9 0x136429e81f5156a))) (q (q (w 0x21dc011882f0f76 0x45c5e081bd012a 0x221a11ac11b023a 0x2df400a82350aaa) (w 0x21dc5e0870908d2 0x47408d8117012a 0x11d41fe42358046 0x9f401180c110d6)) (q (w 0x1b8411a80e50f1e 0x21dc52483490cce 0x46c08b8bc1012a 0x8d62a88095823a) (w 0x221c0f285590129 0x45c5e0827d046a 0x9f405a811b023a 0x46c08e81171782)))) (q (q (q (w 0x2d60ef8938812b 0x520f2c9051351 0x29f42648b630ab6 0x2f4436d8a050282) (w 0x47404a80430236 0x23cc6404235822e 0xb1c19b88fd0a26 0x20bc3dd84d9111e)) (q (w 0x2f44484814b0e22 0x1b8411a884d1572 0x25402181410692 0x47408d81170a7a) (w 0x1ff42f2865303ca 0x45c08e811b17a2 0x52e04a80430282 0x47408d8bd10b0d))) (q (q (w 0x1ff40a081df022e 0x2544d4821f0086 0x52c2a9888683cb 0x136442d85da846b) (w 0x2f443fe882f0f76 0x223c08b811d0236 0x10c0a081e5058e 0x97e11a884d012a)) (q (w 0x88c2db8b231571 0x1f743fe882f0f76 0x45c08e811b17a2 0xd2437086ff1696) (w 0x2540218141058e 0x10b411a884d072e 0x8d60f2888f04be 0x8d434d85511105))))))))) (q (q (q (q (q (q (q (q (w 0x223c16383490dfe 0x5040a5888703ca 0x27aa0a5c0950086 0x104c15041e5927e) (w 0x29b41c6821f098a 0x14f4285898f0d46 0x154c44380a30dc2 0x2540a588770046)) (q (w 0x45c08d85571492 0x292409481e5023a 0x194c2ad80150aae 0x46c08b811d0bca) (w 0x25402180230ffa 0x1ff429b814083cb 0x8c00a80950086 0x102c38b82528283))) (q (q (w 0x186c13a83b5098a 0x47404d82631526 0x1ff4175811705ce 0x1f7c04a81410086) (w 0x8d60f2814b10ee 0x79a12fc5590281 0x10c011861b043e 0x94a0f3c0950282)) (q (w 0x79c1da84c317fe 0x21dc02182eb05ce 0x8d404a81e50296 0x131420988d883cf) (w 0x8c17582e7076a 0x794426814b10ee 0x97c524823512f2 0x45e08e81170236)))) (q (q (q (w 0x9d40f380430405 0x2540a081171706 0x45e472838a812b 0x45a08dc21f1149) (w 0x8c0df4117812a 0x29cc20e88f0823b 0x194c201896f042a 0x18742f281d515b6)) (q (w 0x18f400a86c10b52 0x8c2ad85570aa6 0x301a0a0c2e5025a 0x19e4264857d03be) (w 0x1c341ad414b8d5e 0x14cc4a241e58716 0x80e04a82d703cf 0x1314261865b16f5))) (q (q (w 0x25416b80a5121a 0x94e1018a52846b 0xe2c25f846503c9 0x8d4001801f0cba) (w 0xedc0118253025a 0x99a0f2c5530406 0x25402183510e32 0x2dec2ab840d0716)) (q (w 0x28404e82d7098a 0x20440e41e583ca 0x28403440818eba 0xb5c0f381e48407) (w 0x2142b741e5812a 0xfb431e80bf0432 0x31462a83d505ca 0x26402181e50aae))))) (q (q (q (q (w 0x156c00a80a1013a 0xfb431e41e78046 0x31541ea82e5046b 0x8c08d8c2484a7) (w 0xa043dc80eb0237 0x156c00a81e71246 0x2740f282d70046 0x97e1db811c83cf)) (q (w 0x2e42140c46b06b5 0xd1c1ea428b9512 0x154c140428f85d2 0xa060f38b9b051e) (w 0xedc011828b1689 0xfc235833303ca 0x44434f42818502 0xd4c1ed810f021a))) (q (q (w 0x26c04b82d7069e 0x231a145c0950502 0xa2c140809b051e 0x2334341428188d6) (w 0x8c06081e516a6 0xa041c5838d018a 0x30f448f81728517 0x28c56d86e10806)) (q (w 0x8c1e888e50c3a 0x2541c683b705ae 0x1694172863c852b 0x104c5fb829507ae) (w 0x4b430e8adb0806 0x54145809f012e 0x156c2a9838b0aae 0x79c0f283b70046)))) (q (q (q (w 0x6fc096428b8502 0xa2c14ac2f1081e 0xa2e0f383b70046 0x103c09682f104bd) (w 0x164c080425f83ce 0x1ee42a985890d5e 0xb5c49588f5020e 0x406011828b03ca)) (q (w 0x51601186390289 0x2044536893f0ff1 0x23c465484b90ad6 0x28c48e86e1028a) (w 0x51601180150afa 0x155c2a9838b071a 0xa2c140825f0ab6 0x502150c1e503ce))) (q (q (w 0x27c0a0c3d507da 0x7941db82a10202 0x4061458c5503ce 0x5145a288c31721) (w 0xf6c2ad81e50046 0x4042a981e70aae 0xa0412f893d0516 0x9c40868a7a8203)) (q (w 0xa3c04d809f168a 0xfc1ad82e306de 0x154c08081e505ae 0x35417283d4828b) (w 0x5141c5840f003e 0xa541c540d58aae 0x11ac0f383b70046 0x239451640d581aa)))))) (q (q (q (q (q (w 0x23d43dc814b0b52 0x7941db82d70046 0x3142ab86c10022 0x40406a85530182) (w 0x23920a2c09503ce 0x25416b83ab046a 0x28f406b8172846b 0x100c2098bf7046a)) (q (w 0x25c04f83b7025a 0x30430e8adb028a 0x155c0f381e50046 0x135a06bc10101aa) (w 0x21d443d887903d6 0x5162f286451056 0x1cc21884ff0a1d 0xedc16b8117079e))) (q (q (w 0x37c011861d0d56 0x51451e8235015e 0x79404d80850046 0x154c2ab81e70022) (w 0xe1c011855b002a 0x315408080d50712 0xf6c0a0401581ae 0x8d42d64073876e)) (q (w 0x2d1413881110296 0x27c00a80bf14ce 0x35406b8c5500e6 0x442ab85530d82) (w 0xedc0f281e70202 0xc8a00ac02305ae 0x15dc37e4073812a 0x35e04a82ee81ab)))) (q (q (q (w 0x2512080c0950e51 0x2545224117812a 0x51604a8a468283 0x22a2004c0950011) (w 0x2542c2414b812a 0x79e04a87ca83cb 0x24da0f5c0951801 0x2545ed4235812a)) (q (w 0xa0604a8c9284bf 0x31ba145c09513d9 0x2544b3428f812a 0xa8604a8356852b) (w 0x2a3a152c0950cb5 0x25434f42ad812a 0xae604a8c6c856b 0x4f20c3c095030d))) (q (q (w 0x254356413d812a 0x55e04a8156858f 0x1572164c0951375 0x2540a442e3812a) (w 0xb9604a8a148293 0x1902173c0950ac9 0x25401342e9812a 0x72604a81c8804f)) (q (w 0xaa028c09500a1 0x254002402b812a 0x25604a8c4e800b 0x9d43f2885d0ca1) (w 0x20b416282c30f7a 0x15f448e80430ff2 0x2122175c87b0046 0x1d14011855b0daa))))) (q (q (q (q (w 0x21ec17581a90396 0x6a413a8c1e85d7 0xbb610f82c50582 0x32a405186e10e22) (w 0xbbe01182eb10fe 0x15a4501850911c1 0xb040d481c70386 0x28c37082ef058a)) (q (w 0xbac10f8ca90046 0x117c1f38c148147 0xbae42c82010f4e 0xb34365816d0a61) (w 0x283a177c02305a2 0x4d609a82cf05a2 0xc0e16782cb037d 0xc5616882cb13f9))) (q (q (w 0x209a18eca870c99 0xc7e16782cd07fe 0x20d418a88d50db5 0x82c18f864f09a2) (w 0xbbc41c87d50546 0xbbe3ea82a3026a 0x208c3ea82a30605 0xbbe2ad82a385de)) (q (w 0x14aa09ac0230269 0x13c41c2855f0aaa 0x193451d8919140a 0xb4416682cb0afa) (w 0x8c177881f0546 0xc7441c42a3906a 0xb3c166846285df 0x209c32785488607)))) (q (q (q (w 0x24443558adb0606 0x82c151813509a2 0x8c16882cd05de 0x4d405087ee826b) (w 0x4d40df8822826b 0x4d601182cf0596 0x12920dfc09d0619 0xa8e1be852502da)) (q (w 0x19220e2c1c5034d 0x27c35a42cb865e 0xb3e21885f4859b 0x17c214ac18d0529) (w 0x1e9c0d281ab03da 0x89c14d80b10b0e 0x502058c13501d6 0x22fc0a041a5949e))) (q (q (w 0x1aa20d5c3d303fa 0x17c2f341ed81ba 0x1622168c13500c2 0x1f02177c1d50b26) (w 0xc0e07c80ff09ee 0x14a186c3c710bd 0x107447140538046 0xc7620f84ba862b)) (q (w 0x185a18fc0230b0d 0x8c2fa43238046 0xcae011860a864f 0x45a0f6c22703d9) (w 0xcbe26284c10922 0x16440f581170769 0x16642628a910e6a 0x68a198c44f04b6))))))) (q (q (q (q (q (q (w 0x8c15841a38046 0x84601182108563 0xaca109c0230425 0x8c10742b38046) (w 0x8560118214841f 0x178a19bc0230bb5 0x8c2fe43478046 0xd46011871e869f)) (q (w 0x184a1a9c0230af9 0x4d420b43558046 0xd6609a85ee86af 0x123a16dc13505b5) (w 0x4d433f435d826a 0xd8609a85e686bf 0x1a72000c1350001 0x4d42884363826a))) (q (q (w 0xdee09a8b2286e3 0x1a8a0aec13502b9 0x4d45db437d8046 0xe1e01186ce870b) (w 0x305a1c4c0230cf9 0x8c36a4391826a 0xe86011845e8727 0x30b21d4c13514ed)) (q (w 0x8c37e43ab826a 0xf26011849e8783 0x1c6a1e8c0230a1d 0x4d40ec43d38046) (w 0xf56011871c83b3 0x76a1ebc0230e41 0x8c39341db826a 0xf76011865687b7)))) (q (q (q (w 0x149a1f1c0230e91 0x8c0a343ed8046 0xfbe0118856828f 0x1b2205bc135016d) (w 0x8c42c43f38046 0xfde011853087eb 0x1c521fcc0231199 0x8c09943fd8046)) (q (w 0xffe011851c8267 0x91a046c0230119 0x8c46842478046 0x102e01187a6880f) (w 0x2bba206c0231175 0x8c067440f8046 0x4d401184d6819f 0x10e609a85f8882f))) (q (q (w 0x1c2222fc02309b5 0x4d412444658046 0x11ae011861e8493 0x205223cc023100d) (w 0x8c09744858046 0x6060118180825f 0x10a2244c0230b05 0x8c48444298046)) (q (w 0x7d601181f4891f 0x4d609a80230471 0x115211cc02307d5 0x8c1ca43eb8046) (w 0x35601180d4872b 0x812079c02301e5 0x8c1b242058046 0x1156011873086cb))))) (q (q (q (q (w 0x1c92248c0230dd9 0x8c10044938046 0x125e011874e8403 0x3d2016c0230059) (w 0x8c0fc40f58046 0xdfe011837e83f3 0xb3a175c02305d5 0x8c05842cf8046)) (q (w 0x211432982128047 0x127e04584c08163 0xbe1a7802f063d 0x4da250c043188d) (w 0x10c08241378956 0x129602181be820b 0x99a065c0430195 0x10c54a42678086))) (q (q (w 0x134610586d88973 0x1fb2066c0cd0f2d 0x7045f744d78e2e 0x211433883a10566) (w 0x206408488988567 0xa1420444d99002 0x130411a84c489b7 0xf043708940846b)) (q (w 0x2fc0f744e38692 0x13a619f86ee89cb 0x13b614181830bc1 0x1dba27bc16d1031) (w 0x1d8a27fc74b01d2 0x17aa287c855045e 0x15440bc451186c2 0x584102451d8ab2)))) (q (q (q (w 0x1554357851d0cf2 0xc1c0ea868a840b 0x19b418380cb05ae 0x15540bb8113040a) (w 0x40c16b810702c2 0x754345892e8197 0x41c33683070086 0x2645d6417785ae)) (q (w 0x8164d1805d0e7a 0x5dc10288ed0f3d 0x154c089818f0316 0x32c365817902ea) (w 0x1a0a065c10302c2 0xd7a081c0c109b6 0x109c193411382fa 0x2f3c4d883dc82c3))) (q (q (w 0xd444d141758956 0x24aa0bbc0bf013e 0x5e605f809f08ea 0x5e40bb84310599) (w 0x1eb20bac0df02ea 0x37c0ba80c1013e 0x1e443298ca082eb 0x156c3658557108a)) (q (w 0x4406f8797045e 0xba0bbc1750086 0x54218822f0922 0x5dc0218011059a) (w 0x77c10a417582ea 0x62e30d86ca82ef 0x14f433c84e30dc5 0x244b1855702da)))))) (q (q (q (q (q (w 0x72c36581cd0352 0x63c2c6858a831f 0xef418f418f8aa6 0x244a102c1df0e2e) (w 0xb0c5d6819701a2 0x3354102818f058a 0x34604f8015020a 0x63e51e80bf04e1)) (q (w 0x5d4021801101a2 0xedc102830681a3 0x5e4021801107da 0x79c28b80c11256) (w 0x27c6468add017e 0x32d20cbc17519aa 0x335404f80f3067a 0x37c0688cd902ea))) (q (q (w 0x5da068c18f032e 0x5d632980f38252 0x6bc25580af1479 0x1b43b440af81a2) (w 0x63e057872a81a3 0xa1423e87170711 0x10c00888670f16 0x63c05e8105015e)) (q (w 0x5d4422418f815e 0x1abc2a8867902eb 0x44083864f0e76 0x104c20684fc832f) (w 0x1242c784c10b26 0xb5c16a88e7040a 0x1cc5858107020a 0x10c0088197018e)))) (q (q (q (w 0x27c0c780af01a2 0x1304102808a832f 0x2fe453f83af0282 0x2fc06288e70076) (w 0x440cb800b007e 0x68a0cbc18f0086 0x4a40b681b70c8a 0x154c3c88793108a)) (q (w 0x6de3978c830aae 0x105c15d8cc71265 0x66c260843d0552 0xdac26241e78e8e) (w 0x79c04580c3022e 0x31410281b701b6 0x3440218011017e 0x4140058197015e))) (q (q (w 0xf4c3a541b7831e 0x10f42ab875111f6 0x31a0f3c4c50826 0x9c608b8435046a) (w 0x8bc1e941e783ce 0x10f42ab87970f22 0x36c13884c50826 0x344021801103ce)) (q (w 0x6dc0cb818f015e 0x79c0cb8c8683cf 0x11c41b2875084e3 0x1304262846f004e) (w 0xa1c66389308577 0xaec21e82cd8552 0x63c0cd827101b6 0x79c05780d1032e))))) (q (q (q (q (w 0x1cf406d878283cf 0x65c05780d103ce 0x1a4422c858e83cf 0x10f427e822f066e) (w 0xb8416f82d30826 0x10c00882d905ae 0x63c08280af01a2 0x2cbc04f810c84e3)) (q (w 0x5ac1d442bb8336 0x17ec137840902c6 0x434007833d908a 0x327c15d82630286) (w 0x66c15482750086 0xcf215dc3490dfe 0x1adc007c00f0286 0xa4c15d87cf111a))) (q (q (w 0x10f415482750522 0x129a0a1c19b0826 0x11c41548275070e 0x1304262846f0092) (w 0x79c13880510286 0x63c0218011036e 0x1d420a1c1970336 0x34a0cbc79701b6)) (q (w 0x2c00380cb0086 0xb140d4839281a7 0x3429c826312c6 0x32c4d18111021a) (w 0xdcc1b4809f020e 0x10ec21e814105c6 0x67405f80510086 0xab424685ec836f)))) (q (q (q (w 0x6dc26084c50092 0xd9409741b780a2 0x6dc0138471032e 0x3440a186cb04e2) (w 0x130423784c5015e 0x50c365855b031e 0x2ec196812e83cf 0x65c26180950116)) (q (w 0x10c00881b7087a 0x79c2ad80af01a2 0x63c0a186cb04e2 0x167c1bd856a812b) (w 0x1b8428a851301fa 0xd241ed831f081a 0x8bc063800903d2 0x260218011032e))) (q (q (w 0x1d400485550799 0xa1c0d481c70386 0x6dc21e8413013e 0x50c36580af01a2) (w 0x9c40f38095071a 0x6345ec4009831e 0x2e0c0e580731226 0x9c4004809f0c36)) (q (w 0x10c0c781430d96 0xbfc2ac813c8013 0xa1c21e82e518ce 0x130204ac0730396) (w 0x41406140af834a 0x13142608027022e 0x2b3c3f24027887e 0x30e1c2810a8177)))))))) (q (q (q (q (q (q (w 0x41c1f683b7060d 0x41c47a85ac81fb 0x50e2fb8156822f 0x1dfa004c09b0011) (w 0x36e044873901b6 0x89c158826b041d 0x4406a88c50342 0x211432983490cce)) (q (w 0x1a0c06e863282af 0x2406280c11462 0xa8c40c418f813e 0x6960f78716832f) (w 0x70e004809b0109 0x4dc52a41c78e56 0x63c004809b1722 0x4de0e180bf038e))) (q (q (w 0x1e403d81590061 0x9f427786ae8063 0x41c065853903be 0x36c036407b925e) (w 0x147a0acc09b0012 0x24497800d01ce 0x4dc0ac80bf013e 0xcdc02484c282b3)) (q (w 0x129c0b380dd0d06 0x27c00480a114aa 0x131421e841300da 0xdbc01840498136) (w 0xb5404f843b0282 0x26c02488e7098a 0x37415c8cb48093 0x24bc088810f021a)))) (q (q (q (w 0x1b4169809f0012 0x1b2c273807a821b 0x164c2ac85510af2 0xf4c0088679081a) (w 0x50427e86290142 0xebc033810d0826 0x26c0368049075a 0x4dc0c7809f0012)) (q (w 0x4f4260404982b2 0xebc0a083b10ab2 0x6d40c040678016 0x7dc06e879300f7) (w 0x89c0da802c821b 0xf3c2a8830a821f 0x63c086810f09ae 0x1b40f583b10022))) (q (q (w 0x2405080bf03de 0x1b2c00583af0282 0x4dc0ac804900ce 0x12c01840098136) (w 0x146c262843b0282 0x22025c00b013e 0x564024804b075a 0x69c3654009826e)) (q (w 0x29ac60288108093 0x284336404b8a16 0x130c26083af0282 0x1b624285ba80cf) (w 0x304495810501f9 0x8140bc809f017e 0x2fc04f80a10f3e 0x44408b40fd8182))))) (q (q (q (q (w 0x4a411380b0821b 0x155c36586790c66 0x43e04f879f0ab6 0x30431980231255) (w 0x43c4d180f70cca 0x2843cf80fd0052 0x8e365809f017e 0xa6c32985f30425)) (q (w 0x26c0d78845044e 0x32c07e80290046 0x27c39580bf0f3e 0x6c01840238142) (w 0x4540e88bac8037 0x12c40c285e08053 0xd742b385690216 0x3de2cf8b7702ba))) (q (q (w 0xe7c1f785d30acd 0x8b411185b901ee 0xf6c4b886e10dfe 0x3de20e83550692) (w 0x1e4c087c0971975 0x12ac40c844301ca 0xa4c551896281cb 0x258a088c0e50522)) (q (w 0x44415f804d15b2 0x1465d404d81ca 0x52c2cb4005953a 0x258c04880d9000a) (w 0x44415f883b153a 0x258a002c04d01ca 0xafc002825115ba 0x12d2002c0e50222)))) (q (q (q (w 0x5c03c838d02a6 0x244448b80bf0d5e 0x12ac0048c3d0182 0xe2c4284017800a) (w 0x54c25a8351071a 0xbc448b84ab187a 0xa244888adb124a 0x13c060835b0012)) (q (w 0x143b88017008e 0x12d40608152800b 0x1d3448889170746 0x1a1c2ef4017800a) (w 0xb04676827502b6 0x1074257889915c6 0x1dc414480170826 0x241aa897101d2))) (q (q (w 0x5e07280050e9a 0x145425a85a10185 0xf6c0bd83a30a26 0x22644b1841d0b7a) (w 0x87c12d825704a2 0x1dc448b86ff002e 0x1d3407489110692 0xa2444287c5000a)) (q (w 0xd0a002c00901ca 0xf8425a807f073e 0xfb435083c9122e 0x21442ad86cb1222) (w 0x21bc23b888506a2 0x1dc41428033096e 0x1abc002879301be 0x1e4c06f8771012e)))))) (q (q (q (w 0x81c12a4017800a 0xb0423c89630a12 0x2b8c66a81a9039a 0x12cc20e889904b6) (w 0x1d343b880170826 0x143c980e301be 0x16004828901ca 0xc9c04b83cd02a5)) (q (w 0x81c4b14017800a 0x64416085cb06ee 0x226412d8ae30582 0x104c04d8861083a) (w 0xf8c4284017802e 0x13620086ca808f 0x13e062809f0d5d 0x24600b84ab187a))) (q (q (w 0x244002855b008d 0x2460028bc2808f 0x2144061c39707bd 0x156c023886f000a) (w 0x87c1788580808f 0x30f400a82130822 0x2ba44b140d98826 0x1e4c66a8add1606)) (q (w 0x36424c874d08aa 0xd4c35886531476 0x142558349108a 0x224409480170ee2) (w 0x200402386cb0aae 0x478086 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1769933346462318598),(2,128649974784033),(4,1761313),(6,79174099320848),(7,6235607537843131834415),(8,12214255649),(10,1728719),(11,1053948425945301089),(12,126455515504777),(13,64987511373629571260842118),(16,123707273224246),(17,15034146973),(18,56630755123279),(19,8302003213754764042354),(20,58035117846566791021691014),(21,1121520016166502557),(22,35738154893360),(23,7748177509190992330807),(24,7674746338161263214726),(28,130873009199294453656182826),(32,9187491980132503199888),(33,1581239),(34,13355924648408021327914),(35,9187532504832567754849),(36,96768433111086),(37,911191576360861617584031457327),(38,1121502420356177966),(39,128657559052394),(40,1013428127551471773),(41,57181517660198),(42,927847637990088751),(43,878307490923741217),(45,108202698242195238399959087),(51,1013430876867010674),(52,1753174),(54,940948080690393990570818633784),(55,747785305227620810178873917487),(56,128103306305670),(57,1013428126678753425),(58,7181303856),(61,58828234612783),(62,9187577551273463791705),(63,1585320401323098189),(64,9150449835257115492416),(65,873799495061987466),(66,1008911880117485601),(67,1666451723256750181),(68,702645114417717281),(69,995415378846400626),(70,70730204155719028157636672),(72,1053900593431273560),(74,68010010327079028511670417),(81,1053965471060451424),(85,106393515591103980252037152),(87,1013430876867412113),(88,3758546982),(90,12684517431),(91,4464562476382815789090),(92,8634085152673193787434),(93,1396221999169036343),(94,123160000913504),(97,53332421500960),(101,11476746374),(102,1116978479695863836),(103,7870322672226120318008302663680034),(104,118207701319704),(105,107215337152657),(106,69520835506133846121111594),(107,116561924391106),(109,7084252369418885275673),(121,1396179113316114479),(122,1008919578443186230),(123,299612925268157718622342758433),(126,118210453282913),(128,119311240405195),(129,120405785362474),(130,1581235),(131,15234842758),(132,1441218405574565920),(133,14905419600110310195234),(134,1116999369477898354),(135,128653397794922),(137,247613398103517356307134160930),(141,58639654381210912887791648),(142,5839142982),(143,981897974974750798),(150,14362787926),(151,136349911769116),(152,1008926173768335456),(153,7895909108658951815200),(154,4237642536536500268882079431016264585233989666),(156,7261850416460390495037289012781098),(157,188030649040983),(159,1035907085977919535),(161,106114953101483),(162,1121520016837673154),(163,411078048925822023393198867443441444667426),(164,1013430876330541209),(166,977381185167450166),(167,481938491744452637),(168,101716571013289),(170,927847082864812096),(171,4665464298171224379070894672453657),(174,4464639046922329718818),(175,105562780344367),(176,544988887400488992),(178,8265105228602035347534),(179,1116998272919207993),(184,10994736874783114616842),(185,8264825971336050040848),(186,63228831260719),(187,170432020275238),(188,981902926803640413),(190,15089887047994768236578),(191,8633895967396333010991),(192,481920897947926575),(193,21073076269),(195,1013430876666085521),(196,128452353101016640017219596),(197,106115221299246),(201,1117015867520909405),(202,120409543843993),(203,70729244699791686139117615),(204,8634040080387332194393),(206,106114617548957),(207,106114617516185),(209,1360113478899417126),(210,105563586191415),(213,71032693928104962286960754),(217,8633760840166997958711),(219,557138004599431401567939657872),(223,105565398474816),(226,788225053955506321),(228,810745251450986635),(231,1892398),(236,4237634335697963120381636660080629051138785309),(237,111225639894958074438746146),(240,134703127920796),(241,1121522765885251784),(242,9187491977934554128578),(245,1013426478418247825),(246,1441187618577686553),(247,12886179901),(248,35738154819616),(249,1053947875585507377),(250,1012667294590757331856315924512),(251,8634058124477420765248),(252,63228026216503),(254,71032509456158976296632434),(256,7181402172),(257,1499222),(258,12952952887),(263,1396146674501828646),(264,170428060852274),(265,170428060852262),(266,170427993702438),(268,1117019163707097185),(269,12987052816778924843040),(280,1441187618443493401),(282,1013430327178813634),(283,35737886384160),(284,481935193277063238),(286,66528171876412),(287,1117005966950203439),(288,55497419007054343473973257905663180870),(289,106663970545802),(291,783705504362233888),(292,297137951883807536263962427426),(293,7718051895),(297,1121522765683933395),(302,106664977424541),(303,1121502422503882887),(304,120409476759732),(306,931005871429888224074912694326),(307,1116999372497830022),(308,130873009199320292984750127),(310,172627352502314),(311,21072674866),(313,1008911879848075288),(320,1013430875457790097),(323,1116998822272401560),(324,14362001441),(325,1121520016233611421),(326,14021083914121373245469),(327,1013416579323601041),(330,103915929821352),(332,238051448447005),(334,1360122824748253222),(335,120409409642560),(336,4766935777286371820168416515866738),(337,58034195207588390975832111),(338,1013431426891710658),(339,1013428127148507250),(340,9150454358653791305872),(342,1013431425616593053),(345,9150404794861318799392),(346,8043744285425212391538),(347,12618117938603604238415),(348,1013428676434567313),(350,109416420679150790068887594),(355,70730462473201303583596658),(356,1121520015293784209),(357,65591900478473131273625738),(358,9150454350956001951888),(359,544988887400054809),(360,1751943688910815250),(365,1805998431794724936),(370,1121520017038917777),(371,1013430325701976209),(372,1121520016233693378),(373,297140067762403910382004748320),(374,14021182926793124708409),(375,124252666609715),(378,1630361895557619791),(379,56826586155609843855182518111602556934),(381,103372308143979643743690822),(383,123709555286161),(384,4362534960),(385,1612415116274950179),(386,981902379464229016),(387,124258908258418),(388,963883583378350214),(389,8486475169637500305608),(390,8486511197880870289497),(392,202317387866183),(394,544988887064903712),(395,15235506391),(396,1117021358501929015),(398,12986944724889504055321),(399,3758546994),(400,175926222979104),(401,292766964819165209),(402,97863179329587),(403,53332488683552),(405,63228093358167),(407,1013428677307285661),(408,9187491965289096224882),(411,66528171720760),(416,1116992773347090489),(418,827043686533867342118183862342),(419,66524144877593),(420,413),(421,14021182926792185053264),(422,12952510513),(423,66528238829624),(424,53332488683599),(425,420),(426,416),(427,14942407690241203429452),(428,1841990940500246534),(429,1053962173263995018),(430,1824012830304206920),(431,1837523629186318408),(432,1751918947952836614),(433,7707612789455434058513330266013768),(434,66528171753501),(435,927825095786094616),(438,1612355193965133894),(440,36272091640008665385730100),(443,136903694753961),(445,4021768550023289962530),(446,7181500496),(447,1396182408629633049),(449,13355929156954645651498),(450,1824012831176761416),(455,128452205720740277076287535),(456,1837523630058872904),(457,58829174079505),(458,4464508426040528871457),(462,828762948495548531),(464,35738154827808),(466,1013429776818602129),(467,4362469408),(468,30225174861921610354475014),(469,3689596540762116677671),(473,123159127916625),(477,119309226369078),(479,864767003750424608),(480,26391433527334),(483,8486511163792654278743),(485,12470512453668838203410),(488,1035894442466934840),(489,66527366414392),(490,7785504860),(491,544992186270941263),(492,14832787571),(493,66527433523256),(495,53332421509152),(497,53332220174368),(500,8117553800061971415155),(501,1441187618913452079),(504,981897974974726225),(505,66528171884636),(506,7785504828),(507,58830449360938),(508,53331682918429),(509,8633778871607937736737),(510,3948067152569081397327),(511,9150593980134220038176),(513,188022394642514),(514,188022394642502),(515,35738154696721),(516,491562),(517,35738154893344),(518,544999332492271641),(519,170427993604115),(523,869291491817087023),(532,53331615809565),(533,297140067799297398528887103522),(535,1540297598853234713),(537,7181058095),(539,491570),(540,450392951777255463),(544,8043483061248158343201),(547,136902151102633),(548,1121530461929537689),(552,927847086824210493),(553,50032745463837),(558,62266800964106156824993870),(559,783705504362201120),(560,4665206776114060220146751226658822),(561,190221619183690),(562,53332488495136),(564,4362461216),(565,544988887333396560),(568,9187473959137796292723),(569,481935193209798685),(572,6979977264),(580,20106885893416393068388679796971061282),(583,58830382293040),(585,63228026224727),(586,9187514482735061278822),(587,7748434218219788238904),(590,7181140015),(591,8302016736649750888562),(592,869293696008462390),(593,53332488618016),(594,12282208320),(595,136353871380600),(596,1630361895087759407),(598,7651155997),(602,1585320401323098192),(604,1116998822540837016),(605,1585320401054597152),(613,12684451887),(614,194621209362531),(615,194621209395299),(616,1040449724307996727),(617,1612398074918617126),(618,15436898419),(620,96723216208178772049739808),(625,3984960645111929495594),(626,12886040637),(628,1630361895557521419),(630,208928282214445),(631,58827899027503),(634,136355080052904),(635,1053947870216314923),(636,14020579451589546967118),(637,8486322008206566809616),(639,8486186900221437157409),(640,111228259602847364056350767),(641,58830046847055),(642,1585320401255989280),(647,9150512885651294593079),(648,247603725516224686323537100806),(651,124806650757288),(652,297137346941367964621597106216),(656,128108541313192),(657,8634112154473641828406),(660,14021083914120836374557),(666,8486466127797655748697),(667,7717969967),(672,13356496664934795034666),(675,106110053130287),(677,136355885252801),(679,15906472108),(695,1008911876090093600),(696,616556406365087977856096124961),(697,114859759901112006355722272),(708,134155586650226),(709,134154512908402),(712,136905641074802),(717,9187491977384999534737),(721,13724918087124272185396),(723,1117016966630621298),(724,124259109585010),(725,13355960682153648021583),(726,1117016964482875506),(729,103371644061172647422779471),(730,986407080079966322),(738,136904298914000),(742,1121523865060548665),(746,136903225057395),(748,9150593986731289845789),(756,1098993769745629283),(757,14315123789751604543522),(765,3547451),(770,15100256337),(771,75264118786715999410110511),(774,13651135613328006242359),(778,70730425570698807533633583),(780,3514649),(781,106115221545105),(786,3318049),(790,14794739135668052885538),(791,1711558094985322525),(792,3187043),(795,1540284404713799705),(797,3186987),(798,1121530463070650568),(799,13577668408550703628335),(801,12281151512),(802,3547439),(805,103371644007129452095668311),(807,1017933926738870386),(808,1098984973653106802),(809,3547447),(812,59379735412765),(815,9187496482082192269426),(816,4362313745),(817,1711434386572542012),(822,13087719538),(823,11142297321521979711530),(824,3547457),(825,16644595826),(827,3285347),(828,126453099315302),(829,124258908291186),(832,1017933376915914866),(834,1117021365884239977),(841,3514703),(842,9187514477789004071027),(844,109962371203209),(845,1693419988130259000),(850,3416411),(851,1121515067424546930),(852,1441187618644819997),(853,3514715),(855,128652122570858),(858,136349979033720),(860,1116992769656299574),(861,111829881547431942942285874),(864,15705358563),(865,1859759),(869,1425454),(870,1657383493724545103),(872,1121523863517569138),(875,3416427),(877,424),(879,136355885326525),(881,7181451306),(884,172630506594333),(888,7158205996492928401542),(889,3449203),(890,17780452909914999316148471765338963974),(892,436899197002973213),(893,940939013525822837421339729974),(898,8486466157489234174016),(899,864776896872423488),(901,107212048482320),(903,222109000089699),(905,208914457788445),(913,9150620964349528440888),(917,123159732002912),(921,824212062485094428),(922,136903225057464),(925,63229099696175),(972,12618090917005437362255),(973,235851418918986),(975,100064820248630),(977,63145794622822810432645099555444326434),(984,94909310780751780942069807),(986,126454307012669),(988,123154564431968),(990,1515699),(991,1121530462734590009),(995,4464548958986394001440),(999,136348703965304),(1042,100615784054812),(1058,432),(1103,1008901983707070513),(1104,1585320401054588960),(1107,196819561537571),(1112,1117019166458323040),(1116,1657381842778980369),(1122,927847086018789423),(1130,3481959),(1133,4362338321),(1135,120408737497116),(1137,53332220182560),(1139,123708951314577),(1140,1053928081825964123),(1144,8486511180284925698087),(1148,175926222979120),(1154,170436718387255),(1160,428),(1161,103916265373852),(1162,1441187618913386528),(1163,3514721),(1164,3481935),(1170,1540284404713701401),(1171,21072592925),(1172,3416379),(1173,119856029548634),(1175,105562378387520),(1177,106115221586076),(1181,15906381997),(1200,1585320401323024416),(1201,1053941280395296874),(1202,927820697337643055),(1208,3416445),(1223,1657391190574424112),(1224,927840490828922958),(1225,8486484121853924925523),(1227,1035913683047817277),(1230,11678351531),(1231,1612355193964904486),(1233,113258959781966),(1240,123159933321309),(1241,15906513089),(1244,3947895998738730450991),(1246,8486331036855090684078),(1251,8486484158686758821927),(1256,1053942371987087403),(1263,108202661326189092844003375),(1268,1666398390298755127),(1272,13355929156955451023407),(1275,123154295685148),(1278,13208332681418425950255),(1284,1693419987257720888),(1291,1396179110161997862),(1294,120410348306460),(1295,62266321312731439733334087),(1299,1585320400987529296),(1301,7600743172038122463310),(1302,5756032745219017154593),(1303,208914390679612),(1304,120409409241152),(1308,202317320814640),(1309,3449191),(1310,702645114417979425),(1316,1035926881885814886),(1320,13872496542762007986201),(1322,118210386018368),(1324,136903694032953),(1327,175929981149225),(1337,9150620988537844391975),(1344,12953493680),(1345,106115020210320),(1352,15101264077),(1356,1117016417008984216),(1359,15101296841),(1361,106114214731921),(1370,1657384043413250121),(1372,1657384043480358991),(1382,13087727702),(1386,1008919575893114927),(1388,106115020071065),(1389,3514711),(1390,106114483200145),(1393,136902151110809),(1404,13577290080341602082863),(1411,927841588460568623),(1412,1121520015294005401),(1418,128655277023401),(1422,8634112112688173015079),(1423,1666466560019808338),(1424,29922832695026112912244742),(1430,15200986377992186560592),(1432,11806970155047147995184),(1441,66498742345067553988214924),(1443,1121515067424317545),(1447,208914994782300),(1449,123160000249952),(1453,1540279456911450119),(1457,199018786078767),(1467,202317119627341),(1468,202317119479885),(1472,282281160255261575416230772770),(1473,106115489980561),(1479,106115489964177),(1481,1441187618040840209),(1485,117659959230603),(1488,172627016982570),(1490,108211921663782136115421222),(1494,6494010602255776055430),(1498,12322906976431257542726),(1503,213862662881379),(1505,53332421574688),(1507,105563385053248),(1514,1013422628717961364),(1515,4464639043075850993704),(1516,6826115059173484216454),(1518,819734302320672815),(1519,119857237205085),(1520,981897978128842799),(1530,15101198425),(1531,1117015867252736089),(1532,123709689503900),(1534,15100256345),(1535,14832812243),(1542,1630362445917470767),(1550,117112015798416),(1553,9150269683578593550423),(1554,873799495061684358),(1557,1117015863091470423),(1563,7896134288640320413774),(1566,8634085150470546735193),(1570,927841585306673206),(1579,5756068774016036118561),(1583,8043465042452072341537),(1606,136902151151773),(1615,206716307021912),(1617,1053955572166901807),(1619,175926222979119),(1620,128657893728352),(1624,128656685768782),(1627,13651108582384393183287),(1633,1035907085978165295),(1636,927820693310414895),(1638,981883686357368922),(1640,1116978477548707933),(1641,927827291655610446),(1642,136902151053457),(1644,7600761203479598972961),(1646,9150598488137800417432),(1649,14020579451587936239676),(1659,936854836976165004),(1660,96766755168392),(1661,1035941173657387055),(1663,74961702814823761507975312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2382270 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142558c3d07c5 0x3660238851002e 0x11dc4b0404f809e 0x13c43783490d62) (w 0x11e002804710a2 0x36402380230f25 0x10c404840478956 0x5c3b880471132)) (q (w 0x13c060886e809f 0xb3c44c404f8f26 0x1400b8771008e 0x1b2a00bc04f0906) (w 0x9f4191404780ba 0x8540ea8324809f 0x51a048c12913be 0x9440b40d984f2))) (q (q (w 0x155436540e59016 0x4461f1884e81d3 0x3c208ac39f11c5 0x9f417540f18c4a) (w 0x1edc43a887b022f 0x3de28580f6826f 0x225444c839707f9 0x200209ec85510e6)) (q (w 0x5063f9877d029e 0x1fec3ce81171001 0x10ac12441478fda 0x258410d88548297) (w 0x54e13e849c829f 0x56626783590d8d 0x1fca0adcc9f1119 0x42640588550212)))) (q (q (q (w 0xacc20582810681 0x840c2c77d04f6 0x137426f8ab8831f 0x69e07c829c8323) (w 0xc620d7c2830f45 0x150c29641c38452 0x1a142b6416982d2 0x104c23781fc838f)) (q (w 0x1c3a0e8c8a112c2 0x137c2ee41e786ae 0x1e6443941e989c2 0x10841ca41fd912a) (w 0x1b2103c0090512 0x2642036c2330b42 0x86e4b18ccd0472 0xfd419085090b99))) (q (q (w 0xe72111c27d06fa 0x2964278422d849a 0x18f41db8b1e8467 0x1b8c3e242398616) (w 0xa92128c0fb01fe 0x1e1212ac4c105fe 0xfc212bc8510a52 0x1b2a135c4bb0a0a)) (q (w 0x113415242718146 0xa462c8844884f3 0x21520d9c1b31131 0x1654439429b9456) (w 0x24a412b42b18af6 0x130a12bc9710d4a 0x79611a82a503ca 0x954172844b0549))))) (q (q (q (q (w 0x130c54f83b48567 0x16002887a8577 0x21ea017c3b7005d 0x67c5244017802e) (w 0x5620cfcad9033a 0x4a426940ff81fe 0x456216811482b3 0x3de00480f70511)) (q (w 0x282213fc27f06e1 0x213c42a850f0536 0x122c16582a4857f 0x95e12b88468597) (w 0x180a0ffc1ff04c5 0x1b2a000c0630002 0x227c03740638ab6 0x1b2c39d801680df))) (q (q (w 0xc1a167c5530ab6 0x563608105002a 0xb3e16785530aae 0x77c02189c70429) (w 0xb8e0fc806885a7 0x1be365806f002d 0xf02175c21f0425 0x100a178c16d0a8e)) (q (w 0x1ac0c442ff88b6 0x6263d1828300d7 0xe2c034838d0639 0x25c00f809f0eb6) (w 0x31402187f90f3e 0x245c36b852f0666 0x1b2c4e8891106aa 0x154c00b853d0ab6)))) (q (q (q (w 0x138a00fc2cf0086 0x14f43718201069a 0x156c36589d108ea 0x1fe43ff8553002e) (w 0x7c2ab80430fee 0x644120401f859e 0x10541cb896105f2 0x25c33c42418836)) (q (w 0xc8e07986788617 0xc964228653013e 0x10a4196c0c10f21 0xd0620e83e2867b) (w 0x4660a181191339 0xb4a0a1c3250d95 0x1f3a169c8450ca6 0x10741354325883a))) (q (q (w 0xac21a1c14f0326 0x3342158c1df196e 0x5bc288434d8182 0xf142a081690b3a) (w 0x494095857b0afe 0x1eac0ef81770992 0x2114329884f1096 0xd5436b83530de6)) (q (w 0x1cec365412b80d2 0x744120806882df 0xe140b0835c86af 0x13cc26786c516ee) (w 0x142c2aa86cb0252 0x213c4258855022a 0x1b842928205003e 0x4561a98a3b0692)))))) (q (q (q (q (q (w 0x586488891703a1 0x5e64b081791361 0x8141a0806902c2 0xd6608a8911122e) (w 0x149437c83570bb1 0xe5c1a486e10d26 0xd5e488891712c2 0xd5c3cb80c10325)) (q (w 0xd641ff889512c2 0x245c102801f022a 0x16c07441159222 0x21e405e819380d2) (w 0x8c09843579092 0x212445883570326 0xd4c51d811510f2 0x41a08ac205003e))) (q (q (w 0x268a0c9c64f013e 0x3046694357812e 0xd5c61b832706b3 0x64e02180c50326) (w 0x1e14353837708b9 0xf7c25684130766 0x245c0c9884704d6 0x1b4413041939222)) (q (w 0xcf412d805b0a12 0x1a4c12083e284c3 0xd243708911122e 0x9ac186811084d7) (w 0x115c0b0806904c2 0x1b2c1a98a3b0a4a 0x81408a81930aaa 0x245c0bc4111803e)))) (q (q (q (w 0x24408e41619222 0x28ec422865305f2 0x30c436409186a6 0x4440b080690122) (w 0x1554365801f0326 0x4c2061c205022a 0x244034872b017a 0x1b2c06188791092)) (q (w 0x1544102801f0aaa 0x30e18b864e817b 0x30466987130f09 0x45600f81119962) (w 0x53c1cb83150699 0x1c4408a80c300d2 0x10c4888349122e 0x45610280bd003e))) (q (q (w 0x4461a487110221 0x1a9a061c0430185 0xe5c49988e30826 0xe5c099413184b6) (w 0x30c08880c10262 0x2f4102801f022a 0xd5407e82568187 0x258407e89b0822b)) (q (w 0x1a408a8911122e 0x4c648889170686 0x106c20a839b04fd 0xf7c67184f900d2) (w 0x211c08f81151786 0x258208ac3490e22 0x4ce488891717be 0x2b8c0a7c1a9091d))))) (q (q (q (q (w 0x5841cb80aa82c3 0x45409980fd00d2 0x16bc00b8911122e 0x7c06180ab8262) (w 0x1e2a061c0bd040a 0x3f606088450532 0x28c365816d0172 0x2f400b801f0186)) (q (w 0x2f609482f08147 0x12543c840c38d96 0x10a446f41158dd2 0x4c602187f30ff2) (w 0x311409883df0fed 0x7c05180430ff2 0x28e35c80f4803f 0x1b842b581a90175))) (q (q (w 0xe5c42283490ca6 0x154c18380bb9042 0xb6429c81050a76 0x32c41682d505ae) (w 0x3d600f80070016 0xd8a098c55b02dd 0xe7c09c8201035e 0xf7c23a85050672)) (q (w 0x14f429781031052 0x1b843888a3b0dae 0xd4c1aa89170c8a 0x1c48888450692) (w 0x20c43d282d50016 0x4c42ad86cb02da 0x14f405d4131905a 0x3d400b882d0262)))) (q (q (q (w 0x11b405540bb803e 0x20844b0846f0176 0x5c48889170262 0x20b416a82d701ea) (w 0x120c38940ab803e 0x193c03440bb8a7a 0x14a43a140f5863a 0x18407f41318e5e)) (q (w 0x277c02f840f00c3 0xafc2aa86cb0252 0xd4c32986ff1476 0x1a429288450692) (w 0x1cec58e81768267 0x5be422865302c3 0x104c260846f0655 0x64e1cc83fc82f3))) (q (q (w 0x1dc2102c2f11945 0x92130c899085e 0x104260426b8826 0x12341534041889e) (w 0xc8a0d5c1ab0542 0x29cc1a3876f012e 0x1b2c0ef81770252 0x194c02180c50aaa)) (q (w 0x10bc396427f908a 0xa6617c850b1172 0x332407f816b01a9 0x267c02d805305fa) (w 0x103c1a98a3b0a16 0x8fc42286530252 0x95413582be80a7 0x1554365805305ce))))))) (q (q (q (q (q (q (w 0x1bfc03485250086 0x154c13f81ab0692 0x167c1c081da81ff 0xd1c217840d03ae) (w 0xa1c3b785350352 0x15543658cc305ce 0x3fc3e08895109e 0x24441a48adb0dc2)) (q (w 0x9fc0d580690182 0x16220edc0ab0aa6 0xb64170854b020a 0x2520edc27f03b6) (w 0xe345fa426b8136 0x142c117856d07b6 0x21ca150c3490dc2 0x26cc29c42a7851a))) (q (q (w 0xfc1ec803b0036 0xe04d8003015e 0x26c00180b50551 0x13542aa81430232) (w 0x22544c989e88007 0x155407986ca8037 0xc034801b016b 0xd4c37988450ca6)) (q (w 0x145c00781068007 0x56c29c8293017e 0x26cc1b484b904ea 0x9c15482bb0826) (w 0x130c54186cb0232 0x22c2aa80670982 0x3e00183490dfe 0x229c42584ed0911)))) (q (q (q (w 0x17ec4cf850b05f2 0x28ec1a48711108a 0x12b43cb406786a6 0xa3c237806710e6) (w 0x10c02981290502 0x1a436580030a4a 0x12b43c84053801e 0x330c436828f00cf)) (q (w 0x1b2c0018053109e 0x2ac0ed80538aaa 0xb4430441078aa6 0xbcc2308453011e) (w 0x16841d580ad024e 0xdfc21783c30772 0x100c2068347045e 0x225443685350ede))) (q (q (w 0xafc18181331102 0x1a42aa86cb020e 0x1bfc51d8003001e 0xd4c30c8adb0ca6) (w 0x154c48888450692 0x153a007c1db0156 0xb7c06585391276 0xb64003800b05aa)) (q (w 0x522007c00f011f 0xa843b840ad84f2 0x41e09482f11132 0x41c44887b50939) (w 0x1b2c05682870352 0x2b62ad80c1046a 0x9c08cc1050d01 0xe9416640278d82))))) (q (q (q (q (w 0x1a140d684888267 0xbc408387c51132 0x1ac03a41438252 0x9d429e816d0f46) (w 0x2254448813f0e96 0x239c0a182a90f82 0x104c54c815b06b6 0x4cc1978051017e)) (q (w 0x156c365816f004e 0x1bfc37086db015a 0xd5436b83490e22 0x1461cc837c804f) (w 0x1abc3e7806b8a16 0x31404b800d1346 0x4ce0948204815b 0x31404b85b10e45))) (q (q (w 0x17741cc82ed06fa 0x22443da874b0a7a 0x3040568895109e 0xd2438886e105ce) (w 0x144357413f804e 0x27c285800d1346 0x1b2c062826b094e 0x9c360864f02de)) (q (w 0xe4c3a840518086 0x72c365409f8532 0x6a404f81070287 0xbe413080c1050e) (w 0x2b6c0288069057e 0xd2437f86e11222 0x1ed2028c13f004e 0x125a083c23d0182)))) (q (q (q (w 0x1a429a81050276 0x1dbc11781070c9e 0x4fc02888951122 0x10c4888adb0d82) (w 0x2cc67c80c680a3 0x2ce30d828f0396 0x41e44c860d10dd 0x1a408384c90561)) (q (w 0x2cb40f3836c820f 0x21445bc839905f2 0x221444c86850e9a 0x2fd41e9413b8dc2) (w 0x14f41be82ed071a 0x1c44370813f8a16 0x64c3a841498692 0x4ec0a4885510e6))) (q (q (w 0xd4c51d83490166 0x2142059c09b00d2 0x4a4178868500b6 0x28ec08380b30d96) (w 0x1a402883530de6 0x1b2a02dc0270136 0x14a42548791033e 0x16c436884f1122)) (q (w 0x21142fd89110d56 0xd5436b83490e22 0x131202dc051004e 0xf442098a91076a) (w 0x2fe409782a7045e 0x12ac068826b036e 0x21142fd89110d56 0x6a059c3490e22)))))) (q (q (q (q (q (w 0x1b2c0598069020e 0x9c1a986f302de 0x71a059c05b00a2 0x6dc14381a91472) (w 0x2bc02d83490dc2 0x2cc04584c3071a 0x1b2a083c02700a2 0x22c05781070266)) (q (w 0x41e01380510166 0x1d428a81bb17ad 0x1d2c596840d05ea 0x2254436884f1122) (w 0x130c209838d020e 0x34404584c1015e 0xd5436b83490956 0x2cc02d8051004e))) (q (q (w 0x2e0c58a81fe81a3 0x1942083c0430c36 0xb0c16286df0f7a 0x41c15d809f0352) (w 0x98454c80b30dc2 0x1bfc01382bf05f2 0x344034805b0692 0x984061891115b6)) (q (w 0xafc4888adb05f2 0x9c02d80d100d2 0x1bd204fc3490dfe 0x11ec2978b5b05e6) (w 0xcec29e842f0806 0x22443b785350a06 0x27c440889510da 0x34403482bf0606)))) (q (q (q (w 0x2b6c013805100b6 0x28ec1a486ff1222 0x9e1aa86d706a6 0x210c41b813f1075) (w 0xd243708711004e 0xbaa007c0ab001e 0x2a0c36589330252 0x211432980c10aaa)) (q (w 0x155402340518566 0x14442780478e96 0x31a028c5530566 0x11c4260405b8592) (w 0x174204fc43d0b8a 0x2ce227825b03c2 0x2d642286530169 0x1b441bc8cf70569))) (q (q (w 0x78c29081eb0936 0xb9466a8bf90116 0x10f424f40c38592 0x16411583a881a3) (w 0x84c10a816302d6 0x1cfc3b18cc901aa 0x34403480911096 0x155436581290186)) (q (w 0x194c02180b50662 0x1660288553108a 0x1e44164809f05c5 0x17ec48886ab051a) (w 0x154c1a48711108a 0x2d602c805110da 0x213c05a80c3008d 0x23c2a9805100b2))))) (q (q (q (q (w 0x8d422581e4808f 0x166095885080a3 0x130c222810107d1 0x1754174408f8982) (w 0x27c04782a50916 0x1302047c2b300a2 0x16240f085c317fe 0x10c32781050cf6)) (q (w 0x30404780b58d82 0x5dc00a408f808e 0x1e4200ac8450ca6 0x4a44e388910a52) (w 0xac2ad86cb002a 0x17ec48886ab0086 0x11c1a48711108a 0x2545cd4015811e))) (q (q (w 0x105a02dc04300b6 0x1b444428963039a 0x1b2c094816f05e2 0x2fe429080b300b6) (w 0x23c02382c919aa 0x6741c6821a80b7 0x2562238c8d0516 0x762059c9270f25)) (q (w 0x13c43c4853d0a1a 0x2cc26486bb02d2 0x3e409282f9012a 0x1a404380590d96) (w 0x27c0b781df02ee 0x1c4442285fb0ca6 0xd4c3798a3b0692 0x1b5c047801500b6)))) (q (q (q (w 0x25202cc04706aa 0x3234223819d143e 0x1a409986cb060a 0x16c020805901a2) (w 0x10600a808f008e 0x32340ce84471491 0x14a425487910d96 0x104436884f1122)) (q (w 0x2444355808f002a 0xd2438888450bf6 0x5602383550dae 0x1cf423783990695) (w 0x34c41080418576 0x20ec05e86cb0ab6 0x1c4400a82df106e 0x3c02383490dc2))) (q (q (w 0x1740e7400f8156 0x16e0cd81d280b3 0x1b2a043c19b1505 0x2c54365408f8d86) (w 0x27e5ec86ca812b 0x1b2a059c1510d95 0x66c4de40838106 0x660cd80188187)) (q (w 0x91a06acb830d95 0x66c22f41018336 0x4960cd82a8820f 0x1b2a095c1c90d95) (w 0x66c0144133838a 0x34e06986ca8053 0x1b2a037c19b00dd 0x2c065413b845a)))))))) (q (q (q (q (q (q (q (w 0x2414440cb800e 0x5dc094801a827f 0x52601282be8037 0x54639f80e31439) (w 0xf5a0b4c0c50615 0x1ee44d187cf064a 0x64e062813f012e 0x2fdc1a486ff0291)) (q (w 0x2ac09f80090326 0x120c19641498aa6 0x2254427841d06a2 0x2ac09f814910f2) (w 0x1eac07b41498aa6 0x277a0cdc84b10aa 0xd4c51d805f00c2 0x21143298129081e))) (q (q (w 0x1860cd884880bf 0x2114329801b00bd 0x3a400dc3530de6 0x4fc0a4852500c2) (w 0x11aa030c5530156 0x2254436884f072e 0x4fc0a4806110f2 0x13fa030c5530156)) (q (w 0x17c42441498616 0x1dba0cdc0ab027e 0x12540b4879101be 0x117466c40df90f2) (w 0x66c02f83570ae2 0x4fc422865302ee 0x4a40558cd5018a 0x3a406f85530a4a)))) (q (q (q (w 0x54206fc0ab00c2 0x149456a817500be 0x2ac09f855301d2 0x3a406f8cfb01be) (w 0x7e416940df8aa6 0x1e14646845c82a3 0x19a0bac847095a 0x5d4048886d092a)) (q (w 0x66a0baccd502a2 0x10c43c88f102ee 0x154c42286530a4a 0x2d1c0b2419b81d2) (w 0x332425a84790826 0xd24358805f023e 0x5440ba8cfb0766 0x37c07485530336))) (q (q (w 0x4fc004852500c2 0x25c131405f8156 0x50c0c5809f0166 0x64c0b440618086) (w 0x62c540809504c6 0x27e02180630286 0x52405680c11479 0x17c0318271013e)) (q (w 0x28b204fc0ab018a 0x4ca056ca3d012e 0x244c62b818d003a 0x13406a818b0182) (w 0x304056401d818a 0x9c4062809f003a 0x18200ec05f0156 0x62c5408095052a))))) (q (q (q (q (w 0x21b2030c14301aa 0xecc23587b301ee 0x4f420e815b00c2 0x741a486ff04e2) (w 0x2ac02f813f00c6 0x31c56e825e80c3 0x1340c58b9b014a 0x28e2026c0090086)) (q (w 0xd2a04acae30352 0x1341d9809518be 0x1b84138801700c2 0x18c00e83490e22) (w 0x2f400ec0ab00be 0x1272026c05f002e 0x1f0444a8061835e 0x1c44370816f009a))) (q (q (w 0x741aa86d70692 0x45204ac05f002e 0x25442285fb009a 0x13602f8017003a) (w 0x25c3c880bf0cf1 0x2f427d84ff01c6 0x1914026806f05e2 0x740558043108a)) (q (w 0x73c00ec05f002e 0x1e8c1418a2e809b 0x9d40d0826c80bf 0x77c2fd89050582) (w 0x134422865302ee 0x2562a8801c80df 0x15402d80c50485 0x25c0a78286813f)))) (q (q (q (w 0x10c33680c5021a 0x742ab81110182 0x29604a801700de 0x3e4052806110fd) (w 0x7403784eb05e2 0x1b5c1a487110dc2 0x13404a801706aa 0x60c1d48432803b)) (q (w 0x30342a084e909be 0xd5436b88450bf6 0x131c08c40a582da 0x1bc00482cf014a) (w 0xbc40918127003a 0x1340558095002e 0x96c04b86f0803b 0xb045c7825e80df))) (q (q (w 0x1bc62b849d04ea 0x27c571406f818a 0x19b407e806f147a 0x10c06082cf0e76) (w 0x13404a801d002e 0x2b7415a406f8156 0x132c16040a599aa 0x1740b940ad84b6)) (q (w 0x2b462f84b502ca 0x1cec05c80a50766 0x2464682cf02da 0x741a486b1002e) (w 0x2ac09f804d012a 0xe5c1a5401d80de 0xb3c12b86151362 0x1b84388806f003a)))))) (q (q (q (q (q (w 0x25400b834906aa 0x4400f4017809a 0x5e02180170fe2 0x9a00ec4cb0249) (w 0x154c2ab8017002a 0x2f42ab8836803f 0x154c00f883b00c6 0x1c4c24382da803f)) (q (w 0x14541e5837b0d2e 0x75c1ed83e105e6 0x8bc206842f03ba 0x14d43b78403068e) (w 0x2254427879102d2 0x3fc06087c11102 0x5c00f845704fe 0x1c44007813f0012))) (q (q (w 0x1364888adb0692 0x7c0268053002d 0x100c117802e80a7 0x6c44a85350ede) (w 0xc02982bf01d2 0x244437f8adb009a 0x5c292801f0692 0x1544007813f0012)) (q (w 0x6e02380168007 0x6a017c2c90609 0x3a2001c0030aa2 0x208428586db071e) (w 0xc41b8843003e 0x6c2a8800f027e 0x5c01380038aa2 0x34c035870a801f)))) (q (q (q (w 0x20ec4218837017a 0x7c00780071042 0x6e0e7800f8006 0x2ff419b40278a6e) (w 0x7c651404787e6 0x14540ae404d8006 0xf6c1a78713061e 0x104c0d9846f054a)) (q (w 0x13412a82e7058e 0x1c443e288990f26 0x73c00180c10692 0x1360138017001e) (w 0x5ec26f833f0751 0x30341fb854109de 0xb0c2638275052e 0xb9c043809f0b5a))) (q (q (w 0x41406083550dae 0x48c093816d003e 0x73c001804d05e2 0x1360138017001e) (w 0xb1c06284bd0595 0x13425c808704aa 0xc00780c1039e 0x1e4a026c027002e)) (q (w 0x21bc013810f095a 0x162a029c003009a 0x7542c98403076e 0x4b40cc834714a2) (w 0x244456d83490dfe 0x9d421c406b8ee2 0x6c0398205024a 0x14c0d9806b110a))))) (q (q (q (q (w 0x7c01380431132 0x1c4a037c0170006 0x14543c988e902ba 0xf6c206806f0a26) (w 0x1ac04584c10826 0x21bc02987710366 0x1c4400f87c51132 0xc00b80430692)) (q (w 0xaf2029c04d004e 0xa3c08c8be1098e 0x1ae00b809b02da 0x13d428384c716c5) (w 0x26c04b8aa30612 0xbc4090806b17f2 0x3c013801b00a6 0x7c00b83550dae))) (q (q (w 0x4c2037c003009a 0x1ac12b806f00ba 0x1aac1a48711003e 0x1b5c42285fb1222) (w 0x14c026802706aa 0x14ba035c01b0006 0x2154658805f05fe 0xd2438886e1108e)) (q (w 0xd5436b891115b6 0xe0c217405f82da 0x5b443987670a7a 0x1142a18b8080df) (w 0x17c5d0806f13e2 0xae4096841302b6 0x2b6c1a486ff00e6 0x1b5c42285fb1222)))) (q (q (q (w 0x10c00e816d06aa 0x76178812301f2 0xc14098808b015d 0x1ac00e825700ba) (w 0x9c026801b00a6 0xd243888355003e 0x21142fd89110d56 0x3c27580170006)) (q (w 0xbb402385a6801f 0xb8416b82d90a7a 0x1c44007883b1086 0x5c00183490dc2) (w 0x73c21c8204801f 0x7c4428793050a 0xacc06080150006 0x16a00dc017001e))) (q (q (w 0x9d4161801d80aa 0x5b449982590812 0x30400d81cf010e 0x3c00a801f0566) (w 0x14dc0e7401b802e 0x9e00b800f002a 0x9c0688331005d 0x5c00d801f001e)) (q (w 0x6c02c874c8037 0x54001801f10a2 0x72013c017001e 0x9d416182c104b2) (w 0x6c0e7816d0812 0x5c00f8015004e 0xb7c020400f801e 0x40c41440159042))))))) (q (q (q (q (q (q (w 0x54069816d0952 0x7c410800b000e 0xd2438886e11076 0xc00783550dae) (w 0x11bc1b24003802e 0x843be814d0982 0x7ec2f440078086 0xb040f0836d076e)) (q (w 0x99417c84030942 0xb9c0968413050e 0x843f881ab04aa 0x244456d86db11aa) (w 0x17439b83490dfe 0x1fcc00b800701d2 0xc3ff88050aa6 0x12b43fb400f8086))) (q (q (w 0x1df4003800f002b 0xc40280170042 0x1814517400f8086 0x1df4285828506fa) (w 0x20143ff80170042 0x3c1a487111002 0x3a2007c0030086 0x1fdc2a982b3160e)) (q (w 0x1c4435585fb051a 0x1fc41a48911108a 0x3c00b80210efa 0x2f7200dc0430006) (w 0x10c3f987f10566 0x6c0748553002a 0x10c00180210efa 0x80200ac00f002e)))) (q (q (q (w 0x534260801b88de 0x1fda00ec0430042 0x1fcc05a801f88e6 0x843be8285003a) (w 0x10c00180151002 0x5fa00ec017001e 0x14403187f708fa 0x843be87f1003a)) (q (w 0x3c00b80430006 0x562a8800f802a 0xb1a00ec557001d 0x164100873708de) (w 0x1df414288010fe2 0x1fcc00f80430042 0x1df40038285003a 0x201400780170042))) (q (q (w 0x10c00180151002 0xacc5ee81ce800f 0x196200fc0430fe2 0x1fcc00f87f70676) (w 0x54400853d003a 0x843be800f000e 0xe02180170006 0x19140b181ad0345)) (q (w 0x4a428588450912 0x205c07b8810800f 0x3e00187a11026 0x27f200aca551019) (w 0xbbc1074017899e 0x1bfc34d8a17003b 0x131c42286530692 0x28ec285812909e6))))) (q (q (q (q (w 0x109400a401f86a6 0x5da00acbc70eba 0x4a400388450ca6 0xc3d08813102e) (w 0x1c1148ca6800f 0x3a429283490cce 0x27f40ef84ce800f 0x18c41b08013042a)) (q (w 0xfac0b580cf081e 0x9f40748a73053a 0x199c32286531476 0x82c1a4884506a6) (w 0x1f34001881d0a4a 0x1e0038895111a 0x194c00180f3102d 0x2444054027908a))) (q (q (w 0x2017c003102e 0xbf401a840f01da 0x27f433788490f56 0x194c322812913be) (w 0x4fc1a98a3b108a 0x106060880e806b 0x3a2021c799101d 0x4b2013c24b004e)) (q (w 0x19b4017880b03a2 0xc2b780270416 0x154c07483490d62 0x203a022c0e908d2) (w 0x11a4023c15507be 0x3a42b780450aa6 0x131c0ac40458006 0x4b421e864f0b6a)))) (q (q (q (w 0x82c0018817005e 0x7c400383531476 0xc06081ef0aa6 0x136013804501d2) (w 0x154c01780d10259 0x82c02280e9009a 0x3a42348007004e 0x1360608084808b)) (q (w 0xabc0678bbf0069 0x4a404880b10f56 0x7a442286450a4a 0x3a42a9802f04fa) (w 0x1c440138045027e 0xc6c20240358692 0x894110837b0a32 0xfac513856d0a8a))) (q (q (w 0x213c0da839715f2 0x9f401a87c110f2 0x4fc2d78553005e 0x1b843588667008a) (w 0x1c4888adb0692 0x4c00b403581d2 0x5ac06780010c62 0x2c4157866f01f6)) (q (w 0x194c3228129081e 0x2441a98a3b108a 0x3a2000c13f0a4a 0x154c022813f005e) (w 0x407087848027 0x1dba000c13f0122 0x1e4426080dd089e 0x3a406080010c0e)))))) (q (q (q (q (q (w 0x1d8c048876e802f 0x1cd415684c1089e 0x57c0ab88f9043e 0x199c00182c90516) (w 0x154c00980e90692 0x4fc01a820b0cda 0xbe0038027008a 0xbc000806710d9)) (q (w 0x3a413e81e9002e 0xd2438885530026 0x1c01a8045004e 0x1e05f8bc68003) (w 0x207440883411015 0x62a880008027 0x21141a786530039 0x760238810802f))) (q (q (w 0x1a241af83130689 0xc06081a4804f 0x1dc40f68792805f 0x11646d874a806b) (w 0x202c40785ab1031 0xbc031824b102e 0x400183550dae 0x4422865302c2)) (q (w 0x3ec0d3402f839e 0xc39d8818808f 0x18fa017c001005e 0x202a028c7390746) (w 0x14e01582c90a02 0x3ba017c24b005d 0x168a02ac9250c4a 0x1661ea832707ca)))) (q (q (q (w 0x207403182b71015 0x4fc00188171022 0x17e0e1832080b7 0x19e00083490cce) (w 0x18c28586cd0211 0x19c40b8811103a 0xd2433386e109b2 0x1ae00180010416)) (q (w 0x82c00984d10259 0x18c1a4866700be 0x4e001800100d6 0x12c29783330271) (w 0x2074285853d06fa 0x19143708067102e 0x1b5c1a98a3b108a 0x199c26c816d06aa))) (q (q (w 0x82c00080030692 0x18440e404b8026 0x1ae0e1823680bf 0x94402584eb00be) (w 0x1b8438886d709b2 0x4c1a483550cce 0xc000802f0416 0x1a040ca804c8027)) (q (w 0x8440ea85ad0cda 0x82c360805b0386 0x21143298009005e 0xc009891115b6) (w 0x2072025c1cf0002 0x1ec0098003001e 0x40258013000a 0x54c3d0805e801f))))) (q (q (q (q (w 0xd5436b800f09d6 0x141a486e10e22 0xc000802f0026 0x55407a400f8096) (w 0x1c3ae8063003a 0x1ac438880bb0efe 0xbc10586c10692 0xc40880011032)) (q (w 0xc7403181548027 0x1c268875d025a 0x1ac438880bb0efe 0x440c820b0692) (w 0x4e00980031022 0x18c139841f01c9 0x2ec3bf813f000e 0x206400983490e22))) (q (q (w 0x73c00188110002 0xe1437b80588027 0x6c40d6810b0c5a 0x17ec2718ab51742) (w 0xd2442286e30dc2 0x3c2d7802f102e 0x14f440888130f42 0x440c801302da)) (q (w 0x11d4020404b8006 0x19dc3bf86f700b2 0x17ec26680bb1742 0xd2442286e30e22) (w 0xbc02584eb02da 0x440c800f0b5e 0x10600980031022 0x2c8408582fd00a9)))) (q (q (q (w 0x103c01b81b1035a 0x194c09f812909c6 0xde4888adb108a 0xf5403f83e106e1) (w 0x18dc4928311070a 0x1b1431280ef083e 0x14bc0328037099a 0x1b5c02880bb1742)) (q (w 0x1b8438885fb15b6 0x24441aa86e30d62 0x10409f8349108a 0x204429e801302da) (w 0xc3d088131032 0x3c2d78001005e 0x22441068ba48027 0x45c13785610d8e))) (q (q (w 0x17ec128842b02fa 0xe9c1a98a3b108a 0x884388827d03d2 0xbc1a486670642) (w 0x4c00785af0002 0x155c0138cb0806f 0x11d4240856311c6 0x10ac0be811708fe)) (q (w 0xe9c2d7825108ca 0x1c440f489110d26 0x102c110827d0692 0xdc0078001005e) (w 0xbc09b801304fa 0x4c00785af0002 0xde0eb831e804f 0x12c403a82af0856))))))))) (q (q (q (q (q (q (q (w 0x7a4128853d0402 0x141a4871104fa 0x52c11080368083 0x1043db88751952) (w 0xbc00785af000a 0x1601380130002 0x25c0318a3103ed 0x1e0008003000e)) (q (w 0x14a43bf80bf0029 0x1094096864f101e 0x1c3ae816707a6 0x206401786c1102e) (w 0x17ec1a48711103a 0x82c48886ab108a 0x1e0e780030002 0xfd4202859300f9))) (q (q (w 0x193c0f7812d0e0a 0x4b2007c0030182 0x13041c6843d07fa 0x7dc281846f0516) (w 0x18c405800f101e 0x202410586c1102e 0x14003802f1032 0xc000891115b6)) (q (w 0x4e033800f839e 0x7a43b88755022d 0x15ca00ac27d009e 0x113c260802788de) (w 0xde1a487110cce 0xdc1a487110029 0x16bc000800f000a 0x622009c02f0026)))) (q (q (q (w 0x57c39c863f131e 0xb9a00ac53d02da 0x7c03040379012 0x12a4407803702ce) (w 0x544738109003f 0x207429e852f0666 0x1b8436d8005005e 0x9441aa86d70e22)) (q (w 0xd2433384d902da 0x4c10580010006 0xde000801300d6 0xac020c1ef0939) (w 0x206440480050097 0x400980370006 0x1ec417783f4809b 0x202c28082c903de))) (q (q (w 0x20645b184c7009a 0xbc00280031012 0x21142fd83490dc2 0x4c01b83550dae) (w 0xa442cd40378002 0x4c2348036809b 0x102401981708027 0x1b42f5863b0d5e)) (q (w 0x2cc413e8a5f0372 0x1bfc3338251110a 0x1a0201bc3490e22 0xc7c0ea808f05ce) (w 0x4c0048005005e 0x704078810a809f 0x23e452f806d0372 0x199c064827d03d2))))) (q (q (q (q (w 0x14605387110dfe 0x1cbc10384870269 0x7a41f381c10e7e 0x8041fa806d005a) (w 0x13c031805103de 0x142558097006e 0xc6412880030386 0x1bfc3708667000e)) (q (w 0x400983490e22 0x1a042338186806f 0x75404785a9060e 0x24002802f063e) (w 0x11bc05b404f8026 0x2a6467f82bb061e 0x13c031827d03d2 0x70c0048005006e))) (q (q (w 0x1c44003831904a2 0xde00080130692 0x13040908413002d 0x8040d4846f0092) (w 0x32c41d827d11f2 0xd24333803705b2 0xc640e18005005e 0x132003c001000e)) (q (w 0x1dac1244017889e 0x8841138017006a 0xb24027821f055e 0x1c2d78005005e) (w 0x9441a48667001e 0x2cc200bc0130002 0x164c3df403583e6 0x9f410085df006a)))) (q (q (q (w 0x199c22784c108de 0x75c21540378e22 0xd447c831f0a7a 0x9f40f482510cce) (w 0x1dc201ac3490e22 0xd415782271472 0xdc044828b071a 0x16bc0028003002e)) (q (w 0x1b84007802f000e 0x19b400080130692 0x202a003c02f0416 0x207400a88e7003e) (w 0x1b8436d87a10416 0x14bc19983490e22 0xd5436b816d0a7a 0x14c0018040801f))) (q (q (w 0x20641a486e1001e 0x1401780031012 0x329a007c001000e 0x3c00383490cce) (w 0x3c00081c30027 0x2c240c08770802b 0x20c4124883a802f 0x87c1108227002e)) (q (w 0x11c00281b50026 0x1c00088450c8a 0x600a85af001e 0x1c1a002c0bf0615) (w 0x6a41d340078182 0x1d340738770801f 0x560f983a68027 0x43f6801108d1)))))) (q (q (q (q (q (w 0x86200bc0630006 0x2fc133401f813a 0xd604e8266805f 0x14ba01bc00309ed) (w 0x203c17b853f0672 0xbf401980c5084a 0x264040892f0eba 0x204c3d080a100d2)) (q (w 0xdc40e88171032 0x1b5c4888adb0aa6 0x5c031800306aa 0x11a4019c017013a) (w 0xfc473403780c6 0x26400986af007f 0x1094391401390f6 0x2092020c6b5017e))) (q (q (w 0x27dc0208089007e 0x1274155827b0c86 0x864009813f0132 0x5c01b80630066) (w 0x5e00b809d0aa6 0x362019c09d0f71 0x7c411b864504ee 0x1fb201bc1b5108a)) (q (w 0xfe000800308d2 0x5b401b404180c6 0x21d43db887b1022 0x99a01bc0010006) (w 0x212023c09d018a 0x13e252804d8132 0x7c200bc557002d 0x146010877d04f6)))) (q (q (q (w 0x1dfa006cb930019 0xc40c80bb094a 0x27427283be80a7 0xd24388805303e2) (w 0x154c02080630ade 0x2643ae40538006 0xc5184055883e 0x1443f64059813a)) (q (w 0x2062028c0010006 0xc025c8090096 0x3202dc01700c6 0xac00582d511ce) (w 0x199c02d81f103de 0x27403180030692 0x154c020801700a6 0x36146880e8017))) (q (q (w 0x32405f87330065 0x2c22015c04d009e 0x154c0254033849e 0x2c00080110056) (w 0x5e0318003002e 0x27400b81530025 0x4401585530956 0x18c001800b0002)) (q (w 0x2c003801c8017 0xc0aa84a30006 0x405140078016 0x73c00f40138016) (w 0x199c11140138026 0x20041dd80130692 0x1c0058c4501d2 0x8c0a040138002))))) (q (q (q (q (w 0x4a00bc00b0002 0x26461b401d8142 0x1e4400283c68047 0x8c1ef83f90482) (w 0xd2437086b111c6 0x47a002c9110d26 0x2c1cb846506b2 0x2c01188e28083)) (q (w 0x7400980070082 0xe440de81f48047 0x64420d8005091e 0xe5c18183e312c2) (w 0x1ac43708a3b0046 0x1a40e7834906a6 0x4c003800b003a 0x405087f88027))) (q (q (w 0x1da411d85be803b 0x21fc45880991856 0x1e645a988668047 0x2c4248879013a) (w 0x43fc891115b6 0x4c00e8069039e 0x8dc52c84788027 0x1f1c40283bb036a)) (q (w 0x1fb40058013188a 0x28400ec0010006 0x202c02a83e28097 0x1a400e800b0006) (w 0x11a4009401d8096 0xc009856f003a 0x28407480168027 0x1fec3ce8116802f)))) (q (q (q (w 0x31140748801062a 0x1c009800b0002 0x7c00ec01700d2 0x104c111401f839e) (w 0x10433388e3000a 0x2c03480070692 0x73c00e8017003e 0x142348006800b)) (q (w 0x1bfc0118202800b 0x204400087f90692 0x3a443d40078006 0x20443db8875022e) (w 0x4c00385af0006 0xc2b74007800a 0x73c003c007000a 0x13ac00280368027))) (q (q (w 0x1c2a88013000e 0x11bc13d8662800b 0xd240c7877d0e22 0x1fb43f88021100a) (w 0x1e00180050002 0x19e44d18c230049 0x1a404c809d018a 0x4e003800b0142)) (q (w 0x205a00bc0a1000d 0x2c001880b0086 0x76034891115b6 0x7e423829b0c95) (w 0xbe40fe85350b65 0x1a404c82fb003e 0x4c4888adb002e 0x12fa003c0070016))))))) (q (q (q (q (q (q (w 0x1bcc21e82390baa 0x1c44013401386a6 0x148c1a480130cce 0x10f405080e90fda) (w 0x1c00580010006 0x148c1194013800a 0x1df417c80e90d52 0x1fb401083bb0fe6)) (q (w 0x235400580010006 0x5e42286710db6 0x10dc1fa85750239 0x268c35781ef05f2) (w 0xc04e80c1018a 0x1400b80e90016 0x4e003801300d2 0x1ffc04e80c50cf1))) (q (q (w 0x1bea009c0010026 0xd2438880010042 0x244435588450bf6 0xc021880a802f) (w 0x1e644d1401f8016 0x3c5d640239256 0x1a400f80230076 0x2b6c04c809d0142)) (q (w 0x1c09d800b1222 0x8e05f8022801f 0xc39f8451080d 0x19843a140278016) (w 0x8c01387990f12 0x284034801f013a 0x244456d8017001e 0x3e00980050016)))) (q (q (q (w 0x5e00080a10ffd 0x108c1d083350225 0x100c23182310832 0x264164876f132e) (w 0x205c41b80010ffe 0x213c44087c10006 0x2b6c42286710016 0x264c02289110d56)) (q (w 0xc40b801700d2 0x14009800f10da 0x45c41d4007800e 0x200413d801a801f) (w 0x84074877d030a 0x400187ed0fe2 0x3140414013800a 0x11c0094017843e))) (q (q (w 0x51a009c0070ce6 0x6e2d780010006 0x7bc02c80170815 0x202200bc0030182) (w 0x3e3d28831001e 0x3a42d78003002e 0x1c00980e90036 0xcec237879a8027)) (q (w 0x1fdc40081851222 0x1fc401087f301d2 0x1400080030fda 0xd200bc0130016) (w 0x754340401f817e 0x284010c1ef086e 0x4c2011c01f0006 0x7bc00a89150382))))) (q (q (q (q (w 0x21142fd86710006 0x244435583490e22 0x3a43608022802b 0x8e00b8013000e) (w 0xff41c6809919b9 0x20dc414883b0142 0x8c16e8acd1042 0x4c005800501d2)) (q (w 0x3a400d4017802e 0x1aba00dc017000e 0x171c04e8593169e 0x35c15d832908de) (w 0x24c13a8bd5028a 0x307410f824f0816 0x6fc05f828b0106 0x3a400580030592))) (q (q (w 0x8e1a48711000a 0x2fe403b86990091 0x5404c803b007a 0x102c0d4821f0106) (w 0x8c0fb81ef0742 0x3a4360865f0006 0x6c0098007000a 0xc00780170016)) (q (w 0x5c00380e90b5e 0x19e41fe8068800f 0x1abc050892b1346 0x2fc145838d013a) (w 0x144003400f8016 0x27408d4013800a 0x4c0038059018a 0x5e317877e802b)))) (q (q (q (w 0x1aac4948971094a 0xc407891106aa 0x8dc13d80cc8037 0x99c05f809903e2) (w 0x5400d8023813a 0x9a009c0070026 0x203a013c72f00ba 0x24443558003002e)) (q (w 0x5e1aa89711252 0xb2400181ef03e1 0x141648017006b 0x560098015000e) (w 0xde00580031189 0xdd45a182090b91 0x35c156850917aa 0xe3460e873508f2))) (q (q (w 0x9c01ec28b1612 0xc0af800504f6 0x40413a8107043e 0x1c0098015006e) (w 0x11a440440138016 0x1e00180070026 0x5601f8013839e 0x11c4078551032d)) (q (w 0x4c00a8027894a 0xc005880b000e 0xfc0118014807f 0x343bf40238026) (w 0x3600182c9053e 0xb2414f82a3101d 0x154440c805d0e72 0x1400380031016)))))) (q (q (q (q (q (w 0x5400580130046 0xd401e81ee802b 0x7c411b8275043e 0xc0028015036a) (w 0x1600580130046 0x144048469039d 0x72002c003000e 0x440048003053e)) (q (w 0xa3422040078002 0x24a44b88007025e 0x26448883550d56 0x140088047003e) (w 0x7c02380210002 0x2400180e90d82 0x1e00080050022 0x400880590035))) (q (q (w 0x6403b4013800a 0x87c0ea80c3043a 0x199c27283eb086e 0xc133803b0692) (w 0x40028011013a 0x4200ac0070026 0x400280198132 0x1dc411d8b308037)) (q (w 0x8ec1b3401d9132 0x660008018803f 0x64180801f047d 0x540af80050016) (w 0x1e00380130006 0x9c40540138aa2 0x560e7800b0006 0x199c10f82690039)))) (q (q (q (w 0x7bc1a48845005a 0x4c00d8015036a 0xc04e802f039e 0x40028011000e) (w 0x44001802a800f 0xa434a40138002 0xec04c800301d2 0x44003809d184a)) (q (w 0x124a00ac0050002 0x23400cc44102f2 0xacc09f8003002a 0x1c04c80130592) (w 0x2c00280010022 0x11443cc8996802b 0xc00b83eb0882 0x199c4888adb0016))) (q (q (w 0x2eb200bc13f0692 0x5c063803b0256 0x5410f824d048a 0x26400982c90566) (w 0x40088007013a 0x7ac03c4015800a 0x17242e58071088a 0x7ac5fc8030802f)) (q (w 0x309401d80170b22 0x27404c82c90566 0x16442e1859a802f 0x94c10b858a8037) (w 0x2400a80170036 0x4c00080110566 0x32004c005000e 0x1aac49489710032))))) (q (q (q (q (w 0xacc09f891106aa 0xb2400080110132 0x26e41fd400d8026 0x5c0fb821f036a) (w 0x73c0f7800d0aa2 0xacc16480990012 0x4008800b0006 0x2600280070026)) (q (w 0x400880e9001d 0x23e401b400d8026 0x97410f800302be 0x199c00480010022) (w 0x30400680050692 0x2592006c007000a 0x340e780bf013a 0x2400080110016))) (q (q (w 0x36c3ae400d800a 0x24019800d0112 0x4400180070026 0x2ed2003c001000a) (w 0x104c41d84c5071a 0x304012882901d2 0x1012004c82105f2 0x240da88f90152)) (q (w 0xd2448c8adb0cce 0x20dc17c86db1222 0x3ac4168821027e 0x87c01c86dc8013) (w 0x9f40b689b90952 0x73c0da85511076 0x208406088290012 0x4400580990ec2)))) (q (w 0x1400188090002 0x1c04c8057000e 0x400180050022 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h29 h55 h56 h59 h61 h62 h79 h80 h95 h111 h119 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2382270 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4045,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1328 82),(R Z2191 u59 59),Z3353⟩,⟨⟨(R u1 Z414 1),Z4141,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u29 Z1508 29),(R u62 Z2343 62),Z3644⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,(R u119 Z2627 119),Z3859⟩,⟨(R u18 Z1082 18),(R u7 Z1965 7),Z2946,Z3947⟩⟩,⟨⟨⟨Z146,Z4080,Z146,Z146⟩,Z1395,Z2231,Z3469⟩,⟨(R u79 (R u75 Z557 75) 79),(R u63 (R u29 Z1568 29) 63),(R u63 Z2388 63),Z3722⟩,⟨Z917,(R u98 Z1827 98),(R Z2696 u120 120),Z3881⟩,⟨(R u7 Z1141 7),(R u56 Z2030 56),(R u62 Z2978 62),Z3987⟩⟩,⟨⟨⟨Z249,Z4099,Z249,Z249⟩,Z1416,Z2258,Z3539⟩,⟨(R u79 (R u77 Z648 77) 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3769⟩,⟨Z967,Z1874,(R u56 Z2757 56),Z3907⟩,⟨(R u56 Z1202 56),Z2076,Z3112,Z4005⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4119,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1443,(R (R Z2300 u13 13) u61 61),Z3595⟩,⟨Z791,(R u98 Z1732 98),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z1023,(R u34 Z1910 34),(R u56 Z2872 56),Z3927⟩,⟨Z1259,(R u34 Z2125 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4066,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1334 82),Z2198,Z3412⟩,⟨⟨Z471,Z4147,Z471,Z471⟩,(R u62 Z1515 62),Z2356,Z3670⟩,⟨(R u18 Z894 18),Z1794,Z2647,Z3863⟩,⟨Z1100,(R u119 Z1990 119),(R (R Z2960 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨Z172,Z4084,Z172,Z172⟩,Z1401,Z2236,Z3488⟩,⟨Z584,Z1617,(R u63 Z2399 63),Z3738⟩,⟨Z935,(R u98 Z1837 98),Z2710,Z3885⟩,⟨Z1182,Z2042,Z3007,Z3992⟩⟩,⟨⟨⟨Z276,Z4105,Z276,Z276⟩,Z1426,Z2265,Z3572⟩,⟨Z671,Z1659,Z2499,Z3784⟩,⟨(R u18 Z981 18),Z1882,(R u56 Z2769 56),Z3911⟩,⟨Z1214,Z2088,(R (R Z3119 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4125,(R u7 Z356 7),(R u7 Z356 7)⟩,(R u29 Z1449 29),(R u77 Z2311 77),Z3615⟩,⟨Z795,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u29 Z1032 29),(R u98 Z1932 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3931⟩,⟨Z1288,(R u98 Z2145 98),Z3318,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1364 u11 11) u59 59),(R (R Z2217 u111 111) u123 123),Z3432⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,Z1538,Z2368,Z3684⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),Z2656,Z3873⟩,⟨(R u82 Z1113 82),(R u56 Z2014 56),(R (R Z2964 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4089,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1406,Z2242,Z3495⟩,⟨(R Z590 u11 11),(R Z1628 u64 64),Z2450,Z3758⟩,⟨Z948,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨(R u56 Z1189 56),Z2055,Z3085,Z3996⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4109,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1432,Z2271,Z3578⟩,⟨(R u77 Z705 77),(R u34 (R u1 Z1669 1) 34),Z2525,Z3791⟩,⟨(R u82 Z998 82),Z1893,(R u127 (R u119 Z2843 119) 127),Z3916⟩,⟨(R Z1230 u120 120),Z2096,(R Z3123 u128 128),Z4017⟩⟩,⟨⟨⟨Z379,Z4130,Z379,Z379⟩,(R (R u29 (R Z1471 u13 13) 29) u61 61),Z2330,Z3619⟩,⟨(R Z799 u15 15),Z1746,(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z1046,(R u98 Z1942 98),Z2920,Z3935⟩,⟨(R u18 Z1297 18),(R u98 Z2157 98),Z3328,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u75 Z1375 75),Z2227,Z3437⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4160,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,(R u63 (R u29 Z1557 29) 63),(R Z2379 u126 126),Z3716⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2671,Z3877⟩,⟨(R u82 Z1120 82),(R u56 Z2021 56),Z2969,Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4093,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1412,Z2253,Z3506⟩,⟨Z607,(R Z1632 u64 64),(R Z2459 u64 64),Z3762⟩,⟨Z961,Z1860,(R Z2751 u125 125),Z3903⟩,⟨(R u56 Z1197 56),Z2065,(R (R Z3092 u59 59) u64 64),Z4000⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4115,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1438,Z2277,Z3589⟩,⟨(R Z723 u80 80),(R u98 (R u65 Z1695 65) 98),Z2541,Z3806⟩,⟨(R u82 Z1008 82),Z1901,(R u127 (R u119 Z2850 119) 127),Z3922⟩,⟨(R u29 Z1241 29),(R Z2115 u73 73),(R u62 Z3197 62),Z4022⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u80 80),Z4135,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R u29 Z1502 29),(R u62 Z2335 62),Z3635⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R u119 Z2621 119),Z3848⟩,⟨(R Z1075 u93 93),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z3942⟩,⟨(R u82 Z1316 82),Z2170,Z3337,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1329 82),(R (R Z2193 u11 11) u59 59),Z3384⟩,⟨⟨(R u1 Z415 1),Z4142,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u62 (R u29 Z1509 29) 62),(R u62 Z2345 62),Z3658⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,(R u119 Z2632 119),Z3860⟩,⟨(R u18 Z1083 18),(R u7 Z1971 7),Z2947,Z3948⟩⟩,⟨⟨⟨Z158,Z4081,Z158,Z158⟩,Z1398,Z2232,Z3471⟩,⟨(R u75 Z558 75),(R u63 Z1571 63),(R u63 Z2390 63),Z3733⟩,⟨Z922,(R u98 Z1828 98),(R Z2699 u120 120),Z3882⟩,⟨(R Z1151 u55 55),(R u56 Z2031 56),Z2989,Z3988⟩⟩,⟨⟨⟨Z261,Z4100,Z261,Z261⟩,Z1421,Z2259,Z3540⟩,⟨(R u77 Z653 77),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3771⟩,⟨Z970,Z1875,(R u62 Z2762 62),Z3908⟩,⟨Z1210,Z2077,Z3113,Z4006⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4121,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,Z1444,(R (R Z2302 u13 13) u61 61),Z3596⟩,⟨Z792,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R u29 Z1025 29),(R u34 Z1916 34),(R u56 Z2875 56),Z3928⟩,⟨Z1265,(R u34 Z2128 34),(R u63 Z3246 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4067,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1341,(R u75 Z2200 75),Z3415⟩,⟨⟨Z472,Z4148,Z472,Z472⟩,(R u62 Z1516 62),Z2357,Z3680⟩,⟨(R u18 (R Z900 u2 2) 18),Z1795,(R u56 Z2652 56),Z3864⟩,⟨(R u82 Z1103 82),(R (R Z2006 u71 71) u111 111),(R (R Z2961 u123 123) u125 125),Z3952⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,Z1402,Z2239,Z3489⟩,⟨(R Z587 u11 11),Z1618,Z2435,Z3739⟩,⟨Z937,(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨Z1184,Z2044,(R Z3016 u126 126),Z3993⟩⟩,⟨⟨⟨Z277,Z4106,Z277,Z277⟩,Z1427,Z2266,Z3574⟩,⟨(R Z692 u13 13),(R u34 (R u1 Z1663 1) 34),Z2511,Z3786⟩,⟨(R u18 Z983 18),Z1886,Z2789,Z3912⟩,⟨Z1216,Z2089,(R (R Z3120 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4126,(R u7 Z357 7),(R u7 Z357 7)⟩,(R u29 Z1452 29),(R u77 Z2320 77),Z3616⟩,⟨Z796,(R u98 Z1740 98),Z2594,Z3831⟩,⟨(R u29 Z1037 29),(R u98 Z1936 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3932⟩,⟨(R u18 Z1290 18),(R u98 Z2148 98),Z3319,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1366 u11 11) u59 59),Z2223,Z3433⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4155,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1540,Z2370,Z3686⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u56 Z2664 56),Z3874⟩,⟨(R u82 Z1114 82),Z2016,Z2965,Z3956⟩⟩,⟨⟨⟨Z194,Z4090,Z194,Z194⟩,Z1407,Z2243,Z3496⟩,⟨(R u75 Z599 75),(R Z1629 u64 64),Z2453,Z3759⟩,⟨Z951,Z1852,(R u119 Z2727 119),Z3899⟩,⟨Z1190,(R Z2058 u120 120),Z3086,Z3997⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4111,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1433,Z2273,Z3579⟩,⟨(R u77 Z707 77),(R u98 (R u65 Z1689 65) 98),Z2537,Z3799⟩,⟨(R u82 Z999 82),Z1894,(R u127 (R u119 Z2846 119) 127),Z3918⟩,⟨(R Z1231 u120 120),Z2102,(R u62 Z3194 62),Z4019⟩⟩,⟨⟨⟨Z395,Z4131,Z395,Z395⟩,(R (R u29 (R Z1473 u13 13) 29) u61 61),Z2331,Z3620⟩,⟨(R Z801 u15 15),Z1751,(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨Z1052,(R u98 Z1943 98),Z2921,Z3937⟩,⟨(R u18 Z1299 18),(R u98 Z2158 98),Z3331,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u75 Z1381 75),Z2228,Z3439⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4165,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R u63 Z1560 63),(R Z2380 u126 126),Z3718⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2681,Z3878⟩,⟨Z1129,(R u56 Z2025 56),(R u62 Z2971 62),Z3982⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4094,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1413,Z2254,Z3517⟩,⟨Z611,Z1643,(R Z2460 u64 64),Z3763⟩,⟨Z963,Z1866,Z2753,Z3904⟩,⟨(R u56 Z1198 56),Z2067,(R (R Z3093 u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4116,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1439,Z2281,Z3591⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R u82 Z1009 82),Z1903,(R u127 (R u119 Z2852 119) 127),Z3923⟩,⟨(R u29 Z1242 29),(R Z2116 u73 73),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4023⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u80 80),Z4136,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,(R u29 Z1503 29),(R u62 Z2337 62),Z3637⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,Z2623,Z3849⟩,⟨Z1076,(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z3943⟩,⟨(R u82 Z1319 82),Z2171,Z3339,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1331 82),(R (R Z2195 u11 11) u59 59),Z3395⟩,⟨⟨(R u1 Z426 1),Z4143,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u62 (R u29 Z1510 29) 62),(R u62 Z2348 62),Z3661⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,(R u119 Z2633 119),Z3861⟩,⟨(R u18 Z1087 18),(R Z1979 u55 55),Z2948,Z3949⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,Z1399,Z2233,Z3473⟩,⟨(R u75 (R Z562 u73 73) 75),Z1606,(R u63 Z2394 63),Z3735⟩,⟨Z926,(R u98 Z1829 98),Z2700,Z3883⟩,⟨(R u119 Z1162 119),Z2039,Z2994,Z3990⟩⟩,⟨⟨⟨Z262,Z4103,Z262,Z262⟩,Z1424,Z2261,Z3543⟩,⟨(R u79 (R u77 Z659 77) 79),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3773⟩,⟨(R u18 Z971 18),Z1877,(R u62 (R u56 Z2767 56) 62),Z3909⟩,⟨Z1211,Z2080,Z3117,Z4007⟩⟩,⟨⟨⟨Z353,Z4122,Z353,Z353⟩,Z1445,Z2307,Z3613⟩,⟨Z793,(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨Z1027,(R u34 Z1917 34),(R u56 Z2878 56),Z3929⟩,⟨(R (R Z1282 u73 73) u93 93),(R u34 Z2131 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4068,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z1343,(R u75 Z2205 75),Z3417⟩,⟨⟨(R Z483 u2 2),Z4149,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u62 Z1519 62),Z2359,Z3682⟩,⟨(R u82 Z901 82),Z1796,(R u56 Z2653 56),Z3866⟩,⟨(R u82 Z1107 82),Z2011,(R Z2962 u123 123),Z3953⟩⟩,⟨⟨⟨Z186,Z4086,Z186,Z186⟩,Z1403,Z2240,Z3491⟩,⟨(R Z588 u11 11),Z1620,Z2446,Z3741⟩,⟨Z938,(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨(R u56 Z1186 56),Z2046,(R Z3017 u126 126),Z3994⟩⟩,⟨⟨⟨Z287,Z4107,Z287,Z287⟩,Z1429,Z2267,Z3575⟩,⟨(R Z694 u13 13),(R u34 (R u1 Z1666 1) 34),Z2512,Z3787⟩,⟨(R u18 Z985 18),Z1887,(R (R Z2800 u120 120) u126 126),Z3913⟩,⟨Z1222,Z2091,(R Z3121 u123 123),Z4013⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4127,(R u7 Z361 7),(R u7 Z361 7)⟩,(R (R u29 Z1469 29) u61 61),(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨Z797,(R u98 Z1742 98),Z2597,Z3832⟩,⟨(R u29 Z1038 29),(R u98 Z1937 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3933⟩,⟨(R u18 Z1293 18),(R u98 Z2151 98),Z3325,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1367 u11 11) u59 59),Z2224,Z3434⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4156,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1548 u93 93) u126 126),(R Z2376 u126 126),Z3697⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u56 Z2665 56),Z3875⟩,⟨(R u82 Z1115 82),(R u56 Z2017 56),(R u62 Z2966 62),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1410,Z2250,Z3498⟩,⟨(R u75 Z600 75),(R Z1630 u64 64),(R Z2456 u64 64),Z3760⟩,⟨Z952,Z1854,(R u119 Z2729 119),Z3900⟩,⟨(R u56 Z1191 56),(R Z2060 u120 120),Z3087,Z3998⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4112,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1436,Z2275,Z3582⟩,⟨Z716,(R u98 (R u65 Z1692 65) 98),Z2538,Z3801⟩,⟨(R u82 Z1000 82),Z1898,(R u127 (R u119 Z2847 119) 127),Z3920⟩,⟨Z1235,(R Z2112 u73 73),(R u62 Z3195 62),Z4020⟩⟩,⟨⟨⟨Z398,Z4133,Z398,Z398⟩,Z1500,(R u62 Z2332 62),Z3632⟩,⟨(R Z802 u15 15),Z1752,(R (R Z2619 u55 55) u59 59),Z3842⟩,⟨(R Z1070 u93 93),(R u98 Z1944 98),Z2922,Z3938⟩,⟨(R u18 Z1303 18),(R u98 Z2160 98),Z3333,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4077,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R (R Z1389 u95 95) u123 123),Z2229,Z3452⟩,⟨(R u79 (R u75 Z555 75) 79),(R u63 Z1562 63),(R Z2381 u126 126),Z3719⟩,⟨(R u82 Z914 82),Z1824,Z2682,Z3879⟩,⟨(R u7 Z1132 7),(R u56 Z2027 56),(R u62 Z2972 62),Z3983⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4097,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,Z1414,Z2255,Z3531⟩,⟨(R Z617 u80 80),(R (R Z1653 u80 80) u95 95),Z2472,Z3764⟩,⟨Z964,Z1867,(R u62 (R u56 Z2755 56) 62),Z3905⟩,⟨(R u56 Z1200 56),Z2068,(R (R Z3094 u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4117,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1440,(R Z2297 u61 61),Z3593⟩,⟨Z789,(R u98 Z1730 98),(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨(R u82 Z1011 82),Z1905,(R (R u119 Z2855 119) u120 120),Z3925⟩,⟨(R u29 Z1247 29),Z2117,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4024⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u80 80),Z4138,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,(R u62 (R u29 Z1504 29) 62),(R u62 Z2339 62),Z3639⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,Z2624,Z3854⟩,⟨(R u18 Z1077 18),Z1958,(R (R Z2935 u59 59) u61 61),Z3944⟩,⟨(R u82 Z1323 82),Z2172,Z3341,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1332 82),(R (R Z2196 u11 11) u59 59),Z3399⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,(R u62 Z1513 62),(R u62 Z2349 62),Z3665⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R Z2644 u123 123),Z3862⟩,⟨(R u18 Z1094 18),(R u119 Z1987 119),(R (R Z2959 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4083,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1400,Z2235,Z3475⟩,⟨Z565,Z1611,(R u63 Z2396 63),Z3737⟩,⟨Z934,(R u98 Z1836 98),Z2707,Z3884⟩,⟨(R (R Z1176 u71 71) u95 95),Z2041,Z2995,Z3991⟩⟩,⟨⟨⟨Z275,Z4104,Z275,Z275⟩,Z1425,Z2262,Z3553⟩,⟨(R (R u77 (R Z669 u73 73) 77) u93 93),(R (R Z1658 u80 80) u128 128),Z2488,Z3774⟩,⟨(R u18 Z972 18),Z1880,(R u62 (R u56 Z2768 56) 62),Z3910⟩,⟨Z1213,Z2086,(R (R Z3118 u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨(R u7 Z354 7),Z4124,(R u7 Z354 7),(R u7 Z354 7)⟩,Z1446,(R u77 Z2309 77),Z3614⟩,⟨Z794,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u29 Z1031 29),(R u34 Z1922 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3930⟩,⟨(R (R Z1286 u73 73) u93 93),(R u34 Z2134 34),Z3317,Z4029⟩⟩⟩,⟨⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R Z1363 u59 59),(R u75 Z2211 75),Z3418⟩,⟨⟨(R Z484 u2 2),Z4150,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u62 Z1520 62),Z2364,Z3683⟩,⟨(R u82 Z902 82),Z1799,(R u56 Z2654 56),Z3868⟩,⟨(R u82 Z1108 82),Z2013,(R Z2963 u125 125),Z3954⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4088,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1404,Z2241,Z3493⟩,⟨(R Z589 u11 11),Z1623,Z2448,Z3756⟩,⟨Z941,(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨Z1187,Z2052,Z3071,Z3995⟩⟩,⟨⟨⟨Z288,Z4108,Z288,Z288⟩,Z1430,Z2268,Z3577⟩,⟨(R Z695 u13 13),(R u34 (R u1 Z1668 1) 34),Z2513,Z3789⟩,⟨(R u82 Z997 82),Z1892,(R (R Z2805 u120 120) u126 126),Z3915⟩,⟨Z1225,Z2093,(R (R Z3122 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4128,(R u7 Z362 7),(R u7 Z362 7)⟩,(R (R u29 (R Z1470 u13 13) 29) u61 61),Z2329,Z3618⟩,⟨(R Z798 u15 15),(R u98 (R Z1745 u66 66) 98),Z2598,Z3833⟩,⟨(R u29 Z1043 29),(R u98 Z1938 98),Z2912,Z3934⟩,⟨(R u18 Z1296 18),(R u98 Z2154 98),Z3327,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4073,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u75 Z1370 75),Z2226,Z3436⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z4159,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,(R (R Z1551 u93 93) u126 126),(R Z2378 u126 126),Z3703⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R u56 Z2666 56),Z3876⟩,⟨(R u82 Z1119 82),(R u56 Z2019 56),Z2968,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1411,Z2252,Z3501⟩,⟨(R u75 Z601 75),(R Z1631 u64 64),(R Z2458 u64 64),Z3761⟩,⟨Z960,Z1855,(R u119 Z2738 119),Z3901⟩,⟨(R u56 Z1192 56),Z2064,Z3091,Z3999⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4114,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1437,Z2276,Z3586⟩,⟨Z717,(R u98 (R u65 Z1694 65) 98),Z2539,Z3803⟩,⟨(R u82 Z1007 82),Z1900,(R u127 (R u119 Z2849 119) 127),Z3921⟩,⟨(R u29 Z1236 29),(R Z2114 u73 73),(R u62 Z3196 62),Z4021⟩⟩,⟨⟨⟨(R (R Z400 u71 71) u80 80),Z4134,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R u29 Z1501 29),Z2333,Z3633⟩,⟨Z830,Z1754,(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨(R Z1074 u93 93),(R u98 Z1948 98),Z2932,Z3941⟩,⟨(R u18 Z1306 18),(R u98 Z2161 98),Z3335,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4079,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1394,Z2230,Z3458⟩,⟨(R u79 (R u75 Z556 75) 79),(R u63 (R u29 Z1566 29) 63),(R u63 Z2385 63),Z3721⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2693,Z3880⟩,⟨Z1140,(R u56 Z2028 56),(R u62 Z2977 62),Z3984⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4098,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,Z1415,Z2256,Z3538⟩,⟨(R u79 (R u77 Z646 77) 79),(R (R Z1654 u95 95) u128 128),(R (R Z2482 u111 111) u128 128),Z3765⟩,⟨Z966,Z1868,(R u56 Z2756 56),Z3906⟩,⟨(R u56 Z1201 56),Z2070,(R (R Z3096 u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4118,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1441,(R (R Z2299 u13 13) u61 61),Z3594⟩,⟨Z790,(R u98 Z1731 98),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R u56 Z2871 56),Z3926⟩,⟨(R u29 Z1248 29),(R u34 Z2119 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4025⟩⟩,⟨⟨⟨(R Z405 u80 80),Z4139,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u62 (R u29 Z1507 29) 62),(R u62 Z2341 62),Z3641⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,(R u119 Z2626 119),Z3858⟩,⟨(R u18 Z1081 18),(R u7 Z1962 7),(R (R Z2938 u59 59) u61 61),Z3946⟩,⟨(R u82 Z1325 82),Z2175,Z3352,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
