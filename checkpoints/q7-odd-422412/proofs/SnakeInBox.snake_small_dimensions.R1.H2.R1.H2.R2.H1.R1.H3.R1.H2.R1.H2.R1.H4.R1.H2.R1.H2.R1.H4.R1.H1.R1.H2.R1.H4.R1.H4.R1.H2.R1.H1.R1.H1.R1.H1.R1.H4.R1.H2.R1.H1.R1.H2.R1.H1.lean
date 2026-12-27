import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1540272) (lf 3293523) (lf 141838208024582)) (node (lf 86871620378770) (lf 123709085573325) (lf 119857237147676) (lf 86871620378770)) (node (lf 53328528777233) (lf 53332555816989) (lf 53328528777233) (lf 53328528777233)) (node (lf 16174686383) (lf 1974385) (lf 16174686383) (lf 16174686383))) (node (node (lf 10403029131) (lf 1646665) (lf 3424615) (lf 10403029131)) (node (lf 32437673615379) (lf 7718264915) (lf 102266258800686) (lf 32437673615379)) (node (lf 3825541159) (lf 53332555800609) (lf 3825541159) (lf 3825541159)) (node (lf 4094107701) (lf 16443408564) (lf 4094107701) (lf 4094107701))) (node (node (lf 5301985287) (lf 129206509478091) (lf 3359103) (lf 5301985287)) (node (lf 102815008776331) (lf 14564368533) (lf 123159932829786) (lf 102815008776331)) (node (lf 102816082649227) (lf 16242229475) (lf 102816082649227) (lf 102816082649227)) (node (lf 466969) (lf 3260675) (lf 466969) (lf 466969))) (node (node (lf 86321931657363) (lf 15906611405) (lf 128652524994576) (lf 86321931657363)) (node (lf 2214846491) (lf 119311240331416) (lf 2214846491) (lf 2214846491)) (node (lf 11142112670088899674150) (lf 1925227) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1548349) (lf 3211559) (lf 1548349) (lf 1548349)))) (node (node (node (lf 9799024774) (lf 1679561) (lf 3424599) (lf 9799024774)) (node (lf 1253401) (lf 132506252353743) (lf 131951865233436) (lf 1253401)) (node (lf 1482921) (lf 121510733455517) (lf 1482921) (lf 1482921)) (node (lf 16174686377) (lf 132506990739632) (lf 16174686377) (lf 16174686377))) (node (node (lf 909820593553113227) (lf 15638012103) (lf 3285391) (lf 909820593553113227)) (node (lf 50031738707987) (lf 120410819158163) (lf 119859250413626) (lf 50031738707987)) (node (lf 15637749927) (lf 106390194929471083827036192) (lf 15637749927) (lf 15637749927)) (node (lf 12685090997) (lf 1693423836420833336) (lf 12685090997) (lf 12685090997))) (node (node (lf 96766755176584) (lf 129206509461643) (lf 3473791) (lf 96766755176584)) (node (lf 6862900449933387776138) (lf 1540282755513466950) (lf 126458870415456) (lf 6862900449933387776138)) (node (lf 1053944578930204810) (lf 1612345848116297766) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1531963) (lf 3449251) (lf 1531963) (lf 1531963))) (node (node (lf 1237015) (lf 12322848423588720623686) (lf 86871619387416) (lf 1237015)) (node (lf 10671571094) (lf 12765570287955624935450) (lf 10671571094) (lf 10671571094)) (node (lf 11812593834) (lf 130307900137643) (lf 11812593834) (lf 11812593834)) (node (lf 12685058205) (lf 3424567) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 11208302727) (lf 1630279) (lf 3473755) (lf 11208302727)) (node (lf 972878684850667668) (lf 123709085556881) (lf 113260301500446) (lf 972878684850667668)) (node (lf 3154452519) (lf 995415378645057692) (lf 3154452519) (lf 3154452519)) (node (lf 3959857203) (lf 1990771) (lf 3959857203) (lf 3959857203))) (node (node (lf 3154370577) (lf 15638143177) (lf 3424627) (lf 3154370577)) (node (lf 102815008792731) (lf 133055538421906) (lf 131953878499386) (lf 102815008792731)) (node (lf 15637881001) (lf 15101264080) (lf 15637881001) (lf 15637881001)) (node (lf 16443220149) (lf 210015311609918) (lf 16443220149) (lf 16443220149))) (node (node (lf 3422773267) (lf 1053962173263995018) (lf 85771570872336) (lf 3422773267)) (node (lf 8043618172539877081226) (lf 1777753) (lf 1835104) (lf 8043618172539877081226)) (node (lf 12684992683) (lf 15503777959) (lf 12684992683) (lf 12684992683)) (node (lf 11584834533905444192282) (lf 3383707) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 2080563219) (lf 13960339658) (lf 123155503644696) (lf 2080563219)) (node (lf 18144022470681) (lf 120410684874907) (lf 18144022470681) (lf 18144022470681)) (node (lf 62125695688749) (lf 129758144315562) (lf 62125695688749) (lf 62125695688749)) (node (lf 4228341791) (lf 3350935) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 84122371432583) (lf 127007486189767) (lf 3490145) (lf 84122371432583)) (node (lf 17044376608779) (lf 8855378520966094717072) (lf 128653464518686) (lf 17044376608779)) (node (lf 96218610196615) (lf 6376087583) (lf 96218610196615) (lf 96218610196615)) (node (lf 133603213615283) (lf 16443662515) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 5301854219) (lf 58829979639883) (lf 3449251) (lf 5301854219)) (node (lf 120407060603019) (lf 14832804051) (lf 126457662455886) (lf 120407060603019)) (node (lf 58827831894059) (lf 194620672491619) (lf 58827831894059) (lf 58827831894059)) (node (lf 1396149972701069334) (lf 3162371) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 10403111059) (lf 15906480331) (lf 113259361976336) (lf 10403111059)) (node (lf 990895282651873428) (lf 729113) (lf 131957099724906) (lf 990895282651873428)) (node (lf 12684992653) (lf 7584161865) (lf 12684992653) (lf 12684992653)) (node (lf 103366643826858) (lf 3522847) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 253975) (lf 62128917192783) (lf 1245208) (lf 253975)) (node (lf 53328528793625) (lf 120410617757850) (lf 53328528793625) (lf 53328528793625)) (node (lf 97318524526737) (lf 132507057873101) (lf 97318524526737) (lf 97318524526737)) (node (lf 12685090993) (lf 3342663) (lf 12685090993) (lf 12685090993))))) (node (node (node (node (lf 1138823) (lf 1507504) (lf 3342675) (lf 1138823)) (node (lf 83573018345606) (lf 114912858316945) (lf 123155772080156) (lf 83573018345606)) (node (lf 53328528744465) (lf 123709890978005) (lf 53328528744465) (lf 53328528744465)) (node (lf 11879686289) (lf 13577380161131920359472) (lf 11879686289) (lf 11879686289))) (node (node (lf 11476885643) (lf 5436416071) (lf 3457383) (lf 11476885643)) (node (lf 50029859659795) (lf 6107586579) (lf 113261375242286) (lf 50029859659795)) (node (lf 7046897705) (lf 106390194929471084095537232) (lf 7046897705) (lf 7046897705)) (node (lf 7852204085) (lf 1990887) (lf 7852204085) (lf 7852204085))) (node (node (lf 5301985311) (lf 129207314784459) (lf 3383707) (lf 5301985311)) (node (lf 120407194820747) (lf 16443482325) (lf 126458467762266) (lf 120407194820747)) (node (lf 129205167055019) (lf 16242262243) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416622745) (lf 3293443) (lf 12416622745) (lf 12416622745))) (node (node (lf 99516071190675) (lf 1695823) (lf 131951059927056) (lf 99516071190675)) (node (lf 2214846487) (lf 1794139) (lf 2214846487) (lf 2214846487)) (node (lf 97318524510375) (lf 1630362445917470794) (lf 97318524510375) (lf 97318524510375)) (node (lf 12685107381) (lf 3309863) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1105927) (lf 1745097) (lf 3490135) (lf 1105927)) (node (lf 101715094462601) (lf 123709085573265) (lf 1277980) (lf 101715094462601)) (node (lf 1482925) (lf 121510733389981) (lf 1482925) (lf 1482925)) (node (lf 16174686353) (lf 132506990543024) (lf 16174686353) (lf 16174686353))) (node (node (lf 918828891648401546) (lf 14564335817) (lf 3375473) (lf 918828891648401546)) (node (lf 50031738707979) (lf 133605361344659) (lf 123157785346106) (lf 50031738707979)) (node (lf 12416589993) (lf 123709823844560) (lf 12416589993) (lf 12416589993)) (node (lf 12416622741) (lf 1693423835615526968) (lf 12416622741) (lf 12416622741))) (node (node (lf 114361021636748) (lf 129207314768011) (lf 3506559) (lf 114361021636748)) (node (lf 8043618172539944263826) (lf 1540282755513466902) (lf 128657893703776) (lf 8043618172539944263826)) (node (lf 4094009387) (lf 1612345848116068390) (lf 4094009387) (lf 4094009387)) (node (lf 11584834534455804051498) (lf 3482023) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 2080579607) (lf 114912858300615) (lf 102264782405656) (lf 2080579607)) (node (lf 10671571094) (lf 12765570287405265141786) (lf 10671571094) (lf 10671571094)) (node (lf 11812593830) (lf 129207851638955) (lf 11812593830) (lf 11812593830)) (node (lf 12684992669) (lf 3522871) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 11208417415) (lf 6912860231) (lf 3490139) (lf 11208417415)) (node (lf 972878684850667656) (lf 132506252353737) (lf 119857371365406) (lf 972878684850667656)) (node (lf 3154436103) (lf 794719) (lf 3154436103) (lf 3154436103)) (node (lf 3959840787) (lf 64329148424243) (lf 3959840787) (lf 3959840787))) (node (node (lf 5301854225) (lf 14564270217) (lf 3309941) (lf 5301854225)) (node (lf 120407194837147) (lf 5973385299) (lf 1523770) (lf 120407194837147)) (node (lf 1400875) (lf 123709823844560) (lf 1400875) (lf 1400875)) (node (lf 1396149973103820838) (lf 1056881) (lf 1396149973103820838) (lf 1396149973103820838))) (node (node (lf 5570256915) (lf 6241787981) (lf 86871082516496) (lf 5570256915)) (node (lf 103914386186381) (lf 6510288969) (lf 128658296356966) (lf 103914386186381)) (node (lf 15906218155) (lf 1044962122311188646) (lf 15906218155) (lf 15906218155)) (node (lf 103916399648939) (lf 3408159) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 2080563219) (lf 13960339654) (lf 126454038577176) (lf 2080563219)) (node (lf 18144022470673) (lf 120960977617098) (lf 18144022470673) (lf 18144022470673)) (node (lf 62125695688745) (lf 129207784521898) (lf 62125695688745) (lf 62125695688745)) (node (lf 516143) (lf 3547567) (lf 516143) (lf 516143)))) (node (node (node (lf 900812294115631238) (lf 113812943986823) (lf 3514795) (lf 900812294115631238)) (node (lf 32437673631771) (lf 8855446076609772716176) (lf 131951999451166) (lf 32437673631771)) (node (lf 127005338443943) (lf 778319) (lf 127005338443943) (lf 127005338443943)) (node (lf 133603213598867) (lf 1099011914909499570) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 5301985291) (lf 50033081278475) (lf 3187075) (lf 5301985291)) (node (lf 120409073885339) (lf 14295916693) (lf 128656685744206) (lf 120409073885339)) (node (lf 102816082665643) (lf 194621209362531) (lf 102816082665643) (lf 102816082665643)) (node (lf 1515577) (lf 3187075) (lf 1515577) (lf 1515577))) (node (node (lf 14161207443) (lf 14832771277) (lf 119856431841296) (lf 14161207443)) (node (lf 990895282651824268) (lf 6510288921) (lf 1917034) (lf 990895282651824268)) (node (lf 15906349229) (lf 132506789404841) (lf 15906349229) (lf 15906349229)) (node (lf 103366643826842) (lf 3178789) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 188423) (lf 53331750412305) (lf 86871887822876) (lf 188423)) (node (lf 53328528793617) (lf 1810525) (lf 53328528793617) (lf 53328528793617)) (node (lf 11879702697) (lf 132507057873069) (lf 11879702697) (lf 11879702697)) (node (lf 12617973936) (lf 3244363) (lf 12617973936) (lf 12617973936))))) (node (node (node (node (lf 1204359) (lf 630857) (lf 3359063) (lf 1204359)) (node (lf 86871620378758) (lf 123709085573321) (lf 126454307012636) (lf 86871620378758)) (node (lf 160532187676712) (lf 123709890977997) (lf 160532187676712) (lf 160532187676712)) (node (lf 16174686381) (lf 132506789224625) (lf 16174686381) (lf 16174686381))) (node (node (lf 13624369291) (lf 14027399367) (lf 3391851) (lf 13624369291)) (node (lf 32437673615371) (lf 12470512453668838203410) (lf 1425454) (lf 32437673615371)) (node (lf 11879653543) (lf 106390194929471084095537184) (lf 11879653543) (lf 11879653543)) (node (lf 12416622771) (lf 1982694) (lf 12416622771) (lf 12416622771))) (node (node (lf 5436088337) (lf 129207314800843) (lf 3408255) (lf 5436088337)) (node (lf 120409073901723) (lf 14832803989) (lf 131956025983066) (lf 120409073901723)) (node (lf 129204361715851) (lf 1892455) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416524441) (lf 3326211) (lf 12416524441) (lf 12416524441))) (node (node (lf 117108525703317) (lf 5436465223) (lf 1179664) (lf 117108525703317)) (node (lf 2080595991) (lf 51133398278171) (lf 2080595991) (lf 2080595991)) (node (lf 96768768688294) (lf 1630362445917274154) (lf 96768768688294) (lf 96768768688294)) (node (lf 12685107373) (lf 3522863) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 581639) (lf 1745101) (lf 3359067) (lf 581639)) (node (lf 828746454143238280) (lf 132505178595473) (lf 95668115193886) (lf 828746454143238280)) (node (lf 12081004712) (lf 123709890928797) (lf 12081004712) (lf 12081004712)) (node (lf 8855234388183685070992) (lf 132506722107568) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 918828892453707914) (lf 15638077641) (lf 3457393) (lf 918828892453707914)) (node (lf 87421711769747) (lf 119860996235410) (lf 126456320278586) (lf 87421711769747)) (node (lf 15637815465) (lf 15101296856) (lf 15637815465) (lf 15637815465)) (node (lf 16443187381) (lf 1056831) (lf 16443187381) (lf 16443187381))) (node (node (lf 114361021636744) (lf 981897982156300426) (lf 3539327) (lf 114361021636744)) (node (lf 8043618172539944263818) (lf 1540282755513368598) (lf 131956428636256) (lf 8043618172539944263818)) (node (lf 4094042157) (lf 1612345298024710182) (lf 4094042157) (lf 4094042157)) (node (lf 11584834534455804051482) (lf 3514795) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 2080579607) (lf 114363102478534) (lf 113259898847256) (lf 2080579607)) (node (lf 1302682) (lf 121510733439131) (lf 1302682) (lf 1302682)) (node (lf 11745444006) (lf 129758144512202) (lf 11745444006) (lf 11745444006)) (node (lf 851282596235411612) (lf 3391803) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 13355901063) (lf 6912794631) (lf 3318163) (lf 13355901063)) (node (lf 972878684850651272) (lf 123709085524113) (lf 123155906297886) (lf 972878684850651272)) (node (lf 6912598055) (lf 778331) (lf 6912598055) (lf 6912598055)) (node (lf 7718002739) (lf 1666395090623021106) (lf 7718002739) (lf 7718002739))) (node (node (lf 5301985297) (lf 1663051) (lf 3252619) (lf 5301985297)) (node (lf 102814874558611) (lf 6241820755) (lf 119860592590926) (lf 102814874558611)) (node (lf 32438747504683) (lf 1859683) (lf 32438747504683) (lf 32438747504683)) (node (lf 1396149973103820822) (lf 1056865) (lf 1396149973103820822) (lf 1396149973103820822))) (node (node (lf 5570453523) (lf 14027432139) (lf 95667175669776) (lf 5570453523)) (node (lf 121508719730837) (lf 794713) (lf 131956831289446) (lf 121508719730837)) (node (lf 12685025453) (lf 1908841) (lf 12685025453) (lf 12685025453)) (node (lf 103916399583387) (lf 3440927) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 188435) (lf 13893189830) (lf 128653061865496) (lf 188435)) (node (lf 53328528793629) (lf 120960977617050) (lf 53328528793629) (lf 53328528793629)) (node (lf 62125695688721) (lf 1941613) (lf 62125695688721) (lf 62125695688721)) (node (lf 516127) (lf 3178821) (lf 516127) (lf 516127)))) (node (node (node (lf 221195) (lf 127007486173319) (lf 3309923) (lf 221195)) (node (lf 50029859676187) (lf 1728595) (lf 133051511095326) (lf 50029859676187)) (node (lf 127005338427527) (lf 778271) (lf 127005338427527) (lf 127005338427527)) (node (lf 102266662445202) (lf 2007157) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 3154370567) (lf 12175256455500821782538) (lf 3219847) (lf 3154370567)) (node (lf 102815008776339) (lf 14832836821) (lf 131955220676686) (lf 102815008776339)) (node (lf 129204361732267) (lf 194621209395299) (lf 129204361732267) (lf 129204361732267)) (node (lf 466997) (lf 3195139) (lf 466997) (lf 466997))) (node (node (lf 14161240211) (lf 15906513101) (lf 123154966773776) (lf 14161240211)) (node (lf 1302559) (lf 123709622493337) (lf 1966192) (lf 1302559)) (node (lf 1433647) (lf 128108541313192) (lf 1433647) (lf 1433647)) (node (lf 103366643761306) (lf 3309861) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 87421443301523) (lf 62127843434513) (lf 102265050841116) (lf 87421443301523)) (node (lf 18143888220177) (lf 53332555817045) (lf 18143888220177) (lf 18143888220177)) (node (lf 97318524493969) (lf 130307833036972) (lf 97318524493969) (lf 97318524493969)) (node (lf 12617973936) (lf 3490127) (lf 12617973936) (lf 12617973936))))) (node (node (node (node (lf 1204363) (lf 178126521466952) (lf 3408215) (lf 1204363)) (node (lf 86871553228934) (lf 114912858284177) (lf 128653330300956) (lf 86871553228934)) (node (lf 1417385) (lf 123709890977949) (lf 1417385) (lf 1417385)) (node (lf 11879653521) (lf 132506990739664) (lf 11879653521) (lf 11879653521))) (node (node (lf 13624500363) (lf 14564270279) (lf 3457387) (lf 13624500363)) (node (lf 50031738740763) (lf 133605361361107) (lf 113262180548666) (lf 50031738740763)) (node (lf 12416524455) (lf 106390194929471084095471648) (lf 12416524455) (lf 12416524455)) (node (lf 12685058227) (lf 1693423836420964440) (lf 12685058227) (lf 12685058227))) (node (node (lf 114908697043081) (lf 120410416439435) (lf 3441023) (lf 114908697043081)) (node (lf 120409073868939) (lf 5973270551) (lf 1785946) (lf 120409073868939)) (node (lf 837765199746654346) (lf 1612345848116297798) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 101716906541208) (lf 3350935) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 954862087519248530) (lf 5302214727) (lf 85772107743256) (lf 954862087519248530)) (node (lf 86441664369572614550798358) (lf 12765570287955625000986) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96768768688294) (lf 1630361895557480490) (lf 96768768688294) (lf 96768768688294)) (node (lf 12685107357) (lf 3309875) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 10134560903) (lf 14228750536) (lf 3391835) (lf 10134560903)) (node (lf 972861642219094152) (lf 132506252353741) (lf 102265185058846) (lf 972861642219094152)) (node (lf 1368103) (lf 123709890863261) (lf 1368103) (lf 1368103)) (node (lf 1466419) (lf 1085497268139327664) (lf 1466419) (lf 1466419))) (node (node (lf 2080514055) (lf 14027399305) (lf 3482023) (lf 2080514055)) (node (lf 87421711769739) (lf 133055135768722) (lf 128655343566906) (lf 87421711769739)) (node (lf 12416524425) (lf 15101296848) (lf 12416524425) (lf 12416524425)) (node (lf 12685058197) (lf 778303) (lf 12685058197) (lf 12685058197))) (node (node (lf 5570224147) (lf 1053955576194228362) (lf 83572547584016) (lf 5570224147)) (node (lf 8043618171440365453450) (lf 1540282755110715414) (lf 133055940280416) (lf 8043618171440365453450)) (node (lf 11879686315) (lf 128108608413863) (lf 11879686315) (lf 11879686315)) (node (lf 11584834534455803985946) (lf 3547567) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 204823) (lf 114363102478534) (lf 119856968712216) (lf 204823)) (node (lf 1302678) (lf 121510733373595) (lf 1302678) (lf 1302678)) (node (lf 1450033) (lf 129758144512170) (lf 1450033) (lf 1450033)) (node (lf 516155) (lf 3522875) (lf 516155) (lf 516155)))) (node (node (node (lf 13356032135) (lf 12027736546106405347334) (lf 3375457) (lf 13356032135)) (node (lf 1269787) (lf 132506252353681) (lf 126454441230366) (lf 1269787)) (node (lf 10847144907794660253702) (lf 6376087631) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11289920815357093109778) (lf 16443662547) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 3154370571) (lf 50033081294923) (lf 3375481) (lf 3154370571)) (node (lf 102814874558603) (lf 14564368595) (lf 123159127523406) (lf 102814874558603)) (node (lf 32438747488267) (lf 63229100089443) (lf 32438747488267) (lf 32438747488267)) (node (lf 1396149973103722518) (lf 8657969249) (lf 1396149973103722518) (lf 1396149973103722518))) (node (node (lf 10134659219) (lf 14832738507) (lf 102264245534736) (lf 10134659219)) (node (lf 990878240020267148) (lf 6510288921) (lf 1884262) (lf 990878240020267148)) (node (lf 15906250925) (lf 7584161895) (lf 15906250925) (lf 15906250925)) (node (lf 102816351084699) (lf 3490079) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 2080563207) (lf 1712209) (lf 131951596797976) (lf 2080563207)) (node (lf 18144022437905) (lf 120960977551514) (lf 18144022437905) (lf 18144022437905)) (node (lf 11879702701) (lf 62129722712109) (lf 11879702701) (lf 11879702701)) (node (lf 4228243487) (lf 3211591) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 352267) (lf 126457260597382) (lf 3342691) (lf 352267)) (node (lf 50031738724379) (lf 6107603027) (lf 1294366) (lf 50031738724379)) (node (lf 126455112851590) (lf 1843297) (lf 126455112851590) (lf 126455112851590)) (node (lf 3825639475) (lf 1675403390463148084) (lf 3825639475) (lf 3825639475))) (node (node (lf 5301854215) (lf 120410416455883) (lf 3416479) (lf 5301854215)) (node (lf 120407194820755) (lf 16443449557) (lf 1687630) (lf 120407194820755)) (node (lf 129204227498123) (lf 15705358563) (lf 129204227498123) (lf 129204227498123)) (node (lf 466985) (lf 3227907) (lf 466985) (lf 466985))) (node (node (lf 7748434236364146507923) (lf 14027432077) (lf 126453501706256) (lf 7748434236364146507923)) (node (lf 18144022454295) (lf 123709622395033) (lf 1982578) (lf 18144022454295)) (node (lf 3154468903) (lf 131957033337000) (lf 3154468903) (lf 3154468903)) (node (lf 102816283967642) (lf 3326245) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 87421443301511) (lf 62128917192721) (lf 113260167282716) (lf 87421443301511)) (node (lf 53328528777241) (lf 53332555817037) (lf 53328528777241) (lf 53328528777241)) (node (lf 11879702673) (lf 131957301805228) (lf 11879702673) (lf 11879702673)) (node (lf 1540280) (lf 3277139) (lf 1540280) (lf 1540280))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9c2270c22b041d 0x1322271c275044a 0x29c25544e586ae 0x130c05384ac89cf) (w 0xf4422083b089d3 0x1106221844087a3 0xca4275c3b1082e 0x108e1e5842289db)) (q (w 0x110421b44ef869a 0xbca278c3b10883 0x95427044f3848a 0x9ca27bc27309eb) (w 0xa1c10744f984aa 0xf3c1ec42838506 0x13ee0a1816c850f 0x9ca27ec11502c1))) (q (q (w 0x112c1d844ff84ee 0xec41e7844c8a03 0x9ca1ecc3d90a07 0x16407645058422) (w 0x1fc077450781de 0x13de27b82748a13 0x9ca285c19b0011 0xd3c1ae450d8516)) (q (w 0x6940ce434f8452 0xcbc15b84f48a1f 0x13d617b82f5065a 0xcc2288c1c30219) (w 0xa24198451385be 0x145e0dd80948a2b 0xcc220cc41b0831 0x106c1fe45198526)))) (q (q (q (w 0xfa61e483e887fb 0x103620b84430819 0xfb61e9843f07d9 0x146e05680af0011) (w 0xc1428ec285041d 0x111e22383b08a3f 0x802281c50307d5 0x714288452182ae)) (q (w 0x33400380ca8a23 0x336140820e8197 0x22291c31d093d 0x149e05f85258186) (w 0x1012204c4390811 0xf92202c4370886 0x5dc10043e5879e 0xf361e683d68887))) (q (q (w 0x12821ebc0c101d9 0x14a628881f302ee 0xf7a295c3f5040d 0xbda1e3c105078e) (w 0x1f407543df848e 0x22297c0bd0a5b 0x7f2298c0c1017a 0x10fc20745338302)) (q (w 0xd2a203c4070a6b 0xa2426e45378842 0xf2429b4539897e 0x9c412b832e8793) (w 0x61410045378502 0xb1406a80668a77 0xd2a02bc057035e 0x8b41ae406786ae))))) (q (q (q (q (w 0x112a06ac38b0712 0x8c41c6444b8836 0xf2c216453d8456 0x10b612e837e8797) (w 0x6b40e3812b0401 0x1fc03e85248a7f 0x9ca292c0ef01da 0xc4c2684541843a)) (q (w 0x41c08581c68a87 0x151e0b7816a8a8b 0xdf2218c4390861 0x9761c6838904ba) (w 0x45426145498262 0x15360d481ec8a97 0x5a22a7c0c501d9 0x10ec1dc45518276))) (q (q (w 0x41400083db0877 0x1556119801a8aa7 0x21b1c23506c5 0x87a1dcc3bb0772) (w 0x2cc07643bb844a 0x15660e081b68aaf 0x5ac0b681770291 0x15760f081fe8ab7)) (q (w 0x9c22afc01504e5 0x5221ddc2750776 0x7b40fe4561829e 0x158e08381090312) (w 0x3aa1e7c3cf07dd 0x5407743ef80b6 0x159e08a834c8acb 0x15a6011802506e5)))) (q (q (q (w 0x5a22b5c24504e9 0x8c076456d8286 0x109e21784268adf 0x5560a8815502d1) (w 0x47a217c12502d1 0x5a40b681250026 0x15c6011816c824b 0x10fc21245738ab6)) (q (w 0x15d600980ee884b 0x72a0bec17d02d5 0xc0c28f4577879e 0x15e619683310a3f) (w 0xbe2195c2890655 0x10e4210457b848a 0x10e6182820e8843 0x83a2bec2bd041d))) (q (q (w 0xc0c21c457f844e 0x16060a2816c8873 0xcc42c1c22704e5 0x33614280cc8b0b) (w 0x10b6216815b0a41 0x148610181a90401 0x636084810b031a 0x81c000843b07e9)) (q (w 0x6740d381fe840f 0x64c2a9419d8a1e 0x6c41d043f58322 0xe8615c832c8363) (w 0x8040ff812b038d 0x143e149820e8877 0xcb22c3c0c301d9 0xb842c4c33104b6)))))) (q (q (q (q (q (w 0x12d22c5c209041a 0x7722c6c31b062a 0x8ac196458f83ca 0xadc1794591865e) (w 0x165611683308b27 0xbd2136c24504d9 0x39a2cbc2f904ae 0xf4a2ccc31d00da)) (q (w 0xa4419743d3887e 0xec422083a8887f 0x110627583248753 0x81a275c5350889) (w 0x73a11bc2370476 0x8ee04d859907da 0xbd41798025049d 0x1666130837c87db))) (q (q (w 0xe222cdc0c503b5 0x7c4073459d8312 0xf4c207459f814e 0x103e16e820e87a7) (w 0xd541c645a185be 0xa3e147850e8b47 0xe341c381570b31 0x7c404d80e6870f)) (q (w 0x113c07984668a1f 0x10be217816c8b4b 0x6a2d3c23504e1 0x2c4076412f825e) (w 0x140e28181b48b53 0x80a2d5c3d901cd 0x112c20545ad830e 0x16be166844b8762)))) (q (q (q (w 0xec21ecc3d90b3d 0x7d42d74445888a 0xa2413845af80f2 0x102e20d840a8b63) (w 0xdcc2d9c15306fd 0x15a62b480ec8b6b 0x7442dbc3cf0899 0xfcc1f541d18762)) (q (w 0xfce29880ec87d7 0x16e603781c10a05 0x6241c681310405 0x16f60dd81fc8b77) (w 0xc9a2dfc3eb0371 0x1e40734327881a 0x17061248270881b 0x83c066824104e1))) (q (q (w 0x90c18282f28b87 0x171e03480ee8b8b 0xec22e4c0a705d1 0xa7c11b44498892) (w 0x104e20d8412846f 0x123220dc5b70761 0x7bc25045b783ea 0x106e20d81cc8b97)) (q (w 0xb9a2e6c1e103f9 0xcc2173c3b109d6 0x13ca275c32f057a 0xa6c13945cf8606) (w 0x79c0ed429b802a 0x6c616181b08ba3 0x1032161c3190b3d 0xc34196440d83ea))))) (q (q (q (q (w 0x7c60f8823a8b3f 0x211dc3c30001 0xef400043c3878a 0xefe1df8000877b) (w 0x412000c3c10001 0xf7408243c187b6 0xec622683b0820b 0xefa1dec43d0779)) (q (w 0x10a400043bf886a 0xf1620a84008003 0xf0a11dc4150475 0x4a41a743c387e2) (w 0xf6e18e840c869f 0x16ba0f8c0f103e1 0xadc19643dd863a 0xcc25143f18572))) (q (q (w 0xf9a200c48d08aa 0x8fc13843e78476 0x105604b80ec881b 0x802057c0af01d9) (w 0x16c156442983d6 0x10f61e1841e886b 0x100a226c30f087d 0x1406744558786)) (q (w 0x128e0dd85cc891b 0xdb22d7c25505e5 0x8442b545b58b6a 0x6140f282008b9b) (w 0xf0c1fc82168ba7 0x16d612285b487f3 0xe7a2eac18b0401 0x68e1d383ab0346)))) (q (q (q (w 0xa921cfc1bb0ab9 0x13e16482cd009e 0x90e1bc824306d9 0x7721bcc18b0405) (w 0x17415740b7816e 0xa3c19743a785ee 0x176610982c88baf 0x7fc04980570129)) (q (w 0xc2c184820e80af 0xdcc13085b28127 0x564025430b86da 0xaf412d84e08b67) (w 0xe9e1d382f289c3 0x112e22582a10bb1 0xe9a2ecc25b041d 0xc2e2da830b041a))) (q (q (w 0x13ca2edc24504e1 0x8fc1d345dd856e 0x81610282168bbf 0x9d210bc153028d) (w 0x91418545e1846a 0x177615e85dc8617 0x3b22f1c2570af9 0x179e13a85e5804a)) (q (w 0xbd22f4c2d50651 0xd5c1a442a98552 0x86e10d82728bd7 0xb222f6c2a10595) (w 0x13c41d545ef8542 0x17c628581da89e3 0x17ce1d1833f0735 0xd7a2fac3cf039d))))))) (q (q (q (q (q (q (w 0xdc22fbc231025a 0x5fc0b54371828a 0x17ee14682708bf3 0xc3e187830d041d) (w 0x69e0ee81a703bd 0x59a2fec0bb03b9 0x2fc29645ff8302 0x180e15b82ac8c03)) (q (w 0x1816217811f02d9 0x5aa303c01702d9 0x17417946098302 0xadc17a460b85ee) (w 0xadc21a460d857a 0xcfc1cd83a4886b 0x9d412a82508c1f 0x101c164461184e6))) (q (q (w 0x6640ec440785d6 0xdbc12c824c8c27 0xa2c197461586e6 0x18660e282028c2f) (w 0x70c0ff4187830e 0x10a230ec1e90c37 0x66c0ed44298306 0x9cc12b857e8337)) (q (w 0x185c275857f84e2 0x7a40ff461f8662 0x3640ac802a8c43 0x86410740d781ae) (w 0x866080847a82b3 0xbe417b82b90bb1 0x52e0a585528bb3 0xdb22a9c18102d1)))) (q (q (q (w 0x176210bc373042e 0x89613a8271044a 0x6ca2ecc3e502c1 0xae41574623832a) (w 0x189608a84c8855f 0x3322d1c2770b45 0x189e1968331061a 0x3bc03e807f0011)) (q (w 0x187e145861e8c53 0x3b2315c315098d 0xaf42bf462d819e 0x5b2317c4e10aff) (w 0x54004463186a2 0xdbc12c83728c67 0x12f401a846284b3 0xd402184528c6b))) (q (q (w 0x124401884588c6f 0x9f41c146378c6e 0x18ee02184948c73 0x11fa31ec0790595) (w 0x18fe25384910136 0xec2320c37b06dd 0xc9c17445778aee 0xc9e1d783ad0602)) (q (w 0x5ec321c1770219 0x172e0f985ca8c8b 0x70c10081e50219 0x5a22e5c5cb038a) (w 0x434323c20102a2 0x172e0e281c30b96 0xc9a324c0c10011 0x1424324464b8472))))) (q (q (q (q (w 0x7140e186428c93 0x7cc2db46438b96 0x193628480088b6f 0x14bc2db864903b9) (w 0x190c2db810d029e 0x172c0fc81ef0a52 0x5aa0fcc1c50386 0xc9a294c12b024e)) (q (w 0x772193c23904f6 0x6a40ec452f82aa 0x4ac09381668b6f 0xae615c82ac8b97) (w 0x16da297c13b0a5d 0x9fc25e45b7834a 0xc04245427f84f6 0x190e01a84a68603))) (q (q (w 0x9a219dc41f0675 0x15cc07642698472 0xd7c2fb85948c93 0x71c0d482010302) (w 0x14a40e345958262 0x172c01181488c9f 0x754100465181da 0x9e4325465382d2)) (q (w 0xbe42cb824e8c97 0xc0618084c68b2f 0x195619685890621 0xb232bc1f30949) (w 0x97e024804d04be 0x11e232cc1e303fd 0x4640b5465b8a12 0x197608e816c8233)))) (q (q (q (w 0x7e410186590c89 0x196c0fa81f988d2 0x7e432b46598cae 0xf5c00441f983ea) (w 0x2f605e80ec8cb7 0x2f432c865b03f1 0x15d427d41f983f2 0x13ee00984fa8cb3)) (q (w 0x195c26d86590011 0xe9232cc0ed0182 0x101a32dc34306a6 0x183c26b829d0426) (w 0x13442ca865b0746 0x122c25f8239064e 0x7e40448657075e 0xa62193c1ff06c2))) (q (q (w 0x162c19886550416 0x196c21a85f2875f 0x7e40448595075e 0x7fc32b818102fe) (w 0x40c16d8326875f 0x192a193c4d103f2 0x117422c846301fe 0x131c1d7832708a2)) (q (w 0x3bc00a80130c22 0x30404b85a903f2 0x19641b080ed018a 0x6b40d2818102fe) (w 0x195c32281e303fe 0xc9e32b80ed0ca6 0xc9c0fc80890105 0x165a044c0bd01de)))))) (q (q (q (q (q (w 0xc4205ec00707de 0x13420fcc2090416 0x7e42c843118602 0x7d4044849e83f3) (w 0xe6c17682b88113 0xc9e08e816a85db 0xa461488295041d 0x19021d7c01302d5)) (q (w 0x8e417443ef827a 0x10d6118835e880f 0x13422cac28b04e1 0x13bc2244597876a) (w 0xb6423544ef866e 0x1906116835e8b53 0x11c2325c15b01a9 0x592329c2d505b2))) (q (q (w 0x4f40b441658266 0x8242d085188cab 0x6240c2810c8caf 0x4b4094816a8cb3) (w 0x82412884e28253 0x196e18384f4825b 0x172232fc00f0035 0xc7431e43198632)) (q (w 0x172618a85ec863b 0x2f2225c3170895 0x1404240bd817e 0x9c12640818102) (w 0x17ba042c36d06de 0xbbc128424d862a 0x3d42454315804a 0x14064436d89a2)))) (q (q (q (w 0xbec17a40058006 0x17b619b83488193 0x892246c0030919 0x15140fe45ef848a) (w 0x12fc13d846483fb 0x9c0a981488c7b 0x8241be415386d2 0xda60a481688413)) (q (w 0x135a1a5c2130695 0xd721bec4bf0426 0x4b410f42098412 0x9c1dd412d8c22) (w 0x19862f1832e86bb 0x9ba331c35709ad 0x9f425b4665846a 0x914271466788ba))) (q (q (w 0xdbc12c837e89c7 0x19a61ab84d284b3 0x19ae00182490775 0x133e26785c90981) (w 0x123a336c1810ad9 0x432337c1ef0112 0x18dc200467183c6 0x15460bb85508803)) (q (w 0xdba339c2d90b91 0x9720abc25902ae 0xa7406442098412 0x6d60ca81b48193) (w 0x120233ac1150971 0xc1dd46778136 0x190e32184568cf3 0x59233bc0a70ced))))) (q (q (q (q (w 0x3fc2274165821e 0x84015467b8202 0x13b233ec0db01b2 0x7bc311467f876a) (w 0x1a0600183688c47 0x1a0e04f80a708f5 0x1172342c09d08f9 0xec2343c0f701f2)) (q (w 0xa341c645d98bb2 0x58400f814a8d13 0x52e0f7841a803f 0x12da0b0c143085d) (w 0x64c0dc441b8c76 0x1a2e0ab81688c77 0x134a267c40b099d 0x5fc10044d3822a))) (q (q (w 0x7bc04484a68d1b 0x60e0c182008d1f 0xdca10dc0cd0435 0x6f41e346918496) (w 0x2b429641bd837e 0xf1e12285b0815b 0xec2296c2970715 0xa2c19845b18bea)) (q (w 0xcb418682908beb 0x11342d086938662 0x1a5600b8610889b 0x1a5e0b686050006) (w 0x103234cc1ab0cf9 0x16842bc440d8502 0x1a7608781668d37 0x177e10683050bbd)))) (q (q (q (w 0xee234ec1510d39 0xa042d0407780ee 0x23400885548d3f 0x460d481af0122) (w 0xa4206dc2c101b5 0x6be196832f05ba 0x80a2aac1950295 0xd5434446a18a52)) (q (w 0x14f4130820e8d47 0x62c35142618716 0x1a260c586888a7b 0x4460df81110365) (w 0x1da0d9c0e50371 0x1984138407180e2 0x7bc09c857680ef 0xf401b823a8aef))) (q (q (w 0x1a8e14b832e8cc3 0x1a9613b82d10661 0xbb2130c2bd04c1 0x89202ec39b00ba) (w 0x72a176c3730046 0xc1c19743738272 0xd962d383648d4f 0x127a0cbc3e7032d)) (q (w 0x50405b43e78062 0x169e02184be816f 0x65a354c033096d 0x5e40b4419780a2) (w 0x159e109856682f3 0x1142355c03108c5 0x18f42f446ad8062 0x116413c84628bd3)))))))) (q (q (q (q (q (q (q (w 0x1bc234427f84fe 0x9e427646af80f2 0x1ace021849a8d63 0x123e2538043091d) (w 0x1ad6021863f0b55 0xd2a35bc03108ad 0xb14047434b822a 0x6640ed42bd857a)) (q (w 0x65415083948d73 0xe240ad825c872b 0x2a4055823a8713 0x2ae0a7810c8153) (w 0xd2a0a7c1150bd9 0x3ec22846bb86ae 0x1acc25e46bd81ea 0x1af410c84528d67))) (q (q (w 0x12f40ba84588433 0x1194019849e82eb 0x3cc2414459897e 0xf9e1f384648d7b) (w 0x126a0c1c1e50305 0x3d423346ab8d56 0x3fc23d46bf81f2 0x1ad207fc6bf08d2)) (q (w 0x84c26a46b583e6 0x119c08184508d7f 0xb6c23c44678cf6 0xb6c31e832885b7) (w 0x3ec08184688c7b 0x114c07c844e8cf7 0x40c23c467b8cf6 0x7a408646c188ca)))) (q (q (q (w 0x29c26346c383d6 0x29c22b46c58966 0x1b1e073803108b6 0x972364c35709e1) (w 0x1b2e083818906b6 0x120210bc245042d 0x122366c50f0586 0xd425c40218042)) (q (w 0x15bc0a3404988be 0x15be01283ba828f 0xc5229dc1eb0a75 0x7bc0e6431584ae) (w 0x73e0f781ce839b 0x9a20e5c1ef0395 0x4240084269862e 0x4260f781d08023))) (q (q (w 0x19420e8c1ef0b61 0x82c10d45b1820e 0xc4e18985e88437 0x6d20d9c1f70365) (w 0x7cc08841b583de 0xc5e18b84068223 0x11aa1b9c1ef06e5 0x1ada203c4570206)) (q (w 0x1b428745e98136 0xcc427582e08ca3 0x1b3e2c582990d6f 0xcb229cc0350a71) (w 0x11ba06dc30d01b6 0xc36249845b01ee 0x11a2368c0f708a1 0x3c424545a58b4a))))) (q (q (q (q (w 0x79c2fe46d3893e 0x1b562d083308bfb 0x6bc18183050522 0x169407886d0835f) (w 0xcb416e85d68da3 0x160e2c186b68daf 0xb342e482130985 0x160e2c183308db3)) (q (w 0x12aa12cc15b04b1 0xcc25c46db85aa 0x82406a46dd88be 0x117435e849481ab) (w 0x194424b42098432 0x19462568473090a 0x110a35ec2d509a1 0x3c4241444383d6))) (q (q (w 0x19560bb86548dbf 0x114a014c2350051 0x1b442d2847b01fa 0x78409981ca81fb) (w 0x1aa6354845c8b4b 0x80a368c03308ad 0x43c2ad46e182f6 0x125c28784848dc7)) (q (w 0x1b960a1868a8a1f 0x1b9e25383d90969 0x15aa348c1450d21 0x2fc15446e9843a) (w 0xf7e06183de8553 0x6d2375c5af07d9 0xfb2376c0690376 0xcba1f6c20d054e)))) (q (q (q (w 0x1bbe2c685430872 0x11b218dc31b097d 0x1dc19846f185b2 0x150a03bc6ef0a86) (w 0x16162c680770b0a 0x9ba2c6c1270405 0x161429180ed05de 0xcc411385910636)) (q (w 0x150a03bc0770a86 0x5043024585865a 0x141c04180ee8ddf 0x1bd62c385228de7) (w 0x1bd4127c255049d 0x956315807705ee 0x15322c3c5870011 0x1bd610182010a8a))) (q (q (w 0x96c181851d0635 0x96e31580770a86 0x164415b850905c1 0x2fc06180090b0a) (w 0x148c2a186eb04aa 0x95612d862b00ee 0xafc30782a90339 0x16141d182e1056e)) (q (w 0x150c12a82850a46 0xafe12d862b00ee 0x150c03b82810d35 0xafe12a862b057e) (w 0x17dc041801306a5 0x2cc13586f501de 0xadc30682a905e6 0x148c2c283a505c2)))))) (q (q (q (q (q (w 0xa14144825b0c56 0xd0c03b854304aa 0x103c2c2426b857e 0x954142828104b6) (w 0x153c135854300ee 0xfb212ac62b0a46 0xa9c2e7425b8872 0xa1412a862b0b86)) (q (w 0x9ae03b85430636 0xf7c30586e90011 0x9142da83410872 0x954291826b0c56) (w 0xc6c14282890502 0xf4403bc0770a86 0x9ae1d984dc84ab 0x136c25f8317098d))) (q (q (w 0xaa60e08474850b 0x1dc1ec803308b5 0x125215bc0770dce 0xafe33d84710d0e) (w 0xc3a170c415062d 0xa5419843038a32 0xc5e0578008852b 0x1b8218dc151028d)) (q (w 0xf7e08683d1838a 0x126a207c61d0886 0x129213cc49104f2 0x45422f45198c86) (w 0x66409d810c8a3b 0x150e05b85f08a47 0x148e0ee852303b5 0x2dc2a180b50011)))) (q (q (q (w 0x150e0a08008816f 0x111a014c13f0051 0x63421d413f80ee 0xb9e03b82e6831b) (w 0xb22073c07701cd 0x1dc19442c980ee 0xc9603b83248653 0xc8a174c07705d1)) (q (w 0x1dc166432380ee 0xb3e03b82ce859b 0xbaa165c0770595 0x1dc22042eb80ee) (w 0x110603b85028877 0xea2223c0770b71 0x1dc1d843a980ee 0x111603b84448763))) (q (q (w 0x1122280c0770a01 0x1dc084444980ee 0x13e03b804e8213 0x13b2281c0770b55) (w 0x1dc27744ed80ee 0x52e03b814a89df 0x15da2c2c0770cfd 0x1dc2ec457780ee)) (q (w 0x74603b81d08b57 0x1b222aac0770aa9 0x1dc36c45b580ee 0x173e03b86cc8b73) (w 0x19422ecc0770d8d 0x1dc31e45f180ee 0x13c603b84f08bef 0x1ac2305c0770d69))))) (q (q (q (q (w 0x1dc1ec460d80ee 0x1de03b850e87b3 0x1292287c40b0599 0x16641c7460f8086) (w 0x12121c7c1070256 0x11cc256849703e2 0x39c161868483e3 0x18ae13083308b33)) (q (w 0x81e15a8053040d 0xc8a31ec1310219 0xed416a85010832 0x194603e80088c87) (w 0x10a431085ad0219 0x16b60c482608853 0xcc42d685b30219 0xa5c35185d50a42))) (q (q (w 0x4222d9c18b0b5b 0x89c136467b8272 0x50c302422b8456 0x19fe15082e684db) (w 0xd721e9c3d305d5 0xb3a0a4c1490006 0x1664254435d8542 0x4f40bc45998b9e)) (q (w 0x5e620582ce827b 0x99e1758267059d 0x7722e7c28d0715 0xc3c36b468583ce) (w 0xd6c1c646878cae 0x1ac6213844886b7 0x9c4139823f02b1 0x60c28841598506)))) (q (q (q (w 0xfb42c8820e8507 0x14021f6c617087e 0x7041d443fd87fa 0xa8411c82ea887f) (w 0x12442498499093a 0x7fc09580aa8473 0xd0c1a940ab8402 0x4a4320412b8746)) (q (w 0x18121c2c353070a 0x143c28044998c62 0x10e2287c213093b 0x1ac41b342938526) (w 0xb3403c849286cf 0x15fc197424d849a 0xb7c2f186168c63 0x120418c847c8bc7))) (q (q (w 0x178c2fa447b88f6 0x29c25845958b2a 0x66405544c5898a 0x76c0d882f48333) (w 0xec20d8c399072e 0x65408443978b7e 0xe660e0844e8213 0xb3416782b30549)) (q (w 0x145631885148b7f 0xf62176c24505d9 0x2aa2f1c1ef00d6 0x15f2318c1ff034a) (w 0x8ce04680910466 0x11ca130c4e104c1 0x138624b84c901f2 0x102421d80c90595))))))) (q (q (q (q (q (q (w 0x84c1ae40c9827e 0x15f62dc84b486bb 0x9fe13f86670999 0x80a1ecc1ef07b1) (w 0x8c24c45b982fe 0x3bc02c80150012 0xb3224cc27501da 0x1ac616b866780de)) (q (w 0x2224cc4990cdd 0x1ad612485758aea 0x3bc01280130011 0x7a434c46c781da) (w 0x90407680cf0c42 0x5b40138561048a 0x5fc32281770d8e 0xd5c25642418a0e))) (q (q (w 0x9dc1c1835506a6 0xdac1e580150abe 0xba40b6841101de 0xc5425480090d6a) (w 0x3b404b82ef004a 0x12c412082fb0a0e 0x8d41d6816f0302 0x15d40b5402583de)) (q (w 0x141c0128169004e 0x1a3c33784990112 0x9404484a0804b 0x15ba012c1ef03e6) (w 0x7d401242418006 0x7d627c8274804b 0xc92177c2890a29 0x7cc27e431585aa)))) (q (q (q (w 0x7de0fb85d8864b 0x16d21aac131071d 0xedc306438f8766 0x6c60d8839a875b) (w 0xe2a1d9c1770c8d 0xede0c2820102b6 0xca21e5c0f30901 0x1b7c23842db85b6)) (q (w 0xf44270441181fe 0x2161bf80848903 0x11c40e0806b0881 0x1b14142406b892a) (w 0x78406c437f893e 0x12d405384a681b3 0x178c23644998922 0x13e60cf81968943))) (q (q (w 0x124425a84a1094d 0xb2610982c88943 0xabe17b82af05f1 0xbde15f861d0411) (w 0x11ca17cc6bf0979 0x11ce16482cb00de 0x9ca15fc3d1057d 0x1864086434f869e)) (q (w 0x1a0c23e44fd8cb2 0x19dc2548515813a 0x118407984868ac3 0x121e03c850288c3) (w 0xd6a2b7c13903a1 0x1904198435b8312 0x6640ee4435886a 0x1d431d419983b6))))) (q (q (q (q (w 0x48c09083488b6b 0x12bc19b84ac8247 0x176616a84ec866f 0x83a192c1390649) (w 0x6da115c5dd0456 0x107c0de84f1058e 0x11242118349067a 0x1ae20dec3b107d6)) (q (w 0x78c30942c783c6 0x186030808e883f 0x14047c09309e5 0x24e10585ef054e) (w 0x1842275c28b09d5 0x13b426744f3802a 0x102c16544cf8a02 0xdc6124837089db))) (q (q (w 0x15ee02d80590af5 0x157a2eec0030ddd 0x9641b745e3851a 0xcbc34f832c84b3) (w 0x5ac2c6811e86df 0x107c1a0460d82fe 0x15b40c086450d16 0x174c31e456d8286)) (q (w 0xcc2309c2030a42 0x2ec2e8457f8afe 0x18ee14585828ba3 0x18f632b84390dad) (w 0xd9210bc2ed042d 0xcba176c449084e 0xb5416643658c56 0xdac1c244278426)))) (q (q (q (w 0x47432e854104ea 0x199a1c2c327043a 0x1cc133462b85b2 0x9c30840738546) (w 0xd3c0b5402784ea 0x9841814267871a 0xc0e20185be84c3 0x6041c481fd04b9)) (q (w 0x9a61fe826883fb 0x72a1a7c03508d9 0x137a0b2c62302ca 0xbfc29543a38746) (w 0x161424a42fd85fa 0xed419442ff8cde 0xa8416c846e8653 0x140a1dac2cd059e))) (q (q (w 0x20a1fec6ad0bd2 0x3b424680ef00b2 0xe0429c84648807 0x4340c48548891b) (w 0x12fa295c26b0ba6 0xd423245e9806a 0x1484325810c8c8f 0x1522325c3450c32)) (q (w 0x15160d481c70a8a 0xeda325c2030c96 0xe04290810d0a72 0x192c23284d70d96) (w 0x18642a243818b2e 0x80c29081eb021a 0x41c29581ec83d7 0x14ac1db810c8a57)))))) (q (q (q (q (q (w 0xa5c290820303d6 0x7ae10085970702 0x7ae0f5818b0c8d 0x7ac1c0c2ef097d) (w 0xe441d241eb8b2e 0xede1088352874b 0x18b212dc25b09bd 0x7ac135452b8a0e)) (q (w 0xd3e1a7844e83d7 0x62c23280350701 0x14b21c0c26b0a42 0xa242f4452d8316) (w 0x14b4246838a8a73 0x9ac086818506f6 0xd920c2c1eb0702 0x6242d684650a72))) (q (q (w 0x18620c2c26b030a 0x6142cb41898312 0x7ae0bd86a0830b 0x129413581810d41) (w 0x184c1c44365830a 0xecc086437b8402 0xe260c085210703 0xd940c284a504d6)) (q (w 0x5dc0bd8670830b 0x30427d84f284d7 0x1b3c07686f301de 0x4340d2859b03f2) (w 0x5dc0bf826b03fe 0x6141d841a582f6 0x6e41b2c3eb04d7 0x7be0f784b28763)))) (q (q (q (w 0x1ca246c66909b1 0x57c1cb40738146 0x6140f98109032a 0x147401a867483e7) (w 0xe5e1cd84de806b 0xd0a1cdc50b09bd 0x6141d543438722 0xa9e15384de8757)) (q (w 0x137a158c3910561 0x61419142ab8556 0xe0e0c283828647 0x10ea1a0c3910681) (w 0x614220443b830a 0x111e0c284468883 0x9521eec18507b9 0x6141d44255830a))) (q (q (w 0x4fe0c2813e8753 0x1402222c1850889 0x61422444f3830a 0x68e0c281a28893) (w 0xe9a280c1850a05 0x61422543a78722 0xc2e1c8830a8897 0x13ba02ec05d09bd)) (q (w 0x66c26f44ef830a 0x140e0c286388337 0x15da0a5c1850295 0xe442ef450b830a) (w 0x14e60c285aa8a5b 0xc4a0e8c18503a1 0x6142aa4313830a 0x15560c285f68a8b))))) (q (q (q (q (w 0x182a278c18509e1 0x6141ec4577830a 0x2de05b84de87b3 0xb9a291c52309bd) (w 0x61415b42e7830a 0x165e0c2867e856f 0x137a2cdc5f309bd 0x61408443ed87da)) (q (w 0x143e0c2850e8213 0x8e21b3c18506cd 0x61418a42398722 0x3260c280c8862b) (w 0xb6a24ec1850939 0x6c426f42db830a 0xabe1c882ae8363 0x137a243c185090d))) (q (q (w 0x61433d41998332 0x10fe0c2843e8b57 0x1282035c18500d5 0xb1c26f44a1830a) (w 0x107e20f84de858f 0x137a2b7c1850add 0xe4426740938126 0x6141764391830a)) (q (w 0x6f60c281bc85db 0x9a2267c1850bb1 0x6141fe4269830a 0xdee0c0837a830b) (w 0x772083c1070a91 0x18120cdc19b0a86 0x13020a2c003028a 0x13bc25641dd85aa)))) (q (q (q (w 0xd5c2f643fd895e 0x12bc0a784ac89bf 0x12ac1d684a6829f 0x70c04644ef8962) (w 0x6542d5401b8036 0x166c1ce83a8811b 0x27e04f8596873b 0x105a1d3c593074d)) (q (w 0x102409f43a984aa 0x5f22c9c5c90a93 0xc295417d8236 0x83416282328b37) (w 0x2ce059865a8467 0x16b61a484230891 0xb14048812f0579 0x4be16a838e8123))) (q (q (w 0x1252203c4070955 0x40422b40ff81fe 0x3840f945d988fa 0x164c26345df81c6) (w 0x1bc0da45e980de 0x5960ca81648bdb 0x16122f9c27705b5 0x5e4279426584ca)) (q (w 0x50c320812a82f3 0x87408e817b0302 0x4ae19385410cba 0xf5c09585070011) (w 0xc4432983228257 0x105c0d284d104fe 0x5fc29882550a12 0x31405880890302))))))))) (q (q (q (q (q (q (q (q (w 0xfca095c12b01da 0x1294095816b023a 0x6962a383828257 0x5960dd81e102c9) (w 0x3f213fc1e70401 0x152416543238daa 0xb2c20283aa864f 0xb0c05383d287af)) (q (w 0x5e2161c4c10956 0x84414e8263004a 0xa2c19943d380d2 0x2040fa869a87e7) (w 0x7d602d8087002a 0x98c01286bd064d 0x7d60fa829d00d2 0xdba104c0d70411))) (q (q (w 0x2040fa805b0572 0x83410580870536 0xa6e02d81f5055a 0xf5420482d50595) (w 0x10160c083ae87ab 0x8240fb83d50585 0xaec106829d01a2 0x9d411a84a5055a)) (q (w 0x34630182b90656 0x34404a85d30a21 0xc0408069080a 0xa6c30182bb001e) (w 0x21c00a81f5055a 0xf5a04ac49f00b6 0x1a433186bd0a2e 0x3c14e83a309ba)))) (q (q (q (w 0x178c15682bb0562 0x25430182b907e6 0x16c043808103ea 0x25607d845a810f) (w 0x180a068c3f10199 0x144c198832f0872 0x3442af805b0106 0x83411f82ac8107)) (q (w 0x94329832681a3 0x20c14e806904c6 0x20e17880ec804b 0x1fc02d82490011) (w 0x942012c087004a 0x16c04380d10bca 0x960438083004a 0x9601283d304e9))) (q (q (w 0x156201ac0350a71 0x25c2b7405b80de 0x14a4086408383c2 0x14ec043c5210406) (w 0x80c294838081a3 0xa920fac1810a42 0x5e4159805308aa 0x7401f82130a1e)) (q (w 0x18741ef40538a02 0x8fe18383328413 0x58429781a70219 0x54408641618286) (w 0x92610382ca82a3 0x1992128c21107b9 0xfe214dc2e904ee 0xb4c00e80a3001a))))) (q (q (q (q (w 0xa842c9850102f2 0x148432782028147 0x4a40fe42a58302 0x22604481ee83fb) (w 0xd920f7c3570755 0x2241d442ad8112 0xace04485ac8563 0x13ca15dc089099d)) (q (w 0x22413542c38112 0x956044825484d7 0x1612169c2d70651 0xac418a42d78112) (w 0xbc604484408563 0x99604482650939 0x7ea193c089088d 0xc3a0b3c1670b4a))) (q (q (w 0x22421d430f85be 0xcae04485968653 0xcce044811500b5 0xdba1b2c53f072d) (w 0x121a187c627061e 0x22428043818112 0x39e04480e6872f 0x6e20dbc089036d)) (q (w 0x22409f41b98112 0xea60448444827f 0x112a1d5c0890891 0x22400f43d38112) (w 0xf560448538803f 0x13c21c7c089071d 0x2241d643d78112 0xb9e04482e6875b)))) (q (q (q (w 0x166215bc089056d 0x22432143df8112 0xfce044850e87e3 0x3221b3c08906cd) (w 0x22424e40c98112 0x1016044843e87f3 0x16d2035c08900d5 0x2241c844178112)) (q (w 0xbb604482ec8723 0x6120dec0890379 0x22413441858112 0xd6044803484d3) (w 0x5e2097c089025d 0x2242c941798112 0x10fe04484ee8877 0xe7204fc089013d))) (q (q (w 0x2241fe439d8112 0xec604483b087fb 0x16a220c0890bd1 0x224029405b8112) (w 0x22604480a280a7 0x1582051c0dd0821 0x37428a441181ba 0x28e05180fe888b)) (q (w 0xada07fc0dd0aed 0x91c11242b78392 0x11261238678888f 0x9d41a885710449) (w 0x89612380030776 0xc1c28f83050645 0x41e08385628647 0x115c07a828b0955)))))) (q (q (q (q (q (w 0x25c0f9803108fa 0x129405c8271018e 0x111c1238079044a 0x7ce1d18448818f) (w 0x30c0f980c7093d 0x30c24f40c7888e 0x25c1c041f3888e 0x31e22381f3018e)) (q (w 0xae20f9c3ad09b9 0x1b54183822f00c2 0x1684079848b065a 0xa542324061841e) (w 0xe842d0820f00c2 0x17a030c5a1093e 0x32c00482f1031e 0x1e40dd82830032))) (q (q (w 0x11341628233057a 0x168424f832d035e 0x167c245405f80c2 0x127c02f846501e6) (w 0x189c22c405f8b42 0x127c23280f30916 0x168410782950b42 0xdfc01482e880c3)) (q (w 0x111406583a90a6a 0x131c1418511008e 0x17d417d8233057a 0xcb436a81af089a) (w 0x18402f85a1093e 0xa4048832c8053 0x184105805f0006 0xe4c1d140298b42)))) (q (q (q (w 0x4fc26b8409063a 0x12fc1f98405064e 0x11e16c806d09d6 0xfcc26b84410745) (w 0xb6424f806d097e 0xa4411386a709ee 0x11943498047041e 0xa423c80f70da6)) (q (w 0x18bc27a4029893e 0xe4c27640478af2 0x1bc20282f10586 0x94c103405f8382) (w 0x70423640618446 0xe3409881c680db 0x1be0c082030a42 0x13f2065c55708cd))) (q (q (w 0x126a0c7c53b0c3a 0x23a103c46301f6 0xc84195408f853a 0x38e07180e10b92) (w 0x82e23b82f90c55 0x432112c1e10a89 0x62c37a422782aa 0x9c62e381b4848f)) (q (w 0xbc2141c5b90949 0xae60ca8545073e 0xfd215ec1c1071d 0x7340e88135026e) (w 0x1bd20e6c26b079e 0x7ac36142c582fe 0xbe631283b083d7 0x1222190c1870219))))) (q (q (q (q (w 0xc9e266849b01ea 0x89218dc31b0155 0xf2409f4225812e 0x1f418b41bd837a) (w 0x3a6284851b01d2 0x322012c02501dd 0x1b8c0dc4317812e 0xf5a195c26b07d6)) (q (w 0x12921a8c2d70b46 0x6540dc437f82d6 0xe3e2a884a4871b 0x129209dc13b0949) (w 0x14c26143938a5e 0xe862088396873f 0x12921d6c66d0949 0x58425243b18ada))) (q (q (w 0x74129824882c3 0xca42058223001a 0x130416183f9072e 0xb5a111c43b0722) (w 0x74006832900c2 0xb0c20582cb072e 0xfcc20584b7059a 0x99426440618586)) (q (w 0x124a030c0610972 0x92624b849107a6 0xf8a129c43b0af9 0x1302132c1170476) (w 0xe41de439189ce 0x6e40df811707c2 0x9ac1f58195036a 0x18616a8060822f)))) (q (q (q (w 0x10fa0dfc0790719 0x10f419e438d8db6 0xf4e0b484a48793 0x1e418bc317072d) (w 0x2e412743e185aa 0xcbc196865b074e 0x5b425240b9860e 0xe9e3078498849f)) (q (w 0xe402a83c30605 0xe6205803f059e 0xb2c14882d1047d 0x37c17a829d054e) (w 0xfc202ac307012e 0x6ec2dc40df8536 0x4fc1f482b7036a 0x4860908264847f))) (q (q (w 0x99623585a900bd 0xa4619682950871 0x3fc14ac0970cb5 0x1a3425240ff872e) (w 0xfc05081168537 0x12cc1a283970086 0x45e1d184bf00f2 0x6e2167c2d5062d)) (q (w 0x6540da80a10242 0xb44006805f08d6 0x102c1878627076a 0x7409f83e90586) (w 0xb54111400d8822 0x1432090c3970722 0xc3c0fb83b50422 0x102c2088121001a))))))) (q (q (q (q (q (q (w 0xd141618397079a 0xb5a006c079022e 0x147c2bf412189fe 0x43c02d846b06de) (w 0x1344195855b032a 0xe5c1f480970bde 0x482111c0c7027e 0x65436d812184a2)) (q (w 0xe5c04b85ef0656 0x45c111831f018e 0x362111c079001a 0x1ac241830900ca) (w 0x65404d81590a16 0x374255845d0996 0x15e2032c0970bde 0x1434232406b85a2))) (q (q (w 0xc4032806b04a2 0x1e40068117072e 0x482006c223094a 0x36006811705aa) (w 0xe8a032c2df0871 0xf0c19d400d801a 0x160a035c13906ce 0xae206cc2890d0e)) (q (w 0x12cc006807901c2 0x12a436d843a801b 0x5dc17b810c822f 0x486101817b02fe) (w 0x3cc235830f08f9 0xa62111c45701ee 0x11f2128c32f0b22 0x3dc079846b081e)))) (q (q (q (w 0x12940c0816685bf 0x6ec0df810f0bbe 0x9ac17883e9079e 0x6fe0ca8079027e) (w 0x25605380950721 0x6e40dd810f02cd 0xf3c09f83e905e2 0x128c0e7416784d6)) (q (w 0x5a40878133036e 0x4fc1f4807902d6 0xe8a0e7c26b079e 0x374200400d801a) (w 0x15c32f823285e3 0xbd608a84d68467 0xfa40ca808d0366 0x152c0d942f7827e))) (q (q (w 0x136c00682f68607 0x5c41fa81b885ef 0x135c192811502e6 0xb3c2664309814a) (w 0x4fc1f484db0612 0xf6c03c826b07ca 0x129416183cd007a 0x5cc0b883f48613)) (q (w 0xc26006830882e7 0x4540b785bd036d 0x78426b8317864a 0x4fc1f480e10ade) (w 0x8f218fc26b07ca 0xfdc03585bf040a 0xef418b83ff07f6 0x64c0f08001077e))))) (q (q (q (q (w 0x16ac2b7803d006e 0xc2403c80e10086 0x9ac20583e907ca 0x136c17182c3027e) (w 0x5ca000c4a505ee 0xc9408a81b3007a 0xfa427480a5098a 0xf6c13583e5027e)) (q (w 0x136c00682c3079a 0xc7a000c001094a 0x34252800100f2 0x181c302400189b6) (w 0xf8426841b384ea 0xb0c1e683db0d8a 0x13842078484840b 0x1e415c423d81ba))) (q (q (w 0x4840dd812e85ef 0x110c288412f81ba 0x4bc090832708ee 0x3d411e80f901ba) (w 0x34000820509a2 0x4be00683a48003 0x8f602186750371 0xc0a088c1110781)) (q (w 0x4fc1f484a5014e 0xd32181c195001a 0xdf41ee43098b9a 0x23c0bc432585aa) (w 0x15ac1dd8211000a 0xc9412285ef09c6 0x4006807901ba 0x23e0708204800b)))) (q (q (q (w 0x19d420b83c90bd5 0xfa406e86b30972 0xf4021813f0842 0xc2c3544327806e) (w 0x177c252816702fe 0xc2e03c8341032a 0xe422e817f02cd 0xb0c03c82130066)) (q (w 0x9dc00b81a48073 0x9142ed856b0776 0xb8c2728039096e 0x5e12a842b0992) (w 0xdc20d83c90611 0xbe43128193007a 0x10841858017094a 0x1426484cd027e))) (q (q (w 0x34000836101ba 0x252002c20500f2 0x129417b816702fe 0x1403c81950bbe) (w 0x128c0db4017840a 0x5ac099810f03a2 0xe609f83e902d2 0x3ec01c817f08c9)) (q (w 0xd640d1409580f2 0x19841dc843305fa 0x844151829f01be 0x130c16a83dd0596) (w 0x102c12a843709aa 0xdc01e82c30826 0x53400f40df80f2 0x48c0e683f5029b)))))) (q (q (q (q (q (w 0x6dc20b81910792 0xdc06f81150372 0x2542528327007a 0x10841f28017011e) (w 0xd8409f826b07d2 0x1403c800d0002 0x1141c1408f840a 0x5bc0bf84e508ba)) (q (w 0x25612a842b0072 0xf2409a812307e9 0x5cc0c981b707aa 0xbe4312803d006e) (w 0xfa42108095094a 0x13341c8813f002e 0xd84002808f0992 0x81403c800d0002))) (q (q (w 0x83c049821e8003 0x182002c4e30ad6 0x52200bc00d00f2 0x6dc0dd853302aa) (w 0x5c0b4816b021e 0x340c0813f07d2 0x99a00bc00100f2 0x6ec1bc408f851a)) (q (w 0x39416781f68127 0xf6c25282c3079a 0x126204ac2c3079a 0x39402180dd059e) (w 0x173c1ba82ec81bf 0x62c09c80df051a 0xb0c1e6809507b6 0x426d8017094a)))) (q (q (q (w 0x9dc0ee82d6802f 0x1e403082670bde 0x340008181002e 0x2561c080a7012e) (w 0x152a049c09306a1 0x129411e81b9042e 0x29c09f83e901ca 0x44206fc1950682)) (q (w 0x1c40af86230342 0x15141f48137026a 0x12940ca813f0212 0x3400b809501be) (w 0x25400b80df072e 0x14f41a44071801a 0x13a424c854b08b6 0x342f7806081bf))) (q (q (w 0xf401883c901be 0x3406e813f0842 0x28404b804306c2 0x1e425280a7014a) (w 0x400b809500e2 0x5e2688079072e 0x89a030c001037e 0x48410085210a52)) (q (w 0x17ea038c0dd0302 0x1ac22f84b9046a 0x78401e8037062e 0x16ac2b780430326) (w 0x9ac1f483e501c2 0x136c03884a5027e 0x3ec03c800d0002 0x11b2035c061002e))))) (q (q (q (q (w 0x714047865307e6 0x14840868481057e 0x3740c081210caa 0x38400b407180f2) (w 0x7ec0f081cc811f 0x6dc1e481bb0246 0x12e433a818b082e 0x4fc21083e90c6e)) (q (w 0x8a400c821e812b 0xa343448273009a 0x66270845f0316 0x1984082814d0399) (w 0x6dc1e481910246 0x6408a84170372 0x10c01e8037012a 0x9ac1f4842107ca))) (q (q (w 0x23c03c80dd027e 0x1ac1b08071094a 0x3407d80f900c2 0x626880170002) (w 0xf40dc84f9036d 0x12ca00bc01d022a 0x5c07340018002 0x11aa00bc28707d6)) (q (w 0xc3c2d48019857a 0xe5c04b85ef07be 0xf34256800100f2 0x43200ec00d0586) (w 0x1a3432a81190352 0x13630685b902fe 0x10c01984a508ae 0x76006801d094e)))) (q (q (q (w 0x12c2002c40d0009 0xc3c1d0401d803a 0x3406e800480c3 0x182002c001025e) (w 0x186000800500f2 0x13a423782d90579 0x1ae1cb83d9098a 0x34002807900c2)) (q (w 0x15740e54005803a 0x6ec087816d0266 0xfa40ca81b50372 0x18613583cf027e) (w 0x1c600080ff094a 0x1b74047c05308fd 0xb8c00081af0cb6 0x2560068397012e))) (q (q (w 0x25432d808f0be1 0xe5c1e680970136 0x4171800d0586 0xc0a038c07101ba) (w 0x1e40388397047e 0x1262047c01d000a 0xe5c1ec84e900a6 0x23c04ac00d01ba)) (q (w 0x74002807900e2 0x1b437881ee800b 0x12a00ec4bd0972 0x196c22b802d052e) (w 0xcc0c083ef0d22 0x10c1cb84a5012e 0x41e384a700f2 0x1400683410486)))))))) (q (q (q (q (q (q (q (w 0xb403c8070805b 0xb60008005078e 0x342568053094d 0x400283c705c6) (w 0x1e4038802d00f2 0xb60028001078e 0x1b600282ef0001 0xb0c03c840b06b9)) (q (w 0x3425684a70952 0xe5a038c06d005a 0x37403c8061074e 0x1c6038806d005a) (w 0x115c0c082610d45 0x5c1ef8033094a 0xb0c1358079079a 0x3400084ad094e))) (q (q (w 0x23c03c8094811f 0x1c4036802d000a 0xb441488456800b 0x12b425383f30066) (w 0xb600680790002 0x1b62bc840d0455 0x16e08a805b08d5 0x14000861f0445)) (q (w 0x116c18783ca80e3 0x1a62047c0dd061a 0x18840f4858b0c5e 0x8ca04ac30f0c4e) (w 0xdbc0e185c30c5e 0x5ec04a80fd03f2 0x23c05380390c8a 0x1e406e86550c3e)))) (q (q (q (w 0x1414166409580da 0x1e414585f505a2 0x48c00f81cc8137 0x6e41e4819f02e6) (w 0x117c28e8417036e 0xdc01e80310d56 0x129404d808f014e 0xf941f58421012a)) (q (w 0xb0c135813f0816 0x1b403c836101ba 0x4002812f00e2 0x7e00082ef001a) (w 0x4cc0e8805503e1 0x78408683f30b96 0x1a3400e82d10352 0x3740d782910b72))) (q (q (w 0x102c01680790002 0x3412a84370586 0x3f42888056806f 0x162414c8307045e) (w 0xf606e8331065a 0x9442d0830701f9 0xb44165829d0b8a 0x37432a8037007a)) (q (w 0x102c09780790002 0xde002801f0586 0x6bc021c0430039 0x3412a84370002) (w 0x129202ac0dd0c6e 0xde00f8055006e 0xa9c17981530b39 0xa3c14981310b96))))) (q (q (q (q (w 0x1bc1018521021a 0x431e81810caa 0x12942d9863680af 0x406e803700ae) (w 0x13201bc01f025e 0xb7c22b404d801a 0xb9c11b831880af 0x1cc11082fb007e)) (q (w 0x743678251014e 0x102c06e858b061a 0x95421b82c30826 0x494008816c807f) (w 0x186c0f081d10266 0x82420880390c8a 0x19540268057007e 0xdc00280790002))) (q (q (w 0x10a002c01f001a 0x4612a8437089a 0xd8406e8327091d 0xde006801f025e) (w 0x1601b80050949 0x140c08655010d 0x7c00285b30802 0x35a002c00101ba)) (q (w 0xa041608397012e 0x334063861f00f2 0x4183832f065a 0x129c03c83f2803f) (w 0xc1c19682d1003e 0xde00684ad0002 0x41413a837706c5 0xcdc1fe81230422)))) (q (q (q (w 0x115c017823b032e 0x6dc0dd819f0b72 0x14404c855b021e 0x31c03c832b072e) (w 0x4fc210826b07d6 0x3425683a9084a 0x1a02017c005095e 0x115c0bf860d0766)) (q (w 0x11f401784a70066 0x1400684b1006e 0x1e414a8396805f 0x25c02340378002) (w 0x10e0008079072e 0x18403b80530c7d 0xb8c06e8079072e 0xbc00682c3079a))) (q (q (w 0x19f2017c043006e 0x33422182c103d6 0xc8c2d0832f01fa 0x37430f8579081a) (w 0x5fc0b283ec806f 0xf3c1f585b90d1a 0x10c2d782508087 0xcbc168831d053a)) (q (w 0xb0c205826b065a 0x11e0d782c48087 0x3f42d083b30079 0x10c1828307008e) (w 0x3740178037005a 0x612016c0050002 0x7c03c80010c3e 0x11d200fc02d094a)))))) (q (q (q (q (q (w 0x88c18f846501ee 0x1e400680050002 0x16841ee82110a1a 0x7c2bc840d05a2) (w 0x15401684a50002 0xe1a00fc02d094a 0x15e419786b70462 0x7c00282890c7a)) (q (w 0x2e412d402d8002 0x7c18385910bae 0xbe002802d0002 0x91c20081810de9) (w 0xb400f863d01ba 0x12c200fc02f0002 0x181200cc4ad0032 0xe30880270006))) (q (q (w 0xc428e8399036d 0x84431d8003094a 0xb4413583dd07d6 0x4187862700f2) (w 0xe002800d003e 0x7c016c4110701 0x3c4237402f8006 0x95c174847b0b42)) (q (w 0xf74108826f046a 0x17d430b82d105f6 0x7c20880dd0516 0xde00082c30826) (w 0xecc11a81490365 0xc7c17d84a505d2 0x3f4230822306de 0xb0c2098037011e)))) (q (q (q (w 0xc208802f00f2 0x3400f800101ba 0x1ac00c4003800a 0x113434986af05a2) (w 0x34000801f01ba 0xadc3688498805f 0x374017807901ce 0xb0c1e68003003e)) (q (w 0x5fc27481ce805f 0xb4425283f30032 0x11343498011003a 0x95421b8003003e) (w 0x460008079001a 0xfa01bc0570a31 0x4401b82f1081e 0x3400f8001005e))) (q (q (w 0x1a740db400d8006 0x1a340bf81bb0a9a 0x169c25240118b72 0x1e413583eb0022) (w 0xc22c800d0006 0x6a40e3400381ba 0x80c1008355001b 0x1a1c14b818b0d46)) (q (w 0x128415b86d08023 0xe402b402f81ba 0xde31b84a50302 0x4406c802f01c2) (w 0x1406e868700f2 0x16001801f0002 0xda008c01f005a 0xbbc00880790b66))))) (q (q (q (q (w 0x1044001800101ba 0x127c000c01f000a 0x15ec319856a8007 0x49c086400581de) (w 0x5ac09e82830a42 0x422008c15d02fe 0x31c002401f826e 0x141c2ba8572800b)) (q (w 0x13fc169402d81da 0x1424077801508d6 0xb541ce402f8a4e 0x7840ff81bb004a) (w 0xb0c20c802f0ade 0x31c002802d094a 0xde05f819d012e 0xb0c20c802f01d9))) (q (q (w 0x3ac37681fe805f 0x2341b9809703c2 0xbc2554039832a 0x9ac1e783eb0072) (w 0x1401684a509b6 0xdc076402f818e 0xc017800509b6 0x1a408b402f89a2)) (q (w 0x25c07780690572 0x894075403781da 0x6e40dd806903fe 0x2201ec1950c46) (w 0xdc001403f815a 0x17cc2af4037805e 0x51407780090a12 0x3a423c40438a0e)))) (q (q (q (w 0x106418a83330602 0x135c13583eb0586 0x1064021804d894a 0xbc1d184d10586) (w 0xb2021c0370006 0xb2028c0ed0482 0x8e07686970046 0x802026c4d1009a)) (q (w 0xf540b780ed0106 0xe8c02640538272 0xbc00180370086 0x141c0a28008805f) (w 0x17042168370806f 0x10e28383850012 0x2fc07580690191 0x156300864c809b))) (q (q (w 0x15e18d810b028d 0x9e415d40618c2a 0x105415c406b8002 0xe34036c0ef00d2) (w 0x1be268802f00d6 0x6042ff85a50401 0xb54026800880e3 0x62c28486f4809b)) (q (w 0xaba039c5570626 0x1e00380c30496 0xb0c20c80730099 0xbc00180070006) (w 0x182026c4d100de 0xb540f940618ad2 0xe542634077897e 0x21e2b486148107))))))) (q (q (q (q (q (q (w 0x20c19a807100c1 0x65424f803d021e 0x12cc1f583cf0862 0xbc000826b027e) (w 0x1922026c06f009a 0xe401e84a5021e 0x9ac1e783eb09b6 0x1294087860880c3)) (q (w 0xf3c2598039007a 0xc26d826b07d6 0x1252026c06f009a 0x1ae000802f00d6) (w 0x9ec229818b0125 0x1ac16a849505fe 0xbc00084950922 0x1344017807680d7))) (q (q (w 0xe240c4847880df 0xb2415a804e80e3 0x107416a83c50652 0x1c42528567067a) (w 0xb8c1b082130d62 0x4fc21082c30816 0x1bc1d184bf09ae 0x22027c02f009a)) (q (w 0xcd41e485690016 0x45401d8567082e 0x6243008389094a 0xfac210862b08e2) (w 0x9ac09f82130816 0x12ac26484b70586 0xe8c0358361009e 0x2e017804d00de)))) (q (q (q (w 0x15c2b38335010d 0x17cc2dd404f894a 0x13c26b40718312 0x106425f80710712) (w 0x1c609f84210586 0xe24315818908e1 0x132425b804f0426 0x4fc205842100e2)) (q (w 0x1bc1d1800b0586 0x2e035804d005e 0x14a026c1f50949 0x1c6252806b822a) (w 0x106401780730b0d 0x134400180bd0586 0x1ce017800b00de 0x15bc23982e50a95))) (q (q (w 0x71c252835b00a6 0xca40f081a901a2 0x17540c5837904ee 0x63c2aa82db0ca6) (w 0x102c20c84b3097e 0x21e26884db0586 0xc04383010561 0x2c037807309a2)) (q (w 0x7042f6400b805e 0x154c252402f88de 0x17a037c1330272 0x166c01b405f85b2) (w 0x10602083c880e7 0xfac01c84d30079 0x53a043c26b079e 0x21c25884ad06ae))))) (q (q (q (q (w 0x62043c13f0842 0x18ac23a40198b52 0x12b435d84a6811b 0x149400c408f8962) (w 0x140c315844e8127 0x256109820b06ae 0x149437a801d02de 0xb0c20580b3008e)) (q (w 0x1412a84370856 0x4dc01a40478006 0xacc10a81750792 0x10841ab80670696) (w 0xfac08a8417027e 0xf2204cc63504d6 0xec2b383f300f6 0x6bc148801d05a2))) (q (q (w 0x129408a84170132 0x9ac1f58361008e 0x4fc2108255086e 0xc00283a50126) (w 0x7a406d404789ae 0xebc322802b041e 0x14dc039821b01de 0x4401b8655028a)) (q (w 0xb7432880908023 0x7e410f85c30bce 0x187c284830f06de 0xccc1ab84768057) (w 0x9ac1f581150692 0x135c03dc13f0842 0x1a941eb4091866a 0x10ac1ab81c10706)))) (q (q (q (w 0x18c00d409384aa 0x7e42fc807d021a 0x1424104811f0012 0x6e0a2865507a2) (w 0x84c1a383570415 0x18e042833509ae 0x4fc210837d00cd 0x108402784bc80cf)) (q (w 0xc08a8067027e 0x1941b74067894a 0x1364049847480cb 0x135c042c11500a6) (w 0x19400c86f502de 0x1440598579094a 0x90429540518006 0x6f2049c30f01da))) (q (q (w 0x21426c848d02e2 0x6426b811500a6 0x8c25280870126 0x127a028c0510006) (w 0x1292043c0010a4a 0x254042809382fe 0x7405986f502de 0x10ac161840b0032)) (q (w 0x14424f8255086e 0x21626b80870002 0x1f40458021019d 0x16e4076844d02fe) (w 0x9f4134402181de 0x119425f837d098e 0x8426d807d89ba 0x12ea010c001093e)))))) (q (q (q (q (q (w 0x454029848d0696 0x108401084a5011e 0x424f8085027e 0x32010c4d700a2) (w 0x362dc868d0b62 0x5bc22180af06d1 0x34367809503f2 0x424f80850856)) (q (w 0x95421b8051003a 0x1c4161840b0042 0xb0c2058213011a 0x7400c8001093e) (w 0x95421b80510042 0xccc23a400189ae 0xfac199834e801b 0x18f415284a504d6))) (q (q (w 0x13c25f40218b66 0xbbc010813f0842 0x1bc235402183ea 0x1a40db82a90382) (w 0x5bc01a815f01de 0x155c25286f5048e 0x9ac1f5863d054a 0x12ba01ac00305de)) (q (w 0x136a027c4a905c2 0x129408a804f00a6 0x62417d8389097e 0xbbc16184130dae) (w 0x3201ac0350006 0xfac08a805b00a6 0x7f41c4400d84d6 0xc01a800d094a)))) (q (q (q (w 0x27c263400d89ae 0xdbc18782fb0916 0x7840548544806b 0x107401a818d005e) (w 0xf404181130672 0x4fc1f584310966 0x187c02184a504d6 0xe8c1b08345000a)) (q (w 0x1c02a8264805f 0xcd42b4864c800f 0xe8c09f84310106 0x13e0a184a48087) (w 0x1292028c11d0949 0x50425240538302 0x16e0bd84a480ab 0x1292037c11b0949))) (q (q (w 0x5dc252407182c6 0x21e2c084a4810b 0x1292045c42f0949 0x16c4252408d8c8a) (w 0x2661d784a4812b 0x129204dc1290949 0x2dc252409f8232 0x29629184a48143)) (q (w 0x1292053c3d10949 0x177425240ad8766 0x2de37284a48167 0x63205cc4fb0949) (w 0x150c25240bd82ba 0x30e0be84a4817f 0x1292064c19b0949 0x34425240cd828a))))) (q (q (q (q (w 0x35e1bd84a481a3 0x129206cc26d0949 0x195425240db8c1a 0x15e0ae805681bb) (w 0x1292016c02d0949 0x8c2524037806e 0x37e1c484a48047 0x1292039c0730949)) (q (w 0x6c25240118022 0x19e0ae80668037 0x67431083a506c9 0x9d4039836b03d2) (w 0x54127808d0ad6 0x3bc28480130132 0xc2838025006e 0x33c0dd84288027))) (q (q (w 0x19ac0348059036e 0x5600280ed01de 0x1ea012c2f50079 0x18a405e8259066a) (w 0x15c3358115002a 0xc009826b07d6 0x1fc329401389ae 0x1a402c800907e6)) (q (w 0x159a004c0ed01de 0x4fc210803b0082 0x9ac1f58115082e 0x5613583eb004a) (w 0x12fc00a80cd0011 0x261b080030966 0x7b2009c4d70026 0x12c1c5815b01a6)))) (q (q (q (w 0xa340c585d50a42 0xfc188402581da 0x114232403b87e2 0x19ac36085090076) (w 0xc0098005004a 0x135c00484d10016 0x8c063802c8013 0x8e04983d28027)) (q (w 0x14c06f80d1020d 0x25429281c6804b 0xee04982830a42 0x134401d85250195) (w 0xee00580030012 0x148404a81510045 0x1f4049829b0506 0x94009803b09b6))) (q (q (w 0x12ca009c0030012 0x136c009800300d6 0x1762004c4d70012 0x432009c40701d2) (w 0x30c0498521015a 0x4e00984aa804b 0x21c284803f0915 0x1194081810108f2)) (q (w 0x9ac1f5803d021e 0xc01280130746 0xee268800b0012 0x4c01d80610745) (w 0x2c0048003004a 0x78420a814a8017 0x6ec1384013832a 0xfac003801303fe)))))))))) (q (q (q (q (q (w 0x24003c3a304d6 0x55c10040138006 0x25c00f402584b2 0x1a403a80eb0476) (w 0xae405484c6803f 0x44c19c841d003e 0x10c4259803d0106 0xd14135813f07d6)) (q (w 0xe8c00983610016 0x10ea009c0030012 0x99429284a90b8e 0xfac1e780390db6) (w 0x4c26d800304d6 0x2600483a30016 0x2e01680af0805 0xbbc01580910049))) (q (q (w 0x24002801100ae 0xbbc01740058006 0x160018009000a 0x4600482ef0001) (w 0x136a009c2650745 0x31c1d1802d0072 0xc13583cf07d6 0x2a00fc0050022)) (q (w 0xfac26d8039006a 0x24002826b079e 0xe8c259801f0006 0x22002c0050022) (w 0x6c00c400b808e 0x135a008c009011e 0x2c004801b00ce 0x18a00cc0050006)))) (q (q (q (w 0x162c161840b01ba 0x10dc002801d0012 0x6e09f842104aa 0x7400d801509ad) (w 0x108400580110032 0x1412a813f086e 0x122005c00306c2 0x2c02680210b66)) (q (w 0x160018009000a 0x10a003c003000e 0xc00284b30a0e 0x4c0024007800e) (w 0x141d1806d000e 0x3400040058006 0xa000c009000a 0x2001c4b300da))) (q (q (w 0x93a000c0030746 0x102c1294003821e 0x72400040058586 0x2606c8000800f) (w 0x2e0008341016d 0x107c006c08b0219 0x2c000804f071e 0x4e0b080008023)) (q (w 0x127a001c00309bd 0x17f4000401581ea 0x6e04683d28033 0x200fc1e30001) (w 0xe6c0004021809e 0xae05d8000804b 0x2016c0c50001 0x75c000402f8182))))) (w 0xe60588000806b 0x201dc1e70001 0x764000403d816a 0x1060ed8000807f)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,186),(1,108205133266470459119820846),(2,8486484171882576412694),(3,59),(4,129208052400174),(5,1080993118621163566),(6,98967590617134),(8,131957167800366),(9,15771844654),(10,86867928424477),(11,1072090532207288848797346816022),(12,14698234013),(13,12080988206),(14,13873032533797814599758),(15,1548469),(16,15771983918),(17,11409694766),(18,98415552807026),(19,1053962173465280683),(20,1013422076948824097),(21,14698127515),(22,14698143899),(23,10671579275),(26,12013887643),(27,1058472366940667950),(28,10671595675),(29,1548445),(30,10537361555),(31,12617924778),(32,12617924762),(40,127004801294382),(41,16174686254),(42,102815813951534),(45,11879653422),(46,9003029042994028437618),(47,942105),(50,1013430327245922457),(55,127004935774254),(56,97318256042030),(59,131955220553760),(64,10604445847),(66,11879686190),(68,284757040223115857019598528534),(70,12081045550),(73,11879456814),(77,15637749806),(79,96768365748270),(80,6936818031165765992494),(81,1008893188419813409),(82,6936818037214422122542),(83,11342651438),(85,12617941163),(86,1417262),(89,126456387690542),(91,1080993118353317934),(92,1058448726903808046),(95,842267148361449518),(100,6936818029516498550830),(106,8892384612296458338472),(107,132506856153134),(109,126453569077294),(113,12618090913706902036511),(126,711654513233231905),(149,127006143668270),(150,8634112174271025463430),(157,102815948431406),(159,420),(172,1040451924674601105),(188,5503500310),(193,12550774929),(195,11342651537),(204,103366643630194),(211,102816485294234),(216,68312389427989571186147442),(219,170428060712982),(252,123709689503900),(259,8855148803294063501345),(268,711654512695975969),(284,856725237389638850566653460506),(292,69521278336085707285266462),(294,12618554818005236908102),(295,11409866798),(298,413),(302,1085496168627437740),(303,6494028618853308776584),(309,432),(319,12550799517),(321,12349218862),(322,12766200861180407021594),(323,3547423),(333,12617654318),(341,120410684416114),(342,311),(353,428),(355,102816485163122),(359,986341646855823382),(373,1558295504352788506),(378,15435423783),(391,123708950945945),(392,123159933321309),(400,98967590477969),(402,126457662414879),(409,170431214903321),(416,15436898419),(417,15705333875),(438,123155771564063),(447,11812519982),(448,2147737626),(457,102815948292142),(459,17594266632214),(463,569518308734706939948716777494),(465,1892466),(466,1884275),(469,424),(470,132506923261998),(472,129208052834350),(474,12618554814706701877270),(475,1044962122310926407),(489,11812552750),(493,157232310509594),(494,5906153503),(499,10604380207),(500,3449143),(517,3514711),(521,3514715),(527,102816485294194),(529,3481959),(531,1540287703919747094),(538,131957033541800),(624,8486511167094544711713),(644,10671562887),(648,12416549017),(662,1013430326574817395),(664,102815008776326),(679,14698373279),(690,13355966599),(700,123709756735695),(709,15101173912),(710,11812544679),(711,102815948423322),(714,123708950913169),(723,13824811039),(731,102816753819818),(740,1540294300586934294),(744,120409074057373),(752,13893156939),(776,1053962173465280650),(780,11812544665),(781,12617949337),(783,15101190289),(784,12349513885),(792,12617932971),(825,1540294300586418198),(830,66498447197157976588845200),(834,102815746990234),(842,8634058125025498710151),(845,1013430326574809241),(855,10604445719),(862,1835097),(871,8855450578559863816336),(889,10671554694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x2021c1df0001 0x15400040458276 0x1260f28000808f 0x2025c1d30001) (w 0x14c4000404d83aa 0x1562c78000809f 0x202bc3930001 0x60c00040598b6e)) (q (w 0x18e050800080c3 0x2033c0a50001 0x1a14000406b8a9e 0x1ce1d6800080db) (w 0x203ac1b10001 0xb1c000407b8332 0x1fe20f800080fb 0x2041c0b30001))) (q (q (w 0xec40004087816e 0x23e2e880008117 0x2048c0b90001 0x2fc0004095834e) (w 0x28606480008133 0x2052c12b0001 0x35c00040a984fe 0x1e00380168003)) (q (w 0x3604a80570019 0x19c00bc08d013d 0xac01d806300fa 0x94155807480af) (w 0x16c04f80638132 0x11c022807d021a 0x25c1ed849e80cf 0xcfc135828700ce)))) (q (q (q (w 0x6a03ac3a50022 0x27e1d2801b80fe 0x13414d407580ea 0xcfc02b80670432) (w 0x13440088075074a 0x26c12e4011813e 0x1d602980d480af 0x4400080730021)) (q (w 0x1ce34a837e8023 0xb5412682110c21 0x11c00882c30816 0x27e1a0808709a2) (w 0xb5412480790009 0x16008809f09a2 0x1374001c00309ad 0x108c1a0808709b6))) (q (q (w 0x4b2002c0050756 0x43402d807380e6 0x114041801100fa 0x27e00680050042) (w 0x109c00e407780ee 0x432057c4e10d5e 0x2bc022807d014e 0xb0c21b840b00ee)) (q (w 0x1604f800504aa 0x27e10c83210145 0x1dc04a806d00aa 0x127a002c4d1000a) (w 0x126a02ac0970702 0x844013406d87b6 0xb5424f802107ba 0xc03640278022))))) (q (q (q (q (w 0x9ac143809709b6 0x9c00583ab0846 0x1a541274005800a 0x6a005c03f004a) (w 0x81a002c027000a 0x80421180930006 0x122c26d803b0756 0xe00a8341010e)) (q (w 0x1fc056803b013d 0xc04580110016 0xe0418027000a 0x13440018325093d) (w 0x161cf84b48007 0xe001808b0001 0x2e029805700e9 0x20c30885650259))) (q (q (w 0xcfc033800c8023 0xc1d2802d0026 0x9607680028037 0x460088091006d) (w 0xa12004c0910011 0xc4404b82c30826 0x3bc00880090072 0xe001801b004a)) (q (w 0x432004c01101dd 0x11c0314011802e 0xe94009833f001a 0x4603e80108027) (w 0x341d28013008a 0x16c2c6837e8027 0x6e35783b4802f 0x234012c01f0c35)))) (q (q (q (w 0x11c0108072804f 0xcc06d8450806f 0x141cb809d003a 0x10dc050803b0d5e) (w 0x186401b849f04aa 0x11403e810d00b6 0xe940088013074a 0x84022800b008a)) (q (w 0x432002c055001a 0x1f403d8049002e 0x9c07e400b874a 0x134100829b0023) (w 0x17433e40138056 0x6b40d580fd0b16 0xa6c05581ff0c36 0x5e0228035009a))) (q (q (w 0xf4a00ec08d0151 0x3f4053810d010a 0x5c03f8023003a 0x22c19f80050006) (w 0x1ac002c00b074a 0x5c0048004802f 0x76284804e8013 0x3c3794023800a)) (q (w 0x3bc030809304be 0xc01181f90d9e 0xbc01c8009002e 0x22c00080050016) (w 0x1bc02d837e8007 0xc022801f021a 0x26c1af40058082 0x8741398353045a)))))) (q (q (q (q (q (w 0x14021400980a2 0x140258630800b 0x2e02a8005801a 0x187c0ff851101f9) (w 0x122c00a804509a2 0xc0048099007a 0x260108343009a 0x11bc22d85110505)) (q (w 0x11407d80f901c6 0x10d41db801a801b 0x7fc038805b0a22 0x11400684d10402) (w 0x4c11c80210686 0x24161840b0826 0x13404b80030016 0x2002c021000a))) (q (q (w 0xc1d180050042 0x23402c86208003 0x24c008400587a6 0x2c000800507a6) (w 0x405280028003 0x127c001c5a70003 0x83434d84d0800b 0x1342004c159059e)) (q (w 0x2426380890b2a 0xc4232805f08f2 0x98c1a2800100f2 0x1722002c3a5000a) (w 0x11e2004c4c70d7a 0x127a005c4c70ce6 0xec3184005800a 0x432006c08f0032)))) (q (q (q (w 0xdb4002400f80c2 0x204014400d801a 0x34296857900ca 0xbaa006c0050006) (w 0x4616184130bc2 0x1e4161840b0011 0x61c0074009801a 0x11bc22d800f804a)) (q (w 0x5e410880108027 0x3cc00982a1013a 0x2a008c07901e2 0x102c008848b061e) (w 0x24001800d0586 0xe24f800500f2 0x1a4005400581da 0xb416180ef0816))) (q (q (w 0x1400e8003000a 0x161d180038006 0x1a004c2ad0665 0x413584d700f2) (w 0x125a001c0050006 0x400184690012 0xbd40db4003800a 0x1e09f83e900d2)) (q (w 0x3bc00381c108f1 0xc003c0050002 0x138400484788007 0x160018001000a) (w 0x14040858b0051 0x3b2001c0070006 0xa002c509009e 0xf9c0004007801e))))) (w 0x18005000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h43 h55 h59 h60 h61 h62 h80 h91 h95 h96 h107 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u27 := (R (R (R Z4049 u62 62) u91 91) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3704,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z561 u91 91) u107 107),Z2039,Z3951,(R (R Z561 u91 91) u107 107)⟩,⟨Z792,Z2333,Z792,Z792⟩,⟨(R u96 Z1217 96),Z2859,(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z225 65),Z1799,Z3787,(R u65 Z225 65)⟩,⟨Z630,(R u43 Z2076 43),Z4018,Z630⟩,⟨(R u18 Z972 18),Z2448,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u18 Z1299 18),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u7 Z319 7),Z1881,Z3880,(R u7 Z319 7)⟩,⟨Z658,(R u98 Z2158 98),Z4124,Z658⟩,⟨Z1063,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1063,Z1063⟩,⟨(R u60 (R u27 Z1404 27) 60),Z3323,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩⟩,⟨⟨Z486,(R u98 Z1948 98),Z3913,Z486⟩,⟨(R u7 Z726 7),(R (R Z2273 u107 107) u124 124),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R Z1151 u55 55),Z2700,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z1500,Z3500,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1735 98),Z3719,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z565,Z2045,Z3957,Z565⟩,⟨(R u82 Z907 82),Z2362,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u96 Z1226 96),(R (R Z2907 u119 119) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨(R Z244 u71 71),(R u98 Z1828 98),Z3823,(R Z244 u71 71)⟩,⟨Z637,Z2097,Z4055,Z637⟩,⟨(R u82 Z1000 82),Z2460,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R u60 (R Z3094 u59 59) 60),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1894,Z3884,(R (R Z400 u71 71) u80 80)⟩,⟨Z665,(R (R u43 Z2191 43) u59 59),Z4135,Z665⟩,⟨(R Z1074 u81 81),(R (R Z2616 u55 55) u59 59),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1447,Z3333,Z1447,Z1447⟩⟩,⟨⟨Z512,(R Z1979 u55 55),Z3919,Z512⟩,⟨(R (R (R Z771 u71 71) u80 80) u95 95),(R Z2300 u61 61),(R (R (R Z771 u71 71) u80 80) u95 95),(R (R (R Z771 u71 71) u80 80) u95 95)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2736,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1538 96),Z3575,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1746,Z3738,(R u65 Z117 65)⟩,⟨(R Z614 u80 80),Z2052,Z3969,(R Z614 u80 80)⟩,⟨(R u27 Z922 27),(R Z2380 u126 126),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u27 Z1236 27),Z2912,(R u27 Z1236 27),(R u27 Z1236 27)⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1839 98),Z3837,(R u7 Z308 7)⟩,⟨Z647,(R (R Z2116 u97 97) u107 107),Z4061,Z647⟩,⟨(R u82 Z1011 82),(R (R (R Z2486 u80 80) u111 111) u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1903 u97 97),Z3896,(R u1 Z423 1)⟩,⟨Z670,Z2223,(R (R Z4140 u62 62) u126 126),Z670⟩,⟨(R u82 Z1107 82),(R u123 Z2640 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1473 u61 61),Z3341,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u27 Z524 27),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3931,(R u27 Z524 27)⟩,⟨Z778,Z2320,Z778,Z778⟩,⟨Z1186,(R (R Z2750 u119 119) u125 125),Z1186,Z1186⟩,⟨(R u63 Z1569 63),Z3613,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨Z172,Z1778,Z3762,Z172⟩,⟨Z620,Z2060,Z3976,Z620⟩,⟨Z949,(R u63 Z2398 63),Z949,Z949⟩,⟨Z1268,(R u123 Z2942 123),Z1268,Z1268⟩⟩,⟨⟨(R u7 Z315 7),Z1866,Z3861,(R u7 Z315 7)⟩,⟨Z653,(R u98 Z2148 98),Z4108,Z653⟩,⟨Z1038,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1038,Z1038⟩,⟨(R (R u27 Z1367 27) u59 59),Z3317,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1937 98),Z3906,(R u65 Z443 65)⟩,⟨(R Z720 u80 80),(R u60 (R u43 Z2233 43) 60),Z4158,(R Z720 u80 80)⟩,⟨(R u82 Z1119 82),(R u60 Z2664 60),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3467,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z2019,(R (R Z3939 u62 62) u126 126),(R u43 (R u27 Z531 27) 43)⟩,⟨Z784,(R (R Z2328 u111 111) u125 125),Z784,Z784⟩,⟨Z1211,Z2782,Z1211,Z1211⟩,⟨(R u96 Z1643 96),Z3651,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3706,(R u65 Z24 65)⟩,⟨(R (R Z562 u91 91) u107 107),Z2041,Z3952,(R (R Z562 u91 91) u107 107)⟩,⟨Z795,Z2356,Z795,Z795⟩,⟨(R u96 Z1222 96),(R Z2884 u55 55),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1800 34),Z3789,(R u65 Z237 65)⟩,⟨Z631,(R u43 Z2077 43),Z4022,Z631⟩,⟨(R u18 Z985 18),Z2456,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u18 Z1303 18),(R u127 (R u123 Z3055 123) 127),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u7 Z320 7),Z1886,Z3881,(R u7 Z320 7)⟩,⟨Z659,(R u98 Z2160 98),Z4127,Z659⟩,⟨Z1064,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1064,Z1064⟩,⟨(R u96 Z1432 96),Z3325,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z488,Z1958,Z3914,Z488⟩,⟨(R u7 Z729 7),Z2276,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1156,(R (R Z2721 u55 55) u61 61),Z1156,Z1156⟩,⟨(R u96 Z1527 96),Z3505,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1736 98),Z3722,Z88⟩,⟨Z599,Z2046,(R (R Z3960 u62 62) u126 126),Z599⟩,⟨(R u82 Z910 82),Z2364,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u96 Z1228 96),(R (R Z2909 u119 119) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1836 98),Z3826,(R Z296 u66 66)⟩,⟨Z638,Z2109,Z4056,Z638⟩,⟨(R u82 Z1007 82),(R (R Z2482 u111 111) u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),(R u60 (R Z3096 u59 59) 60),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z1898,Z3885,(R (R Z403 u71 71) u80 80)⟩,⟨Z667,(R (R u43 Z2193 43) u59 59),Z4136,Z667⟩,⟨(R u18 Z1081 18),(R (R Z2619 u55 55) u59 59),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1469 u61 61),Z3335,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u27 Z518 27),Z1985,Z3924,(R u27 Z518 27)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z2302 u61 61),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2745,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1540 96),Z3579,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u43 Z1763 43),Z3739,(R u65 Z128 65)⟩,⟨(R Z616 u80 80),Z2054,Z3971,(R Z616 u80 80)⟩,⟨(R u27 Z934 27),(R u63 (R u43 Z2388 43) 63),(R u27 Z934 27),(R u27 Z934 27)⟩,⟨(R u27 Z1247 27),Z2922,(R u27 Z1247 27),(R u27 Z1247 27)⟩⟩,⟨⟨(R u7 Z309 7),(R u98 Z1840 98),Z3848,(R u7 Z309 7)⟩,⟨Z648,(R u34 Z2119 34),(R (R Z4064 u62 62) u126 126),Z648⟩,⟨Z1023,(R (R Z2487 u80 80) u128 128),Z1023,Z1023⟩,⟨(R (R u27 Z1363 27) u59 59),(R u63 (R u60 Z3269 60) 63),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1916 34),Z3897,(R u1 Z424 1)⟩,⟨Z705,(R u43 Z2228 43),Z4153,Z705⟩,⟨(R u82 Z1109 82),(R Z2643 u119 119),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1478,Z3462,Z1478,Z1478⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3934,(R u43 Z525 43)⟩,⟨Z779,(R (R Z2323 u111 111) u125 125),Z779,Z779⟩,⟨Z1189,(R (R Z2752 u119 119) u125 125),Z1189,Z1189⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3620,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z1779,Z3763,(R Z190 u66 66)⟩,⟨Z621,Z2063,Z3977,Z621⟩,⟨Z950,(R u63 (R u43 Z2399 43) 63),Z950,Z950⟩,⟨Z1280,(R Z2963 u125 125),Z1280,Z1280⟩⟩,⟨⟨(R u7 Z316 7),Z1867,Z3866,(R u7 Z316 7)⟩,⟨Z654,(R u98 Z2152 98),Z4109,Z654⟩,⟨Z1051,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1051,Z1051⟩,⟨Z1394,Z3318,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1942 98),Z3908,(R u65 Z447 65)⟩,⟨(R Z723 u80 80),(R u60 Z2242 60),(R (R Z4161 u62 62) u126 126),(R Z723 u80 80)⟩,⟨(R u82 Z1120 82),Z2680,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3488,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z2020,Z3940,(R u43 (R u27 Z532 27) 43)⟩,⟨Z786,Z2329,Z786,Z786⟩,⟨(R u96 Z1213 96),Z2783,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z3665,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1719 34),Z3716,(R u65 Z25 65)⟩,⟨(R (R Z563 u91 91) u107 107),Z2042,Z3955,(R (R Z563 u91 91) u107 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2357,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1223 96),Z2904,(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1826 98),Z3803,(R u65 Z238 65)⟩,⟨Z632,(R Z2089 u33 33),(R (R Z4033 u62 62) u126 126),Z632⟩,⟨(R u82 Z997 82),Z2458,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u7 Z362 7),Z1892,Z3882,(R u7 Z362 7)⟩,⟨Z660,(R u98 Z2161 98),Z4129,Z660⟩,⟨Z1065,Z2594,Z1065,Z1065⟩,⟨(R u96 Z1437 96),Z3327,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z498,(R u7 Z1965 7),(R (R Z3917 u62 62) u126 126),Z498⟩,⟨(R u7 Z735 7),Z2283,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2724 u55 55) u61 61),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨(R u96 Z1528 96),Z3543,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u98 Z1739 98),Z3733,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z612 u80 80),Z2047,Z3963,(R Z612 u80 80)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2368,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1231,(R (R Z2910 u119 119) u128 128),Z1231,Z1231⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1837 98),Z3829,(R Z298 u66 66)⟩,⟨Z645,(R (R Z2112 u97 97) u107 107),Z4059,Z645⟩,⟨(R u82 Z1009 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),(R u63 Z3236 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R Z1900 u97 97),Z3886,(R (R Z404 u71 71) u80 80)⟩,⟨Z668,(R (R u43 Z2195 43) u59 59),Z4137,Z668⟩,⟨(R u18 Z1087 18),(R (R Z2620 u55 55) u59 59),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1470 u61 61),Z3337,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z2005 u111 111) u119 119),Z3928,(R u43 Z519 43)⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z2309,(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R Z1551 u126 126),Z3591,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u43 Z1766 43),Z3756,(R u65 Z129 65)⟩,⟨(R Z617 u80 80),Z2055,Z3972,(R Z617 u80 80)⟩,⟨(R u27 Z935 27),(R u63 (R u43 Z2394 43) 63),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u27 Z1248 27),(R (R Z2938 u59 59) u61 61),(R u27 Z1248 27),(R u27 Z1248 27)⟩⟩,⟨⟨(R u7 Z310 7),Z1852,Z3854,(R u7 Z310 7)⟩,⟨Z650,(R u34 Z2122 34),Z4104,Z650⟩,⟨Z1025,Z2488,Z1025,Z1025⟩,⟨(R (R u27 Z1364 27) u59 59),(R u63 (R u60 Z3270 60) 63),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1932 98),Z3900,(R u1 Z426 1)⟩,⟨Z716,(R u60 (R u43 Z2229 43) 60),Z4154,Z716⟩,⟨(R u82 Z1113 82),Z2647,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1481,Z3463,Z1481,Z1481⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3935,(R u43 (R u27 Z528 27) 43)⟩,⟨Z781,(R (R Z2325 u111 111) u125 125),Z781,Z781⟩,⟨Z1192,Z2753,Z1192,Z1192⟩,⟨(R u63 (R u27 Z1572 27) 63),Z3632,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z1791,Z3773,(R u7 (R u1 Z205 1) 7)⟩,⟨Z622,Z2064,Z3978,Z622⟩,⟨Z962,(R u63 (R u43 Z2401 43) 63),Z962,Z962⟩,⟨(R (R Z1282 u81 81) u91 91),Z2965,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u7 Z317 7),(R Z1874 u33 33),Z3868,(R u7 Z317 7)⟩,⟨Z656,(R u98 Z2154 98),Z4110,Z656⟩,⟨Z1053,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1053,Z1053⟩,⟨(R u60 (R u27 Z1398 27) 60),Z3319,(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1943 98),Z3909,(R u65 Z450 65)⟩,⟨Z724,Z2262,(R (R Z4164 u62 62) u126 126),Z724⟩,⟨Z1129,(R (R Z2697 u114 114) u124 124),Z1129,Z1129⟩,⟨(R (R Z1497 u95 95) u125 125),Z3495,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z539,Z2021,Z3945,Z539⟩,⟨Z788,Z2330,Z788,Z788⟩,⟨Z1214,(R (R Z2804 u114 114) u126 126),Z1214,Z1214⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3686,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3718,(R u65 Z28 65)⟩,⟨(R (R Z564 u91 91) u107 107),Z2044,Z3956,(R (R Z564 u91 91) u107 107)⟩,⟨(R u82 Z906 82),Z2359,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 Z1225 96),(R (R Z2906 u119 119) u128 128),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1827 98),Z3806,(R u65 Z239 65)⟩,⟨Z634,Z2096,Z4053,Z634⟩,⟨(R u82 Z998 82),Z2459,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),(R u60 (R Z3092 u59 59) 60),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z392,Z1893,Z3883,Z392⟩,⟨Z664,(R u43 Z2179 43),(R (R Z4132 u62 62) u126 126),Z664⟩,⟨(R Z1070 u81 81),(R (R Z2615 u55 55) u59 59),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z1444 u91 91) u124 124),Z3328,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨(R Z510 u66 66),(R u7 Z1971 7),Z3918,(R Z510 u66 66)⟩,⟨Z747,(R Z2299 u61 61),Z747,Z747⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 Z1529 96),Z3560,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3735,(R u65 Z116 65)⟩,⟨(R Z613 u80 80),Z2051,Z3965,(R Z613 u80 80)⟩,⟨Z917,Z2370,Z917,Z917⟩,⟨Z1235,(R Z2911 u128 128),Z1235,Z1235⟩⟩,⟨⟨(R u7 Z305 7),(R u98 Z1838 98),Z3830,(R u7 Z305 7)⟩,⟨Z646,(R (R Z2114 u97 97) u107 107),Z4060,Z646⟩,⟨(R u82 Z1010 82),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1331 82),(R u63 Z3246 63),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1901 u97 97),Z3895,(R u1 Z421 1)⟩,⟨Z669,(R (R u43 Z2196 43) u59 59),Z4138,Z669⟩,⟨(R u82 Z1103 82),Z2630,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1471 u61 61),Z3339,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z2006 u71 71) u111 111),Z3930,(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z2311,(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111)⟩,⟨Z1182,(R (R Z2748 u119 119) u125 125),Z1182,Z1182⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3596,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1769 u33 33),Z3758,(R u65 Z130 65)⟩,⟨Z618,Z2057,Z3975,Z618⟩,⟨(R Z940 u17 17),(R u63 Z2396 63),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1260 u17 17),(R u123 Z2941 123),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u7 Z314 7),Z1854,Z3858,(R u7 Z314 7)⟩,⟨Z652,(R u98 Z2145 98),Z4105,Z652⟩,⟨Z1037,Z2499,Z1037,Z1037⟩,⟨(R (R u27 Z1366 27) u59 59),(R u63 Z3272 63),(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1936 98),Z3902,(R u65 Z434 65)⟩,⟨(R Z719 u80 80),(R u43 Z2230 43),(R (R Z4157 u62 62) u126 126),(R Z719 u80 80)⟩,⟨(R u82 Z1115 82),(R u60 Z2652 60),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1490,Z3465,Z1490,Z1490⟩⟩,⟨⟨(R u27 Z529 27),Z2011,Z3936,(R u27 Z529 27)⟩,⟨Z782,(R (R Z2326 u111 111) u125 125),Z782,Z782⟩,⟨(R u96 Z1210 96),Z2757,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u63 Z1573 63),Z3644,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1796 u97 97) u107 107),Z3774,(R u7 (R u1 Z206 1) 7)⟩,⟨Z628,(R u43 Z2065 43),(R (R Z3980 u62 62) u126 126),Z628⟩,⟨(R (R Z967 u81 81) u91 91),Z2435,(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u18 Z1290 18),(R (R Z2990 u50 50) u62 62),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u7 Z318 7),Z1880,Z3875,(R u7 Z318 7)⟩,⟨Z657,(R u98 Z2157 98),(R (R Z4113 u62 62) u126 126),Z657⟩,⟨Z1059,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1059,Z1059⟩,⟨(R u60 (R u27 Z1403 27) 60),Z3321,(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩⟩,⟨⟨Z455,(R u98 Z1944 98),Z3912,Z455⟩,⟨Z725,Z2267,(R (R Z4166 u62 62) u126 126),Z725⟩,⟨(R u7 Z1141 7),(R (R Z2699 u114 114) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3496,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z543,Z2031,Z3949,Z543⟩,⟨Z790,Z2331,Z790,Z790⟩,⟨(R u96 Z1216 96),(R (R Z2805 u114 114) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3703,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
