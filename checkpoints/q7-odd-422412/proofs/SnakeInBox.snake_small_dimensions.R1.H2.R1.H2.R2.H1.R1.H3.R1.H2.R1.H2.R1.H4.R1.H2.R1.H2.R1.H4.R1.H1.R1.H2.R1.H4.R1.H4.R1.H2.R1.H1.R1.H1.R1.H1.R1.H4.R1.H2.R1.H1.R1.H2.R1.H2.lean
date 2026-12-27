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
private def s2574050 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103366643826842) (lf 130307900137643) (lf 141838208024582)) (node (lf 12013756563) (lf 129206509478091) (lf 3293461) (lf 12013756563)) (node (lf 8043492070650799079562) (lf 1728595) (lf 3285391) (lf 8043492070650799079562)) (node (lf 1053937981860438154) (lf 6241755165) (lf 1687630) (lf 1053937981860438154))) (node (node (lf 84122371432583) (lf 12685058205) (lf 1657386792527921232) (lf 84122371432583)) (node (lf 2080563207) (lf 15906480331) (lf 3260709) (lf 2080563207)) (node (lf 2214846491) (lf 14564368595) (lf 3375485) (lf 2214846491)) (node (lf 11812593834) (lf 778331) (lf 128657893703776) (lf 11812593834))) (node (node (lf 918828891648401546) (lf 14228750536) (lf 958579) (lf 918828891648401546)) (node (lf 972878684850667656) (lf 13893189830) (lf 3162439) (lf 972878684850667656)) (node (lf 53328528777233) (lf 6510288969) (lf 1179664) (lf 53328528777233)) (node (lf 1378164161628233746) (lf 63229100089443) (lf 1378164161628233746) (lf 1378164161628233746))) (node (node (lf 114910844559501) (lf 7047094345) (lf 778303) (lf 114910844559501)) (node (lf 87421711769739) (lf 123709085573321) (lf 3318163) (lf 87421711769739)) (node (lf 11879653543) (lf 121510733439131) (lf 119857237147676) (lf 11879653543)) (node (lf 16443220149) (lf 62129454243913) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 9799024774) (lf 1548349) (lf 129758144315562) (lf 9799024774)) (node (lf 10182981059645284720658) (lf 129206509461643) (lf 3522841) (lf 10182981059645284720658)) (node (lf 51129505521691) (lf 7718264915) (lf 3457393) (lf 51129505521691)) (node (lf 11879686315) (lf 121510733455517) (lf 1917034) (lf 11879686315))) (node (node (lf 900812294115631238) (lf 4228341791) (lf 132506789224625) (lf 900812294115631238)) (node (lf 1253401) (lf 15906611405) (lf 3162419) (lf 1253401)) (node (lf 10671571094) (lf 14564368533) (lf 3506557) (lf 10671571094)) (node (lf 11879702701) (lf 778271) (lf 133057014022256) (lf 11879702701))) (node (node (lf 3154370577) (lf 6912860231) (lf 16443408564) (lf 3154370577)) (node (lf 17044376608779) (lf 53331750412361) (lf 3457359) (lf 17044376608779)) (node (lf 1417385) (lf 6510288981) (lf 126453501706256) (lf 1417385)) (node (lf 102266662445202) (lf 16242229475) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 114361021636748) (lf 15638077641) (lf 3293443) (lf 114361021636748)) (node (lf 120407060603027) (lf 123709085573265) (lf 3473761) (lf 120407060603027)) (node (lf 11879653513) (lf 120960977551514) (lf 95668115193886) (lf 11879653513)) (node (lf 1405154423310975000) (lf 62129453998121) (lf 1405154423310975000) (lf 1405154423310975000)))) (node (node (node (lf 4764917767) (lf 4094124061) (lf 7584194637) (lf 4764917767)) (node (lf 99516339658901) (lf 1679437) (lf 3522845) (lf 99516339658901)) (node (lf 103914386186381) (lf 120410819158163) (lf 3424627) (lf 103914386186381)) (node (lf 11879686285) (lf 1008927827197329612) (lf 119860592590926) (lf 11879686285))) (node (node (lf 11476885643) (lf 12617973936) (lf 132506722107568) (lf 11476885643)) (node (lf 101715094462601) (lf 5436465223) (lf 3359035) (lf 101715094462601)) (node (lf 18144022470681) (lf 5973368855) (lf 3408255) (lf 18144022470681)) (node (lf 16174686383) (lf 12986944728738600517664) (lf 16174686383) (lf 16174686383))) (node (node (lf 5301854219) (lf 127007486189767) (lf 206715971502168) (lf 5301854219)) (node (lf 50031738724379) (lf 62127843434513) (lf 3359063) (lf 50031738724379)) (node (lf 1368103) (lf 123709622395033) (lf 1245208) (lf 1368103)) (node (lf 4094107701) (lf 1612345848116297798) (lf 4094107701) (lf 4094107701))) (node (node (lf 3422740499) (lf 1663051) (lf 3482023) (lf 3422740499)) (node (lf 102815008776339) (lf 132505178579089) (lf 3342691) (lf 102815008776339)) (node (lf 1400875) (lf 53332555817037) (lf 119857371365406) (lf 1400875)) (node (lf 1531963) (lf 128108541313192) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13356032135) (lf 12685107373) (lf 130307833036972) (lf 13356032135)) (node (lf 1237015) (lf 6241787981) (lf 3178785) (lf 1237015)) (node (lf 990878240020267148) (lf 1744981) (lf 3449251) (lf 990878240020267148)) (node (lf 1433647) (lf 6510338139) (lf 123159932829786) (lf 1433647))) (node (node (lf 24740957921293) (lf 178126521466952) (lf 16443662547) (lf 24740957921293)) (node (lf 119309428007049) (lf 114363102478534) (lf 3178821) (lf 119309428007049)) (node (lf 53328528793625) (lf 1540282755513368598) (lf 3539327) (lf 53328528793625)) (node (lf 16174686377) (lf 15101296856) (lf 16174686377) (lf 16174686377))) (node (node (lf 1187857) (lf 1646665) (lf 208914994790492) (lf 1187857)) (node (lf 50029859659787) (lf 62128917192721) (lf 3490135) (lf 50029859659787)) (node (lf 126455112851590) (lf 12765570287955625001034) (lf 131951596797976) (lf 126455112851590)) (node (lf 12685090997) (lf 127008828350631) (lf 12685090997) (lf 12685090997))) (node (node (lf 10134659219) (lf 50033081278475) (lf 3457297) (lf 10134659219)) (node (lf 120409073901723) (lf 132506252353681) (lf 3359083) (lf 120409073901723)) (node (lf 102816082649227) (lf 6510321749) (lf 131951999451166) (lf 102816082649227)) (node (lf 103916399648939) (lf 1630362445917470762) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1138823) (lf 103366643761306) (lf 129207851638955) (lf 1138823)) (node (lf 14161240211) (lf 129207314784459) (lf 3375385) (lf 14161240211)) (node (lf 8043618171440365453450) (lf 6107603027) (lf 3375473) (lf 8043618171440365453450)) (node (lf 1053944578930204810) (lf 123709890978005) (lf 1785946) (lf 1053944578930204810))) (node (node (lf 92919001391241) (lf 12684992669) (lf 1657386792527921200) (lf 92919001391241)) (node (lf 87421443301523) (lf 14832771277) (lf 3309861) (lf 87421443301523)) (node (lf 2214846487) (lf 14832804051) (lf 3391869) (lf 2214846487)) (node (lf 11812593830) (lf 6376087631) (lf 131956428636256) (lf 11812593830))) (node (node (lf 918828892453707914) (lf 1630279) (lf 958549) (lf 918828892453707914)) (node (lf 972878684850651272) (lf 1712209) (lf 3342663) (lf 972878684850651272)) (node (lf 53328528744465) (lf 794713) (lf 113259361976336) (lf 53328528744465)) (node (lf 102816485367955) (lf 194621209395299) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 114910844559497) (lf 14027399367) (lf 25636356158) (lf 114910844559497)) (node (lf 102815008792731) (lf 132505178595529) (lf 3375457) (lf 102815008792731)) (node (lf 12416524455) (lf 121510733373595) (lf 123155772080156) (lf 12416524455)) (node (lf 1515577) (lf 7047274569) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1105927) (lf 4094124085) (lf 129207784521898) (lf 1105927)) (node (lf 10182981059645553156114) (lf 981897982156300426) (lf 3375389) (lf 10182981059645553156114)) (node (lf 85835946946058649289785356) (lf 6107586579) (lf 3482023) (lf 85835946946058649289785356)) (node (lf 12684992683) (lf 121510733389981) (lf 1966192) (lf 12684992683))) (node (node (lf 221195) (lf 4228243487) (lf 132506990739664) (lf 221195)) (node (lf 84628054144109948558278664) (lf 14832738445) (lf 3309875) (lf 84628054144109948558278664)) (node (lf 1302682) (lf 16443482325) (lf 3539325) (lf 1302682)) (node (lf 97318524526737) (lf 1843297) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 5301854225) (lf 5302181895) (lf 1990887) (lf 5301854225)) (node (lf 32437673631771) (lf 62127843434569) (lf 3490127) (lf 32437673631771)) (node (lf 1482921) (lf 6510288969) (lf 131951059927056) (lf 1482921)) (node (lf 133052988022930) (lf 16242262243) (lf 133052988022930) (lf 133052988022930))) (node (node (lf 114361021636744) (lf 14027399305) (lf 3326211) (lf 114361021636744)) (node (lf 102814874558603) (lf 132505178595473) (lf 3490145) (lf 102814874558603)) (node (lf 15637815465) (lf 120410617757850) (lf 1294366) (lf 15637815465)) (node (lf 12416622745) (lf 13282160193960348811304) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 10134560903) (lf 4094074909) (lf 7584194605) (lf 10134560903)) (node (lf 117108525703317) (lf 5436448843) (lf 3359007) (lf 117108525703317)) (node (lf 121508719730843) (lf 133605361344659) (lf 3375481) (lf 121508719730843)) (node (lf 15906250925) (lf 1008927827197329564) (lf 123159127523406) (lf 15906250925))) (node (node (lf 13624369291) (lf 1540280) (lf 1990771) (lf 13624369291)) (node (lf 119309428007063) (lf 5302214727) (lf 3522875) (lf 119309428007063)) (node (lf 18144022470673) (lf 5973270551) (lf 3441023) (lf 18144022470673)) (node (lf 11879686289) (lf 12986944728738600452128) (lf 11879686289) (lf 11879686289))) (node (node (lf 3154370567) (lf 113812943986823) (lf 206715971502136) (lf 3154370567)) (node (lf 32437673615379) (lf 62128917192781) (lf 3408215) (lf 32437673615379)) (node (lf 96218610196615) (lf 123159866671304) (lf 119856968712216) (lf 96218610196615)) (node (lf 12416622771) (lf 1612345848116297766) (lf 12416622771) (lf 12416622771))) (node (node (lf 5570224147) (lf 50033081294923) (lf 3514795) (lf 5570224147)) (node (lf 120407194820755) (lf 132506252353737) (lf 3424615) (lf 120407194820755)) (node (lf 58827831894059) (lf 6510321755) (lf 123155906297886) (lf 58827831894059)) (node (lf 11584834534455804051482) (lf 131957033337000) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 13745036271623) (lf 12685107357) (lf 131957301805228) (lf 13745036271623)) (node (lf 2080579607) (lf 7315529805) (lf 3326241) (lf 2080579607)) (node (lf 990895282651873428) (lf 5973385299) (lf 3539321) (lf 990895282651873428)) (node (lf 11142112670088899674150) (lf 794719) (lf 126458467762266) (lf 11142112670088899674150))) (node (node (lf 42333143965709) (lf 1679561) (lf 16443662515) (lf 42333143965709)) (node (lf 828746454143238280) (lf 114363102478534) (lf 3260741) (lf 828746454143238280)) (node (lf 53328528793617) (lf 1540282755110715414) (lf 83572547584016) (lf 53328528793617)) (node (lf 16174686353) (lf 15101296848) (lf 16174686353) (lf 16174686353))) (node (node (lf 1140957193) (lf 5436416071) (lf 208914994790460) (lf 1140957193)) (node (lf 50031738740763) (lf 123709085573325) (lf 3359067) (lf 50031738740763)) (node (lf 1384489) (lf 12765570287955625000986) (lf 86871887822876) (lf 1384489)) (node (lf 12416622741) (lf 15503777959) (lf 12416622741) (lf 12416622741))) (node (node (lf 12013707411) (lf 58829979607051) (lf 3522833) (lf 12013707411)) (node (lf 120409073868947) (lf 8265082710607389065360) (lf 3391851) (lf 120409073868947)) (node (lf 129205167055019) (lf 6510321741) (lf 133051511095326) (lf 129205167055019)) (node (lf 103916399583387) (lf 1630362445917274154) (lf 103916399583387) (lf 103916399583387))))) (node (node (node (node (lf 1204359) (lf 846779546229620890) (lf 129758144512202) (lf 1204359)) (node (lf 15944596496403) (lf 129207314800843) (lf 3408153) (lf 15944596496403)) (node (lf 1286173) (lf 7718215763) (lf 3408241) (lf 1286173)) (node (lf 7315234859) (lf 123709890977997) (lf 1835104) (lf 7315234859))) (node (node (lf 110511187435657) (lf 851282596235411612) (lf 1657386792527724592) (lf 110511187435657)) (node (lf 87421443301511) (lf 15906513101) (lf 3326245) (lf 87421443301511)) (node (lf 2080595991) (lf 14832836821) (lf 3416479) (lf 2080595991)) (node (lf 11745444006) (lf 6376087583) (lf 131956831289446) (lf 11745444006))) (node (node (lf 5301739531) (lf 5302198343) (lf 958517) (lf 5301739531)) (node (lf 1269787) (lf 53331750412365) (lf 3162443) (lf 1269787)) (node (lf 10625756950164884619280) (lf 6510288921) (lf 119856431841296) (lf 10625756950164884619280)) (node (lf 133603213615283) (lf 133606435250403) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 96766755176584) (lf 14564270279) (lf 3162371) (lf 96766755176584)) (node (lf 120407194837147) (lf 114912858284177) (lf 3408225) (lf 120407194837147)) (node (lf 15637749927) (lf 120960977617098) (lf 126454307012636) (lf 15637749927)) (node (lf 3825639449) (lf 7584161865) (lf 3825639449) (lf 3825639449)))) (node (node (node (lf 188423) (lf 33539064438813) (lf 1941613) (lf 188423)) (node (lf 117108257235091) (lf 1053955576194228362) (lf 3391773) (lf 117108257235091)) (node (lf 85837127663781805736280084) (lf 12470512453668838203410) (lf 3506545) (lf 85837127663781805736280084)) (node (lf 15906218155) (lf 123709890928797) (lf 1982578) (lf 15906218155))) (node (node (lf 614411) (lf 12685090993) (lf 132506990739632) (lf 614411)) (node (lf 84628054252200188107210772) (lf 8707854109071898132620) (lf 3211577) (lf 84628054252200188107210772)) (node (lf 1302678) (lf 14832803989) (lf 3359103) (lf 1302678)) (node (lf 11879702697) (lf 53332555800609) (lf 11879702697) (lf 11879702697))) (node (node (lf 5301985297) (lf 6912794631) (lf 1982694) (lf 5301985297)) (node (lf 50029859676187) (lf 62128917192783) (lf 3162451) (lf 50029859676187)) (node (lf 1482925) (lf 6510288921) (lf 85772107743256) (lf 1482925)) (node (lf 1482805) (lf 1892455) (lf 1482805) (lf 1482805))) (node (node (lf 936845489248239752) (lf 15638143177) (lf 3350935) (lf 936845489248239752)) (node (lf 120407060603019) (lf 132506252353741) (lf 3514795) (lf 120407060603019)) (node (lf 12416524425) (lf 1810525) (lf 102265185058846) (lf 12416524425)) (node (lf 12416524441) (lf 132506789404873) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 11208417415) (lf 4094009373) (lf 13429734148749316948012) (lf 11208417415)) (node (lf 117110136348821) (lf 6241755211) (lf 3490079) (lf 117110136348821)) (node (lf 121508719730837) (lf 119860996235410) (lf 3408249) (lf 121508719730837)) (node (lf 12684992653) (lf 1008927827197264028) (lf 126457662455886) (lf 12684992653))) (node (node (lf 13624500363) (lf 1540272) (lf 64329148424243) (lf 13624500363)) (node (lf 101715094446217) (lf 12322848423588720623686) (lf 3350935) (lf 101715094446217)) (node (lf 53328528793629) (lf 1540282755513466950) (lf 3473791) (lf 53328528793629)) (node (lf 16174686381) (lf 12986944728738332016672) (lf 16174686381) (lf 16174686381))) (node (node (lf 5301854215) (lf 127007486173319) (lf 206715971371064) (lf 5301854215)) (node (lf 50029859659795) (lf 62128917192777) (lf 3424599) (lf 50029859659795)) (node (lf 127005338443943) (lf 119311240331416) (lf 123155503644696) (lf 127005338443943)) (node (lf 12685058227) (lf 15504007367) (lf 12685058227) (lf 12685058227))) (node (node (lf 5570256915) (lf 58829979623499) (lf 3547567) (lf 5570256915)) (node (lf 102815008776331) (lf 123709085524113) (lf 3457383) (lf 102815008776331)) (node (lf 102816082665643) (lf 53332555816989) (lf 126454441230366) (lf 102816082665643)) (node (lf 11584834534455803985946) (lf 1925227) (lf 11584834534455803985946) (lf 11584834534455803985946)))) (node (node (node (lf 22541666230281) (lf 103916399665309) (lf 1974385) (lf 22541666230281)) (node (lf 1677910023) (lf 14027432139) (lf 3178789) (lf 1677910023)) (node (lf 990895282651824268) (lf 6241820755) (lf 3187075) (lf 990895282651824268)) (node (lf 97318524510375) (lf 6510338127) (lf 131956025983066) (lf 97318524510375))) (node (node (lf 95118293082253) (lf 1745097) (lf 1099011914909499570) (lf 95118293082253)) (node (lf 972861642219094152) (lf 13960339658) (lf 3293509) (lf 972861642219094152)) (node (lf 18143888220177) (lf 1777753) (lf 85771570872336) (lf 18143888220177)) (node (lf 8855234388183685070992) (lf 15101264080) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 82209907429036952849055752) (lf 7047028807) (lf 208914994659388) (lf 82209907429036952849055752)) (node (lf 50031738707979) (lf 132505178595533) (lf 3391835) (lf 50031738707979)) (node (lf 3825606697) (lf 12765570287955624935450) (lf 1277980) (lf 3825606697)) (node (lf 16443187381) (lf 1044962122311188646) (lf 16443187381) (lf 16443187381))) (node (node (lf 10403111059) (lf 12175328513094859710474) (lf 3178773) (lf 10403111059)) (node (lf 120409073868939) (lf 8855378520966094717072) (lf 3457387) (lf 120409073868939)) (node (lf 129204361715851) (lf 6510321693) (lf 1425454) (lf 129204361715851)) (node (lf 102816351084699) (lf 130307900334283) (lf 102816351084699) (lf 102816351084699))))) (node (node (node (node (lf 1204363) (lf 102816283967642) (lf 129758144512170) (lf 1204363)) (node (lf 46731190542357) (lf 120410416439435) (lf 3473689) (lf 46731190542357)) (node (lf 33537319477275) (lf 5704933395) (lf 3441009) (lf 33537319477275)) (node (lf 7315365933) (lf 123709890977949) (lf 1884262) (lf 7315365933))) (node (node (lf 110512261177481) (lf 4228341807) (lf 1657386792259289136) (lf 110512261177481)) (node (lf 83573018345606) (lf 14027432077) (lf 3522863) (lf 83573018345606)) (node (lf 86441664369572614550798358) (lf 16443449557) (lf 3441021) (lf 86441664369572614550798358)) (node (lf 1450033) (lf 778319) (lf 131957099724906) (lf 1450033))) (node (node (lf 5301739527) (lf 6912811079) (lf 134706483601589) (lf 5301739527)) (node (lf 17044376608787) (lf 62127843434573) (lf 3342667) (lf 17044376608787)) (node (lf 160532187676712) (lf 729113) (lf 123154966773776) (lf 160532187676712)) (node (lf 133603213598867) (lf 15705358563) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 114358941221000) (lf 14564335817) (lf 3187075) (lf 114358941221000)) (node (lf 102814874558611) (lf 132506252353743) (lf 3440993) (lf 102814874558611)) (node (lf 12416589993) (lf 120960977617050) (lf 131951865233436) (lf 12416589993)) (node (lf 3825541145) (lf 7584161833) (lf 3825541145) (lf 3825541145)))) (node (node (node (lf 581639) (lf 4094124077) (lf 7584194667) (lf 581639)) (node (lf 99516339626131) (lf 1053962173263995018) (lf 3490077) (lf 99516339626131)) (node (lf 85837127663781805736280076) (lf 133605361361107) (lf 3539313) (lf 85837127663781805736280076)) (node (lf 12685025453) (lf 123709890863261) (lf 126456320278586) (lf 12685025453))) (node (node (lf 10403029131) (lf 12617973936) (lf 132506990543024) (lf 10403029131)) (node (lf 84628054252200188107210760) (lf 1695823) (lf 3326265) (lf 84628054252200188107210760)) (node (lf 10671571094) (lf 9003002018649834406036) (lf 3383707) (lf 10671571094)) (node (lf 11879702673) (lf 12986944728738600517712) (lf 11879702673) (lf 11879702673))) (node (node (lf 3154370571) (lf 12027736546106405347334) (lf 7852597305) (lf 3154370571)) (node (lf 32437539397643) (lf 53331750412305) (lf 3342675) (lf 32437539397643)) (node (lf 12081004712) (lf 123709622493337) (lf 86871619387416) (lf 12081004712)) (node (lf 4094074931) (lf 57731273482279) (lf 4094074931) (lf 4094074931))) (node (node (lf 5570207763) (lf 14564270217) (lf 3449251) (lf 5570207763)) (node (lf 120409073885339) (lf 123709085556881) (lf 3539297) (lf 120409073885339)) (node (lf 15637881001) (lf 53332555817045) (lf 113260301500446) (lf 15637881001)) (node (lf 101716906541208) (lf 132506789159081) (lf 101716906541208) (lf 101716906541208)))) (node (node (node (lf 13355901063) (lf 12685107381) (lf 132507057873069) (lf 13355901063)) (node (lf 954862087519248530) (lf 5167996941) (lf 3522847) (lf 954862087519248530)) (node (lf 846763051944411276) (lf 133055135768722) (lf 3424633) (lf 846763051944411276)) (node (lf 15906349229) (lf 995415378645057692) (lf 131955220676686) (lf 15906349229))) (node (node (lf 15944059559947) (lf 1507504) (lf 1666395641519816754) (lf 15944059559947)) (node (lf 119309428007061) (lf 114912858300615) (lf 3547567) (lf 119309428007061)) (node (lf 18144022437905) (lf 1540282755513466902) (lf 3506559) (lf 18144022437905)) (node (lf 11879653521) (lf 123709823844560) (lf 11879653521) (lf 11879653521))) (node (node (lf 5301985311) (lf 126457260597382) (lf 206715166064696) (lf 5301985311)) (node (lf 32437673615371) (lf 62127843385361) (lf 3473751) (lf 32437673615371)) (node (lf 127005338427527) (lf 1794139) (lf 126454038577176) (lf 127005338427527)) (node (lf 12148170901) (lf 15504007335) (lf 12148170901) (lf 12148170901))) (node (node (lf 5570453523) (lf 58829979639883) (lf 3383707) (lf 5570453523)) (node (lf 120407194820747) (lf 132505178546321) (lf 3309929) (lf 120407194820747)) (node (lf 129204361732267) (lf 6241869853) (lf 128653464518686) (lf 129204361732267)) (node (lf 11584834533905444192282) (lf 59930564976683) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 40133852274697) (lf 103916399599773) (lf 62129722695761) (lf 40133852274697)) (node (lf 2080563219) (lf 14832738507) (lf 3195173) (lf 2080563219)) (node (lf 1302559) (lf 7852433491) (lf 3219847) (lf 1302559)) (node (lf 96768768688294) (lf 6510338079) (lf 126458870415456) (lf 96768768688294))) (node (node (lf 112711552868493) (lf 1745101) (lf 2007157) (lf 112711552868493)) (node (lf 972878684850667668) (lf 13960339654) (lf 3342661) (lf 972878684850667668)) (node (lf 53328528777241) (lf 6510288981) (lf 86871082516496) (lf 53328528777241)) (node (lf 1466419) (lf 1859683) (lf 1466419) (lf 1466419))) (node (node (lf 97316510998665) (lf 5973352521) (lf 208914457788476) (lf 97316510998665)) (node (lf 87421711769747) (lf 114912858316945) (lf 3490139) (lf 87421711769747)) (node (lf 7046897705) (lf 12765570287405265141786) (lf 113260167282716) (lf 7046897705)) (node (lf 12685058197) (lf 7584161895) (lf 12685058197) (lf 12685058197))) (node (node (lf 14161207443) (lf 120410416455883) (lf 3277077) (lf 14161207443)) (node (lf 6862900449933387776138) (lf 8855446076609772716176) (lf 3309933) (lf 6862900449933387776138)) (node (lf 837765199746654346) (lf 6241820701) (lf 1523770) (lf 837765199746654346)) (node (lf 103366643826858) (lf 130307900334251) (lf 103366643826858) (lf 103366643826858))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf22d5c2670481 0x98c15e45ad8586 0x14bc24945af8582 0x16c628c85168927) (w 0x16ce28b85190a0d 0x16d628b851909cd 0x138a2dbc3df08a1 0x14b423144938926)) (q (w 0x14bc271447788ee 0x16ee297852c8b73 0xed42dec46309c6 0x12c629784b08b7f) (w 0x17062bc82d90a7d 0x51c25e84e10945 0x11c427a45c38472 0x16ee2dd851289eb))) (q (q (w 0x16de2db85c588c6 0x16aa2e3c28506c9 0x172e15f85c9853a 0x14b42e6c52f0a05) (w 0x174623184270b9f 0x6922e9c475092d 0xb0c15f45d582f6 0x14de29b84628baf)) (q (w 0x125c23184750a71 0x4b403e812a892f 0x15a40bd856c8bb3 0x176e052812c8ad3) (w 0x177616c81430769 0x222e5c5cb0581 0x147425445df838e 0x1114105845a8953)))) (q (q (q (w 0x115c2d984228bc3 0x7222d9c40f07be 0xc842e445e383a6 0xda41b383b90776) (w 0x17960f5814e8b93 0x1396291852509c9 0x13aa2f3c2e70779 0x142c26445e989da)) (q (w 0x17ae17983bc8993 0x22265c4ed0995 0x136a074c0e901da 0x17b627184db8a5e) (w 0x8dc2f7c18f0449 0xb8412045f18466 0x118a2fac3850be7 0x7b42f245338a66))) (q (q (w 0x17de16d82408bcb 0x222fcc3a10b05 0x146426a45fb81ee 0x134629784d089ab) (w 0x8d2253c475094d 0xd0c2c245fd8352 0x180629285228bff 0x53a239c4730929)) (q (w 0x15fc2be8217035a 0x8642f24495831e 0x12e411c46038afe 0x51c23684a48c0b) (w 0x1296143836888db 0x4a2303c07f06cd 0x182e07886098146 0x183607a80f10011))))) (q (q (q (q (w 0x1022307c0f5025d 0x149426e461182f6 0xeea309c4d309bb 0x185616d82bd053e) (w 0x25a30bc1b50469 0x1e40ef832d022a 0x10b413483f080f3 0x9b42184097885e)) (q (w 0x11c4284411584ce 0x158c1bb859888e3 0x186600b80088a13 0x186e0f781670469) (w 0x161230ec44108a9 0x14bc27c461f8736 0x29405185fa8a5f 0xafa310c12d0256))) (q (q (w 0x5cc0fa462384aa 0x5340f746258422 0x146428846278292 0x13e62e684f88a23) (w 0x10c421682a50831 0x892314c16f0b9b 0x13e41fd462b83b2 0x11bc29344f9884a)) (q (w 0x4aa237c51708ba 0x764100451781f2 0x5d40d0452783a6 0x18be28e84648c5b) (w 0x18c60a38001093a 0x119623384650001 0x29a233c26304ad 0x4aa319c003000e)))) (q (q (q (w 0x6a40c1463581ca 0x8ca31bc1a3034a 0x5c15f46398412 0x3cc303812e8c77) (w 0xb0423382bc8c0f 0x6e4112823088cf 0xd9a112c1490296 0x11d4259423181f2)) (q (w 0x12ce220845c88eb 0x4b231ec07f0251 0x12c4290463f802e 0xc4019840a8963) (w 0x190e14282c08c83 0x682322c3df08ad 0xc4095464782f6 0x13f628584fc8c93))) (q (q (w 0x192e0c5818f0341 0x562326c1610341 0x6840d28161002a 0x193e01881a482c3) (w 0x4b227dc52509f5 0xd8c0954651802a 0x12e428e84cc8ca7 0x131628e84c4899b)) (q (w 0xef42fac3830be9 0xb9c1db46558772 0x1966142836a8caf 0x117a32dc2530571) (w 0x94415f465d881e 0x13ce28c84f28cbf 0x90228cc3850481 0x5ac1f84661864a)))))) (q (q (q (q (q (w 0x9021f8c42b085e 0xe0c28c466384ca 0x19961a384548a33 0xfea333c0330579) (w 0x99415f466989fa 0xb842fb466b877a 0x19b60d382368bef 0x19be11b81d90469)) (q (w 0x19c60a5814d037a 0x8e4000862f0971 0x7240ea82328973 0x78422441c98bc6) (w 0x8cc0b381ee8893 0xbcc12045e3846a 0x18be07b812a85e7 0x19ce1de82a30771))) (q (q (w 0x19d611d823f06aa 0x19de1d383a10b21 0xee233cc07d0259 0xd9233dc3bb04ce) (w 0x9a41de467d8642 0x9e01382408cff 0xe4e1c9823f0729 0x14321cac2d90769)) (q (w 0xa1415c468189da 0x1a1602485408d07 0xa7c1b346878afa 0x26c093468986d6) (w 0xf641e4468b8752 0x1a3617783ba87b3 0x16ee23185bb08a9 0x16f41d8468f8882)))) (q (q (q (w 0x1a4e26e85308d23 0x1a5600e81e7015d 0x9ce13982790971 0xd9c1b280330519) (w 0x36c114812684f3 0xc2c18184b88d2f 0x1a6e1a782408d33 0xbb4179469d86a2)) (q (w 0x1a7e24983b485e7 0x1a8611480cb024d 0x1a8e29d81330a99 0x692352c37306b9) (w 0x17b41d8464d8c9a 0x5b401446a786b6 0x11ac25a84c68d53 0x13aa263c00104fa))) (q (q (w 0xb5421046818d02 0x38c09543e187c2 0x1ab624b81268d57 0xed234fc69f024d) (w 0x6dc11b46af8592 0x125e24b86968d63 0x1a42298c53108c5 0x149429846b386fa)) (q (w 0x1ad622c85238a46 0x8e235bc3730d21 0x16e41d744bf897e 0x13b426c452d8a5a) (w 0x16e60c6841a89b3 0x11d429c46b98816 0x7de23181f70d77 0x8da35ec21103e5))))) (q (q (q (q (w 0x1afe0dc843102de 0x13ac276852908bd 0x14a616183ba89d7 0x118a2f6c5ed0765) (w 0xf7c1e845cf8b9e 0x139c26a83368d83 0x1b1613884088d87 0x9042fb82810579)) (q (w 0xa0c1c283648d8f 0x1b2e04c812c8d93 0x118a25ec4bd0471 0xb7415e45358a6a) (w 0x14b423142818502 0x1336266823885bb 0x118a26fc4ed09bd 0xd4145452d8d76))) (q (q (w 0x4ba35dc407080a 0x14b40f946cd818a 0x14b62de83b283e7 0x16f6231869306b5) (w 0x1a4e1dd83250779 0x1122367c3830b8d 0xe9434b432b8656 0x1a5e1cc86a48893)) (q (w 0x1a7a352c3990d6d 0xe64353439f873e 0x11a623480008733 0x51a000c46b0001) (w 0x127c0a3446b893a 0x127e2508146893b 0x8e20a3c4a3028d 0x14e423142398976)))) (q (q (q (w 0x1236292848c88c7 0x123a23cc50b08f1 0x12dc23d448f89da 0x122625b848888f7) (w 0x1302248c4b70921 0x147c24e44a18a3a 0x127e280849e893b 0x120211cc5010471)) (q (w 0x1384234448189c2 0x128e27084bc88d3 0x12ba24dc4b50935 0x12d400044af896a) (w 0x12d611386248003 0x14c225bc0d10d79 0x173c21244bb89ba 0x130613f82bc897b))) (q (q (w 0x1062270c0c50255 0x106621584310326 0x8d2276c0e10255 0x173c21045018446) (w 0x142e03f83148843 0x133a28ec38f0d19 0x6d40a7451f8002 0x14e6066868a8a4b)) (q (w 0x12f22e7c4bb06b9 0xa741b244bd881e 0x1a7e34982408c4b 0x184e1ad8613066d) (w 0x1a9e18483470136 0xd6a286c4df0a19 0x10d622e84b7086a 0x115225bc6b90809))))))) (q (q (q (q (q (q (w 0x914139446f88de 0x128c27f42458496 0xda2125c187082a 0x18ec0964415850a) (w 0x104c20885c289ff 0x8dc0d384268b87 0x144c22b81e3089e 0x1ade28984510a06)) (q (w 0x6d60da82190469 0x130e00084c3049d 0x10d225bc285096d 0xd6a21ac37701a2) (w 0xb7235ec0cd06ee 0x57c1f542dd859a 0x1b4e20784588da3 0x101236ac1bb0469))) (q (q (w 0x14400046d7878a 0xa5415a46d9897e 0x3400042958532 0xc3236dc2b5005a) (w 0x1b7619a833900e6 0x1cc18686db099d 0x1152039c3350672 0x8da267c4510da2)) (q (w 0x13941d846d18376 0x110436946df88ba 0x1b0e36183b08da7 0xf1436b829f0d75) (w 0x80c0ea81ca8d77 0x3ac10146e1840e 0xda404183168dc7 0xe1414186c9062f)))) (q (q (q (w 0x1a741dc4283847e 0x1b9617983ba8d93 0x8cc06080790185 0x8ec1f6841880f3) (w 0xe2c1c482408183 0x102c15485b88713 0x654034438b880a 0x84427583b280d3)) (q (w 0xa8c2d543ed86fa 0xc5c1b24419864a 0x13ae1618430862f 0x1922d5c2a30481) (w 0x84421a45b9807a 0x1b9e19085c6886b 0x9f2374c18d02fd 0x109213ec605098a))) (q (q (w 0xe241b444c58d02 0xcd4008824e8dd7 0xc943734011866e 0x1b9e12882b8849f) (w 0x16b22dac5b50761 0xa7c33045ad850a 0xb04019812a8ddb 0x1bc61a183b48ddf)) (q (w 0xafa379c31106cd 0x1a04213425384a6 0x1bd618483368d03 0x115a37bc3090669) (w 0x177c10045c58b8a 0x1bee2fb83ba8df3 0x1bf622583c70879 0xe5237fc47503e9))))) (q (q (q (q (w 0x1b7a1cac2d9098a 0x11ba262c37d0282 0x5ac1f946df8882 0x110c2e1470184da) (w 0x79c22b4703888a 0x3441ad470587ce 0x1a6034814e8e0f 0x15f2384c0df0011)) (q (w 0xd34352470b809a 0x1c3e1e2840a8e1b 0x170a388c2c10b01 0x1c22389c3e507ce) (w 0x15c2c0470981c2 0x34c06b80008e2b 0xe3c1c6824081a7 0x81a38bc3b701af))) (q (q (w 0x150238cc20303aa 0xdd41cc471b8096 0x1c7602585808733 0x182238fc17b0405) (w 0x5640d2460981e6 0x10cc1ec47218c9a 0xda4041836487b3 0xc9419083668e47)) (q (w 0x142e190850a8e4b 0x1c9e1e3843d0899 0xafc160829d051d 0x1cae0e281fe8e53) (w 0x102c20382a10515 0x1cbe17483ba8e5b 0x1cc609585db0e11 0x6dc399c1ed046d)))) (q (q (q (w 0x1cde0f582328e6b 0x6cc28047398442 0x71e0e382008a03 0xafc333807d0c31) (w 0xafc14f86628c33 0x1cbc349829f857a 0x8841194663877a 0x88c110814e8e77)) (q (w 0x1cfe1ed81588e7b 0x1ae23a0c017014d 0x16021e2c6d7078a 0x85c0a746b9809a) (w 0x2040ff47438432 0x65402040818406 0x150208cc1190236 0x223a2c58b05a2))) (q (q (w 0x156a333c07d0cce 0x12c432e47478282 0xae2258c211096a 0xc8c2d542e385c6) (w 0x1b822d5c36b06d2 0x6c40d046e182f2 0x102c37484048e93 0xaf413185aa880b)) (q (w 0x103420442638582 0x129c0cd45ab84e2 0x129e1c685f68337 0x22374c3b9077a) (w 0x198a3a5c0a3014a 0x40c095466385d2 0xa7e192829e8e9b 0xf6c0d2474f8832)))))) (q (q (q (q (q (w 0xdc01c86308ea3 0x10de1e08436806f 0xa8620382a10815 0x15aa318c2d1084d) (w 0xdf41d8422b8456 0x1d5620b84068ea7 0x11841ba85ed06b9 0x1d5e0d4814e8bdb)) (q (w 0x176c2fd4759835a 0x89c2be45fb8256 0x1d0c11a475b8c06 0x1d6e3ad82348ebb) (w 0x6823afc2290afd 0x8d42f287618316 0x1d8411a475b8eb6 0x1d8e0d4857c8ec3))) (q (q (w 0x17b23b2c2270bca 0x7ac3ab476784ee 0x15f23abc75b03da 0x176c004422b8456) (w 0x182c115820301ea 0x1d5c115814f0312 0x1d6c11687650afe 0x15aa305c1ed03d6)) (q (w 0x58c0d147578ebe 0xb3c2f6475b82ce 0x16d422a45ed84ee 0x192e32582028b6b) (w 0x67a3b2c1d903fd 0xc523b4c16702c6 0x5dc31b43158646 0x5d4325476b834a)))) (q (q (q (w 0x1d960e987648c97 0x10c220bc417012d 0x1c0433f476d85e6 0x76411a81b107e6) (w 0x4720ecc16f03de 0x19fe1c783bb054e 0x1dbe0d081fb0469 0xa323b3c2cd0ecd)) (q (w 0x1502344c36b0d12 0xdf42b04771809a 0xddc36f477386e6 0xee433983968dbf) (w 0x157436f858c8eeb 0x184e23086128dbf 0xc243bbc43d0b19 0xf8c13947798602))) (q (q (w 0x13d426e83d106ba 0x92419c84d709a6 0x1b5c16085870b02 0xefc1ff84030b1a) (w 0x1de418483030616 0x15741a383770c26 0x26423081810aa2 0x160c07180c50c66)) (q (w 0x29c00b800b01f2 0x77429381ff00fa 0x606305814d03a6 0x6060c0860b0c35) (w 0x161a0ffc2490b01 0x60409643e38782 0x9c438841818456 0x136c19c835d0492))))) (q (q (q (q (w 0xdc087848b09a2 0x26400b86130616 0x2c230813d025a 0xa9c021400b868e) (w 0x1504153c06500d6 0x111422585870016 0xddc1a3846f0dbe 0x8643a1815b02da)) (q (w 0x160c0c08209045a 0x183407180f90aba 0x8ac0f180c501ea 0x1c0a005c60b0aa2) (w 0x2c0954181848e 0x4ac115400b8456 0x117c0c0845c845b 0x141426886010672))) (q (q (w 0xf7c23084270d6e 0x91e096822a8303 0x8dc0db87710af9 0x161a1ffc00b0e86) (w 0xc242c6844b0302 0xddc2c581a70c26 0x56c12380990aba 0x1d0c0dc80c50412)) (q (w 0x160c005823701c6 0x175c115822d01f2 0xd1c1ff8581002e 0x3d40788009048e) (w 0x2942a8822d0456 0x3d40788009048e 0x2c119822d0456 0xd7428684248017)))) (q (q (q (w 0x60613b840f05a2 0x8ae1198495046d 0x8aa0a9c1530345 0x6640f885510c16) (w 0x55c0d2422d8016 0x3c6078812a848f 0x45c08d82ab0081 0xffe0bd872c822f)) (q (w 0x1752237c6510ba9 0x11bc004448b802a 0x4ac07a800b0b12 0x151c284818088df) (w 0x60623085930b46 0xfea24ac13f0bd9 0x134429783390566 0xd1c20784250a06))) (q (q (w 0x15142ce859105a2 0x9dc16884f88567 0x112c1e583dc89a7 0x164c0ec85b30b2a) (w 0x2a4230839509a6 0x2c0d383f5045a 0x1132269c23303c6 0x134a26bc3cb07ba)) (q (w 0x8f417e44d3881e 0x13e633a83bd0eea 0x13e426b850b0df9 0x6bc11680a903b2) (w 0x766119800b0362 0x159c2cb84950b45 0x50c1a684d2892b 0x8b424a8181045a)))))))) (q (q (q (q (q (q (q (w 0x2c0d881af034e 0x152c09f87668303 0x60429e85470a86 0x6940b882b303b2) (w 0x26400b80150e52 0x1aac1168461025a 0x4ac07c80f5018a 0x6bc0d3846f07ea)) (q (w 0x8cc0ee81d30362 0x1dbc0058759042e 0x29a0c0c00b0256 0x4b40c0822d0152) (w 0x18f434440f181e2 0x8f41cb4181800e 0x103430841d98476 0x11be3b985088567))) (q (q (w 0x2a24ac1d90cf5 0x53c11b81630346 0x134e11a8219042e 0x177422187130d01) (w 0x4f416c84c5072a 0x5ec22583c689af 0x71c0418081087a 0x1c0738116838f)) (q (w 0x9c4159857689f3 0xddc1ae86d308b2 0x136c06280fb0ae2 0x149c28a86010a26) (w 0x110427c855b0cca 0x7740ed81c70af6 0x85c0d481af03c6 0x8b423082330386)))) (q (q (q (w 0x53c10b81b10b16 0x2c26981a9035a 0xddc35340f181e2 0x80406280fb0b06) (w 0x13e42c6855d08c2 0x8b40ee81db038e 0x53c07881c3042e 0x134c0d781a9035a)) (q (w 0x6640f8822b0016 0x7c411540f18016 0x16020e1c00b0332 0x71e16182d10c46) (w 0x1104115c44b0b19 0x109428385b108aa 0x103c2d98587038e 0x5e40048589068e))) (q (q (w 0x3c4116876502f6 0x6bc2a081a703c6 0x70c00581b10b16 0x1732078c217046a) (w 0x134a0e1c19f02f6 0x2e00580f10eb2 0x3c621e83610629 0x71e17782f50481)) (q (w 0x108a116c0150345 0xbcc06042b387be 0x9dc1ae40c1847a 0xbbe17b824085a3) (w 0x108217bc0ef06cd 0x9b41f94361881e 0x134e0b983f88843 0xaf227cc3730ae1))))) (q (q (q (q (w 0x3442e7450585d2 0xd1c2a84507844e 0x142e13483f28a13 0x14361a183470aa9) (w 0x6b40d7826b0051 0xef41dc823700f2 0x15f428ac60b0bb6 0x1424113833d0bfe)) (q (w 0x14be0bb81a08a4f 0x8a629382290ad5 0x149e11d869d0bd5 0x5ac0b2c1650345) (w 0x8ec14785ae82d7 0x19e13780668a87 0x1602292c1b90a49 0x15722a5c58b059a))) (q (q (w 0x6dc0a745978196 0x17222e7c1b30b67 0x1a1c2b545c9870e 0xbcc0e381bc8bdb) (w 0x184638e854085e7 0x1d6402082210239 0x89c2be81a30ed6 0x2c3af461383e2)) (q (w 0x18f600c873e8c37 0x1af2328c3a10de9 0x4c429c43a5874a 0x19961d086a68a73) (w 0x60220bc149082d 0xe8437b418181e6 0x1a0600386e08743 0x3fa16ec39d05b9)))) (q (q (q (w 0x1ada07fc003000a 0xdfc2e1468987be 0x162a353c55d0966 0x540d181b10d12) (w 0x161c0b080310012 0x89c2be82290896 0x1d5c096812b00fa 0x88435346bd83e2)) (q (w 0x1872353c1cd0412 0xf9c353823303c6 0x10940a7822907ca 0x69c0d481ad084e) (w 0x163429085130a06 0x1876113857d0d7a 0x68c3058015014d 0x18742c546a7846e))) (q (q (w 0x89c2be86a70362 0x1d5c096812b00fa 0x1f4353461d83e2 0x1a9e3ab812d0256) (w 0x11fc11c83e9093d 0x434037831f0112 0x162c11480d10732 0x6b40a781cd0362)) (q (w 0x6bc2a081410352 0x160a037c2270afa 0x11c4213806f0c42 0xed427784e90922) (w 0xfb41be84130822 0x1cf42ae84c50282 0x2a430582330412 0x69c3ab822908c2)))))) (q (q (q (q (q (w 0x6c42c581af0a82 0x7c4113857d035a 0x1cf426b855c80df 0x6b40a781cd0412) (w 0x8a40d385510352 0x162c0d7854108c2 0x226113857d0362 0xf941f3870308a9)) (q (w 0x109c044823303c6 0x13a427384710b62 0x15440a185dd072a 0x6c42a0858b00de) (w 0x8a423081a7035e 0x15f435382270afa 0x1be2c281f1044e 0x88404780df022d))) (q (q (w 0xa4417e4007800e 0x21c33d83bb0c0a 0x43c085801f06da 0x4f423d849100ba) (w 0x143c2098424810f 0x11ac01b820d010e 0x162c0d78541034e 0x6b40a781cd0362)) (q (w 0x4ac06282af0352 0x1d5c03782270afa 0x146c382403783e2 0x15f40d8858b0452) (w 0x122434a4087844e 0x8a42328037010e 0x11c3ab812d0132 0x6bc2a0813d008a)))) (q (q (q (w 0xde113857d03e2 0x7404384890155 0x15f40d785410452 0x18e4085401d844e) (w 0x2ac056805b03c6 0x11609e84890922 0x170c1bf870308b9 0x162c0f182330412)) (q (w 0x6b40a781cd0362 0x11e113857d0352 0x121424682110215 0x7c02d8047015a) (w 0x1504022852b027a 0x8a4113857d035e 0xf9418384a2803f 0x162c1148461066e))) (q (q (w 0x51c113857d0362 0x11e402e803b0072 0x109c00f80ab090e 0x74022850f084a) (w 0x8a409e8037010a 0x15040d3861d09a2 0x7340d8858b035e 0x2640d481ad029e)) (q (w 0x15f409580c5025a 0x760f88757044e 0x18dc2c683c50b0d 0xce4328828b0492) (w 0x3842c180150cea 0x8a423086350e12 0xabc113857d0362 0x1d5c09680990256))))) (q (q (q (q (w 0x742ae401f83e2 0x1bc30e84d1003e 0xe34309401d8aa2 0xa142fb8103012a) (w 0x5416082bf0c6e 0x29c31986750486 0x6bc11484610672 0x15f40d481ad029e)) (q (w 0x2642ec812b044e 0x16040f88757025a 0x1bc30e84d1003a 0x1604122835c803b) (w 0x1bbc181830b06ee 0x4ac1218583018a 0x28c19b83390bf6 0x157405d80990e96))) (q (q (w 0xd44014822103be 0x182c28a85db0466 0x6a40d6814f003a 0x15f41148461035e) (w 0x187426d84d1044e 0x1a9c0f8875700de 0x760f882270afa 0xf4a00fc36d06cd)) (q (w 0xa1413140378782 0xee3a783ba8073 0x162c16c8585077a 0x68c0d781b10a82) (w 0x6c43a240458586 0x16040d18047835e 0x74113857d008a 0x7402386a6808b)))) (q (q (q (w 0x16e0f882270afa 0x6409686670255 0x11402d8581057e 0x7416181f10eae) (w 0x14f4167855e803b 0xd40c68182808b 0x16e15e81a10802 0x25a02ec1830341)) (q (w 0x95a037c1a1031a 0x119a042c7290a86 0x12b40f44087806a 0xdb42944089893a) (w 0x25637683ba811f 0x8fc19182fd076d 0xa1431b4097847a 0x37e10884b28157))) (q (q (w 0x106a070c2850b5d 0x119a085c4070542 0x117a086c0030512 0x6c432341178e06) (w 0x74005856c831b 0x1992106c61b03bf 0x170a113c0cd06ee 0x8540a3422985ae)) (q (w 0x9160d4862c8473 0x1602145c4410b51 0xcc0804047808e 0x114a040c0810406) (w 0x85c2d942a187be 0x194216cc2370432 0x64c2034307868e 0xc0400f41938216))))))) (q (q (q (q (q (q (w 0xc7e29184b2803f 0xc8e1d884e50965 0x1ca1cac2e70861 0x5a403c40738492) (w 0x119a1ccc2370772 0x742bf43b78006 0x15fc0b98588878b 0x46c017804087a7)) (q (w 0xc02e402f823a 0xf9e04d855080bb 0xfa609b81390a8d 0x10c20cdc19b08c5) (w 0x7429a43ed85d6 0x7ce00e81f28803 0x682208c17b0c99 0x103c26941938326))) (q (q (w 0x106e0d782348827 0x94a229c1b30469 0xde425144618bee 0xdec1bc84be88e3) (w 0x11ee1a586ae88f3 0x116a238c37b08e1 0x1052227c423089e 0x13f41fc441581de)) (q (w 0x11fe00e847687f3 0x121620783f90801 0xef2243c6ff08c5 0xe340e3448985d2) (w 0x1a74246c3bd0772 0x6439444918a3a 0x117c1fb835c8033 0x127616d84c087ef)))) (q (q (q (w 0x10ba24fc69d0ca9 0xb6c34e405b80b6 0x1306194811c895b 0xee41dd834f038d) (w 0x4541548240898b 0x6ec1f64115885e 0x25604a82bc87db 0x13c23444d18912)) (q (w 0xbe41dd405380a6 0x456192811488d3 0x20e21e808301e1 0x3c6205803104c5) (w 0x1742177c2f105dd 0xfbc12042f187be 0x87410f814e87df 0x87e0bc86e2843b))) (q (q (w 0x15f2269c3430761 0xdcc22e44d78346 0x6ae0d581a089b7 0x134c1be80450de1) (w 0xe9618483a4808b 0xd6a269c7150ad5 0x14dc35684df0662 0xb342df43318d22)) (q (w 0xcc606d833086b7 0x116422e829b0495 0x1374149835c8497 0xa4e1b885310a5a) (w 0x40600180050201 0xa6e07e80fb0011 0x109a06dc0db0afd 0xcb405e44598e26))))) (q (q (q (q (w 0x71410044dd864a 0x10b40cb85cc89cb 0x6260c4814e885b 0x13a609a813b0a79) (w 0x6f60a5814d0379 0x13a627487470a7d 0x158a005c00b0789 0x86422943c58266)) (q (w 0x4e409a854c89df 0x153c09f855a8a1f 0x50c2a7450f8a1e 0x4e429d45158276) (w 0x171228ac5150a7e 0x1164212451b87be 0x10161428404884b 0x16a42d3828b086d))) (q (q (w 0x5fe324817e886f 0x7d222cc2230c2d 0x53400341f5803a 0xe660f68398800f) (w 0x25a1cec39d08f5 0x740fb40978642 0x11ee00e848683ef 0x118221ac01d0869)) (q (w 0xe6c0224461847a 0xb461d182d0808b 0x1692039c3a700e5 0x103c2d0439b886e) (w 0x110c0f382288747 0x115c2118427088a 0x26c350422988a2 0xef43498354884f)))) (q (q (q (w 0x115e33a82fd086f 0xee2089c1130255 0x14f2243c38d0982 0x1a8c2a744c1826e) (w 0x148e34e83bc8a3b 0x13141c18385038e 0x147409884c0870b 0xee41a786e48983)) (q (w 0x42e0cb810a8a53 0x14ae2a4804b0b29 0x13a42a383c50ae5 0x15942138574878b) (w 0x17f2213c58f0aae 0x6a4297453b8446 0x37e1bb80de8a5f 0x14742ad813d0a7d))) (q (q (w 0x6b411b44c18982 0x14f60bd81928a3b 0xda4180836d0d85 0x954321453f86d6) (w 0x151e07986f28a87 0x9e2252c0f70949 0xea42b545498c4a 0x102e040840a8753)) (q (w 0x9e21d3c3a70b01 0xeea13cc23f061e 0x19dc30f854d8a32 0x187c04a83bc8ac7) (w 0x19ac30f40958ac6 0x10a2b1c677012a 0x58c11b40438322 0x4ac1b182ba8adb)))))) (q (q (q (q (q (w 0x19ec1d385630752 0x25430f83bd04ca 0x157425a857e812b 0x52431e42bb8b12) (w 0x187a1b1c6370306 0x5e439044b58772 0x1764053812c8ac7 0x169631783a88b1f)) (q (w 0xda42d2829d0519 0x22146c5f9012a 0x189c31543698c5e 0xe9a2d2c237046a) (w 0x187c15183830be6 0xd522d3c5f9012a 0x12d433d83210bb6 0xa3407980f70012))) (q (q (w 0x2541d4861f0a92 0x722146c5a70bf2 0xc8419387270a8e 0xea425a844b06aa) (w 0x25430f828d05c2 0x127a0e4c5a70bf2 0x72430f809505b6 0xf720e4c28d0bf2)) (q (w 0x4b438080a7002a 0xd9407282b70b4a 0xd5419087250a8e 0x17e41d484b5089a) (w 0xa3417082e70b4e 0x7241e580950c3e 0x169c34d84b4814f 0x25414682e105b6)))) (q (q (q (w 0xea428b80a70c3e 0xc3c36740a78bf2 0xb8405385f90d8e 0x72604a861f074e) (w 0x129439185430011 0xa1425b83c90a32 0x29c1d481c90bf2 0xe9c17082e705b6)) (q (w 0x11dc04ac0950c3e 0x1574258858a814f 0xfa42b941c98b12 0x12ea146c5150aaa) (w 0xb4616882b7812a 0xe4216dc5eb01ad 0xfc2193c23b047a 0x19ba1aac2a30552))) (q (q (w 0xbd41de43918376 0xea60c5817e874f 0x14b21f4c09508fd 0xe8c2d143f1812a) (w 0x1644166859c8747 0x7b60f6851c88ef 0x11fe0e28175029d 0x80224fc21f0df1)) (q (w 0x2223fc20308fe 0x87e10f849f01ce 0x14ca24fc1790011 0x19c42f144a5812a) (w 0x12d604a85bc8963 0x49a25bc0950b69 0x25419a4127812a 0xed604a83b4866b))))) (q (q (q (q (w 0xd721d8c0950761 0x2541ac435d812a 0xece04a83b286b3 0xce21d7c095075d) (w 0x25419d4339812a 0xcde04a83368677 0xad21afc09506bd 0x25434842b5812a)) (q (w 0x145604a868e8977 0x16ea28ec0950d41 0x254231452d812a 0x14c604a853088c7) (w 0x14d2299c0950a6d 0x25436d4535812a 0x7de04a81f68a6f 0x1ab22a1c0950db9))) (q (q (w 0x25421a4547812a 0xa5604a8294886b 0x16fa008c0950021 0x2542834549812a) (w 0x155604a87068a0f 0x16da1b0c09506c1 0x25435a4591812a 0xc7e04a831e8b4f)) (q (w 0x10020f9c09503e5 0x2542424401812a 0xfde04a83f6890b 0x66a25ec0950979) (w 0x254198419b812a 0xa4e04a82928663 0x146a23dc09508f5 0x254213451b812a)))) (q (q (q (w 0x16a604a8752884f 0x1aca2d7c0950b89 0x25419145b3812a 0xd6e04a835a8647) (w 0x125a178c09505e1 0x25429f4497812a 0x14fe26c8338812b 0x102a1f3c3e70ad5)) (q (w 0x1d425c440b82f6 0x17a41d744b9863a 0x222dac3430a66 0x179411740a38146) (w 0x2f420c806c8b6f 0x16ee030811c817b 0x29c2968521022d 0x1a40dc81148b7b))) (q (q (w 0x11a436a866f077a 0x1482034c1bb05f2 0xd441d34115814e 0x170e3a5812c8b7f) (w 0x1a0a0fbc17303ed 0x12d2133c26704ca 0xc241af45c58612 0x63c0ca806c8b9b)) (q (w 0x60c0018086831f 0x61c0c281f4810f 0x6160e383ba8307 0x140a0c3c0c50a8d) (w 0x26c19b4195814e 0x5dc0d541c7868e 0x6ae26c833a82ef 0x106a08ac11508b5))))))))) (q (q (q (q (q (q (q (q (w 0xbac21745d18436 0x17763348534885f 0x17ce29380d70a51 0x4522fcc3730761) (w 0xdd41ae4115881e 0x9e433d824086eb 0x105213cc72f0d1a 0x9dc2ee44158712)) (q (w 0x17ee1b983f08bbb 0x9de184827706bd 0xd7e2c185810b12 0x9dc2bd45fd8b1a) (w 0x9de2b785710aee 0x1022305c5190771 0xd0425f440982e2 0x19142c34613867e))) (q (q (w 0xb2c16384be8c2f 0x8cc0b38188858f 0x112c0b04167846a 0x4aa0c4c1790d02) (w 0x5ac28542cb8c1a 0x2aa214c3dd0852 0x142428d40ab81f2 0x162c39d858703c6)) (q (w 0x6c43ac81030852 0x2ac394817b0806 0x18ec00581a50582 0x29400a8017045a) (w 0x4b409580050006 0x2ae1be83f0800b 0xd8a081c7510e41 0xafc15e8103006a)))) (q (q (q (w 0x40c3248362806b 0x181a1b1c0050596 0x1bbc004828f0ca6 0xd41b182c1053a) (w 0x2201ac0050596 0x40c16082890bb2 0x22081c035000a 0xd4081817d0cf2)) (q (w 0xdd2002c12b000a 0xadc2fe403581a2 0x5841eb844b0c82 0x31407b8031034a) (w 0x15fc00e812b025a 0x40e2ec8009000a 0x40c30681890c1d 0x1622081c5d90012))) (q (q (w 0x162c00585d5097a 0x626108847a82c3 0x11c0b0857f018a 0x6940d381710362) (w 0x40c0028015045a 0x56096855d0256 0x924023c53f0a65 0x112c2c385090207)) (q (w 0xa2626a84a482c3 0x2640b0858d060e 0x176c2c1812d0aa2 0x1604095870901ca) (w 0x1600a800b000a 0x154200ac6350ab9 0x11042d341618c42 0x84c10a846a851f))))) (q (q (q (q (w 0xb2e1d08582856f 0x12241a886ed0e5d 0x7140b343078a0a 0x8041958366838b) (w 0x179a195c43b0872 0xa14078403b8076 0x8cc0e9816681e3 0x2fc137866086c7)) (q (w 0x4e42ab426f8176 0xcda1bac5750b3e 0x129426a84bb003e 0x100e27c8572803f) (w 0xcc2214c01d092d 0x6bc11b433186e6 0xee173803a8873 0xec21f7c3ef0ed9))) (q (q (w 0xd0c1da43b18686 0x112e170865e8877 0x10f211dc23b06a9 0xd0c25b432b8656) (w 0x10f60d4876086ab 0x153c2b8870d0ae5 0x1226066855c88d7 0xfc6106840307e1)) (q (w 0x164c2d083a30bb9 0xfc42b944038b32 0x125e124833487e3 0xa3614687390789) (w 0x13420e8c1d10471 0x161a11cc49505d2 0x7fc2c343c5892e 0xacc2c341ff866a)))) (q (q (q (w 0x86c28742b38b16 0x9e42b843358ae6 0x15ec32e836d06ee 0x45429884410c02) (w 0x77e2bc81df0aee 0x70c0ef85690ed1 0x156c0a7816302de 0x86c10c81af0872)) (q (w 0x8240f88199042e 0x1d720e1c41b066a 0x15320efc1af03da 0x77c0e141f18b7e) (w 0x9c41df838a8387 0x132427a82b507a2 0x1794284861683bf 0x9c035427983c6))) (q (q (w 0x5cc23d4027836e 0xad62e78540836f 0xef206dc0db0b05 0x80a19ac4210a16) (w 0x16220e2c201038a 0xd0c2a4420387c6 0x93c13382408717 0x99e10b84e4849f)) (q (w 0x16d21e8c2170e55 0xe242e343e386e6 0x8f401c830f01fe 0x1fc03e865881ff) (w 0x1fe001856280fb 0x101a11ec5bf0c15 0x12b41dc410b8216 0x193410e43898776)))))) (q (q (q (q (q (w 0x53a10ec17b0e3e 0x15b40ac44078a76 0xf220acc1af0346 0x6c43ac819307a2) (w 0x53a0c9c17b0c8e 0x8dc33781b502de 0x108600585fa836b 0x12ec2a482d508f1)) (q (w 0x6560ca842485ab 0xfba23cc3430b51 0x146429441b98372 0x3c420243ef8a4e) (w 0x12b63048368880b 0x2aa25bc2710d2d 0x94417142cd859a 0xdb415b84b285c7))) (q (q (w 0x3c180836708ca 0x71c06280c9018e 0x174c26c81e7024e 0x11c28a81310a42) (w 0x157405384630a66 0x31e106833d0b06 0x32608481070965 0x452083c211063d)) (q (w 0x8440f941098882 0xdbc1b88604822b 0xc241a3855283cf 0x113215bc3390676) (w 0x90c1ee433b8866 0xdbe2ec874c868f 0x10ba1b8c6bb0b19 0x6d4216442f8376)))) (q (q (q (w 0x18442b541b5846a 0x11363138278885b 0x15742c2837d05b9 0x163225ec5810b16) (w 0x177c2c64447888e 0xf2e21983ca89a3 0x16320e5c4330395 0xc4c2c6430f861e)) (q (w 0xf2621983c88627 0xc5a272c6d70b19 0x10cc14143178866 0x20e041858c8507) (w 0x1632145c4330515 0x10cc1cd44f98e1e 0x87e10f858c8737 0x163223fc47f0b19))) (q (q (w 0x10cc13b45058dfa 0xcae195858c84ef 0x16320e2c1c50b19 0xf442c6426784ce) (w 0x3fe07f858c87a3 0x18a20dac1b10369 0xddc16841498292 0xfdc0fa42d18016)) (q (w 0xfde06883770422 0x5f6001817d0e41 0xf0629a83c107f1 0xda1fcc3430b31) (w 0x794389403787be 0x145422d845106fe 0xcf41088441020e 0x1484289800b0aba))))) (q (q (q (q (w 0x162a1bfc57f07d2 0xdf4083435b86b6 0x142e33e83168867 0x4d409f81610ad5) (w 0x1624084858a82c3 0xddc2c1828307de 0x85404443ef8966 0x26c34e83ef0426)) (q (w 0x1574365856b07ce 0x144c228815f0a42 0x2c28a8441014e 0x145c2c1450f867a) (w 0x3242e2857f0ad6 0x16cc1be8433026a 0x29c290855d067a 0x145c2bf40c98016))) (q (q (w 0xfbc34e44338422 0x160c21980a70a42 0x14cc26c850f0ca2 0x2c06485850aba) (w 0x33c25c4527867a 0x11b41f58183049a 0x149c2a881e506fe 0x12fc251857f09ee)) (q (w 0x116c1b683810462 0x14842ae84330966 0x14540af846308ea 0x11c12e86510b06) (w 0x1104053851308a2 0x143c19b83050602 0x14cc26c80c90b0a 0x1542067c33d0016)))) (q (q (q (w 0x16142878651018e 0x2c29984d90192 0x31e067856b067a 0xa4425181d107dd) (w 0x97418280c70d3a 0x16142878047066e 0x1454228815f0192 0x144c29084d90882)) (q (w 0x157400580a70a66 0x6b434340c7867a 0x88439e82370b9e 0xcf428a81e30466) (w 0x326106856b018e 0xc2426c86cb066d 0x160c005833d0a66 0x32606480c70c6a))) (q (q (w 0x1732067c2890ca1 0x146c2c3402d805a 0x7461df87768307 0x161a0c1c22b0305) (w 0x2c1b083df0456 0xf7c2c384e50b12 0xa742c580a70d6e 0xcf406482c3054a)) (q (w 0x2c33983bb0dca 0x1b14283420d847e 0x19742bf840d0b12 0x1d0c2be817f08be) (w 0x1ac40d7858b0412 0x179411b86d10466 0x150409a856b06fa 0x161409f85510282))))))) (q (q (q (q (q (q (w 0x93600580a70a42 0x15fc15682710069 0xfc22984ef032e 0x2c29984df049a) (w 0x160c2c281410a82 0x4d42b585db095a 0x8342c2813f0aa2 0x17fc25e40358aba)) (q (w 0x150401a82df05de 0x8fc10685850282 0x93201ac55d0016 0x138c1d7403f8366) (w 0xdf400580a70bfe 0x4b20cbc2c30b0a 0x8d42f2818f0162 0xfc2ae8197046e))) (q (q (w 0x176c25685830aba 0x1c4c22f403f898a 0x29c2d784450a42 0x8242c183770a5a) (w 0x169411a81e30462 0xc8418c800b046e 0x61419e84690b16 0x154409f85850772)) (q (w 0x6520c7c55d007e 0x63c0d385cf039a 0xeec18c858b0586 0x4fc2c2818508d2) (w 0x1574005803f0aa2 0x15443648584807f 0xfc2a0813d0282 0x150201ac0350aba)))) (q (q (q (w 0x4cc2a88585098a 0xd42b58131026a 0x5841c940358aba 0xfe2ae80350b0a) (w 0x6cc03185e50185 0x111403b81c080c7 0xc7c06881f30aaa 0x8d4104860308ba)) (q (w 0x148426f8063046e 0x90419680a70a66 0xdb400585230d3a 0x12a41c285830b7e) (w 0x16405481450932 0x1b2031c11f0756 0x652036c2370172 0x82422e8443058e))) (q (q (w 0x173c2c581cd0e6e 0x148403681a70376 0xa8c1558673014e 0x8e424d858100c6) (w 0x2c0548385028a 0xeac2ae803506da 0x16602c803f023e 0x45a031c03f0cea)) (q (w 0x1adc296852107ca 0xbe42c58509014e 0x2c1cb86930586 0x18c01f803506da) (w 0x56c11a820903c6 0x8dc02c866f03de 0xe0c17a802680db 0x19bc0f7806d0a32))))) (q (q (q (q (w 0x16401f8035046e 0xb0c0ca402780c6 0x2c1cb83190d26 0x69c031803f006a) (w 0x173c0e681bb0b16 0x10c0334059804e 0x146431783a705ea 0x18c01f803500b2)) (q (w 0xc1b74027804e 0x161c2e284f88087 0x162c2be82f10392 0x2c0d385250352) (w 0x8aa02cc03506da 0xbf40e4810d0b8a 0x3d42bf80c50016 0x105a031c0f70b06))) (q (q (w 0xb442e2858909f2 0x15f403185e70b02 0x7ac2f280590342 0xa8c1cc802900f2) (w 0xdb400582c30832 0xcc01880c5014a 0x7642c180f50afe 0x1544096874b01ee)) (q (w 0x4ac0138541027a 0xa62ae8035007e 0xb442c383710b11 0xcf406485810206) (w 0x148c1de829f0552 0x31407b85830052 0x4b409580990e96 0x150409e85510016)))) (q (q (q (w 0x157401a803f004e 0x9241ef81de804f 0x17142c4822b0b0e 0x160c06682d10a6a) (w 0xbe411e85810b16 0x2c161841905d2 0x1544099854106da 0xd41de80298262)) (q (w 0x9c2b5855d007e 0xaec204847a8063 0x8242be82d90afe 0x76437682330872) (w 0x11d4066869d0552 0x7c42c1803108c6 0x4cc2a080350052 0x9c2b581310aa2))) (q (q (w 0xa6005803f0aba 0x2dc05c85cf0179 0xaac01481eb0166 0x15442a080310d3a) (w 0x9c2b581310266 0x9e2ae8035007e 0xa611f832d04dd 0xc601387390b9d)) (q (w 0x1aa019c0910b9d 0x18411b40318062 0x16ec11085ce806b 0xcc01380c30832) (w 0x9c018803500ca 0x9c01e85e48063 0x173c03240338062 0xc6019803103d6)))))) (q (q (q (q (q (w 0x9a019c491004d 0x8e01880230e7a 0xc401180b10465 0xfe22985e4806b) (w 0xfc05f802906a5 0xc401280330046 0x173c1174025806a 0xce0138091016a)) (q (w 0x47401e805f0b6d 0xc40118033004a 0x1d2c05d4023804e 0x17b439984ed02d2) (w 0x9c119873d03da 0x64411a40258046 0x942f28223023a 0x14ec3854025804e))) (q (q (w 0xbf413580c30bca 0x10640118541004e 0xc62c080250546 0x9ac06184590bc9) (w 0x9c01885f305f6 0x9415184190046 0x53c29287328063 0xce013873908b2)) (q (w 0x4ec19386350ad5 0xa8c013858505fe 0xc425385410066 0xc60128023004e) (w 0x15aa019c38f0a45 0xcc2c2813b09da 0x150401380250062 0x4ec2b585c30046)))) (q (q (q (w 0x9401880330b0a 0x960118541004e 0x8c2168731004d 0x9404986fa8063) (w 0x17dc0198031004e 0xc401380250126 0x4ec398856a804b 0x8c2a080250b0a)) (q (w 0x5b40a74023804e 0x9601382370a02 0x8dc111822b04f1 0xbe42c580c9046a) (w 0x9c00580a70a26 0x962e7802500d6 0x9640dc85bd0b15 0xdb406b838f064a))) (q (q (w 0x56c19e80270016 0x144c11586168063 0x5c40cf870a8067 0x11d408c80c503ea) (w 0x1604194846309da 0x2c17683950dca 0x86c2bf816f02c6 0x8dc0f180310776)) (q (w 0x9c11a82090e7a 0x15442a081370ad6 0xcf401940318046 0xc42c580a70192) (w 0xc6005823703c6 0xb5c28187030845 0x164417883df014e 0x1cf40ad822b0b0e))))) (q (q (q (q (w 0x32419e800b0bc6 0x14942c581a7004e 0x8c01285410062 0x154409b82b4804b) (w 0x44c2f140318046 0x9c018856b0772 0x60a018c0250046 0xc7c0f180338a12)) (q (w 0xdb411a8209046e 0x94011800b0772 0xb6c1dc40318062 0xc42c54035804e) (w 0x8aa012c025006a 0x2c28d85870a2a 0x173c11b81e30a1a 0x942c281430a82))) (q (q (w 0x1ca018c0230aa2 0x10c42c382c307c6 0x132c26c84430456 0x143400585330a5a) (w 0x162c1f6858103c6 0x1cf411b816f0062 0x50c2a085cf0bc6 0x15440128585004e)) (q (w 0x14340f185150046 0x50c2a085cf046e 0x154400580250b0a 0x88411a40258046) (w 0xd601280270063 0x8c00585090a29 0x9c110823303c6 0x18d42c1403d804a)))) (q (q (q (w 0x15ac00582c307c6 0x8c2a880270272 0x4b43118666807f 0x146c2c085870256) (w 0x1434005837305ba 0x4e42b5873b03c6 0x6ec2c58027004a 0x8c2a881430a82)) (q (w 0x160c2c2803f006a 0x161409c856b0c6a 0xfe0118551004e 0x2c0dd80330b15) (w 0x1cec0f1803d0046 0x1ae202cc027004a 0x1ddc21583fd0572 0x9b413283150a0a))) (q (q (w 0x15f425882f30bd6 0xbc06b838d000a 0x19fc02c8541000e 0x1cec0e981dd03b6) (w 0x52c01180270442 0xfc01e8025029a 0x1e01280270062 0x9c00380e50b91)) (q (w 0x2c0194007807e 0x162c11981e3007a 0x4dc2a080350376 0x1544003856b0442) (w 0x1e01380250046 0x11242be85d10afd 0x8e003809b00ae 0x2c05386890b0d)))))))) (q (q (q (q (q (q (q (w 0xbe42c580c90456 0x123424885090586 0x9cc366835c804b 0xc0c1858099013a) (w 0x8c1e281030ad6 0x137c26c84730aa2 0x8e2c3800b0a66 0x8ac01185cb0b01)) (q (w 0xf9c21440238a12 0x160a013c0070ad6 0x96413283870046 0x1a4c1dd836d086e) (w 0x124424680c9004a 0x90c03f87288047 0x136434383390456 0xd5c0058533019e))) (q (q (w 0x1a1c062821c804b 0x15fc01280070a8e 0x8c2b583e7004e 0x7ca012c5090016) (w 0x12a423281c101ba 0x111400d808b08fa 0x1c29680af015a 0x113a00dc0a70906)) (q (w 0x162c2128229083e 0x8dc39d81a70a4a 0x41400d81e303ca 0x29c29085130a06) (w 0x120404580ac8037 0x83c119814703c6 0xc2c00d82090416 0x33c34a83370606)))) (q (q (q (w 0x29c2418105000e 0x1544365853309b2 0x1aac2bf800b0a12 0x6e0118541004a) (w 0x15ac1f381870b91 0x160c00580070c6a 0x8c308401b8036 0x15f4002856a804b)) (q (w 0x6c2c0804d0096 0x9e39880230a82 0xc62c5866d0c61 0x140c01886e90b01) (w 0x144c15081e307be 0xc62c5800b014e 0x110401880230a81 0x1842018c5870192))) (q (q (w 0x15ac01880230bce 0x15aa011c0c9004e 0xee2012c027004a 0xb8406b80278192) (w 0x112c38b4031804a 0x9401880230192 0x1ba41a880d68047 0x9400d80318712)) (q (w 0x2fc35484dc8037 0xd0c28d4025865a 0xd61c2871a8067 0xb1404f80a10db1) (w 0x17a4003838b073a 0x125a01ec01d0a66 0x17fc01e83b1063a 0x17a426c83ab000e))))) (q (q (q (q (w 0x8ac2c3801d0a66 0xd42c2401d8afe 0x7608f83e7003a 0x4201ac4f7099d) (w 0x110401a40118612 0x1ec0e5403588e2 0xf6100811b03ae 0x161201fc00b0805)) (q (w 0x166003858106b6 0x14ca02fc2b10a91 0x7842f840618356 0xb0c35b40638466) (w 0x1ae10d823480cf 0x19bc11b875b029d 0x824227406d88b2 0x78c11b8233034e))) (q (q (w 0x1de21e814e80e7 0xc6c03a851f0619 0x154124810300c2 0x101a03ac5470056) (w 0x195a03cc1ed0e72 0x1c640a7407b8a32 0x22e0bd84110c96 0x130a048c18b029d)) (q (w 0xd0401580d5001e 0xc24067854700c2 0x24e005838a80c3 0x118a04ec00b0a65) (w 0x2c05340a58016 0x2a60058548814f 0x11a056c297098d 0x12ea02fc00b00be)))) (q (q (q (w 0x2c2e240af8016 0x2ce00585468163 0x1a2a05ac00b024d 0x2c35240b78016) (w 0x2ee005839e8173 0x14c205ec00b0949 0x2c29a40c38016 0x33e0058538819b)) (q (w 0x66a06ac00b06c1 0x2c14940d78016 0x396005851a81bb 0x12d207bc00b0b65) (w 0x2c14741058016 0x40e0058102821b 0x7a055c00b0155 0x2c023401f8016))) (q (q (w 0x44e0058330808f 0xb5208bc00b08d5 0x2c16641198016 0x42600581088237) (w 0x41a019c00b0065 0x2c1e041078016 0x1660058058823b 0x18203ac00b00e9)) (q (w 0x27c000400b8016 0xa1c1314061801a 0x4c614383b6824f 0xb041ed864f04c5) (w 0xe143800308ce 0x15fa099c1490449 0x15f41e9855d0312 0x3b40628003026f)))))) (q (q (q (q (q (w 0x3c2001c12701fa 0x4c4160800307aa 0xa6425c4003850e 0xf3c21140ed84b6) (w 0x35e05380d70a06 0x48432883ad0161 0xdcc08640f18246 0x48621c857c81fb)) (q (w 0x12c42d281bd0bdd 0x15e409a85668247 0xea40b341278b46 0x7e062801e8263) (w 0x6840b2806f010d 0x21e06c827c80df 0x36604f83330a6d 0x15f209ec2450af9))) (q (q (w 0x192c2be414182ea 0x5160c6857c8287 0x15f20a3c1930af9 0x40c2c3408b8116) (w 0x160c24480b28293 0x3b4054414b8036 0x2cc015800f015e 0xce404e84d9066e)) (q (w 0x27408184d90b26 0x165402f859e801f 0x12840f3400f801e 0x13641d0825b0022) (w 0x4604e80af0152 0xde416484cd0a85 0x2a426a84c9052a 0xae05e80cd015e)))) (q (q (q (w 0x2e2007c343001d 0x18430940ed8686 0x46008800b01ba 0x6c2c183a50ab9) (w 0x36c016801080c3 0x4604e84df0b0a 0x1602016c5ff00b1 0x17fc0a440dd803a)) (q (w 0x36430941498b02 0xf0c00084f081b3 0x56e0d0857c8003 0x1c40e080530955) (w 0x6dc2148053839e 0x8c2ae416183ee 0xb141bd83b282cb 0x138c069861302d3))) (q (q (w 0x17c05380b300aa 0x17e171807a80ab 0x1ee28c85f50dcd 0x34e01a826108a1) (w 0x92a00fc01f0165 0x108405c83490696 0x5b6053852106e6 0x16120b7c1a50af9)) (q (w 0x16b421d41758036 0x2d406280948307 0xd742d5845e812b 0x1540b480d8816b) (w 0x16042bf80590a96 0x27426580a709c6 0x15fc06f855c80ab 0x29c29080230b06))))) (q (q (q (q (w 0xe9c28c40598456 0x32430880d98772 0x166115805901bf 0x5a61da85f908ed) (w 0x7a0c2c41b0af9 0x107401a401f8686 0xf3401685ff0762 0x29c271839d0a26)) (q (w 0x8ac2c080590b0a 0x2a62eb80a880b3 0x4204ac4930129 0x27426f858300c2) (w 0x11540f180be8023 0xc44046832f087e 0x2413f82510482 0x32431182bd057e))) (q (q (w 0xec41b682c30006 0x19542c285ff0126 0x47c04c83e70022 0x144c27182af079a) (w 0x164064857f07d2 0x11c12180a88023 0x157400d85850bfe 0x11cc2bf80110a3a)) (q (w 0x461158059013a 0x32c2ae801f02e9 0x7e2bf80b301b6 0x15fa023c4290b05) (w 0x25202cc5830226 0x23614281830686 0x53a008c0070021 0x6b40d781a9051a)))) (q (q (q (w 0x4442db4095846e 0x8601080650b72 0x16242c583d30909 0x22032c0110406) (w 0x1bac18982e50cb6 0xf9a054c00306d6 0x31407480b30042 0x4da010c11f0152)) (q (w 0x9c40d380210b2e 0x103c20983fb01ae 0x30c27d806500aa 0x1242a085850b0e) (w 0x15f42c481730b16 0x160a010c0070022 0x1942c480db02c2 0x8600380210afa))) (q (q (w 0x7a202ac125003d 0x178408c815d095e 0x2dc2ff82b30066 0x16142c4840f00aa) (w 0x1484281858b0b0e 0x4404e8473014e 0xdd403c856480cb 0x78c01940a9823e)) (q (w 0x1792019c11f012a 0x25409385590a76 0x2a409c811f0066 0x840328585026a) (w 0x60c01640218022 0x8405384e301b6 0x4419d40338b0a 0x138c0c180dc80cb))))))) (q (q (q (q (q (q (w 0xcc03280a70166 0x160a010c5850042 0x862c280210226 0x47c06d840509a5) (w 0x29c27181828067 0x7600e8581012b 0x95a010c0070041 0x384321824101fe)) (q (w 0x1e41f3801e8153 0x2fe08f80cb0aba 0x6c403784eb0125 0x150402585810022) (w 0x19bc03b404b8042 0x6c408f83e70e6a 0x8402580bf0166 0x1a1c21785808097))) (q (q (w 0x5cc08e840d00ae 0x1be00885870afa 0x7dc0db80530165 0x12c2be806f00aa) (w 0x522025c0210b12 0x157403c83e7011a 0x4408f80cb01b6 0x3dc2ae40538096)) (q (w 0x15608f83e700f2 0x40c161805b0b01 0x14c2ff80550176 0x8400881b10b0e) (w 0x4401c800e80a7 0x15f41e48032801f 0xe625b82bc8067 0x150420282eb0b06)))) (q (q (q (w 0xcc02b80490b02 0x15f41e4809d09be 0x36c00e800e8067 0x840298033018a) (w 0x162007c04b0022 0xcc00780b3003a 0x84008804b00a6 0x412007c0070b0a)) (q (w 0xdcc1f082750d32 0x29c281840f0d2e 0x15fa00ec09d09be 0x1274054400f801e) (w 0x3c0328011023e 0x125401486c68043 0xf9c00d85e50712 0x14bc007811f0132))) (q (q (w 0x2b200fc021003e 0x1c4087800d009e 0x4541088507091e 0xabc1c4836d013a) (w 0x36c1f3801b0aba 0xfd4007811f0b06 0x8400f857d0afe 0x7e2bf8021008e)) (q (w 0x1572010c0df001d 0x840118583086a 0x29429084df08ea 0x15fc00783e9013a) (w 0x43604021803e 0x27c05e84f300a2 0x162c2c082490142 0x7c1fa80210b0e))))) (q (q (q (q (w 0x32c0b240018022 0x157a010c00f0166 0x1724295802380ea 0x3141ab800f070a) (w 0x109a014c0110166 0x32c01485c90046 0x2740598473018a 0x47c00783570022)) (q (w 0x36c05940218042 0x15fc00f80010042 0x403486108003 0x6003801f001e) (w 0x6bc0ac843d00b9 0x8600d800e803f 0x127428e869d07cd 0x11cc08f86550aba))) (q (q (w 0x842bf800f013a 0x3c00f8610801f 0x4600380010022 0x15f2007c007001d) (w 0x3e00780110e2a 0x16242c183f70ab9 0x137c23a85210afe 0x404e80a5014e)) (q (w 0x53a000c021001e 0x5dc090866f02c6 0x3e0cc81af0346 0x46079807d0251) (w 0x176c09687410c85 0x4600180110012 0x2200fc44102d9 0x13fa010c5d902fa)))) (q (q (q (w 0x3cc21d80090586 0x2742f480030256 0xe2c280010ad6 0xb0c09686190255) (w 0x1614000856b0842 0x5fa001c0030b06 0x1692011c131029a 0x18d402281bb0bb6)) (q (w 0xce1a181688053 0x1d2433780910469 0x17a401940458362 0xa41b44047813a) (w 0xc01640298006 0x5605580148093 0x1afc2a08391029d 0x1d5400a82c3059e))) (q (q (w 0x42b580050046 0xe7401a80ae802b 0x541e483cd0bfe 0x15fc1f484e30a26) (w 0x7a00ac41d0b0a 0x542c1841d07ea 0xaa00ac5810b0a 0x161c2ff82490172)) (q (w 0x161402480150456 0x160a00ac0030b02 0x152c049401f81da 0x604014402b8b0a) (w 0xac000856b0b0a 0xc00a809d0bd2 0x82001c585003e 0x88424340158086)))))) (q (q (q (q (q (w 0x8b43ac80410482 0x185400a8461025a 0x3c010852f02fa 0xd3c0518024801f) (w 0x125412b86c70dde 0x198c2ed80310712 0x9611c8122802b 0x15f2014c1af0af9)) (q (w 0x55c2be402b82f6 0xd60d8857c8063 0x15f2020c1790af9 0x5542be4043835a) (w 0x12e0ce857c8093 0x15f2027c64d0af9 0x1d642be40518e42 0x1561ff857c80a7))) (q (q (w 0x15f202bc5d50af9 0x54c2be405982d6 0x17610f857c80b7 0x15f2032c47f0af9) (w 0x7b42be406f8816 0x16002857c80e3 0x15f203ac2470af9 0x1fc2be40778386)) (q (w 0x1f629e857c80f3 0x15f203fc48b0af9 0x1b42be4091893e 0x2660da857c80db) (w 0x15f2011c1990045 0x1142be40218042 0x3e007857c808b 0x56a012c1990049)))) (q (q (q (w 0x1b4099409f8052 0xa022c035008a 0xdb40834003800e 0x1574036c0c70772) (w 0x5401240a18036 0x15ac00d8011001e 0x742007c0030002 0x18c360830103aa)) (q (w 0x9241e285cf0466 0xe1419e85a5089a 0x100427a801b01b2 0x29c289809d09b2) (w 0x284002804d0a82 0xc000856b0afe 0x161c2c5800f0b02 0x3441bb80b4801f))) (q (q (w 0x14011800f0b06 0x27405384df0a42 0x6c2ae857f0422 0x3e00180010ad6) (w 0x562ae806d0afd 0xa0417384950d3d 0x42b5801b0022 0x150400286b90006)) (q (w 0x42b5800f00d2 0x23c32e400f8006 0x162c1ef821101aa 0xc00d855d0afe) (w 0x29c29085890b0e 0x138415d4011801e 0x29423a8011008a 0x42b5801b001e))))) (q (q (q (q (w 0x5411540018006 0x6001801b0002 0xe5a001c15102dd 0xeec349823b049e) (w 0x17a007c2e70bce 0x461418285049e 0x5600083c900f9 0xf44011c04f029d)) (q (w 0x54000802b027a 0x1160458000804b 0x1da001c003006d 0x47201bc4e9026a) (w 0x2026c59f0746 0x14c0ad4037806e 0x13602685a0809f 0x202fc2170001))) (q (q (w 0x1344000402b8056 0x1a607d800080c7 0x2036c0ef0001 0x3d4000407781f2) (w 0x23e0fe80008117 0x2050c0eb0001 0x86c00040a381c6 0x2a60738000814b)) (q (w 0x2055c2050001 0x81c00040ad8402 0x2ee0a08000816b 0x2020c0410001) (w 0x7e400040bf8432 0x31e0fd80008187 0x2065c60d0001 0x15c000405580aa)))) (q (q (q (w 0x3460a1800080af 0x206ac2f70001 0xa6c00040818102 0x36e277800081af) (w 0x202ec05d0001 0x1aac000406580ca 0x1be037800081bb 0x206fc5170001)) (q (w 0x51400040e1882a 0x39e195800081c7 0x2074c1c50001 0xf4400040eb84ce) (w 0x1e603c800081db 0x203ec07d0001 0x1fc00040ef828e 0x3ce38c800080ff))) (q (q (w 0x2048c0910001 0x1ac000403d807a 0x604c800080d7 0x8e07980d10045) (w 0x19404cc05300b5 0x1b4052805d01d6 0x18c18980e680bb 0x10c02d80638122)) (w 0x10405d80eb029e 0x19623c855c80b7 0x29c271858500ba 0xa58676)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16175153198),(1,108205133266470459119820846),(2,1302574),(3,33),(5,284757040223115857019598528534),(7,8892389115899374330012),(8,72846451641951274944553075),(10,1080993118621163566),(12,8634058125025498710151),(13,1843357),(14,279806791444636811835172012038),(15,14630527008),(16,1058472366940667950),(17,11409768494),(18,131957167800366),(19,15101296755),(20,11879456814),(21,15771983918),(22,16107962574),(23,66498447197157976588845200),(24,127004801294382),(25,12987588811662685904928),(26,16174686254),(27,5829873742163489333277),(28,12766083761535466561562),(29,16175079631),(30,990895282651873395),(31,72544183262030423676157994),(32,11476754478),(33,11879653422),(34,15771844654),(35,1080983771161567264),(36,127004935774254),(37,97318256042030),(38,72544183289055313868357674),(39,12080988206),(40,126455246798894),(41,12081045550),(42,8670987648019867975726),(43,15771942958),(44,15637749806),(45,8338914703653691342894),(46,120407060267054),(47,1548469),(48,1558369180758990879),(49,559615092755095888628296859694),(50,193524516266016),(51,1855597953025900632),(52,14698111123),(53,1441949),(54,14698127515),(55,71032730812568864195575854),(56,11342651438),(57,1711570176124485689),(58,127005002620974),(59,14698143899),(60,15436177454),(61,8523409193480704614602),(62,131957167767598),(63,129202750808110),(64,8043694750227223527580),(65,9003029042994028437618),(66,8634112174271025463430),(67,2150160748464547250445959834099739),(68,256733769015558168),(69,10671579275),(70,71032472508562200124973078),(71,12013887643),(72,94018043166766),(73,6510215200),(74,1058466322847637536),(75,8855450582408893153424),(76,98967389003822),(78,428),(79,11409694766),(80,10537361547),(81,10671595675),(82,1035951074294743072),(83,413),(84,10537361555),(85,103366039781530),(86,12617924762),(87,53332488683552),(88,63228093358106),(89,17594266632214),(90,11946770586),(91,1288047087694594073),(92,53332421574688),(93,11611234350),(94,420),(95,1548461),(96,1085496168560730313),(97,12685041835),(99,12684976283),(100,1777779),(101,10671579270),(102,424),(103,1288079523287638041),(105,7626473247822892131641537340309585),(106,120960977617053),(107,14698111110),(108,123709756735633),(109,1417361),(110,1302685),(111,1794207),(112,1058466322848481437),(113,16175161390),(114,62129319903288),(116,12617728114),(117,12147966066),(118,12148097138),(119,15772467246),(120,12618090913706902036511),(123,53332219789341),(126,63229167149147),(128,981871590655615111),(129,56630755057686),(132,63229502775356),(133,1080993118353334442),(134,7718404188),(139,8265123216612265295902),(141,508960089508675613),(144,12349218862),(165,1013429765073526806),(173,11812552750),(179,12617941163),(183,11409866798),(193,12987566294214371975200),(194,12617654318),(227,188021991530521),(255,1540357530223050834),(275,517963987007283225),(277,1892466),(297,114363102470279),(315,856725237389638850566653460506),(325,131949248012400),(339,6494028618853308776584),(347,12618554814706701877270),(357,1540350927046377542),(369,1085494517682487497),(387,123708950913169),(391,120410819158130),(395,990912328773484659),(401,4243188036700492759072),(410,131957033541800),(411,188022394601494),(413,1884275),(419,1044962122310926407),(426,522470889263398944),(428,1558296054712647754),(431,12766200861180407210010),(433,12617932971),(450,123709756219537),(452,123709823770777),(461,111834493805477343605424178),(472,193520556802080),(484,15436898419),(485,15705333875),(492,124807925784691),(499,10604445719),(504,8265123216607433457694),(508,123159932780633),(528,53332421509152),(539,123709018407064),(547,134704470073458),(555,8855450578559863816336),(567,123159933321309),(569,3514655),(586,123709689503900),(590,123709756661965),(608,711654513233231905),(617,13825720367),(618,3449175),(619,11812519982),(620,3514711),(621,1711431636585504828),(623,3514715),(628,711654512695975969),(634,3481959),(638,3481963),(644,1245273),(645,990912329109028979),(648,3449203),(652,123709890977992),(694,11812544679),(711,10671554694),(724,1585320401054203933),(728,3449209),(736,8855148803293056737310),(739,1058466873409683663),(749,10671562887),(754,12416549017),(756,3514721),(763,123709286916303),(767,1835097),(776,13825605663),(799,13355966599),(800,129207784136843),(811,1085491220020134095),(817,15101190289),(826,15101173912),(834,9664061471),(869,1302551),(873,1711431087903563868),(916,1053962173465280650),(921,11812544665),(922,11342651537),(923,12617949337),(935,14832836815),(945,11879686190),(955,1099002567986659442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574050,get4 s2574050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xcec027c0ed009d 0x13a4063818481a3 0xcec1e3805d00b6 0x3442c28025014a) (w 0x1761a181fe804b 0x9400080e30049 0x6600c84d6804b 0x2962cd840f01f9)) (q (w 0xd0c16582430e51 0x104012809d09b2 0xf2403e8171009a 0x174184858281c7) (w 0x1f4026809d09b2 0x940b880e30792 0xe00180a4809b 0x136c0df82090155))) (q (q (w 0xc2ce828b0736 0xf2403e85890b0a 0x33427a80a70a42 0x9402680bd0a22) (w 0x10c00c8084809b 0x1e401280eb029e 0x8c026802b0176 0x6401280468033)) (q (w 0xac01f4019800e 0x642c2403f82e2 0x9ec00e85868033 0x3420783fb0b06) (w 0x33427e81710166 0x1794014822e801b 0x3408b83f10b82 0x31c05d80c5004a)))) (q (q (q (w 0x162c01585890032 0xc2c5400d800e 0x5406684f50b12 0x340278025001a) (w 0x3632080548007 0x2001c0030b09 0x22001c00301de 0x2c200ac0a10152)) (q (w 0x2e1b9800b024a 0x1e4394863f0109 0xf1c02d80228033 0xc19d8077008a) (w 0x14403f812c803b 0xfe2012c0030056 0x2bc16184df0072 0x3142378093013a))) (q (q (w 0x21400b812f0146 0x7401280790e52 0xca001c5850006 0xc05384e30002) (w 0xe2c2801d004a 0x4b400c807f0041 0xe0038002802f 0x53a00cc5db0aa5)) (q (w 0x94c120401d8132 0x10403140218bee 0xcec02283c70046 0x2ec075801c804b) (w 0x96011833b004a 0xce021856d09ad 0x1cda01cc3e7056d 0x116029804180be))))) (q (q (q (q (w 0x1ccc2b583e70295 0x2ec075814f0086 0x8c00180250676 0x1624084858a804b) (w 0x6c0808084808f 0x111c00e404d80f2 0x244010830f0eee 0x2ec1e38069093a)) (q (w 0x9419d80ef011e 0x134001401d8006 0x3440778025003a 0x15ac0c28610803b) (w 0x76012801d018e 0xcec076805302b6 0xe141f3401d803a 0x53a010c6110166))) (q (q (w 0x3ac07480bf0066 0x11426040258676 0x1b40638235030a 0x19d4041802e8067) (w 0x1cdc0ee81db0982 0x31c0c281670466 0x1aa017c0bb011e 0x1d8c0ad404580a6)) (q (w 0x1142608071029e 0xc01780ed013e 0xcec07783c7003a 0xbe06f801d804a) (w 0x5e01780170039 0x11600e85db0195 0xa415380130b1d 0x125422b812d01b6)))) (q (q (q (w 0x5c0178003008a 0x74012808b0146 0x135a001c0ef0002 0x17c0a780490086) (w 0x4e05680030176 0xf74134805907e5 0x5e0188255057e 0xd8a009c0130169)) (q (w 0x4e01180130186 0xc8a00ec0650b09 0x15742ff858506fa 0x160c1bb80b08047) (w 0x24403480a90aba 0x4c0628003002e 0xb2012c02b0796 0x36404b40218042))) (q (q (w 0x9c42858365062e 0x1b4c1fd858506da 0x15bc2ad840f0236 0x1b401085790aee) (w 0x29c2908171018a 0x4c01280cd09fa 0x27426f835f0056 0xac00980c5004a)) (q (w 0x8cc2f284c08043 0xdc05d85850cc6 0x5c04880a90aba 0xac1e580c70006) (w 0x15142f28120802f 0x4ec09c80f10aa6 0xd1c01c40258176 0x12c02185e5066a)))))) (q (q (q (q (q (w 0x9401f82350466 0x9dc01583cb0176 0x27426c84df0066 0x3140018021002e) (w 0x5e0158013018e 0x8ac00b802b0001 0xf6416040018006 0x5e037808102de)) (q (w 0x5c08583d702dd 0xc03a80d7002a 0x4a00ac0010026 0x4001807501ae) (w 0x341eb8056802f 0xc0098015002e 0x28403a8008801b 0xddc08640098152))) (q (q (w 0x162c2c48583081e 0x4c00180090aba 0x2600b800d0002 0x2401a800102b5) (w 0x600280030456 0x57c228400389a6 0xcfc0438358800b 0xc2412f82d30162)) (q (w 0x160c21083730172 0x137c157856b012a 0x261fa8003013a 0x1544006c301038d) (w 0xa1403d83890b8e 0x15ac004858500c2 0xc04e84df09b2 0xdb401e40098676)))) (q (q (q (w 0x7410483b100da 0x161404e85e9008e 0x4c00585828027 0xabc2b583cd0b0a) (w 0x18406c86848017 0x27426f80090016 0xc2b580010b16 0x222004c0c90676)) (q (w 0x84c2d88355000a 0x26c273837d042a 0x2340c1855d0046 0xb8c22085ff01c2) (w 0x161400f8585050a 0x15441838684800b 0x442ae8583044e 0x1600080050036))) (q (q (w 0x17fc04980d30761 0x182005c4410b0a 0x2c06086570a32 0x274271851309be) (w 0x2420e8005014e 0xf34064856b0006 0x53a002c0070676 0x4ac00240098082)) (q (w 0x4600280cb0017 0x15842a983450b51 0x29c05884e30b32 0x28c23780110bb6) (w 0x1400580c500ee 0x158409f80188023 0x11bc05880cb0b32 0x2c06280770146))))) (q (q (q (q (w 0x9a008c0050022 0x3142c180b106da 0x1400580770022 0x3406a40058456) (w 0x2e41b6855d0b06 0x13541a680af01ee 0x1d3c06c400b817a 0x3142c1868506ce)) (q (w 0xcdc05b80cf0602 0x6c2ae83e70a12 0x1354239800b0b0a 0x15ac2a880bd013a) (w 0x3da001c0010006 0x15742a88585068a 0x40a005c00301ba 0xc2c085090d96))) (q (q (w 0x19a006c0050b0e 0x162c21b83df014e 0x37406f800f092a 0x142c380030016) (w 0x392001c509001a 0x140c290840f00e6 0x162401d80a70b16 0x161c00685090006)) (q (w 0xe003800b000a 0xc2ed80cb0255 0x1cd406d8008800b 0x1a1400040038006) (w 0x2856b0006 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h27 h43 h55 h59 h60 h61 h62 h80 h91 h95 h96 h107 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u62 (R u60 Z3265 60) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574050 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1496 u95 95) u125 125),Z2736,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),Z1881,Z3418,(R u65 Z449 65)⟩,⟨Z666,Z2064,Z3823,Z666⟩,⟨(R Z1072 u81 81),(R u62 Z2349 62),(R (R Z4038 u27 27) u91 91),(R Z1072 u81 81)⟩⟩,⟨⟨Z172,(R u96 Z1538 96),(R (R Z2880 u55 55) u64 64),Z172⟩,⟨(R u43 Z530 43),(R u98 Z1937 98),Z3493,(R u43 Z530 43)⟩,⟨(R u7 Z726 7),(R u98 Z2145 98),Z3873,(R u7 Z726 7)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u63 (R u43 Z2394 43) 63),Z4136,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 (R u60 Z2966 60) 62),(R Z296 u66 66)⟩,⟨(R Z616 u80 80),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3642,(R Z616 u80 80)⟩,⟨Z792,(R u43 Z2228 43),(R (R Z3901 u27 27) u91 91),Z792⟩,⟨(R (R Z1259 u17 17) u27 27),Z2499,(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩⟩,⟨⟨Z395,(R u34 Z1811 34),(R u63 Z3246 63),Z395⟩,⟨Z646,Z2042,Z3756,Z646⟩,⟨(R u82 Z997 82),Z2309,Z3951,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),Z2653,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1500,(R (R Z2750 u119 119) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z483 u2 2),Z1894,Z3439,(R Z483 u2 2)⟩,⟨Z675,(R u43 Z2076 43),Z3829,Z675⟩,⟨(R u82 Z1103 82),Z2362,(R (R Z4045 u27 27) u91 91),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u63 Z1569 63),Z2904,(R Z190 u66 66)⟩,⟨Z565,(R u98 Z1948 98),Z3553,Z565⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z2158 98),Z3878,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1210 96),(R u63 (R u43 Z2401 43) 63),Z4162,(R u96 Z1210 96)⟩⟩,⟨⟨(R u7 Z308 7),(R u43 Z1763 43),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u7 Z308 7)⟩,⟨Z620,Z2016,Z3684,Z620⟩,⟨(R u82 Z906 82),(R u60 Z2235 60),Z3912,(R u82 Z906 82)⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u98 Z1837 98),Z3325,(R (R Z403 u71 71) u80 80)⟩,⟨Z651,Z2046,Z3761,Z651⟩,⟨(R u82 Z1008 82),(R (R Z2326 u111 111) u125 125),Z3963,(R u82 Z1008 82)⟩,⟨(R (R Z1415 u27 27) u32 32),Z2666,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u62 Z1510 62),(R u62 Z2767 62),(R u1 Z103 1)⟩,⟨Z497,Z1905,Z3458,Z497⟩,⟨Z705,Z2097,Z3837,Z705⟩,⟨(R u82 Z1114 82),(R Z2376 u126 126),Z4104,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2910 u119 119) u128 128),(R u65 Z237 65)⟩,⟨Z599,(R u7 Z1965 7),Z3589,Z599⟩,⟨Z778,(R u43 Z2174 43),Z3882,Z778⟩,⟨(R u96 Z1217 96),(R Z2458 u64 64),(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨(R u7 Z315 7),Z1778,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u7 Z315 7)⟩,⟨Z628,Z2021,Z3716,Z628⟩,⟨Z917,Z2267,(R (R Z3923 u27 27) u91 91),Z917⟩,⟨(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z420 1),Z1852,Z3335,(R u1 Z420 1)⟩,⟨Z656,Z2053,Z3774,Z656⟩,⟨Z1023,Z2331,Z3971,Z1023⟩,⟨Z1447,(R (R Z2697 u114 114) u124 124),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1528 96),(R (R Z2804 u114 114) u126 126),(R u65 Z130 65)⟩,⟨Z512,(R u34 Z1916 34),Z3469,Z512⟩,⟨(R Z719 u80 80),Z2117,Z3861,(R Z719 u80 80)⟩,⟨Z1129,(R u63 Z2385 63),Z4124,Z1129⟩⟩,⟨⟨Z261,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u123 Z2941 123),Z261⟩,⟨Z611,(R (R Z2005 u111 111) u119 119),Z3632,Z611⟩,⟨Z784,(R (R u43 Z2195 43) u59 59),Z3886,Z784⟩,⟨(R u96 Z1226 96),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z353,Z1799,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z353⟩,⟨Z633,Z2031,Z3722,Z633⟩,⟨(R (R Z967 u81 81) u91 91),(R Z2297 u61 61),Z3936,(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1325 82),Z2636,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1867,Z3395,(R u65 Z434 65)⟩,⟨Z660,Z2057,Z3801,Z660⟩,⟨Z1063,(R u62 Z2341 62),Z3977,Z1063⟩,⟨Z1478,(R (R Z2722 u55 55) u61 61),Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1497 u95 95) u125 125),Z2745,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),Z1886,Z3432,(R u65 Z450 65)⟩,⟨Z669,(R u43 Z2065 43),Z3826,Z669⟩,⟨(R Z1074 u81 81),Z2356,(R (R Z4040 u27 27) u91 91),(R Z1074 u81 81)⟩⟩,⟨⟨Z184,(R u96 Z1540 96),(R (R Z2881 u55 55) u64 64),Z184⟩,⟨Z539,(R u98 Z1942 98),Z3495,Z539⟩,⟨(R u7 Z729 7),(R u98 Z2148 98),Z3874,(R u7 Z729 7)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u63 Z2396 63),Z4137,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1746,(R u62 (R u60 Z2977 60) 62),(R Z298 u66 66)⟩,⟨(R Z617 u80 80),Z2011,Z3651,(R Z617 u80 80)⟩,⟨Z795,(R u60 (R u43 Z2229 43) 60),Z3906,Z795⟩,⟨Z1267,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1267,Z1267⟩⟩,⟨⟨Z398,(R u98 Z1826 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z398⟩,⟨Z647,Z2043,Z3758,Z647⟩,⟨(R u82 Z998 82),Z2311,Z3952,(R u82 Z998 82)⟩,⟨Z1394,(R u60 Z2655 60),Z1394,Z1394⟩⟩⟩,⟨⟨⟨Z88,(R u62 Z1507 62),(R (R Z2752 u119 119) u125 125),Z88⟩,⟨(R Z484 u2 2),(R Z1900 u97 97),Z3451,(R Z484 u2 2)⟩,⟨Z692,(R u43 Z2077 43),Z3830,Z692⟩,⟨(R u82 Z1107 82),Z2364,(R (R Z4046 u27 27) u91 91),(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u63 Z1573 63),(R (R Z2906 u119 119) u128 128),(R u7 (R u1 Z205 1) 7)⟩,⟨Z587,(R u98 Z1949 98),Z3560,Z587⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R u98 Z2160 98),Z3879,(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111)⟩,⟨Z1211,Z2435,Z1211,Z1211⟩⟩,⟨⟨(R u7 Z309 7),(R u43 Z1764 43),(R u127 (R u123 Z3055 123) 127),(R u7 Z309 7)⟩,⟨Z621,Z2017,Z3686,Z621⟩,⟨(R u82 Z907 82),(R u60 Z2240 60),Z3914,(R u82 Z907 82)⟩,⟨(R (R Z1285 u81 81) u91 91),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u98 Z1838 98),Z3327,(R (R Z404 u71 71) u80 80)⟩,⟨Z652,Z2047,Z3762,Z652⟩,⟨(R u82 Z1009 82),(R (R Z2328 u111 111) u125 125),(R (R Z3964 u27 27) u91 91),(R u82 Z1009 82)⟩,⟨(R u96 Z1432 96),(R Z2670 u50 50),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u62 Z1519 62),(R u62 Z2768 62),(R u65 Z116 65)⟩,⟨Z498,(R u34 Z1906 34),Z3460,Z498⟩,⟨Z707,Z2109,Z3858,Z707⟩,⟨(R u82 Z1115 82),(R Z2378 u126 126),Z4105,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2912,(R u65 Z238 65)⟩,⟨Z601,(R u7 Z1971 7),Z3596,Z601⟩,⟨Z779,(R u43 Z2179 43),Z3883,Z779⟩,⟨(R u96 Z1222 96),(R Z2459 u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u7 Z317 7),Z1779,(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u7 Z317 7)⟩,⟨Z630,Z2025,Z3718,Z630⟩,⟨Z949,(R (R Z2270 u107 107) u124 124),Z3930,Z949⟩,⟨(R u82 Z1316 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1854,Z3337,(R u1 Z421 1)⟩,⟨Z657,Z2054,Z3787,Z657⟩,⟨Z1038,(R u62 Z2332 62),Z3972,Z1038⟩,⟨(R Z1470 u61 61),(R (R Z2699 u114 114) u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨Z146,(R u96 Z1529 96),(R (R Z2805 u114 114) u126 126),Z146⟩,⟨(R u43 Z519 43),(R u34 Z1917 34),Z3475,(R u43 Z519 43)⟩,⟨(R Z720 u80 80),(R u34 Z2119 34),Z3864,(R Z720 u80 80)⟩,⟨(R Z1151 u55 55),(R u63 (R u43 Z2388 43) 63),Z4127,(R Z1151 u55 55)⟩⟩,⟨⟨Z262,(R u98 Z1735 98),(R u123 Z2942 123),Z262⟩,⟨(R Z612 u80 80),(R (R Z2006 u71 71) u111 111),Z3637,(R Z612 u80 80)⟩,⟨Z786,(R (R u43 Z2196 43) u59 59),Z3895,Z786⟩,⟨(R u96 Z1228 96),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u7 Z354 7),(R u34 Z1800 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u7 Z354 7)⟩,⟨Z634,Z2039,Z3733,Z634⟩,⟨Z970,(R Z2299 u61 61),Z3940,Z970⟩,⟨(R u82 Z1328 82),(R u123 Z2640 123),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1872,Z3399,(R u65 Z440 65)⟩,⟨Z663,Z2059,Z3803,Z663⟩,⟨Z1064,(R u62 Z2343 62),Z3978,Z1064⟩,⟨Z1481,(R (R Z2724 u55 55) u61 61),Z1481,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1498 u125 125),(R (R Z2747 u119 119) u125 125),(R u65 Z25 65)⟩,⟨Z460,Z1892,Z3433,Z460⟩,⟨Z671,(R u43 Z2067 43),Z3827,Z671⟩,⟨(R u18 Z1083 18),Z2357,(R (R Z4041 u27 27) u91 91),(R u18 Z1083 18)⟩⟩,⟨⟨Z185,(R Z1551 u126 126),(R (R Z2883 u55 55) u64 64),Z185⟩,⟨Z543,(R u98 Z1943 98),Z3496,Z543⟩,⟨(R u7 Z735 7),(R u98 Z2154 98),Z3875,(R u7 Z735 7)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u63 Z2398 63),Z4154,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z304 7),(R u43 Z1751 43),(R u62 (R u60 Z2978 60) 62),(R u7 Z304 7)⟩,⟨Z618,Z2013,Z3661,Z618⟩,⟨(R Z802 u32 32),(R u43 Z2230 43),Z3908,(R Z802 u32 32)⟩,⟨Z1268,Z2525,Z1268,Z1268⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R u98 Z1827 98),Z3317,(R (R Z400 u71 71) u80 80)⟩,⟨Z648,Z2044,Z3759,Z648⟩,⟨(R u82 Z1000 82),(R (R Z2323 u111 111) u125 125),Z3955,(R u82 Z1000 82)⟩,⟨(R u60 Z1410 60),(R u60 Z2664 60),(R u60 Z1410 60),(R u60 Z1410 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1508,Z2753,(R u7 (R u1 Z99 1) 7)⟩,⟨Z489,(R Z1901 u97 97),Z3452,Z489⟩,⟨Z694,(R Z2089 u33 33),Z3831,Z694⟩,⟨(R u82 Z1109 82),Z2368,(R (R Z4047 u27 27) u91 91),(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u96 Z1643 96),(R (R Z2907 u119 119) u128 128),(R u7 (R u1 Z207 1) 7)⟩,⟨Z588,Z1955,Z3582,Z588⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R u98 Z2161 98),Z3880,(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1213 96),Z2448,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u7 Z310 7),(R u43 Z1766 43),(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124),(R u7 Z310 7)⟩,⟨Z622,Z2019,Z3697,Z622⟩,⟨(R u82 Z910 82),(R u60 Z2242 60),Z3918,(R u82 Z910 82)⟩,⟨Z1288,Z2594,Z1288,Z1288⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1839 98),Z3328,(R Z405 u80 80)⟩,⟨Z653,Z2051,Z3763,Z653⟩,⟨(R u82 Z1010 82),Z2329,Z3965,(R u82 Z1010 82)⟩,⟨(R u96 Z1437 96),Z2679,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u62 Z1520 62),(R Z2776 u50 50),(R u65 Z128 65)⟩,⟨Z504,(R u34 Z1910 34),Z3465,Z504⟩,⟨Z716,(R (R Z2112 u97 97) u107 107),Z3859,Z716⟩,⟨(R u82 Z1119 82),(R Z2379 u126 126),Z4108,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2922,(R u65 Z239 65)⟩,⟨Z605,(R Z1979 u55 55),Z3613,Z605⟩,⟨Z781,(R (R u43 Z2191 43) u59 59),Z3884,Z781⟩,⟨(R u96 Z1223 96),(R Z2460 u64 64),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R u7 Z318 7),Z1791,(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u7 Z318 7)⟩,⟨Z631,Z2028,Z3719,Z631⟩,⟨Z950,(R (R Z2273 u107 107) u124 124),Z3931,Z950⟩,⟨(R u82 Z1319 82),(R u123 Z2634 123),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1860,Z3339,(R u1 Z424 1)⟩,⟨Z658,Z2055,Z3789,Z658⟩,⟨Z1051,Z2333,Z3975,Z1051⟩,⟨(R Z1471 u61 61),Z2700,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨Z158,Z1532,Z2859,Z158⟩,⟨(R u43 Z521 43),(R u98 Z1932 98),Z3488,(R u43 Z521 43)⟩,⟨(R Z723 u80 80),(R u34 Z2122 34),Z3866,(R Z723 u80 80)⟩,⟨Z1156,(R u63 Z2390 63),Z4129,Z1156⟩⟩,⟨⟨Z287,(R u98 Z1736 98),(R Z2963 u125 125),Z287⟩,⟨(R Z613 u80 80),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3639,(R Z613 u80 80)⟩,⟨Z788,Z2223,Z3896,Z788⟩,⟨Z1231,(R (R (R Z2486 u80 80) u111 111) u128 128),Z1231,Z1231⟩⟩,⟨⟨Z379,(R u34 Z1802 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z379⟩,⟨Z638,Z2040,Z3735,Z638⟩,⟨(R u18 Z981 18),(R Z2300 u61 61),(R (R Z3944 u27 27) u91 91),(R u18 Z981 18)⟩,⟨(R u82 Z1329 82),(R Z2643 u119 119),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1875 u33 33),Z3412,(R u65 Z443 65)⟩,⟨Z664,Z2060,Z3806,Z664⟩,⟨Z1065,(R u62 Z2345 62),(R (R Z4017 u27 27) u91 91),Z1065⟩,⟨Z1490,Z2732,Z1490,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1499 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R u65 Z28 65)⟩,⟨Z472,Z1893,Z3436,Z472⟩,⟨Z674,(R u43 Z2068 43),Z3828,Z674⟩,⟨(R u18 Z1094 18),Z2359,(R (R Z4044 u27 27) u91 91),(R u18 Z1094 18)⟩⟩,⟨⟨Z186,(R u63 Z1568 63),(R (R Z2884 u55 55) u64 64),Z186⟩,⟨(R (R Z562 u91 91) u107 107),(R u98 Z1944 98),Z3543,(R (R Z562 u91 91) u107 107)⟩,⟨Z747,(R u98 Z2157 98),Z3876,Z747⟩,⟨Z1182,(R u63 (R u43 Z2399 43) 63),Z4158,Z1182⟩⟩,⟨⟨(R u7 Z307 7),(R u43 Z1754 43),Z3001,(R u7 Z307 7)⟩,⟨Z619,Z2014,Z3670,Z619⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u60 (R u43 Z2233 43) 60),Z3909,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1280,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1280,Z1280⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R u98 Z1836 98),Z3318,(R (R Z401 u71 71) u80 80)⟩,⟨Z650,Z2045,Z3760,Z650⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),Z3957,(R u82 Z1007 82)⟩,⟨(R u60 Z1414 60),(R u60 Z2665 60),(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u62 Z1509 62),(R u62 Z2755 62),(R u7 (R u1 Z101 1) 7)⟩,⟨Z491,(R Z1903 u97 97),Z3456,Z491⟩,⟨Z695,Z2096,Z3832,Z695⟩,⟨(R u82 Z1113 82),Z2370,Z4059,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2909 u119 119) u128 128),(R u65 Z225 65)⟩,⟨Z590,Z1958,Z3587,Z590⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2166,Z3881,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u96 Z1216 96),(R Z2456 u64 64),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1769 u33 33),(R u60 Z3086 60),(R u7 Z314 7)⟩,⟨Z626,Z2020,Z3706,Z626⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2262,Z3919,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1293 18),Z2598,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z1840 98),Z3333,(R u1 Z415 1)⟩,⟨Z654,Z2052,Z3764,Z654⟩,⟨(R u82 Z1011 82),Z2330,Z3969,(R u82 Z1011 82)⟩,⟨(R (R Z1444 u91 91) u124 124),Z2692,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1527 96),Z2783,(R u65 Z129 65)⟩,⟨(R Z510 u66 66),(R u34 Z1912 34),Z3467,(R Z510 u66 66)⟩,⟨(R Z718 u80 80),(R (R Z2114 u97 97) u107 107),Z3860,(R Z718 u80 80)⟩,⟨(R u82 Z1120 82),(R Z2380 u126 126),Z4110,(R u82 Z1120 82)⟩⟩,⟨⟨Z249,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2934 u59 59) u61 61),Z249⟩,⟨Z607,Z1985,Z3620,Z607⟩,⟨Z782,(R (R u43 Z2193 43) u59 59),Z3885,Z782⟩,⟨(R u96 Z1225 96),(R (R Z2482 u111 111) u128 128),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1796 u97 97) u107 107),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u7 Z320 7)⟩,⟨Z632,Z2030,Z3721,Z632⟩,⟨Z962,Z2276,Z3934,Z962⟩,⟨(R u82 Z1322 82),(R u123 Z2635 123),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1866,Z3341,(R u1 Z426 1)⟩,⟨Z659,Z2056,Z3799,Z659⟩,⟨Z1053,(R u62 Z2339 62),Z3976,Z1053⟩,⟨(R Z1473 u61 61),Z2710,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨Z159,Z1534,Z2871,Z159⟩,⟨(R u43 Z525 43),(R u98 Z1936 98),Z3489,(R u43 Z525 43)⟩,⟨Z724,(R u34 Z2125 34),Z3868,Z724⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2392 63),Z4135,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z289,(R u98 Z1739 98),Z2965,Z289⟩,⟨(R Z614 u80 80),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3641,(R Z614 u80 80)⟩,⟨Z790,(R u43 Z2224 43),Z3897,Z790⟩,⟨Z1235,Z2488,Z1235,Z1235⟩⟩,⟨⟨Z391,(R u34 Z1810 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z391⟩,⟨Z645,Z2041,Z3739,Z645⟩,⟨(R u18 Z985 18),(R Z2302 u61 61),Z3949,(R u18 Z985 18)⟩,⟨(R u82 Z1331 82),(R u60 Z2652 60),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1880,Z3417,(R u65 Z447 65)⟩,⟨Z665,Z2063,Z3816,Z665⟩,⟨(R Z1070 u81 81),(R u62 Z2348 62),(R (R Z4034 u27 27) u91 91),(R Z1070 u81 81)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2733,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
