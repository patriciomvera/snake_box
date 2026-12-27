import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2575209 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16913031292) (lf 90119) (lf 90119)) (lf 7315365933) (lf 7583965201) (lf 68727597867123)) (node (lf 44533509398541) (lf 4094074931) (lf 66526426882073) (lf 3326231)) (node (lf 102814874558611) (lf 103916399648939) (lf 6174736464) (lf 13087408144)) (node (lf 88859811084653856798556166) (lf 5839052807) (lf 58830516477995) (lf 917539))) (node (node (node (lf 4764852231) (lf 136354072559706) (lf 4764852231) (lf 4764852231)) (lf 96218744414351) (lf 133605092909203) (lf 9298276040563618513076)) (node (lf 12013723795) (lf 31339772796967) (lf 1794139) (lf 3162419)) (node (lf 12684861589) (lf 68723570860085) (lf 893029) (lf 10201096216)) (node (lf 3288670247) (lf 5973286921) (lf 1071986469458493610) (lf 126455514972206))) (node (node (node (lf 900812294652502150) (lf 133056342933606) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703081) (lf 16443416787) (lf 136905574121688)) (node (lf 10256632912558071889926) (lf 1515577) (lf 999920078253867210) (lf 3244363)) (node (lf 10537345169) (lf 851282596235411612) (lf 128108608643239) (lf 102265050841116)) (node (lf 1400875) (lf 981896882577490058) (lf 130307900154029) (lf 136351656640566))) (node (node (lf 918828891648401546) (lf 63225878437907) (lf 119311441748167) (lf 139104597410012)) (node (lf 7896026202252887867526) (lf 136901614297241) (lf 68725718556701) (lf 3309933)) (node (lf 1417385) (lf 11953940565911115726914) (lf 62129454243881) (lf 12215148598)) (node (lf 129204227498123) (lf 5436432399) (lf 64329148555315) (lf 14630469699)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 63228026200147) (lf 68727597867093)) (node (lf 1204243) (lf 7852204085) (lf 5973286937) (lf 3227941)) (node (lf 12550627475) (lf 846779546229620890) (lf 1859683) (lf 126453501706256)) (node (lf 127005338443943) (lf 118210990497927) (lf 58830449360938) (lf 16643981347))) (node (node (node (lf 13355786375) (lf 15704342629) (lf 13355786375) (lf 13355786375)) (lf 1071953480082866342) (lf 8929188018558074372242) (lf 2039929)) (node (lf 14161436819) (lf 30790016876566) (lf 50583642456138) (lf 3350935)) (node (lf 1269911) (lf 4094074909) (lf 1941733) (lf 10201374744)) (node (lf 7046832169) (lf 15638012041) (lf 68727060930667) (lf 136351119769646))) (node (node (node (lf 5033287691) (lf 133056611369066) (lf 5033287691) (lf 5033287691)) (lf 97318524493969) (lf 16443482325) (lf 136904768684216)) (node (lf 12282175639) (lf 8120639543) (lf 1810525) (lf 3342675)) (node (lf 352291) (lf 491576) (lf 131407143526599) (lf 119857237147676)) (node (lf 32438747488267) (lf 6241755211) (lf 16040943847) (lf 117660227125306))) (node (node (lf 3154239499) (lf 100617462112403) (lf 122609976631495) (lf 1139544861982818492)) (node (lf 14564139161) (lf 1116994424628740264) (lf 139103053766813) (lf 3309941)) (node (lf 1876141) (lf 1679561) (lf 108807456308923179341512744) (lf 1597603)) (node (lf 129205167022219) (lf 5369282574) (lf 63779392733234) (lf 1876163)))) (node (node (node (node (lf 1597579) (lf 136353804124246) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 63228026183699) (lf 112434676557187076642734132)) (node (lf 3422773267) (lf 16443154611) (lf 119311441764505) (lf 3162407)) (node (lf 14698373275) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 136349106503696)) (node (lf 127005875364007) (lf 1035937878814244998) (lf 130307900334251) (lf 100067235512366))) (node (node (node (lf 11208417415) (lf 16241279077) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 6241820755) (lf 66528238960728)) (node (lf 954862087519248530) (lf 101717107859607) (lf 122610379350227) (lf 3260741)) (node (lf 1826959) (lf 8389107741) (lf 57731273482279) (lf 10201464856)) (node (lf 11342766217) (lf 7181393995) (lf 68726792478765) (lf 117659958689846))) (node (node (node (lf 11476770955) (lf 16643981424) (lf 11476770955) (lf 11476770955)) (lf 97318323159184) (lf 48934106587207) (lf 68726792364093)) (node (lf 118209782161559) (lf 3825541145) (lf 6241869853) (lf 3162467)) (node (lf 1400995) (lf 614467) (lf 1071984270166999206) (lf 128653330300956)) (node (lf 90067113590792198824411146) (lf 5436448781) (lf 62129722695729) (lf 126456320278586))) (node (node (lf 96216999387275) (lf 102816619585683) (lf 972895731106496662) (lf 3187075)) (node (lf 50031738724379) (lf 1531963) (lf 995415378645057692) (lf 3219847)) (node (lf 30239724216359) (lf 1876173) (lf 136904835915945) (lf 14631067738)) (node (lf 8633913991695749628042) (lf 7583965261) (lf 134706483716275) (lf 15705071722)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 26391433494542) (lf 133605092925651) (lf 139104664576213)) (node (lf 10403094675) (lf 12685058197) (lf 136903762026649) (lf 3195179)) (node (lf 1286173) (lf 4094124077) (lf 8929278099347788546210) (lf 10939990040)) (node (lf 8486322024707362447522) (lf 7047028807) (lf 131407411765419) (lf 117659421818926))) (node (node (node (lf 9740205152083657170950) (lf 16912449637) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7583703087) (lf 5973385237) (lf 136905641238745)) (node (lf 47830433718279) (lf 101167352135830) (lf 121510733439131) (lf 3211591)) (node (lf 122056126677134) (lf 139100906021037) (lf 57181517430822) (lf 10469269532)) (node (lf 12416524425) (lf 129207314784459) (lf 110016824868412175078228012) (lf 126456051843126))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 48384350765078) (lf 68726725247036)) (node (lf 12282159239) (lf 101717107974297) (lf 6241820701) (lf 3309929)) (node (lf 10773348927599370633250) (lf 1663171) (lf 1071983720075411622) (lf 138548935098396)) (node (lf 96218878664843) (lf 14832771277) (lf 62129655578672) (lf 136351925076026))) (node (node (lf 11745222795) (lf 6863008549520194945170) (lf 5973401685) (lf 3326211)) (node (lf 10537361555) (lf 32989308665898) (lf 14967070935) (lf 10939924496)) (node (lf 56628540203047) (lf 5839069255) (lf 1117020815994978472) (lf 15435874339)) (node (lf 7315234859) (lf 663569) (lf 134156727894194) (lf 16241942642))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119861129461846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 1728595) (lf 66528306159701)) (node (lf 360314359609671692) (lf 7852171315) (lf 8120901717) (lf 3162395)) (node (lf 102814874558603) (lf 103916399648923) (lf 753752) (lf 117657408552976)) (node (lf 88859811120682653817520134) (lf 6912794631) (lf 59380809351242) (lf 1335408))) (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 131403384971431) (lf 133605361344659) (lf 9150688575524852891828)) (node (lf 14161207443) (lf 31339772796951) (lf 51133398278219) (lf 3277107)) (node (lf 14832607389) (lf 33539064438813) (lf 958565) (lf 13087473688)) (node (lf 3825541159) (lf 14564270279) (lf 1062978719843958954) (lf 128654538260526))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 7583703057) (lf 14832836821) (lf 136905574121656)) (node (lf 10268893331) (lf 3825655861) (lf 999920078253867162) (lf 3342667)) (node (lf 10470228112) (lf 1135011022027194524) (lf 131407277777095) (lf 10469531676)) (node (lf 32438747504683) (lf 1053954476615417994) (lf 139104127393965) (lf 138550679928886))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 119311441748119) (lf 139104597409980)) (node (lf 1253401) (lf 136901614280857) (lf 105181121517887267174711324) (lf 3342701)) (node (lf 1482921) (lf 1646787) (lf 66527500755017) (lf 12482723875)) (node (lf 102816082649227) (lf 5436399631) (lf 64329148424243) (lf 14631329882)))) (node (node (node (node (lf 1597575) (lf 128657222615126) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 63228026216531) (lf 68727597867061)) (node (lf 1812127763) (lf 7852236853) (lf 8120901657) (lf 3260709)) (node (lf 14698111123) (lf 103366643826858) (lf 63229100089443) (lf 128652524994576)) (node (lf 100616656707719) (lf 127007083520135) (lf 131407546245347) (lf 16644333688))) (node (node (node (lf 10134610055) (lf 15705350250) (lf 10134610055) (lf 10134610055)) (lf 1071953480082866318) (lf 8929206032956583854226) (lf 66528306077785)) (node (lf 7748434236364146507923) (lf 30239925518358) (lf 50583642456090) (lf 3178821)) (node (lf 1269903) (lf 8389107765) (lf 2007269) (lf 15369175064)) (node (lf 7046897705) (lf 1663051) (lf 62129722712141) (lf 138550143057966))) (node (node (node (lf 2885902347) (lf 136355146301546) (lf 2885902347) (lf 2885902347)) (lf 97318457409704) (lf 14832803989) (lf 1121530463204868280)) (node (lf 14429659287) (lf 66524279136281) (lf 6241869909) (lf 3211609)) (node (lf 417827) (lf 491568) (lf 131407143526567) (lf 10469810204)) (node (lf 58827831894059) (lf 7315497035) (lf 16040943791) (lf 119859250413626))) (node (node (lf 3154239495) (lf 133602945179827) (lf 118211661586583) (lf 1958111)) (node (lf 7969822186296669536392) (lf 1116994424628740248) (lf 139103053717661) (lf 3342709)) (node (lf 1876149) (lf 1745097) (lf 108807751456828358694338600) (lf 14362001443)) (node (lf 6862972516324592599178) (lf 4966629390) (lf 63779392602162) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 26941189316623) (lf 102157552558725185994768402) (lf 139104933028083)) (node (lf 5570256915) (lf 12685090997) (lf 136903762043081) (lf 3309863)) (node (lf 120409073868947) (lf 102816283967642) (lf 133606435250403) (lf 138548129792016)) (node (lf 127005338427527) (lf 1646665) (lf 130307900137643) (lf 102266258800686))) (node (node (node (lf 13355901063) (lf 16242221170) (lf 13355901063) (lf 13355901063)) (lf 3288719405) (lf 7852433491) (lf 66528238960696)) (node (lf 954862087519273109) (lf 100617327796375) (lf 122610379350219) (lf 3293509)) (node (lf 10403111055) (lf 103916399665309) (lf 56631493189671) (lf 133051108442136)) (node (lf 15637749927) (lf 6107521035) (lf 68727060930637) (lf 119858981978166))) (node (node (node (lf 10403045515) (lf 16912449648) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 48934106587159) (lf 68727262249052)) (node (lf 12282159251) (lf 8120639529) (lf 68725718605901) (lf 3309923)) (node (lf 1466531) (lf 680003) (lf 8781695141208057757862) (lf 10469900316)) (node (lf 90068884478223274941366282) (lf 7315628109) (lf 62129722499121) (lf 128655343566906))) (node (node (lf 9731956871) (lf 133603213631667) (lf 999917878962077846) (lf 3227907)) (node (lf 50031738707987) (lf 33539064487979) (lf 1135028616763703452) (lf 83572547584016)) (node (lf 56628003282983) (lf 1876181) (lf 136904835670185) (lf 1876003)) (node (lf 1417261) (lf 663625) (lf 134706483585203) (lf 917571)))) (node (node (node (node (lf 4764803079) (lf 128657491050586) (lf 4764803079) (lf 4764803079)) (lf 25841342136334) (lf 133605361361107) (lf 139104664576181)) (node (lf 12013707411) (lf 16443220149) (lf 136903761928345) (lf 3244331)) (node (lf 51131384569869) (lf 4094124061) (lf 1876069) (lf 95667712540696)) (node (lf 8486285992611741450374) (lf 5973352521) (lf 129207851638955) (lf 119858445107246))) (node (node (node (lf 92918464454791) (lf 16913309820) (lf 92918464454791) (lf 92918464454791)) (lf 3288702993) (lf 7852499029) (lf 136905641238713)) (node (lf 47832447000599) (lf 828762948696850582) (lf 122610245066955) (lf 3293511)) (node (lf 1286297) (lf 139100906021021) (lf 56631426072614) (lf 10940022812)) (node (lf 15637881001) (lf 120410282221707) (lf 110016824881924623227781164) (lf 128655075131446))) (node (node (lf 13624369291) (lf 32439284424723) (lf 48384350666774) (lf 139104664527037)) (node (lf 14429642887) (lf 136901614297269) (lf 8389369933) (lf 3342697)) (node (lf 1384611) (lf 1728707) (lf 1908841) (lf 11677319203)) (node (lf 129204361732267) (lf 15906611405) (lf 62129655382064) (lf 138550948364346))) (node (node (lf 11745222791) (lf 8929043885775664726162) (lf 5973401673) (lf 3350935)) (node (lf 10537361547) (lf 32989308665882) (lf 1827035) (lf 95667175669776)) (node (lf 56628003266567) (lf 6912811079) (lf 1925227) (lf 15436374118)) (node (lf 4094042157) (lf 7583965201) (lf 134156727763122) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 14362124374) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 50033618231379) (lf 66528306159669)) (node (lf 360314359609671688) (lf 4094107701) (lf 5973385241) (lf 3178789)) (node (lf 120407060603019) (lf 103916399583387) (lf 753744) (lf 119856431841296)) (node (lf 100617059377319) (lf 98531217821732469624815622) (lf 59380809351210) (lf 16241279011))) (node (node (node (lf 4765048839) (lf 15435874405) (lf 4765048839) (lf 4765048839)) (lf 131403384971407) (lf 8929206034056162730178) (lf 9298262528114529304756)) (node (lf 12013756563) (lf 30790016974886) (lf 51133398212635) (lf 3211577)) (node (lf 121508719730837) (lf 68723570860077) (lf 1876195) (lf 117657945423896)) (node (lf 7046766631) (lf 15638012103) (lf 1071985919098699946) (lf 11677859886))) (node (node (node (lf 1812062219) (lf 138553901154406) (lf 1812062219) (lf 1812062219)) (lf 91882494582086001678942224) (lf 16443449557) (lf 136905573990584)) (node (lf 100615582834835) (lf 3825655849) (lf 999920078253801626) (lf 3162451)) (node (lf 1335331) (lf 4094107697) (lf 131407277777063) (lf 13087506460)) (node (lf 58827026571307) (lf 1679437) (lf 1067481769849749676) (lf 12482797626))) (node (node (lf 1140973575) (lf 92487031319405306755432466) (lf 122610110881991) (lf 139104597278908)) (node (lf 12416393367) (lf 136901614182553) (lf 139103053766869) (lf 3285391)) (node (lf 1876137) (lf 1679555) (lf 66527500754985) (lf 12483584058)) (node (lf 129205167055019) (lf 5369315398) (lf 63228563054643) (lf 1876035)))) (node (node (node (node (lf 1204363) (lf 14362214486) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 50033618214931) (lf 112434528969722038816768052)) (node (lf 3422740499) (lf 12416622771) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 12550627467) (lf 103366643826842) (lf 106993846205060452603936802) (lf 9664593936)) (node (lf 127005875314855) (lf 127008023044231) (lf 131407546245323) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 917605) (lf 11208351879) (lf 11208351879)) (lf 1071953480082833550) (lf 1744981) (lf 66528305946681)) (node (lf 15944596496403) (lf 101717107957927) (lf 50583642390554) (lf 3195205)) (node (lf 1826971) (lf 4094009373) (lf 1892455) (lf 126454038577176)) (node (lf 11879653543) (lf 6107537483) (lf 62129722712109) (lf 102266795671606))) (node (node (node (lf 5033517067) (lf 138554169589866) (lf 5033517067) (lf 5033517067)) (lf 97318457409680) (lf 16443416725) (lf 2072701)) (node (lf 100615582834823) (lf 3825639449) (lf 6241869901) (lf 3244381)) (node (lf 811043) (lf 458800) (lf 131407143297191) (lf 15369207836)) (node (lf 58827026554891) (lf 6241787981) (lf 16040911023) (lf 12483076154))) (node (node (lf 9961448974183116652550) (lf 102816485367955) (lf 999917878962176198) (lf 1949918)) (node (lf 1269787) (lf 1116994424628641944) (lf 139103053652125) (lf 3252619)) (node (lf 1026919682631073954) (lf 1876169) (lf 108807751488355205353373736) (lf 14362632278)) (node (lf 8633859947400709554314) (lf 1712209) (lf 63228495937586) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 14630559834) (lf 1597587) (lf 1597587)) (lf 26391433527334) (lf 102158438020455122562727954) (lf 136905641320661)) (node (lf 5570453523) (lf 12416622741) (lf 119311441666201) (lf 3326247)) (node (lf 120409073868939) (lf 1548349) (lf 8634112179769926238370) (lf 85772107743256)) (node (lf 127005875298439) (lf 5436416071) (lf 131407411962059) (lf 11677491246))) (node (node (node (lf 13356032135) (lf 16643981413) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 6241853525) (lf 66528238829624)) (node (lf 1237015) (lf 828762948696850582) (lf 122610379350171) (lf 3342661)) (node (lf 14966546583) (lf 139100906021045) (lf 57181517660230) (lf 136349643374616)) (node (lf 12416589993) (lf 7181262859) (lf 68727060930605) (lf 12214640694))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 48934106488855) (lf 68727262249020)) (node (lf 14429642899) (lf 8120639513) (lf 68725718605853) (lf 3342691)) (node (lf 1859747) (lf 811075) (lf 1044962122311188646) (lf 133051376877596)) (node (lf 90068884532266470469812234) (lf 14832738507) (lf 62129454063665) (lf 12483166266))) (node (node (lf 96216999387271) (lf 133602945163411) (lf 999917328870719638) (lf 3285391)) (node (lf 50031738707979) (lf 33539064422427) (lf 1135028616763637916) (lf 85771570872336)) (node (lf 56628540153895) (lf 1026937276964864194) (lf 1117020816129425608) (lf 1335397)) (node (lf 3288703019) (lf 7583965257) (lf 133605898215603) (lf 1597552)))) (node (node (node (node (lf 1543626759) (lf 14630649946) (lf 1543626759) (lf 1543626759)) (lf 131403519221931) (lf 133605361377491) (lf 139104933028053)) (node (lf 14161191059) (lf 16443154581) (lf 977398781112287384) (lf 3309867)) (node (lf 414364153013288980) (lf 8389107771) (lf 827491) (lf 100065759117336)) (node (lf 8486322021408760414342) (lf 7047094345) (lf 1071986469458690250) (lf 11677769774))) (node (node (node (lf 92919001325703) (lf 128658296356966) (lf 92919001325703) (lf 92919001325703)) (lf 7583703085) (lf 14564368595) (lf 136905641107641)) (node (lf 47832446984211) (lf 101167352037526) (lf 122610245066907) (lf 3342663)) (node (lf 1286289) (lf 139100905971869) (lf 131407277777123) (lf 95667980976156)) (node (lf 15637749897) (lf 129206375243915) (lf 139104127639757) (lf 12214730806))) (node (node (lf 13624500363) (lf 63225878470707) (lf 47834259308566) (lf 139104664395965)) (node (lf 14429905047) (lf 101717107875993) (lf 6241755165) (lf 3178861)) (node (lf 1417379) (lf 1859779) (lf 66528037642343) (lf 11678277678)) (node (lf 102815948431499) (lf 14832738445) (lf 62129386946608) (lf 14362001475))) (node (node (lf 783705509597364358) (lf 8929061900174174208146) (lf 8120901719) (lf 3293449)) (node (lf 12550643867) (lf 32989308600346) (lf 1827031) (lf 100065222246416)) (node (lf 56628540137479) (lf 56629748359175) (lf 59930565173323) (lf 15704342563)) (node (lf 3288702989) (lf 7583965261) (lf 133605831098546) (lf 16644595832))))) (node (node (node (node (node (lf 1204359) (lf 15369683030) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 63227757764691) (lf 68727329415221)) (node (lf 7674638247921714299016) (lf 3825639445) (lf 8120901705) (lf 3195173)) (node (lf 120409073885339) (lf 102816351084699) (lf 720976) (lf 9664503824)) (node (lf 96218610196615) (lf 127008023060679) (lf 59380809154602) (lf 16241680498))) (node (node (node (lf 11208302727) (lf 15436914790) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 8043744303020015894674) (lf 9298276040562678857908)) (node (lf 14161240211) (lf 30790016974870) (lf 50033349713947) (lf 3326265)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 1908965) (lf 119856968712216)) (node (lf 3825606697) (lf 15638143177) (lf 1941613) (lf 133052584837166))) (node (node (node (lf 2885804043) (lf 15704391786) (lf 2885804043) (lf 2885804043)) (lf 97318524526737) (lf 14564368533) (lf 1121530463204868280)) (node (lf 10268893319) (lf 3825655833) (lf 999919527894007962) (lf 3277139)) (node (lf 319523) (lf 4026990640) (lf 128108608413863) (lf 117658213859356)) (node (lf 58827831877675) (lf 5436448843) (lf 1135037413527748780) (lf 13087752250))) (node (node (lf 3154255887) (lf 102816619602099) (lf 119311441649815) (lf 139104060407996)) (node (lf 14563877013) (lf 833265998702641304) (lf 139103053766861) (lf 3277173)) (node (lf 1482925) (lf 1745091) (lf 66528037642281) (lf 1597475)) (node (lf 129204361715851) (lf 5369315342) (lf 63779392733266) (lf 1597541)))) (node (node (node (node (lf 1335435) (lf 133055269191766) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 63227757748243) (lf 112434676543674628493180980)) (node (lf 5570224147) (lf 12685058227) (lf 136903762043093) (lf 3326245)) (node (lf 14698111115) (lf 103366643761306) (lf 106994141352965631956762658) (lf 133050571571216)) (node (lf 100617059360903) (lf 963880284776317062) (lf 131407546245291) (lf 16912769148))) (node (node (node (lf 13355835527) (lf 1876080) (lf 13355835527) (lf 13355835527)) (lf 1071952929991475342) (lf 5973385299) (lf 66527500640313)) (node (lf 954862087250813074) (lf 101717107957911) (lf 50033282596890) (lf 3227973)) (node (lf 1826967) (lf 8389107757) (lf 57731273482311) (lf 128653061865496)) (node (lf 12416524455) (lf 7181279307) (lf 68726792478797) (lf 13087719478))) (node (node (node (lf 10403029131) (lf 16241279088) (lf 10403029131) (lf 10403029131)) (lf 97318457376912) (lf 1761367) (lf 68727329366109)) (node (lf 118207768879239) (lf 8120639541) (lf 8389369947) (lf 3318163)) (node (lf 1368227) (lf 581699) (lf 1071984270166999238) (lf 126454307012636)) (node (lf 58827831861259) (lf 7315529805) (lf 131407344877742) (lf 15369453626))) (node (node (lf 9731956875) (lf 133603213615283) (lf 999917878962176150) (lf 3162371)) (node (lf 32437539397651) (lf 1116994424494424216) (lf 1135028616763703500) (lf 3187075)) (node (lf 1368103) (lf 1745101) (lf 136904835915977) (lf 14630469667)) (node (lf 8633913990596238000266) (lf 663629) (lf 134706483716307) (lf 15704342595)))) (node (node (node (node (lf 873787397950750854) (lf 15369715802) (lf 873787397950750854) (lf 873787397950750854)) (lf 26391433527310) (lf 120410953392339) (lf 136905641320629)) (node (lf 3025491222364862709779) (lf 16443187381) (lf 136903762043033) (lf 3162411)) (node (lf 8043618171440365453450) (lf 4094124085) (lf 8929260084949279064226) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 5973286983) (lf 131407411962027) (lf 13087653934))) (node (node (node (lf 7305658333200028598407) (lf 16644874360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719377) (lf 7852466261) (lf 66527433523256)) (node (lf 47830433718291) (lf 101167352135846) (lf 121510733439179) (lf 3162439)) (node (lf 14966546575) (lf 103916399599773) (lf 57181517660198) (lf 138548666662936)) (node (lf 15637815465) (lf 99740291233316286277107722) (lf 110016382146554406048989228) (lf 15369420854))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 63225610018867) (lf 48384350765126) (lf 68727262117948)) (node (lf 118209782145171) (lf 94300641405253634983526424) (lf 8389369941) (lf 3211625)) (node (lf 368681) (lf 1630403) (lf 1071984270166769830) (lf 136349911810076)) (node (lf 102816082665643) (lf 15906480331) (lf 62129655578704) (lf 133053390143546))) (node (node (lf 11745239183) (lf 133603213598867) (lf 1777753) (lf 3293443)) (node (lf 10404368996933625331722) (lf 32439015923739) (lf 1135028616360984732) (lf 9663963152)) (node (lf 30239724199943) (lf 1630279) (lf 1049465172316979368) (lf 1876131)) (node (lf 4094009387) (lf 925777) (lf 134156727894226) (lf 16241279043)))) (node (node (node (node (lf 2617368583) (lf 133055537627226) (lf 2617368583) (lf 2617368583)) (lf 97318524477583) (lf 120410953375891) (lf 139104933028021)) (node (lf 10403111059) (lf 1499191) (lf 1117012018828214424) (lf 3211569)) (node (lf 414364153013288972) (lf 33539064504349) (lf 860261) (lf 102264782405656)) (node (lf 1384489) (lf 7047159881) (lf 1071986469458690218) (lf 15369355310))) (node (node (node (lf 900812294115631238) (lf 15435956326) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670225) (lf 14832804051) (lf 136904835801273)) (node (lf 47832446984199) (lf 100617260679318) (lf 122610245001371) (lf 3162443)) (node (lf 1253521) (lf 139100905906333) (lf 128108608643271) (lf 100066027552796)) (node (lf 8560118009301034123400) (lf 129207314768011) (lf 139104127639725) (lf 133053121708086))) (node (node (lf 7453250302387237781643) (lf 63225610002451) (lf 122610110882003) (lf 139104127525053)) (node (lf 118209782145159) (lf 136901614297257) (lf 8389369885) (lf 3244397)) (node (lf 1482915) (lf 630857) (lf 62129454243913) (lf 12214255651)) (node (lf 129205167038635) (lf 5436432455) (lf 1990771) (lf 14362894422))) (node (node (lf 1187857) (lf 3825639475) (lf 5973401625) (lf 3162383)) (node (lf 14698127515) (lf 32438948806682) (lf 6241853521) (lf 102264245534736)) (node (lf 88858040197222780681601030) (lf 6912925767) (lf 59930564976683) (lf 15704809578)) (node (lf 7315267629) (lf 7583965257) (lf 2007157) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e242dc41d08d9 0x8e437d485d8a42 0xfdc1f2485f8486 0x14d2431c85110c3) (w 0x14da432c34f06aa 0x1c42433c147029a 0x122c39648698486 0x1cc2436c55d10d7)) (q (w 0x210a437c8510916 0x144c2a7486b90d6 0x125624a837490e3 0x1c22439c55d0c61) (w 0x15e243ac83f0802 0x1bb436f48778366 0x21ee2dc868910f3 0xd842dc88790d5d))) (q (q (w 0x21e60f2822e8b73 0xaf243ec1790429 0xd3243fc0cd031e 0x13443a948818472) (w 0xc6c3a94883903a 0xd641ae859c910b 0x22262008506910f 0x85a445c0cf08e5)) (q (w 0x11f4283488d8396 0x134409d8746911f 0x11f424588030e4a 0x1772448c5070a0a) (w 0xd3428388938c5e 0x54c13b8016912b 0x1a8637786a0912f 0x98e0ac82630d0a)))) (q (q (q (w 0xa9244cc0dd0271 0xc741a3489b8592 0x227e14b8626913b 0x2072013c0270081) (w 0x15c2d048a18b52 0x153423948a38456 0xa3413c48a58cda 0x8141048662914f)) (q (w 0x22ae0c885509153 0x17ea456c4970c91 0x1db400b48af8c26 0x1dc400b48b18fbe) (w 0x200400b47718fc6 0x1d9400b48b38f1e 0x19ec35a47658f8e 0x125245ac68f06c2))) (q (q (w 0x64411444918922 0xdd43bb8016892b 0x42c08780168eef 0xd641ad84c0916f) (w 0x14a429586609173 0x1ebc3b080169177 0x1ec416488108ec3 0x22fe0c882be917b)) (q (w 0x1f02460c4e706e9 0x5b2461c7b108fa 0x1bc434348c58366 0x1a8a352c1590d4a) (w 0x19d634582650cea 0x1a8e403876d02d9 0x198a3b6c6ab06c1 0x5b2463c5290a56))))) (q (q (q (q (w 0x1a3a3c7c83b0f1e 0x1ad433dc1590cf6 0x8ba143c361050e 0x294156801700a6) (w 0x1a3e0eb830f0616 0x2312464c6130c89 0x1914324852b0c2e 0x14ac2fc48c5829e)) (q (w 0xc4a466c5251197 0x44409c48cf80aa 0x53c0a982be91a3 0x434084877091a7) (w 0x79411448d58222 0x236603c813891af 0xd6c23a48db821a 0x7942d048dd86ae))) (q (q (w 0x21ee43d815891bf 0x167a470c6130bf1 0x184c32048e38a26 0x239e0c8822e91cb) (w 0x23a618e831b0eb1 0x1d3a475c3310695 0x1f5a476c7d10636 0x1eaa477c7550636)) (q (w 0x2132478c73d0662 0x1562479c7510662 0x14e247ac35706ba 0x1a9416b48f78aba) (w 0x1e5c00b46a5906a 0x234c00b48f98eba 0x14ac2fb48d391ba 0x78c11548fb8a4a)))) (q (q (q (w 0x66e0a7819a91fb 0x23fe293852b0c85 0x314480c2710571 0x16c2d085189207) (w 0x11f43d449058022 0x58c17549078f32 0x8dc1a642eb85da 0x5840b382e885db)) (q (w 0x6660d781989213 0x242e3d981791031 0x243614682930619 0x1a14487c6ef0cdd) (w 0x734488c1590006 0x5bc29d41c5838a 0x19c43378002839b 0x19c610181ee8cdf))) (q (q (w 0x1cd2489c43f09ed 0x1ea248ac2c70592 0x130a48bc7d90396 0x2d409c49198222) (w 0x24760bc853a9237 0x145e0aa85250a2d 0x247e02c805b0b49 0x1692490c5310549)) (q (w 0xd32491c05500ae 0x17fc33049258592 0x17fc18a8664924f 0x24ae20085dc9253) (w 0x2302496c2c90ff9 0x169c49344e589ca 0x12e418748c18bce 0x24be08984c2924f)))))) (q (q (q (q (q (w 0x24c6333829b0cc1 0x24ce102820b0455 0x188a49ac1ad0455 0x24de33386610536) (w 0x10a249cc25d05f5 0x169c333493b8882 0x24fe0bc82a4927b 0x131a4a0c4490ccd)) (q (w 0x1b124a1c35906b6 0x1bbc35f46c58dde 0x251630e86648d7f 0x251e3d282370e19) (w 0x251a4a4c2110472 0x5bc154494790be 0x25362d486589297 0x131a4a7c0310271))) (q (q (w 0x16a42ed4951883a 0xc401a847492a7 0x255e221837492ab 0x130a4acc3a308dd) (w 0x59c128495b87aa 0x257e105834092bb 0xbba4b0c253057d 0xa5c312496382c2)) (q (w 0xd024b2c6410c92 0x120431a4967851e 0x93c0b0824c92d3 0x93e4608582849b) (w 0xb04460c55b0c91 0x25b614682e692d7 0x190432281bb0aed 0x25c60f3822e92df)))) (q (q (q (w 0xae44b9c1af0335 0x5a4bbc2bf12eb 0x1aaa38cc7230e32 0x1aae1b08003121e) (w 0x243e2e685cb0a29 0x25e612a825b1221 0x25ee32e829b0c4d 0x25920adc15b002d)) (q (w 0xafa4b2c6410a56 0x156c321497d84e6 0x2606139831292ff 0x199a45ac8b502b1) (w 0x11143304983862a 0x261e3098660930b 0x262632e829b0685 0xe3a28ac5250a29))) (q (q (w 0xdbc27a498b8746 0x107423744f389e6 0x139c1dc84c489eb 0x263e248888a931b) (w 0x19024c8c4490bed 0x19124c9c5730926 0x11d24cac6410376 0x19d40ac495992b2)) (q (w 0xf641ee80868ceb 0x238e2e488e2932f 0x17f24adc95b098d 0x9a415c499984e6) (w 0x266e300863484d3 0x1aaa4cec4cf0951 0x17da4cfc3ad0766 0x16c1e149a18a26))))) (q (q (q (q (w 0x5b24d1c4c30982 0x26543308293041e 0xcc41a449a58c8a 0x26a6088830c934f) (w 0x26ae2c482f70bd9 0x1ec24d6c5ff0c61 0x13ec27e87b30816 0x166e2cd8312935f)) (q (w 0x1aaa4d8c5a90b05 0x5fa202c40d080a 0x26ce29d85350ac2 0x26d6148829b0615) (w 0xd641ba84170781 0x24d649a822e936f 0x175a4dcc2730bf1 0x176a4ddc55f07fe))) (q (q (w 0xfdc28249bd87ee 0xc3c32d85c6937f 0xa440cb827902c2 0x27062df86268cb7) (w 0x634156816d0c92 0x17dc2fe82910cb6 0xdac1d284270aa2 0x19ac2cf838f1316)) (q (w 0x18542bc465b8a26 0xab432285789387 0x270c2fb85f9087a 0x109a4e2c1b306ea) (w 0x5b24e3c79709fa 0x17dc2fe82911382 0x27141b5856f138e 0x153c2ac81b3032e)))) (q (q (q (w 0x19ac3cb879f0eba 0x13f432d49c18a26 0xefc1de805b1382 0x1e7c3ae85a50b3e) (w 0x34289866b0f2e 0x270605d845a8cb7 0x2ec38d49c58902 0x271e1bf845b0932)) (q (w 0x272630a848f12dd 0x140a4e5c3f70bad 0x26844e449cd89a2 0x7a44c049a18c2a) (w 0x78430c85c69393 0x1e7c289865b0bee 0xfcc28341e186de 0x273e24585028cb7))) (q (q (w 0x141c4e8c3f70f49 0x25bc4eac47713a7 0x7844ebc79f0c2a 0x2766264850283c3) (w 0x274a4edc4fb0f35 0x13f40f089dd920e 0x277e27e89dc83c3 0x2ec4f0c37f08b5)) (q (w 0x1e8423b89c693c7 0x17dc3cc851312de 0x26863cf86151342 0x140a4e3c4cf0ca5) (w 0x26844ef49e589be 0x1eac4e389da9343 0x9d42fd85ff0c32 0x5c2d389a10f22))))))) (q (q (q (q (q (q (w 0x7863ae879703c2 0x13443d5833b0e79 0xb7415e49a1899e 0x27a6267850293cf) (w 0x17fc30c89c70f55 0x1ad635a836093d7 0x15424ebc9d713bd 0x270c2a789df806a)) (q (w 0x17dc30c85c702c2 0x7844eb836f0a26 0x19b20f0c79f0cd6 0x272a4e1c5f70b16) (w 0x27ac4e149d78aba 0x7a444b49ed8b4e 0x7844f6879a93df 0x9e400681ea93db))) (q (q (w 0x27ce1c8846c93e3 0x22de3ae8797116d 0x11ba4fac58d0cd9 0x19124fbc46d0066) (w 0x11244e149f985c2 0x27d44f681e10982 0x11dc32441e183c2 0x27dc4f949c38ab6)) (q (w 0x27ce2ff865293db 0xaf24fac7ab0bee 0x19224fdc0350066 0x11dc28049fd85be) (w 0x28063cf896f13ff 0x28043d4855d0bad 0x1e944fa85f107ee 0x27d63d584cf0f42)))) (q (q (q (w 0x27d2501c55b0bad 0x7841ba85bd0b4e 0x17ea4fac79f0f2e 0x169c26789f513e6) (w 0x7841ba85bd0f56 0x13024fac79f0f2e 0x27d43cd8a0589f6 0x7841ba83db07ae)) (q (w 0x27c24fac79f0f2e 0x154401a818d13de 0x5b431385710a9e 0x17dc2fe85a50522) (w 0x17044fa85130b92 0x7841ba83d70b7a 0x7863cb879f0eba 0x162c2fc85f31401))) (q (q (w 0x169c1fb89f30cda 0x1eac26787a503c2 0x11044b749f18b7a 0x1e7c4f88375087a) (w 0x272a4f8c1e10f2e 0x1ea42ae89f38b4e 0x27c63d087a513e2 0x115a4fac9d70f51)) (q (w 0x280c3244a0186fe 0x1c6c30b816d05ca 0x11dc503c47f12de 0x1d741fb837f08ae) (w 0x78420185a70f3e 0xdd42e087a50f42 0x1e643cf87970836 0x7844f8879b083a))))) (q (q (q (q (w 0x1e842d387a513ea 0x281c48349f189fa 0xfdc1bf845708ee 0x169c3cf875d0b82) (w 0x1e943d081e10806 0x27d24f8c9f10f32 0xdd421e844112de 0x169c3cb879f13e2)) (q (w 0x27c63d287a103c2 0xae24fac55d0a69 0x6bc3244a078146 0x5b2504c5710aa2) (w 0x110430b83750b82 0x17242898a090c8a 0x153c2ad89ca9417 0x6342a84a0d88d2))) (q (q (w 0x9ac2fc4a0f8ae2 0x26943324a118c2e 0x184c1ba843d087e 0xeac25449a58b7a) (w 0xdbc2e382090b4a 0x28562e4866c9427 0x1abc1b04a1793e2 0x169c2ff89c68d5f)) (q (w 0x1e5c0f089a50f56 0x109a4e3c75d0f3e 0x17e40548a0d1426 0x144c20185a7138e) (w 0x285c3d289f10b92 0x26943d584cf0942 0x1d743cf879703c2 0xddc501854e934b)))) (q (q (q (w 0x144c20185a708ae 0xfdc0f089f10b92 0x1c6c171816c938f 0x11dc23f8a091416) (w 0x1e641ba85c1138e 0x26943cd841d0836 0x7843cb879f0eba 0x1e944f885c90a26)) (q (w 0x154401a838e934b 0x21dc2ac49c78a9e 0x241c22b48778a9e 0x100c50b84690f32) (w 0x269443b837703c2 0x1e7c4f885130b92 0x11a614d830c83c3 0x14024d2c4cf0a01))) (q (q (w 0x1eac30986610992 0x27b423b81e1134a 0x27c63d283f70f2e 0x27fa501c3f71349) (w 0x13244f689ff87ee 0x27c43cd83b90982 0x1e943cf879706ea 0x2f422e49f189fa)) (q (w 0x14ec0be8405133e 0x1acc36786d30a22 0x11ec23c83b306c2 0xfdc1bf850110c2) (w 0x1e743ad87951417 0x1e5c1ba83c50af6 0x1e443d087a50f3e 0x26fa506c4cf0f32)))))) (q (q (q (q (q (w 0xee42608a138992 0x1e5c1ba8a0d0f36 0x27c42ef87a50f3e 0x1394505879a941b) (w 0x28343d589870992 0x1e743ad87950f22 0xdd41e2857b0bbe 0x27c43cc879f0f2e)) (q (w 0x28363d081e10f4a 0x14444d9801f0a75 0x1acc36786d30d26 0xfa423d847906c2) (w 0x1e743ad87950a02 0x1402349c3f706fe 0x6cc2bb49b387ee 0xaf450cc649142f))) (q (q (w 0x1c6c50dc2e10192 0x1e7c4d9847708fe 0x287626787990f4a 0xee426084c90d25) (w 0x15ec2ef8a1d0f36 0x1e7c3cb8375078a 0x1e843d289f10f32 0x195a349ca0d053e)) (q (w 0x28764b78a0d8bfe 0x287e30b826b0bf5 0x261c4b784c913fd 0x1a4c4ffc7ab0c26) (w 0x1a4e0f087a50f3e 0x1d6c3ca8a0b0f21 0x11fc38d8a1b0f3a 0x1e7c26789b308ee)))) (q (q (q (w 0x177c3cc87a50f42 0x1e5c1ba83c50af6 0x1a4c4ed89f10f3e 0x1e943cf81e113fe) (w 0x11d4068849e8d27 0x1acc1b049f188da 0x282e1dc84c093ff 0x17dc2fe82910c4d)) (q (w 0x14244d685f69437 0x26b63d287a10aba 0x28863d289f50f41 0x28841bb80cb08e9) (w 0x27b423b849f135a 0x288e34987a90f2e 0x241c1bf89ad1441 0x26b63cc87a90f42))) (q (q (w 0x16e2511c6931446 0x13f44d64a2583fe 0x14d2349c6931446 0x6942b649ad86fe) (w 0x19b20d2c5350a76 0x26943d54a2389f6 0xfdc23b8443130e 0x7843cf87a512de)) (q (w 0x13024d2c6930c2a 0x289e2ca896f0886 0x19b2514c115098d 0x1e7c4d2879b144e) (w 0x289e34986150bee 0x269651389a513b5 0x27b44838a030f49 0x1eac22289a50f2e))))) (q (q (q (q (w 0x1e92513c6930c32 0x27b43cc837f10c2 0x289c3cd84c10756 0x112422287a10f2e) (w 0x16cc2eb4a278d26 0x1304501879a9457 0x17dc33685950f4a 0x110c33087ab08ee)) (q (w 0x28b60f08a270d26 0x1e943cc855d1359 0x1ea43d0879713da 0x289c2fb8509134a) (w 0x1741e049ad945a 0x195a513c59f0b3a 0x1b3c37085b70402 0xfcc1f783610d66))) (q (q (w 0x1e743ca8a030a02 0x28aa359c4cf0af6 0x193c43946e187ee 0x28824ebc9b313ae) (w 0x1e841bf85f70a12 0x280e4d287990f52 0x17fc21686b313d5 0x241c4ed86190f56)) (q (w 0x269434989ad1406 0x1a4e2648504885b 0x10b64d684fd0859 0x2182359c37f07c9) (w 0x8140f5490786fe 0x288c1e049a58602 0x238c1b7805d0f2e 0x17240f085130b3a)))) (q (q (q (w 0xc7432b49ad885a 0x15c40b681df0f26 0xa442ff879f0eba 0x282413a819693b7) (w 0x271c01a8465002e 0x133c4ed854f0aa2 0x17dc33387ab1436 0x238c2fe805d134a)) (q (w 0xee43cd83d50eba 0x1e7c3cb89ad06ea 0x17240f085130b3a 0x10b42e4866d085a) (w 0x119606d8472885b 0xfa23aec07d0271 0xb1c1a649a586ee 0x145e1ae8516935b))) (q (q (w 0x1452013c1b1004d 0x54c13e451582aa 0x65e0a7819684fb 0x188a213c35b084d) (w 0x14ac31246238a56 0x14660aa85188c4b 0x9ea1c7c357071d 0xd6c215427b82a6)) (q (w 0x7ae0a881ea8857 0x7b20f7c15103dd 0xd641e041ed82a2 0x10961ad84248783) (w 0x672214c35b0851 0xd5c1c8419d829e 0x188629586208723 0x227a13cc15304f1)))))))) (q (q (q (q (q (q (q (w 0x14ac313489f8a56 0x7c60a881f08c4f 0xf0a2e2c5290b89 0x149c2ba43c386b2) (w 0x15de29385768aeb 0x171a2bcc5270af1 0x54c45345c78a52 0x254627c8950914f)) (q (w 0x24ea0ccc14f0331 0x544338493b86b6 0x243e0aa890e8ce3 0x25ea4c5c3571315) (w 0x5240e9497b8892 0x15a628f856883a7 0xe12307c5230c1d 0xd441db4385869e))) (q (q (w 0x7560a481d4876f 0x15b22b5c51f0ad5 0x148c308456d8a3e 0x1836291860c8c23) (w 0x5fa132c14b04c9 0x14842dd417f828e 0x16de29085b68b77 0x104a20ac3530829)) (q (w 0x5240e8441386a6 0x60e0a3818283a3 0x143a0c0c1470301 0x534286450f829a) (w 0x14460a685108a1b 0x4e24b8c07912e1 0x52c13149db89f6 0x1a963c486a484c7)))) (q (q (q (w 0x712482c1551209 0xd444cf41c58292 0x10161a98404933f 0x2702347c15d0d1d) (w 0x19dc00149c188fe 0x19e633c80028cef 0x562001c6730005 0x1a1c0ac46738d0a)) (q (w 0x1a1e34481588d0b 0x562344c68b02b1 0x1ab41b041598d1a 0xd8635883608d17) (w 0x1ada346c6ef0da1 0x1bbc33f46ad8dde 0x1a0e37786828cff 0x1a5a348c6ef0d21))) (q (q (w 0x1bc434c46978dde 0x1a1637886848d33 0xa345c6f10d15 0x1bb434340038dda) (w 0x1abe37686ae8d0f 0xd82344c6e50d11 0x1b3c33e43618dca 0x1ac636786ba8cfb)) (q (w 0x27fa33bc6cf0ced 0x1aa434046b78d9e 0x1a5635486948d03 0x19e2353c6a90d4d) (w 0x53c00b46798d52 0x57e0af8016829f 0x5a0aac155002d 0x54400b4145828a))))) (q (q (q (q (w 0x54e0a9801682a3 0x5a0aec15d002d 0x1dec00b46a98eea 0x1b3e3c380168d77) (w 0x5a368c783002d 0x1e2c00b46e58e76 0x1bbe3bf80168ddb 0x5b200bc6f9002d)) (q (w 0x3c0b640098012 0x4e009816c801f 0x143a0b6c76902d9 0xd54286450f86aa) (w 0x14461aa85108a1b 0x1432287c51d0a1d 0x1474288450d8a3a 0x14561ae85148a23))) (q (q (w 0x243a28cc5250a31 0x14ac4bd46f18a4a 0x5561ae81548df3 0x1aa20a2c7670289) (w 0x1fa40b646a98fce 0x1cee2e5897082db 0x1b3a35dc7ed0d75 0x1fd436846cf8ff2)) (q (w 0x1b963a286e48da3 0x1bba376c7fd0dd9 0x1c0400b46ef8fe2 0x1d1602c8904802f) (w 0x229a359c3b10d65 0xd143194767855e 0x17e23b4c5d90caa 0x240a947758152)))) (q (q (q (w 0x1dd4213477b801e 0xec425747758bee 0x1e0e18d83488eff 0x22d23c3c3b10951) (w 0x159445a478b8736 0x28c4bb47e78ac6 0x8140f647e9800e 0x243e1898905861a)) (q (w 0xaf24b8c00d014e 0x10fc4c8497b82de 0x17e422085fc9323 0x199410785c493d7) (w 0x280e07e830c93ff 0x1aaa510c32f0cf5 0x552515c38106f2 0x109a516c0d901a6))) (q (q (w 0x65415e4a2f8146 0x28ce02a81ec9463 0x3c009800911f1 0x28de20185fa946b) (w 0x45a51cc3fb0bb5 0x71c45a4a3b800e 0x9d406982b8947b 0x2906118834a947f)) (q (w 0x241613989051301 0x11d2521c42108e9 0xe0c1f44a45871a 0x10444cf406580ca) (w 0x292605d8458948f 0x267a525c02d029d 0x293e1c08a4d86f2 0x1b62528c5ff0bcd)))))) (q (q (q (q (q (w 0x1b5c2b44a538d6e 0x44426245698d0a 0x27dc04f88f88daf 0x130c02d8a5588de) (w 0x296620b8a578982 0x16d62da85b31169 0x198252dc5a90bad 0x297630e89ff93fe)) (q (w 0x191252fc40308dd 0x195c1608a618bfe 0x2a43f44a63934e 0x299601784748fd3) (w 0x299e20184fd08d9 0x29a62c181f90b75 0x199a51ac79f1469 0x14024d0c4c91342))) (q (q (w 0x29ae22b84a907be 0x2184536c0210709 0x19b2537c3f707ce 0x102c5354a7189fa) (w 0x8433c86bc94d7 0xf9c5378411008a 0xfdc25484ad10c2 0x13f4065846e8d7b)) (q (w 0x13ac276837494e7 0x279e0c689e694eb 0x12ba4c2c4431309 0x1ae453649ab9356) (w 0x13fc34583e707ca 0x16a43294a77890e 0x50442f889494f3 0x1344245873d0e36)))) (q (q (q (w 0x11b253dc5050a0e 0x56253ec3770806 0xfdc53d4a7f8342 0x28c2154a7b8f52) (w 0x16da540c47308da 0x4ec39e45b78dbe 0x29ee53d87a49507 0xd32542c0cb08e5)) (q (w 0x29b41f24a878462 0xe344454a6d87ce 0x21c62e488709117 0xe0422d801d07d5) (w 0x2a2e289859c9513 0xa243074a8d8b92 0x10642fb4a8f8c6e 0x2a3c3184a918c32))) (q (q (w 0x2a4e0688472951f 0xf9254ac61b0bf1 0x19e254bc3cd0792 0xfa41f28049003a) (w 0x116c04784149533 0x2a643644a9b88ae 0x115c22d808f082a 0x2a761eb83c2882b)) (q (w 0x2a7e1f983790829 0x1b1c216839306c1 0x1e7422b8a9b0806 0x10b2363c7a70f2a) (w 0x1e7c3cb83750836 0x2a8e07f84c29543 0x138a552c33d1469 0x1312271c6af0d9a))))) (q (q (q (q (w 0xfdc28346cd89f6 0x179c04a8412954f 0x124452a4aa98bd2 0x130426183bf0772) (w 0x295627c879f0f2e 0x23e2555c4f90cd9 0x1304262841f020a 0x7fc1a5410589f2)) (q (w 0xf9402483b6955b 0x37c5224aaf87d2 0x23e41c3898e948b 0x1e5c1dc83bf06ea) (w 0x412558c4f90f3e 0x1e8453b83ab1116 0x13e422787950f3a 0x11dc245871b0906))) (q (q (w 0x107c47c488b8992 0x1e7c3cb8a55131e 0x2ace1df83b909f2 0x11cc55980cf0209) (w 0x142c3d18aaf06ee 0x1b0427f84f91116 0x120c3ca879d0d5e 0x11dc245871b090e)) (q (w 0x1cf426d879b0992 0x1db43628aa909be 0x1e543ce84db0c02 0x33e2418487089e) (w 0xedc55780010709 0x1abc53b86b90d82 0x13fc24184870d16 0xddc4c781048003)))) (q (q (q (w 0xf1426e8a970e7a 0x295420f8ab10002 0x1e743cf87970af6 0x122c38d844f0f2a) (w 0x13e423b87a114b2 0x22da000c4c90f36 0x13140658473071a 0x1e543ce8a770756)) (q (w 0x11dc27c844f0992 0x1e84245871b0906 0x56412c81d0820b 0x11c0fa85eb0d32) (w 0x18ac2b386b90d62 0xf9c53685870806 0xf244d185d70bb6 0x1e8c08283c507a6))) (q (q (w 0x1e743cb87a50002 0x121c27c844f0eb6 0x27743d489d309fe 0x653d879b0992) (w 0x175c2ee83d31449 0x1e941c2c55d020b 0x1ea43ca879d0af6 0xf4c1e48582876f)) (q (w 0x17742d68a7e8acf 0x18ac29b87a50bae 0x1db43628aa90c0a 0x1e8c28585670d6e) (w 0x1e740678001076e 0x2774227875b0f2a 0x13fc241848714f6 0x295a000c7a913a6))))))) (q (q (q (q (q (q (w 0x1e9a067c4f9083a 0x274c23b80cf0002 0x29ec3cd84c913ba 0xede33d86da8003) (w 0x11b234cc3b91541 0x180453c46b1870e 0xfdc00085048d73 0xefc26240018f4a)) (q (w 0x8241b485c69117 0x144c54585a503c2 0xe942a841e18b92 0xce40f649d38ab2) (w 0x17cc18649dd8626 0xf545134a258cca 0x11ca513c5131516 0xa3c13d4a55871a))) (q (q (w 0xc4c52cc30f14af 0x29ee081830e94ef 0x29c2144a7f83d2 0xb4c44e4a8b898a) (w 0xc741a54aa18482 0x25c605489709563 0x562559c8710f41 0x9041a34ab5847a)) (q (w 0x182c30485b505a6 0x171a55bc6590cae 0x2ae62d2859d03be 0x17aa55dc1df061d) (w 0x2afe1298abd8806 0xada560c3c30989 0x24a41a44ac384e6 0x19ec3754ac58c6a)))) (q (q (q (w 0x1cf42018aa2958f 0xdfc28184df08ae 0x6a42b54aa389f6 0x137c541871a9593) (w 0xfdc283850508fe 0xd22541c7ab0f4a 0x13ec50a4acb8582 0x2b3e1f68504959b)) (q (w 0x1a6e343869b03a5 0x26dc47c838908c9 0x107c1dc8465877e 0x1cf407f84c3098a) (w 0x141428384df08ee 0x13ec3cf87a507ee 0x26fc3d248f98f56 0x23e4568c4c9136f))) (q (q (w 0x1db247cca830f32 0xf2435fcaaf0d7e 0xfdc483847b06fe 0xe242394a83886a) (w 0x263420f846495a7 0x13ec3cf84c3098a 0xc13085ea88cb 0x25bc02486c10bfe)) (q (w 0xe2443083e9155e 0x1e4c239840306ee 0x44406d89f709ba 0x22dc07f80190e7a) (w 0x11dc541879908ca 0x1e941fb85050a0e 0x1e743cf8acd0f42 0x13ec3d3875b0f2a))))) (q (q (q (q (w 0x2b44000857b0f36 0x15aa001c79b11f2 0x135c26d846594a6 0x141428381a9073e) (w 0xfdc2d485d70bb6 0x1e543ce852d0f4a 0x1eac3d180010c52 0x193e32785828f3f)) (q (w 0x1b142628aa90756 0x1cf43b68aa301fe 0x1e7426f84d709fe 0x142c3cd84fb0f2a) (w 0x298a47cc3ef07e6 0x4f439e87ab11e2 0x23e4478c50308ee 0x43d583f90df6))) (q (q (w 0xeac32785e691f3 0x3fc26184c50806 0x193e27d84df0e7a 0x142c32788f90a09) (w 0x1e8c3cd879f0f42 0x137c282464f8f56 0x137c09e873c8f3f 0x447883f90df6)) (q (w 0x1bee1fc86fb0f56 0x193e001864f0f4d 0x93a478c035032d 0x130c26284030756) (w 0x1544478854e849f 0x217c2d585da91e3 0x1e7408c813d09c6 0x39432241198f2a)))) (q (q (q (w 0x113c23f893b0e36 0x13743b686ad14de 0x4e405181190e7a 0x21841f3839700c6) (w 0x1e7426184c50756 0x10d423b852d0f2a 0x4663cd84fb0f4a 0xafc15e828d04f9)) (q (w 0x298e06c819511f3 0x176c0d4839f1169 0xc7c33385a70bae 0x97417d83150646) (w 0x1cf426e8a630f22 0x22dc08580ff0f26 0x1e9408c80ed0222 0x1e742828507086a))) (q (q (w 0x19343d3875b0f2a 0x1e6208cc0010f36 0xd429d847306fe 0x1e4406c82bf02de) (w 0x17a218fc25304ba 0x1e4c18f82fb1252 0x3b408888b708ee 0x1e84285824f0a0e)) (q (w 0x13ec3d389d10232 0xc327879b0f46 0x46637d85048007 0x93e1c3849308e5) (w 0xc7e16084770c89 0xd32191c3490a06 0x2b44001464f8582 0x11cc03189a48007)))))) (q (q (q (q (q (w 0x123c1ba46fb8272 0x37c52a48b78926 0x135c23c85009253 0x153c1d189c6934b) (w 0x126c24c837493a3 0x29be54584c08933 0x28d2545c2931469 0x1904324861f05ca)) (q (w 0x11ec38d81050ab6 0x1414283843508fe 0x2a8e32687950f3a 0x1192566c31d0691) (w 0xac40cb44658352 0x11cc2aa8031035e 0x187c16d86428563 0x2b5621886b495a3))) (q (q (w 0xac61c382b10c91 0x2b5e2df83390ccd 0x187c56cc3350cc9 0xc3c052827a95b7) (w 0x172428b4add8616 0x2b861d58a6e95bf 0x742571c5d30cb1 0x179a0e8c6730d2e)) (q (w 0x133c4db4ae58a16 0x2ba63d5800315cf 0x129c236837710c1 0x9c415f44a78806) (w 0x1172576c0d715d7 0x1e941c083f71532 0x14342f68091133e 0x1ad4205875b0a5a)))) (q (q (q (w 0x1e741d686b70da6 0xb6c3224aef8f2a 0x2bce201847095e3 0x2bd619982670619) (w 0x199a57bc29b0c49 0x2a8c57cc5bf067e 0x15ec26484d10e7a 0x2bba551c7a507ee)) (q (w 0x12ac254847b08f2 0x42058aa314d6 0x2ba42bd87a70006 0x19944ca8aa494d7) (w 0x2a9627e8a149547 0x28d2535ca6b0f32 0x156c3248ad105be 0x2bbe2d385bf0bae))) (q (q (w 0x17a257dc57113f9 0xd240ac82811242 0x156c32482c1047a 0x176c2eb87910d6e) (w 0x1e742d38aef1376 0x1e940cf875b0f2a 0x1a5c0e982fc8f23 0x218436e83b3094a)) (q (w 0x4142eb837b10ba 0xb0411e86490ab6 0x1e543ce83490696 0xc541fb84cb099a) (w 0x1e444d086670f26 0x187c51a87a507ee 0x1cf457c8aa30bfe 0x132426684cb09a2))))) (q (q (q (q (w 0x2ba4000864d0af6 0x29ac3d087a70006 0xc541a44105936e 0x12961fb8a5a83a7) (w 0x1b762ad87a30f4a 0x17fc32985a90f49 0x133c3d180010c82 0x4143d586dd0006)) (q (w 0xcf419f8a348dbb 0x1324268873d0cce 0x102c1cb86bc8e7b 0x169c39e87871366) (w 0x1e941fb88610bae 0x1d6c3ca852d0ae2 0x156c36e83b10002 0x1e9c00181050f46))) (q (q (w 0x73c20886788d7b 0x268435a87931356 0x1e543ce84cd0996 0x160c2d385890eb6) (w 0x104453387868823 0xdfc1c1837b0f32 0x1e84285853506ee 0x1e8c1d887a70d7a)) (q (w 0x156c36e8003020a 0x12a427e84a68823 0xe6423244a7895a 0xfdc43085db0bae) (w 0x1e543ce85a70f4a 0x155235ec52d0c52 0x21841bb873d035e 0x133432486bd0f4a)))) (q (q (q (w 0xbcc1a446bd8996 0x19242ff82c10bd2 0x169c4d087930c82 0x1e8428585830b12) (w 0x1e5c28c87a70d7a 0xc08287a30762 0x104620880010dba 0x102c3cc84a70f49)) (q (w 0x1e8c1d887a70f0e 0xe2088003020a 0x27a2082c409148d 0x150415e440988ee) (w 0x129e23b85068823 0x275400146bd87ee 0x1b7605e899e8007 0x140a39ec40b1401))) (q (q (w 0x185c578479188ee 0x9cc0ef830a8f27 0x15bc34c81e08f2f 0x1a66272898683c3) (w 0x1302490c20f0cc9 0x261a4d0c3db07ae 0x33451849ab89ce 0x13e44d088b69463)) (q (w 0x11fc2834a35883a 0x299e139830c948f 0xdfc4d984d70829 0x9bc2fd441587ee) (w 0x2a7c2324a6b8c2e 0x26cc4d285db09b6 0xfdc2d484a5082a 0x22dc51a89aa88cb))))))))) (q (q (q (q (q (q (q (q (w 0x26ae57387aa934b 0xd2251ac4cf137d 0xdfc5594a9f8656 0x2a0c20a4aa386ee) (w 0x12943d181e10f42 0x177c3ad87950f3a 0x132406787990f56 0x26ac3cd80010232)) (q (w 0x1e942ad89d50006 0x1b0423d86ae83c3 0x15ec5518aaf0d8e 0x10562ef87950f3a) (w 0x19540fd832b0cf5 0x1ad40d486410bfe 0x16a4232839f0bb6 0xfdc20a87a3094a))) (q (q (w 0x18a43ad87950f3a 0x1eac26d84d70bbe 0x46426480cf0f32 0xc4d5879b0002) (w 0x33e3d281e113aa 0x261c331833b09e1 0x83c54541198c26 0x26dc26489870cca)) (q (w 0x33c30989950c8a 0x6000800313aa 0x7aa001c1b70aed 0x1a1434f40cf8412) (w 0x18744b741e1848a 0xa0c308424586d6 0x198a141c5e70bda 0x143414144158b7e)))) (q (q (q (w 0x1a1623f8a4888cb 0x141234fca5d06e9 0xb0432346c18802 0x17fc32546c78bfe) (w 0x1d6e30086568c97 0x19ea3cac36b09e1 0x14da3cdc23d0482 0x18322b2c56502ea)) (q (w 0x255a3cec6b70dd2 0x2b1c30647a187aa 0xa2c21b879c8f47 0x196432983fd0f4b) (w 0x108406b846e8f57 0x19643d286529357 0x26de210846e8f4b 0x9e24eac0910cdd))) (q (q (w 0x9dc1894a49851e 0x2a0e35b86e894bb 0x10aa4eac04513a9 0x17fc2f54a8b887a) (w 0x15c417286489547 0x2b9e167867a9567 0xd32574c36f0b89 0x2bbe28386370baa)) (q (w 0x2a12578c40b08b1 0x102c22b44918922 0x2bfe44b830c95fb 0x1912132c6a104c9) (w 0x83433146a18c3e 0x2c0e22286249603 0x190a582c3ab120d 0x34c13e4b078536))))) (q (q (q (q (w 0x1772584c2b7057a 0x7042c24b0b87ee 0x182c30485b4961b 0x2c3e07884aa8c13) (w 0x53a588c51310ed 0x4e2589c0310146 0x1a5c0ea4b1581b6 0x4f437e46978ce6)) (q (w 0x2c660f1830e962f 0x7f41e88439050d 0x47608f811d034e 0x1f20fec2d50f81) (w 0x79418942878422 0x10e628985a487a3 0x12b258dc3270cb1 0xfe42824b1d8762))) (q (q (w 0x2c860f48312963f 0x2a7a591c2d50691 0x8d43394a9f859e 0xb341a44b258466) (w 0x562594c317164f 0x131a595c233046a 0xa3c1894b2d8222 0x1d82598c30f165f)) (q (w 0x2cce3db8013001e 0xc3a59ac2d30cf5 0x13442554b37820e 0x2cce0048b329673) (w 0x2cee222843d0bed 0x8b259ec33b061d 0x7941874b3f80ea 0x2d0e2898b3a9683)))) (q (q (q (w 0x2d1608580c30271 0x19925a3c43d084d 0x19c41174b49851e 0x29c2604671845a) (w 0x10f45174b4b898a 0x2d361d88588945f 0x2d3e08681090ec1 0x16942cf83d70781)) (q (w 0x2a0e5418a8e96a3 0xc32547c7b71665 0x6cc0ce4b3384ee 0x9bc30b85f896a7) (w 0x2d5e0c4822896ab 0x2d6618780a50615 0x11ca5adc4e50985 0x130a589c46d1626))) (q (q (w 0x2d764ad83750886 0x82c5afc28f0685 0x2d8e159831296c3 0x54a5b2ca8b08e5) (w 0xa4413c4b678142 0x19525b4c5fd0bee 0xe8c1c845b18b62 0x2db623a846f16d7)) (q (w 0x10742fe4b6f883e 0x17dc14885fc96e3 0x7dc4884b73883a 0x2dcc13c85fc96eb) (w 0x3a424f4b73883a 0x2de60f18a7696ef 0xaf25bdc2431561 0x53c1174b7d8322)))))) (q (q (q (q (q (w 0x6cc0cb4b7f82a2 0xd2a5c0c54f0ab2 0x33c2ce4b838636 0xe9c2ab40cf8b4a) (w 0x1c9406a8718970b 0x2e261c38374970f 0x58c0d7827d0571 0x24425c5c8f90336)) (q (w 0x13c20bdc17b02e6 0x2e36332866307b6 0x17aa5c7c5f90606 0x23fc41b4b9184ba) (w 0x2e5612e82a49727 0x26b25cbc2910cc5 0xe942394b998472 0xb043224b9b874e))) (q (q (w 0x265414982e6973b 0x197457b4b9f8c8a 0x11bc0178b6a95ef 0xf6c2d14b6b88ea) (w 0x171a5d0c3b9098a 0xb447c4ba3841e 0xbc2ac4ba59716 0x18043194ba7805a)) (q (w 0x11bc1c38b5c9753 0x15d25aec8dd08ea 0x28c09c45759736 0x13a42624bab8216) (w 0x34c4584bad81fe 0x27741864baf81b2 0x10a421f84c493bb 0x340704bb19452)))) (q (q (q (w 0x8342e24bb3800a 0xadc06c8b66976b 0x10fc2144bb7857a 0x2eee0b782149773) (w 0xc8612a832105f1 0x25825dec5c30ccd 0x142c2f4496182de 0x2f0630989b8977f)) (q (w 0xa3c2d1830104f1 0x16f4330866307aa 0x12dc18085a29787 0x249a25bc6610cc6) (w 0x19ac26249278cbe 0x12ec3364bc58b4a 0xc0c5e2458d8b1a 0x1992493c9270cca))) (q (q (w 0x163c180866d0962 0x229c25b858d124e 0x22dc1d387750c86 0x2a45e1835b06ea) (w 0x2cec30985f90bee 0x9e425b81188b1f 0x2cec2c7816b0a52 0x17e42fb80a91786)) (q (w 0xce433144b78c26 0x149c3bd858f8b7e 0x265432088a7051a 0xd6c05484b70c8a) (w 0x12de30985f90bee 0xf5e2cf83d70b49 0xee4336845f0ee9 0x166659d85f70b32))))) (q (q (q (q (w 0x249e22f84fb0ee9 0x2f0e2fb8b3b0cda 0x28ba5e2c37f07d1 0x4e44cb80db098a) (w 0x85410d894700c6 0x2f1e3de883f02f2 0xe9c06d80c70939 0x2f1c42f82169793)) (q (w 0x6f4293835b06ea 0x18c1d38577036e 0x2cec5e4813900e6 0x2f0c33580010bee) (w 0x79418389ef0b32 0xd6c59d83750382 0x15dc0b182790a4e 0x17e42fb80a9074e))) (q (q (w 0x214c4f4881c8b33 0x2f0e0bc821893df 0x2f1e2d389cb13dd 0xc544f7885f0695) (w 0xef40a9803700e6 0x118c2308bc70b46 0x12dc5d0830f0eea 0x6f450b855b08ee)) (q (w 0x2a42bb816304f2 0xf5c2e5866b0bf2 0xd6c59d83a706ea 0x56a1dec5270bee) (w 0x11840958037021a 0x2cec1ad877508c6 0x17dc054816304f2 0x58c13c81110bf2)))) (q (q (q (w 0x285c2fc85f70152 0x16642bb83bd037a 0x168a1dec527074e 0xb943bd85c103be) (w 0xda41b883b9093a 0x3a424e4461851a 0x217e23b8a008b33 0x217c3d8893f0f31)) (q (w 0x1cb24f7c2c110bf 0x2e8640487b90d0a 0x12ec33685cb13de 0x225dc40304a6) (w 0x217c5d0493f927e 0x126c25d8ab90b96 0x12dc20e84610b32 0x2cec201835b04a6))) (q (q (w 0xef432188a70582 0x11862fc85f70152 0x20fa24dcaa70f79 0x126c49f84bb954e) (w 0x1dd422f866d0b96 0xef432182c108c2 0x11dc2fc85f704a6 0x249c50a43bd9676)) (q (w 0xef61de8b3b0bee 0x117e187805b0781 0x106c2cf820f0b4a 0x1dec0ef83d706ea) (w 0x19144538995051a 0x149c1ad85f90152 0x11862fb83bd0c82 0x16362fb858d0ee9))))))) (q (q (q (q (q (q (w 0xdac2c6841d08bd 0x16942cf820f08c2 0x1dec45381df07ae 0x149c4ca8645051a) (w 0xd6c05483bd0c82 0xb9a22fc5f90bee 0x25bc5cd84618196 0x2654322828d0b92)) (q (w 0xef432085270bf2 0xf9a2c6c45f0cd6 0xdfc1f5459987ee 0x249e2cc883f10bf) (w 0x18c49385991019 0x54c17380c7006e 0xd6c14683ab077e 0xc3a01bc1990152))) (q (q (w 0x168c10781998222 0xea42c68775006e 0x17244b7836b074a 0x1dec0ef845f0b96) (w 0x1904453828d0a4e 0xd6c1de8645132a 0xde2fc85f70152 0xf5c2cf8ba3061d)) (q (w 0x117e18e82f8877b 0x6722c6c1110625 0x249e11582270b9a 0x240a8814f0451) (w 0x292a49fc16d001e 0x14e115822900a6 0xc3a4f7c40b0955 0x2d640294a4b821a)))) (q (q (q (w 0x24fe009893e9743 0x75c5d0cba1061d 0x63c06682be9747 0x17e44f5889e978f) (w 0x30c0848138913f 0x2f2e09f82509793 0x2f3603c807b02bd 0xc325e7c0e914e5)) (q (w 0xe3a5e8c313040a 0x293c1f44bd393a6 0x144c2ac4a4f87ce 0x2f5e149830a97ab) (w 0x8a25ecc0a70bf5 0x15625edc1b5035e 0xce456e4bdd86ee 0x2f8621f842697bf))) (q (q (w 0xf0e263895b0785 0x17124a0c9410c45 0x2f8e332866307b6 0x8242e24be59152) (w 0xdbc22486670b8b 0x1ec1134be597ca 0x2486490866097cf 0x2fa611781db0ce1)) (q (w 0x76c5f5c5bf0b3d 0x19ac5f44bed8b96 0x24cc1874bef8272 0x172c3364bf183ae) (w 0x2f5e1468bd697e7 0x2fd60da81af044d 0x1d62310c9410c41 0xafa4a0c4cf09a2))))) (q (q (q (q (w 0x107408b4bf7829e 0x2f1c13e813b179e 0x17e25e7c2d9000e 0x2fee3368bf98de2) (w 0x2ff63ab848b0e29 0x2ffe410848b0e4d 0x17da600c5cd0cd9 0x2db2601c46f0c7a)) (q (w 0x13443a04c058b9a 0x1ec0d7819c980f 0xf92604c22b0452 0xec41f34c0b8762) (w 0x303e2108b6c981b 0x1ec03b8079002d 0x255401a8b64802f 0x304e03d81389823))) (q (q (w 0x305e27e8c1581b6 0x305c0a8841f0785 0x78c27e81111286 0x3744694c1983ca) (w 0x30760c782be9837 0x2d4260fc3f90a0d 0x2a41894c218b96 0x1bc03988d29847)) (q (w 0x155a612c0dd09fa 0x137c4114c278b92 0x2122614c9410e92 0x18043874c2b8c02) (w 0x184c3314c2d8e26 0x30c628587b8985f 0xece1d983ad0809 0xc2a619c21d17ad)))) (q (q (q (w 0x7946104c35866a 0x21e62e588789843 0x21e261bc1e50b49 0x17fc51b4c398062) (w 0x30ee0f28bda946f 0x2f825eccbd91665 0x61c59f4c3d8972 0x61c03a8226987f)) (q (w 0xc41164c418492 0x2d9c3358c438056 0x13c2622c2bd056e 0xe9c50b4c4789ca) (w 0x2862624c6430c8a 0x3124312844506d6 0xa141e6878a9433 0x194c2eb81fb034e))) (q (q (w 0x10aa3c5c5d90caa 0x8341144c4b8c26 0x7ba626c66b0412 0x2f6c627c22d00aa) (w 0x31460da81af02c2 0x8e4629c55d0bb1 0x315e2f8851698ab 0xe259bc33b166d)) (q (w 0x141c1f483a10036 0x198a00dc3f9010a 0x130a01cc61f066a 0x1c1c84085820e) (w 0x19921d0c42b1502 0x22dc5a34c59867a 0x6ec1d3857898b7 0x72c2c24c5d8c7e)))))) (q (q (q (q (q (w 0xe9c1d1887098bf 0x318e2b8855098c3 0xdd25aec4f916b9 0xcfc3344c658ade) (w 0x142c29d4c6794ea 0x31ae0a78bb698d3 0x31b623e847f0e69 0x14e2637c48b0e49)) (q (w 0x31bc4084c7186fe 0xec44264c6d98da 0x31d646988b098e7 0x239a63bc3a9010d) (w 0xe944f648e78b9a 0x11fc3974c7988da 0x31f623f873298f7 0x11ca63fc0550451))) (q (q (w 0x79c4514c818722 0x31fe63f822c9147 0x320e0db81b30459 0x434642c10918e9) (w 0x1922643c0dd1132 0x2402644c46d074a 0x9b4186490181a6 0x2c62646c1091917)) (q (w 0x19246364c8f821a 0x78c5b34c9188ee 0x176a649c30d061e 0x1ef264ac4c9127a) (w 0xdbc24e4c9787ee 0xd7428c4c9986d2 0x1bc61ae86f08a33 0x2bda517c463145d)))) (q (q (q (w 0x149c50b4af78892 0x216e27c885a942f 0x2eba46fc5cb11bd 0x13f444c4baf81ba) (w 0x2eb627d8bac9133 0x1e82637c47d18dd 0x13ec5a247a186b2 0x1dee009877a968b)) (q (w 0x2d5a5d5c4fb1755 0x37c60e4b578b9a 0x1d162928744983b 0x316a602c66b1809) (w 0x172c4514c5b86b6 0x32262498c889147 0x268a4c7c00b131d 0x23ec50d48b99172))) (q (q (w 0x9161b982449347 0x1e7250dc00714c5 0x13f4248479d8a46 0x298e47f8c488923) (w 0x16d2624c16918cd 0x148430445b58a42 0x5ee0a3817a8c13 0x1bea3f3c51f0fcd)) (q (w 0x1741e046fb89fa 0x1dea633c59d0b3e 0x9dc5ec477b82da 0x2de60068b7897b3) (w 0x289a643c4fd190d 0x17245884a278b92 0x2f3e0028bce9623 0xdfc1fc806707d1))))) (q (q (q (q (w 0x27ac31385f89937 0x29960158a648c4f 0x130a64ec18f11f1 0x277c1c74c9f8992) (w 0x22d24efc8710a26 0x142c29b4ca18402 0x28ee0028a3a9947 0x2d4e01a854716a5)) (q (w 0x1c4a012c02502fd 0xfe437a4ca587f2 0x31fc10481ee994f 0x34c1344ca98452) (w 0x32b614782b89957 0x319e1b8852918cd 0x1e7c4094caf8a4a 0x6445314cb18e8e))) (q (q (w 0x32d605385fc9967 0x32de0698275057d 0xaf265cc3f90e19 0x274c2bc4cbb9966) (w 0x34c0a84cbd8aa2 0x330603d86d0997f 0x2162655ccab0025 0x1c12661c8450aba)) (q (w 0xfdc65c4cc589a2 0x331e4c887749973 0x167c2ce805d03d5 0xede1db856a9993) (w 0x332e5db818f029d 0x333606980d916fd 0x333e32182910571 0x9ac30b8cb3056d)))) (q (q (q (w 0x167c1eb85c699a3 0x21042ae88548b8f 0x20f42ae884a99a7 0x335e1a0866499ab) (w 0x1bb266cc01316fd 0x20dc004800f0026 0x2f4e5e9855899b7 0x22c45d784fd11b9)) (q (w 0x13f45b64cdd8016 0x33861d4804099bf 0xc3215ac1850569 0x34415c4ce3813e) (w 0x227e139889e99cb 0xc2a673c40b0bcd 0xfec4a94ce98412 0x89c156830a99d7))) (q (q (w 0x3c009815499db 0x1dea677c5250012 0x4c0a74cf184ce 0x33d6220862499e7) (w 0x33de4298601109d 0x2ae267cc55d0c65 0x2ae61ae835906ca 0x27da67dc41d0bed)) (q (w 0xefc5144cfd883a 0xc3c19b8cf099ff 0x1d41174d018626 0x168456f85a29a07) (w 0x3416139830a95bf 0x9cc56180310571 0x62c67882b89a0f 0x1e6c35a4d098062)))))))) (q (q (q (q (q (q (q (w 0x188631086629a17 0x11d446e83a312ad 0x1204578495788de 0x188457486229a1b) (w 0x110c3224ae997c6 0x99c3124d0f8c3a 0x172c491462584e6 0x8343104d1190f2)) (q (w 0x8342cf4d1395d2 0x6dc65e4d158b8e 0x346606b82b89a2f 0x327a68dc191056d) (w 0x28dc32b4c9f8806 0xdfc29d4a378956 0x190c58186489a3b 0x347e06e8b7c9607))) (q (q (w 0x33ba690c25d054d 0x33ba691cbd717b6 0xc32692c2db05be 0x11a44dc4d27866a) (w 0x16402e895088d3 0x34ae17386449a53 0x2e1e22780db170d 0x34b606980d90e31)) (q (w 0x1cac00780130e31 0x17ea697c72b0012 0x243774d3192e2 0x34ce4158013001e) (w 0x34d616e81850579 0x54269bc1d716b1 0x190a69cc0130012 0x1cf43e44d3b8c26)))) (q (q (q (w 0x15b269ec7d10f96 0x13443b84a5394a6 0x2435d4d3f8dca 0x3506413800f0026) (w 0x10744ad89570985 0xe9c42d495789f2 0x14fc63c4d43874a 0xdd43d0899110b6)) (q (w 0x256c4a189511a86 0x350e20e84f90986 0x86410a804716e9 0x351603d822e96eb) (w 0x2faa6a3c26f1529 0x70410a4beb83be 0x352e11c834a9a93 0x332a6a6c25b0555))) (q (q (w 0x102c5c84d4f81a6 0x14ac29386409723 0xdfc1d8883c9aa3 0x92a6a9c3e907ce) (w 0x3413c4d55836a 0x356615682289aaf 0xd741ad83671345 0x356e13985fa9347)) (q (w 0x31324b1c16712c5 0x135c35b4d5d8322 0x28861958a209abf 0x17742ec83fd1941) (w 0xff41c285049ac3 0x358e24184870d6a 0x359624184870d6d 0x183c6b3c79b0dd5))))) (q (q (q (q (w 0x18dc31984830516 0x16ac6b24d698692 0xfdc6b2c5d70a0e 0x2b8c2824d6b82b2) (w 0x91c12486a295c7 0x35be1fb89529adb 0x35c626d84d70d69 0x359e1448d670c19)) (q (w 0x357a6b9c4870cb5 0x177c5844d5f89b6 0x22ac0c88d169aeb 0x85c00f81829a2f) (w 0x8c0c04d77842a 0x35ee1fb88949af3 0x220418c83171669 0x32f259ac2390696))) (q (q (w 0x2f4a6bec5511906 0x26f26bfc5590066 0x274c1ba4d818b4e 0x35dc21d88729b07) (w 0x19cc24186910a06 0x72c59a83190d6a 0x220416982cf0696 0x361616985b49aef)) (q (w 0x14da6c3c423125d 0x962ae89f5004a 0x8aa2dcc3d30b71 0x362e4918d8983ce) (w 0x274c2ac8ba7071d 0x23f603888fc9b1b 0x318a6c7c4cf0a09 0x172c2898c638312)))) (q (q (q (w 0x16de34385b69b23 0x16126c9cd910d45 0x90c4954d958b52 0x17f44f584269b2f) (w 0x19642bf84ac9b33 0x36762008d8e9b37 0x2c7a6cfcb7b1019 0xb1c1a44da189be)) (q (w 0x1a8a6d2c7251b47 0x342a6d3c33d067e 0x16fc3514da987fa 0x36b62688b0e9b57) (w 0x19ca6d7c4330c21 0x11dc4444db18d22 0x20343248db38e06 0x1a8a6dac1b70492))) (q (q (w 0x17344044db78c3e 0x259a6dcc50b0cda 0x17fc55e4967841e 0x2fee3098bfa957b) (w 0x1c0c4d682431019 0x1ec409d8725027a 0x20341218b829b77 0x1c0c3e48dbb0e8e)) (q (w 0x259c4c34dbd827e 0x36f46d2496797f6 0x36ec3a3831b0f62 0x184c3324bfb8f92) (w 0x36ee09e87029b4b 0x14126decb830e8d 0x25fc2ee4dbf89a2 0x370611c8ab092ff)))))) (q (q (q (q (q (w 0x14dc29d83990ad9 0x370e28885368adb 0x130a280c4870a01 0x133c32b4dc589f6) (w 0x37260e582f89b8f 0x36be2f48daf0bd9 0x19ec34686eb0a1a 0x144c25b4dcb8ce6)) (q (w 0x144c62f880a9b9b 0x13ac27487750a12 0x184c6178da50b4e 0x264434f4dcf9012) (w 0x8526e8c36b06de 0x2a413c41c38386 0x374e1ce856a84f3 0x172428986191b05))) (q (q (w 0x309c28c85549b07 0x375e2898bd29bab 0x376616d82df0d45 0x123634586cb0919) (w 0x1a2e101820d0b41 0x1d1a365c31d1595 0x4f46584ddb827a 0x204c6cf870307ee)) (q (w 0xc8a658c80d0f92 0x310c5b34d9f941a 0x6445be82b718fe 0x298c1488a189887) (w 0xa5c14986629bbb 0x378663f8c449bbf 0x1e426f1c50b0bd9 0xc541a54de58992)))) (q (q (q (w 0x37a61608a869bcf 0xb643328c6d13b1 0x37ae5fd82970526 0x358a6b4cd690699) (w 0x90411e83170cf6 0x15741a683490c6e 0x1dac40287dd1012 0x15ec160864d0f92)) (q (w 0x31b45534d639022 0x37ac35182dd1bdb 0x358c0c8822903b6 0xe126b1cbfb1bd2) (w 0x141428384cb090e 0x204440287dd1012 0x37be06288b09bd7 0x198c2f882bf178e))) (q (q (w 0x7bc28c8963040a 0x31fc1148ca9197a 0x37c65fd8c510322 0x8f418b8db10049) (w 0xd341a4850b0482 0x2014404855d1ad2 0x20445fd829f0ed6 0x37a46f840258f92)) (q (w 0xb046b1880b004a 0x1e644068cb10c9a 0xff4169887a9ac7 0xc6418b834d18a6) (w 0x37aa43dc34b112a 0x15ec27d880307ee 0x310c1188d7a9bd7 0x1e643ef866d1bd6))))) (q (q (q (q (w 0x37ae326881117f6 0x198c24185ff10e5 0xc541ff85a71ac2 0x15741a5889518a6) (w 0x1f7411e8d6a9ac3 0xb4c2ae876b100a 0xb4c1678d61059e 0x20143ee8809004a)) (q (w 0x3586408864d0ed6 0x199433184ed1769 0x2e0c1a58747062a 0x345c28c85f10462) (w 0x1f243ef8c43056e 0x202c6b08bfb0322 0x20346588d631bd6 0x228c1e04bb58f32))) (q (q (w 0x261c10584b307aa 0x16fc0ed85a1185e 0x64454382289147 0x76c2cf88a30a2e) (w 0x19b41608dd90b7e 0x32542824d1797f6 0x35861a5831507ee 0xe9c0014d638462)) (q (w 0x29d2001c8c91a76 0x232469d8da5074e 0x298c0ed8db69ad7 0x36de116822b030a) (w 0x88430f8dab0b3d 0x248c622818514c6 0x31166db866d0fbe 0x184c6d5ca631bc1)))) (q (q (q (w 0x1f7c6b18c450a2e 0x311668b8bfb0cda 0x19b466888a31b25 0x343c53a8c469147) (w 0x15bc33186650b7a 0x2c24568861f051e 0x31140c88d1b1146 0x2fec3ef88071a2e)) (q (w 0x23844548d589147 0x1a4c3334c458c26 0x16142d385d3188f 0xc543758daf05e6) (w 0xd341a48b290f36 0x2014622880f0a16 0x1c94314864d0ed6 0x2fec6ec8a8705c2))) (q (q (w 0x202428a87c90582 0x14646c64c459016 0x8a46548205185e 0x31140c88a87045a) (w 0x31165fd82c11bb2 0x187c2bb83a70c89 0x270c29b4ca995a2 0x2c24381816f1112)) (q (w 0x142c6da8ca91ada 0x20245fd8003101e 0x184c6d5866c9387 0x140c1fe8ad49a2f) (w 0x96423b867b0a0e 0x7cc2f485e70c92 0x17fc2ad855f0ac2 0x61453185370d46))))))) (q (q (q (q (q (q (w 0x20143ee8b0902de 0x20244078bfb0ed6 0x58c6544ad58f92 0x345c407850b15aa) (w 0x2fec3ef88091386 0x23246b68db29387 0x14646bf4cd199a2 0x6445be8c4319a2)) (q (w 0x228c4058c451386 0x1f7c3cc880d176a 0x311a451ccb117f6 0x5bc15d49c39bce) (w 0x144c1358a948577 0x201c53a8dbc976b 0x21ec4044c458fbe 0x19343e4876b100a))) (q (q (w 0x8e4658857b1022 0x360a43dc8a3101a 0x29d433386650b7a 0xd2c18a831b0e8e) (w 0x201c351818d13a6 0x144c11c87c90fbe 0x35225dacbfb176a 0x16fc65e88e302de)) (q (w 0x8e42898bb502c2 0x10c42814bb5901a 0x143430184830bce 0xff41ff86d50d6a) (w 0x2ed44078895166a 0x203411c887b0a5a 0x1dac40287dd0af6 0x20444518cb10f92)))) (q (q (q (w 0x14360a087028863 0x18cc31b84370c1d 0xff41ff8d768c1f 0x21ee4068239112a) (w 0x16ee2c483cb0b75 0x2044218887b1015 0x1f243b588050fba 0x10c64518bfb053e)) (q (w 0x21ee4018dbf0e8d 0x203459ac2391bcd 0x3322623c8a3176b 0x1d1c6b585171b02) (w 0x201c6ec834b0636 0x33465fd87c90fbe 0xb040318c770c91 0x11dc1a682170e06))) (q (q (w 0x80c10383ed0802 0x167c28285030382 0x199c28b84c9188a 0x1f2466885bf185e) (w 0x81e40682390422 0x2bec1f6c3a30aad 0x3114351856f031a 0x2fec33186670c3e)) (q (w 0xfb424e4c778f92 0x1a8c30e8499031a 0x201c56886430c92 0x25121f6cdd90fbe) (w 0xfb42b7837514ea 0xc6c3a38c770b7a 0x1f243ef88070696 0x8e432743ed97f6))))) (q (q (q (q (w 0x25143c88648928b 0x199c2648c450ade 0x311c10383ed0b7e 0x10c440682390f92) (w 0x36ba103c8a31962 0x5ec33d82610dd6 0x223410a81a30092 0x203c285834d0b12)) (q (w 0x72c3b588050fba 0x369427487748093 0x1d1c02486131ba2 0xd2c18c831b062e) (w 0x1f7c40388090a2a 0x203411c86290c9a 0x27cc33440499016 0x187c2ad856f14ea))) (q (q (w 0x146450786a315a2 0x352c18d87471b9e 0x12429687df100e 0x1f245fd880d166a) (w 0x8e45dd855082f7 0x2eec58443ed901a 0x15bc624863b13e7 0x8e45fd87df07da)) (q (w 0x14b46e78167101a 0x156c2ec43ed8f92 0x169c10a816f0aa2 0x1d1c6e7851907da) (w 0x14b40bd8d4b0636 0x202c0e58b350092 0x10c44068239040e 0x12665887c91146)))) (q (q (q (w 0x35820bdc55d0bb9 0x172c3cc880d0472 0xb3c6b28ab4840f 0xfdc2ae834b05a6) (w 0x17344068809004a 0x1dac40287dd0f32 0x352c40643ed9022 0xd1444a43ed87da)) (q (w 0x1734406802507ee 0x961f688110f32 0xb54033850d0e49 0x10c63e4834d111a) (w 0x204421882371b75 0x943e4831b0e8e 0x81c405864d07da 0x2b5430f897e804b))) (q (q (w 0x1d1c6b5880f1b72 0xd2c1a6831b0582 0x1f243ef88071bce 0x169c34c43ed87ee) (w 0x1dd42ad83a71396 0x184c6e888c91a76 0xcf416f81851612 0x2fec3ef88071b4e)) (q (w 0x187c56a433d901a 0x203c32284319b72 0x11dc1a489670582 0x1f7c28285070992) (w 0xfdc2e6880b0cd6 0x1bc419e8315101a 0x32c40248207004a 0xb04218880e867b)))))) (q (q (q (q (q (w 0x13241a48da50cca 0x26ec35a44318a0a 0x159c333879b0b4e 0x10c42648435062e) (w 0x203c6dc85050a0e 0x1f243b588050fba 0x284c6d244319012 0xfdc1f6833d0862)) (q (w 0x202c33585cd101a 0x32c40248025040e 0xcf45da8798867b 0x199430f89f287db) (w 0x1d1c6b58a130472 0xd2c440831b0582 0x72c1f6880d0472 0x202c012833d0f32))) (q (q (w 0x1f243ef8807040e 0x960248cb117f6 0x1261478293056d 0xd22103c1851611) (w 0x82c1a1433d8592 0x13ec6148b1e87db 0x216426788208863 0x18ee11b89248a1b)) (q (w 0x340234cc1e314f5 0x4ec21848a38206 0x259e61485028863 0x1c4423e813b09f6) (w 0x3c5fb44318862 0x33c40b680130012 0xc4c102834292ff 0x26fc42849f3861a)))) (q (q (q (w 0x29ee104830e941f 0x2218c13f0861 0x5bc1098ab5845a 0xd32109c23100c6) (w 0x2b561628ad1847e 0x16821ebc51307ad 0x11dc07545c18b82 0x24761bf891c976b)) (q (w 0xda5fbc1e51a05 0x1d22622c5f30bea 0x25064a084df09f6 0x311e09f8ca50a09) (w 0x311e62384fb1851 0x31de1bc847b08b5 0x4fc65389410a09 0x25046cf4cb18662))) (q (q (w 0x30a428249419962 0x4ec4a08c469963 0x11f438844318862 0x223a4a0cb1f0a06) (w 0x140a623c757194e 0x15c42ab4cd188fa 0x189622486248aaf 0x190c22183a70939)) (q (w 0x91c1154d038c8a 0x7f438e4d1783ae 0x3c69c41fd922a 0xb8c3224d3982da) (w 0x184c3ba4d498c3e 0x35866a587529ab3 0x358e16e82d912fd 0xae2674c33919d1))))) (q (q (q (q (w 0x23ec4194d639ac6 0x2aee19c8aba9acb 0x11ec23c84dd1169 0x29ee19c8a7a9aef) (w 0x11dc6bfccb90a0d 0x360e2ed881c9b03 0x360c2ed8dbf0ea5 0x42d38cb91292)) (q (w 0x364e65c85049b07 0xce46cfc6670992 0xc5426483229b4f 0xc8e3098c2f130e) (w 0xc546d5c9470695 0x340f68b591b67 0x8dc4e14db584f6 0x2aca4e1c70507f2))) (q (q (w 0xf542ce85170f22 0x1dec264844909e2 0x19ac46386670cc6 0x27346b04db78072) (w 0x145c6778ab308ee 0x36dc18a83010b3e 0xc8c3358db51386 0x46c180391b4e)) (q (w 0x8dc03382168647 0x358620587869387 0x10c41918db30619 0x4fc09684fb0276) (w 0x25042688c468647 0x1ecc31d87049283 0x18ee00089411042 0x311e38882c90df9)))) (q (q (q (w 0xc8c09d813f0c75 0x18ee26489828647 0x2a72191c4fb0645 0x26f22c9c05d0b26) (w 0x53c15b49838472 0x19224dec009001e 0x36060d98a9d9b02 0x29ec6cf4d8385c2)) (q (w 0xb8447f8d8319e2 0xce46c0877a9b07 0x99c17088ff1b06 0x360e03382189b03) (w 0x4fc15c8d810579 0x10c4170812d025e 0x260c3684d818646 0x169c0008ae903d2))) (q (q (w 0x188453d8d090c42 0x9cc48188c7061e 0x367e15e82b904ce 0x367a6d3c9490695) (w 0x29ec3104d9f9b66 0x231c186877b04e6 0xdcc27888ba94f7 0xce453d4db386e2)) (q (w 0x367c16e82d912fe 0x4b4097813f1b66 0x360419184310276 0x1134058432389f6) (w 0x133c38240998132 0xcc442940b18e26 0x34e418944318ea6 0x13ec43d444d8ef6)))))))))) (q (q (q (q (w 0xc8c38183f90276 0x136435a432389fa 0x1e1c3f7487b89ba 0xc8a53dc3530fc2) (w 0x33c46b14323827e 0x1d046df87ca9ac7 0x1bfc1fc813b09f6 0x19c33e801a9b03)) (q (w 0x2b543a5873902b2 0xd2c18d83170632 0xc6c6d5401b846e 0x6e000801b0dea) (w 0x1bf439f82371705 0x4071813b0036 0x6e09f83231b02 0x19f609f83231b01))) (q (q (w 0x1bd26c0c25305f5 0x360e1a5831b1b06 0x1c1418d80f105f5 0x94c6c182370dea) (w 0x4bc15e82b902de 0x19f4170813b09f6 0x6e09f80010036 0x273233ec18d1611)) (q (w 0x147c3184d8388fa 0x25043e54d9f8a46 0x250609d84fb027e 0x1c4437a8d830e09) (w 0x223c5c187569b07 0x4ec27d8d8307f2 0xc8c012801b1282 0x13ec6c14941827e)))) (q (q (w 0x2b9c1a44d838276 0x4fc6c14ae790f6 0x940008941046e 0xaf200dc01b0646) (w 0xd340b783238582 0x13f400d49418432 0xd741ab854e8037 0x14141e384ac8a9f)) (q (w 0x5546cc4d83899a 0x10c26d5c2731a0e 0x349a6dac3491102 0x35c26dbc00f19e2) (w 0xce42264db99442 0xa443bd444d866a 0x36f64f487c29b77 0x2ef619f84ed1779)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,9335174031210347692209),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,96217066496016),(13,14966702233),(18,14362820694),(19,109962371203209),(27,9187577560622870315190),(28,1139547610761617589),(36,103916131229862),(41,71938244396500788295458962),(50,56630217678855),(66,8191345281055680061597),(76,1103480875222524053),(88,1135026962529230864),(103,71939757254709658328088714),(130,284756435538809090376894529542),(140,626472924476854018960980017339),(142,1115162498626862568999740453831568170053509146),(162,80273610948643),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(172,14905419600110310195234),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,107214464712872),(189,544997684231667760),(191,10846928735012546469894),(192,10847144907794660253702),(193,10847144912192706764806),(203,819750800968704134),(204,120409141239978),(205,1035923583082487942),(206,1035927981128999046),(210,891353100192596835057327996998),(225,265738769448411174),(226,2170465435547780508135207559380998),(230,91816133935174),(232,2028384577127457100133599765872650),(233,1548344),(234,10994736881380184383498),(240,2271877479334687806636249575604240),(245,837765199746654346),(246,1053937981860438154),(247,1053944578930204810),(248,1053944579064422538),(254,136351656902713),(259,73146875104243433854066857),(265,130845172359183),(290,1139547610359202005),(294,11879694480),(295,9187519002281500024982),(305,282280554095039643588122443794),(306,14352080331592878678034),(308,828762948898046099),(316,950361788171845811),(317,1089971177462849682),(318,1089973376486105234),(321,112434676557185976996888658),(323,648596970684858415),(344,5050894465311299362994449282572462),(346,6789226075725204103318),(349,828762948696719399),(373,136351858475160),(374,3758481425),(399,136905572950073),(400,562982392705753130),(401,100616455241785),(414,8120664119),(432,14794739153262386675778),(450,168800160858396484364908356664655144878146),(455,117661167575174),(456,126457260597382),(464,4908912643605202259445476209877192),(473,247615514129579596624601300998),(475,2434149150677748454006948261855266),(478,76171108344370893549813914),(480,119860459298954),(481,8634076146023963771018),(488,1058448728716075162),(491,8966189605742276354218),(502,1135011022027235484),(514,2028466291749516060052333485178886),(516,14563647579),(520,8597223194669492920470),(521,12470404365078758055954),(522,1139544861915447469),(530,1089990970954121427),(531,981902380739747986),(532,1089988771796639890),(533,1089990970819895442),(534,8966176081197418266670),(536,138548935000125),(540,8966189605742276329642),(550,9335079425928473149594),(559,68723436568618),(560,7932933217693809836183),(562,7545932871587363591546438876299346),(564,73450582312183786861117594),(582,2434136767347830231678982132613144),(584,8412683683694915371161),(586,8781690611216795689130),(588,9187505488733100589209),(589,12214534198),(594,68727060914280),(595,1777744),(603,9335174031210683580598),(605,15435874392),(625,2515266406971510306941989988876316),(626,9335079443522806939842),(633,138553297944732),(634,8966117539351138853014),(640,66526628151369),(646,1135043460169924701),(647,194621209362531),(648,194621209395299),(650,15705358563),(651,16242229475),(652,16242262243),(679,130857454854339),(683,9187550532425552830630),(690,544992186337779753),(691,58830449516621),(692,2271889873848535090615370251567138),(693,13282196222757367775272),(694,108807751488354105707266086),(698,9150634525731852050582),(699,128108541313192),(700,136355079848104),(710,120409074057386),(711,1139544861915439277),(713,15906463915),(716,7583907854),(717,8670992143371883397274),(728,563013732276863021),(730,2535581007851665260734022372622370),(731,2271899778577775211286597128749090),(732,2515288693821595332952751874785324),(733,901257829432726517331750387754),(736,8781708637711677890730),(738,130307833036971),(739,9298230999068712468650),(772,2535600817311215543840439949131810),(774,13724918087124272185396),(775,112434676561689027270869044),(776,13724936103172250435636),(784,9335169527061367193780),(785,1117027414004367540),(786,9298262516566905512115),(787,9298276039463032750258),(797,139104059367485),(805,1121523865061097589),(807,1515568),(813,720969),(823,14351864145614343323654),(824,71939720181062681064751242),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,73148535320217816925634729),(831,3186959),(832,3350807),(833,3186971),(834,47834259185689),(835,14647165183078376472610),(836,14794739135668052885538),(837,1071985917487882413),(838,3187043),(839,4827693863230753725883793372717190),(840,3186983),(841,1810512),(842,3350823),(843,2150183023526277184971203076702218),(844,846779546028187787),(845,2150183021712667094620374800023562),(847,626472924144776597936163848386),(848,1139547609419415733),(849,963869287847886934),(850,614054529363309102598229131288),(851,3350841),(852,80273610948709),(853,2028448957264014187361744988487686),(854,3187015),(855,14647165200672710262850),(856,8523395679932775022793),(857,481941791085092944),(858,15052993570294320398402),(859,14942313105852063088706),(860,4612231017211802509404),(861,1035908187906162790),(862,1777777),(863,2150183033198864495656684560629826),(864,7584055313),(866,3187027),(867,1121523865060548665),(869,12416163899),(870,120960977551514),(871,1089951383434608754),(872,80273610948720),(875,999920078253801659),(878,16617195862012337758510142966942851078),(880,68727060889677),(882,702641815480746012),(886,1116972981198831736),(887,1053922586415644778),(888,16040878255),(892,136355885326525),(893,972895727348006992),(908,684627416971264024),(925,129204361674891),(926,517970588104065111),(930,8929296118144344219787),(941,563016481593065532),(942,67101803149186385772101766),(944,819735405792378934),(946,837749804301860922),(947,837771247530205330),(948,4612231017761558331496),(950,14315123807345938333762),(952,981864992377716826),(954,9003105606939157643476),(955,64080595611984007657504902),(957,1026919683100868776),(959,58829979664410),(961,3959881757),(963,58830046847058),(965,170160459558587824708729868625326983553058),(967,1135006073687965820),(968,1777756),(969,1121529912375042229),(970,995415378108162204),(971,8966176069101918019757),(973,15089945614031377539106),(974,297140974714950986839901093940),(975,8389263389),(976,1026942225639629000),(977,2434178864865468816020628893401122),(978,20771621605574722358532351492748804162),(981,170161124192880507379636677883731208896578),(1011,2454431560583041301546289728946210),(1012,1035943925054292115),(1069,1094495120471548102),(1070,13429788191944845393964),(1071,56630687907854),(1072,7583907910),(1073,136347495514182),(1074,6980165699),(1075,6980165667),(1076,1116971880479072305),(1077,1117019161626460249),(1078,8486186887577791701081),(1079,136349643309145),(1080,1094503917638443206),(1081,544999334170386520),(1082,126453501706321),(1083,74962182506742967994745030),(1084,1058448728514674830),(1085,15052993575241854238749),(1086,463901001410535466),(1087,828762948495417479),(1088,7583760431),(1089,119857237327965),(1090,85769423659067),(1091,130857723322563),(1092,7584022545),(1093,8670969634721742667915),(1094,481917598943272974),(1095,8120885328),(1096,119861129715792),(1097,4464621021529240969264),(1098,66528037437488),(1099,8965991420966902775942),(1100,118209782169742),(1101,66524144877606),(1102,68723436617776),(1103,76171477315281164759933111),(1104,981853445559246938),(1105,68915671624569631903293579),(1106,8523395679932774670486),(1107,837771247731761298),(1108,139104596893867),(1109,8781695141208057634991),(1110,1121523864993988761),(1111,1139547611231568050),(1112,963850593868234838),(1113,1134987379708313724),(1114,2028448957264014187371642338213922),(1115,9187505488733838868674),(1116,8634076146574324023500),(1117,16980418780),(1118,1117010367546572857),(1119,1040432131183337622),(1120,136903694680169),(1121,1117010367546597430),(1122,9187573042176412975271),(1123,16980418748),(1124,1139547611231617208),(1125,133606032556210),(1126,16309330098),(1127,842270997189091467),(1128,999919526350078094),(1129,67103315912804819283296390),(1130,102814740168794),(1131,8781708627814328426662),(1132,999895334879674507),(1133,999901933358727307),(1134,122060220686486),(1135,1062978718233223343),(1136,1139547611231699122),(1137,1094504467595583658),(1138,1139547611231748312),(1139,1040432130981970062),(1140,138548934582331),(1141,8389001245),(1142,1035930179346415677),(1143,1089973374874959933),(1144,71939646596776408078729384),(1145,1135035759427665981),(1146,130857387450534),(1147,544997684231585830),(1148,8929061901822569136274),(1149,16309330130),(1150,8781492448984833335435),(1151,16711983288),(1152,102816686727315),(1153,842274297670213779),(1154,73450877460088965743984778),(1155,62129319895114),(1156,136351858475181),(1157,8486484158686758821927),(1158,102816753819802),(1159,8633918497494601515146),(1160,2028404384168011861222355525255174),(1161,1135028616293875868),(1162,136349642858551),(1163,9150422825756194070571),(1164,999920078253867195),(1165,122056126611479),(1166,463924643527843887),(1167,1071985919098314891),(1168,139104597278893),(1169,1071985919098216587),(1170,8120623152),(1171,55012618834602977764950150),(1172,8523395679932774801543),(1173,62129386684433),(1174,136352528539703),(1175,8191345281055680061587),(1176,139104060407989),(1177,1071960626908471438),(1178,1071952929991499918),(1179,76473708765686722736128212),(1180,517946946456313882),(1181,1103514963975757970),(1182,139102986403949),(1183,71939498793112749145948328),(1184,824241198402494478),(1185,122060489121946),(1186,12416065583),(1187,11678122033),(1188,9664077871),(1189,91812979466262),(1190,563012083009683516),(1191,999890936833097863),(1192,1094495120404332698),(1193,563012083009585200),(1194,999917328870465671),(1195,8966144560948835467414),(1196,999917328870744214),(1197,999919527894032538),(1198,99517681959056),(1199,851282596235452572),(1200,100615380688935),(1201,136351858401432),(1202,9298280542513307254996),(1203,138553096110168),(1204,544999332425170969),(1205,136903694032953),(1206,833265998635532440),(1207,9187577553475574890696),(1208,1053958323832209555),(1209,1035929630799093894),(1210,69519986937908557633470598),(1211,8486326530506415587462),(1212,16616688732438838669006218255830958086),(1213,101167351906343),(1214,1094477526070509718),(1215,68915671624575129729958038),(1216,1094477526070542490),(1217,7584186415),(1218,139104060383445),(1219,1139547611231781084),(1220,1103503417425625244),(1221,119311374540934),(1222,9335110969269954388122),(1223,68916963040788673358667911),(1224,133605831188693),(1225,1121530462063894697),(1226,136905573990569),(1227,8154384215269987958920),(1228,1094498968359362743),(1229,563016481593032760),(1230,68725584314442),(1231,247615514018863101733507317766),(1232,1067475172176052429),(1233,138555110088899),(1234,626472924476817990714052501698),(1235,8389066781),(1236,120409141239986),(1237,8966117537701804040339),(1238,3691380761),(1239,1004402780179947574),(1240,563012083009732682),(1241,7584055384),(1242,134702725243050),(1243,8966117537701803770003),(1244,1099011914909311159),(1245,62129655570505),(1246,4624869765985163605556354891448466),(1247,925788),(1248,47833453879321),(1249,3154460689),(1250,544983388365709337),(1251,71939646596776410226426050),(1252,8966176068551893532811),(1253,7584186472),(1254,6107627549),(1255,8120926233),(1256,71939646596776410427867330),(1257,1071983720075436198),(1258,117570471157442691406618630),(1259,563016481458937944),(1260,1810520),(1261,120406859235470),(1262,76473192009122789901680778),(1263,73451025250241279394758856),(1264,56630755123222),(1265,463919145969704985),(1266,8389328925),(1267,1040432130579177622),(1268,8389353560),(1269,133605831123122),(1270,69521425955105635693035714),(1271,517964540790104090),(1272,614085362801592058547415859383),(1273,9298001285247925452954),(1274,544997684231815238),(1275,999917878962176135),(1276,1121530462130856089),(1277,109413756493959),(1278,1121523865061089449),(1279,1139544861848600780),(1280,56630755123282),(1281,103366643826845),(1282,120960977617098),(1283,950360688727310483),(1284,9187550532427432263849),(1285,8670969634721743126733),(1286,134698563764284),(1287,16643981404),(1288,1121529913046130869),(1289,1810545),(1290,15772475614),(1291,128108541313191),(1292,623997044361362754161677336743),(1293,1089998115900416135),(1294,616563661211435403167929172028),(1295,1121529911972389045),(1296,15089999657227509891106),(1297,1949915),(1298,76473524199153047258488986),(1299,73450951463264434129682626),(1300,8191340772507713495179),(1301,2028456387322249135360833805762570),(1302,124806851911818),(1303,119861331779735),(1304,1040432681274515591),(1305,1053937981860438159),(1306,8389533787),(1307,73448811145479500027363354),(1308,62129655119889),(1309,981886983818403975),(1310,145657470096019569166547312004427082432546),(1311,133603012305043),(1312,1450044),(1313,8966117537150907105427),(1314,8523395679382683443335),(1315,5839126553),(1316,851282596369686674),(1317,103366643761291),(1318,2028466291749552949036331521163270),(1319,247615514129584102970457473038),(1320,134697892724818),(1321,2434166482744992868098160277864488),(1322,8523395679932774531207),(1323,1089975025887764626),(1324,73146911988722182323912850),(1325,563012083009781840),(1326,1094477525197996179),(1327,999917878961684563),(1328,136903694680181),(1329,1121530463070388391),(1330,999917328870269063),(1331,1094478076094898330),(1332,901257829432717505183217172523),(1333,1121529911972421813),(1334,12027736550504988753992),(1335,73148203431966121018425546),(1336,1949911),(1337,118761685926041),(1338,9335079443521531822237),(1339,8929066404872709161106),(1340,563013732679901276),(1341,128657490935875),(1342,999917878961135687),(1343,1058449279075721355),(1344,73148203422957272563351750),(1345,20605488388510002600252167781001789506),(1346,999917878962077849),(1347,1450040),(1348,48384350699527),(1349,1089990971155439762),(1350,1094504467595583690),(1351,819754099772031030),(1352,1139544311555875029),(1353,8191327264457341984921),(1354,1139544311555596466),(1355,6241755206),(1356,123615616849935886723506194),(1357,102158438020457321854566470),(1358,136904768422032),(1359,8389599285),(1360,563016481458577449),(1361,134697892593714),(1362,15772475607),(1363,925784),(1364,102158511920029105136517204),(1365,15973703895),(1366,7315357741),(1367,12175328519692197920838),(1368,8389091376),(1369,1121523315305160857),(1370,1071953479478657070),(1371,2535600816101810032318700660949026),(1372,1135037963753251003),(1373,1139539910891774106),(1374,134704335314994),(1375,116010490167411),(1376,70730351792736861997449354),(1377,1094477526137757862),(1378,1139531660124684344),(1379,13761721467540317995042),(1380,13282196222757367775281),(1381,1515580),(1382,8389091384),(1383,1712220),(1384,3758432273),(1385,8191327264457543041159),(1386,3691323409),(1387,1139539913106481325),(1388,1139544860908806325),(1389,1139547609687875765),(1390,8929070911221921120426),(1391,1090000867967975594),(1392,73148203431966121018425419),(1393,563012082002788401),(1394,522480785875066962),(1395,20106601907485828151786728867494117405),(1396,76473708765685620539818156),(1397,842273746773524627),(1398,968376736504135827),(1399,66528037503032),(1400,517963990832963606),(1401,972895730300797011),(1402,842273747780214938),(1403,134706416558269),(1404,1139539913106366621),(1405,1121523315305275561),(1406,517963990832963654),(1407,73449401725068866288173190),(1408,1139544858761240749),(1409,9298280542513306992820),(1410,111608014364759),(1411,1121523863249158325),(1412,8929061902373466046630),(1413,7584153648),(1414,94015492808802),(1415,414381199000559645),(1416,74962366992199753001402566),(1417,67103352950434546278785162),(1418,999917325112164487),(1419,100066094661648),(1420,846779546028163211),(1421,563009333223710749),(1422,58830046847002),(1423,753681),(1424,1058448728715903115),(1425,8120664089),(1426,14315123789751940145186),(1427,4026966041),(1428,3959857177),(1429,14905419600110645796898),(1430,999919527894007995),(1431,851283146058317978),(1432,102816485294234),(1433,1094478076094660755),(1434,12684501039),(1435,1139531114798727325),(1436,50033282228250),(1437,133605831155925),(1438,1139513521471725722),(1439,8781442908838572466311),(1440,1058449279075868826),(1441,1094503917571219669),(1442,120406792102030),(1443,981904030141407378),(1444,1139544860908757171),(1445,999920078253801619),(1446,58830449500202),(1447,842273196279382070),(1448,8781708649257623699594),(1449,128106460790951),(1450,1121529913046163637),(1451,1040428282691272873),(1452,103366643761299),(1453,626466576841461225469494444186),(1454,69823878784448976383066262),(1455,1135011021960085660),(1456,1135011021960126620),(1457,6899906535768877908119),(1458,599230082440861471039386992786),(1459,873796744135131270),(1460,8966135548799832473746),(1461,8486502191235264069775),(1462,8486502191235264069766),(1463,69521425968616430548181126),(1464,1094498968963571890),(1465,73450582456316567458594962),(1466,136123914136696357036982884273683326713862),(1467,1117012018828214457),(1468,8929066404873044705419),(1469,68727060520977),(1470,1040432681274695830),(1471,71938244391981243870298246),(1472,71939609680754869359984774),(1473,3959816221),(1474,8781690629910171271334),(1475,968357492902936600),(1476,69823878766432928203858114),(1477,599232499111764944048062873734),(1478,9335151499467107565724),(1479,5132053817913626334644123978662043),(1480,4280162589091381600311),(1481,15369437304),(1482,517946396499173414),(1483,1139540460714762419),(1484,62126098341913),(1485,1049460773398061206),(1486,136905573990457),(1487,9187577545776375971992),(1488,71938244450550581296488618),(1489,71938244450550581296488621),(1490,599232499111764944048062873743),(1491,1071983720074961031),(1492,563016481593163832),(1493,120410684416142),(1494,139102919409821),(1495,100615448510550),(1496,4908892835657731691631724427624587),(1497,963870386017198219),(1498,6789090952341407989849),(1499,873799495061913738),(1500,1089992620221554834),(1501,91812442529834),(1502,139101979648157),(1503,522480785875066930),(1504,9335174031210079281335),(1505,463901001410535438),(1506,56630687957006),(1507,824256600088977543),(1508,999901931882307726),(1509,97318323159193),(1510,873797845257437327),(1511,532370438769445160685260710023),(1512,102816283992218),(1513,8781690634858845749382),(1514,8966189605742276296870),(1515,102816753819818),(1516,1099011912359174291),(1517,1071958427885191337),(1518,1071983720075149383),(1519,76473487157030168680571050),(1520,995415378779332754),(1521,1139544861848338604),(1522,1139539362880913579),(1523,792729753094504583),(1524,71937949244090909535092874),(1525,9335124487216131694765),(1526,1139539913509036205),(1527,460566591502090734002978799754),(1528,8781492448434943377550),(1529,15772401839),(1530,833262149740863630),(1531,71939757079054428111249543),(1532,9003105614084372316335),(1533,117660227911766),(1534,1116978479696125980),(1535,1117012564556595289),(1536,15503966383),(1537,616567590146589204267715207318),(1538,8818512056613516525702),(1539,837755298839748666),(1540,71939572602610340723024042),(1541,58829979648070),(1542,58829979648014),(1543,73450730043779953600913542),(1544,599230082440861446846909923463),(1545,999895334879674503),(1546,999917326521548935),(1547,118209245298823),(1548,986406528444915883),(1549,8191322743262038540422),(1550,968374537145409671),(1551,720913),(1552,8670987648018593210506),(1553,950362337122140307),(1554,968374534997680271),(1555,1058473471284658342),(1556,138553096110173),(1557,8929278042715825545322),(1558,9298248963432396005392),(1559,1139547611231781052),(1560,8486321992267675230262),(1561,8818385942080457679023),(1562,1139513522210095274),(1563,8781708649256550097071),(1564,8670811983991209574535),(1565,8781708627814932406441),(1566,995413179554291858),(1567,8781442908838773792903),(1568,788223404620783751),(1569,71939609536631984769859759),(1570,9187573052623585460403),(1571,1116992772810154000),(1572,76473561164692741804105885),(1573,76473745672675772358877330),(1574,1067475718978773158),(1575,589330187723269991831885406374),(1576,8781704123665549222057),(1577,544997684567400496),(1578,544997684567400495),(1579,134705611301043),(1580,1139544860908757149),(1581,75264044968212307621019794),(1582,15638143161),(1583,486447590205251631),(1584,1094503917571219657),(1585,9187550532427431927977),(1586,75264229494205887253414082),(1587,1071985919300223194),(1588,517972787932479526),(1589,7158165463545855164550),(1590,136353804386393),(1591,117657945710681),(1592,57181517570086),(1593,1135035757280059467),(1594,67102135172563114608607318),(1595,5839069206),(1596,70428415494743934782554306),(1597,1053925882802675799),(1598,1089954680358510679),(1599,1071953480082833547),(1600,69521425955105635021537414),(1601,1071984816164249742),(1602,549701901476982297361701191766),(1603,7932942225440269975638),(1604,9187478466036227449016),(1605,846779546430816403),(1606,103366643851411),(1607,103366643802251),(1608,1044952773643403353),(1609,58639839069350577686372486),(1610,9334899240155627520048),(1611,12214476854),(1612,119311374590104),(1613,56630687686673),(1614,73146875099735434166681735),(1615,999919524135018579),(1616,18112759891526742782501747786997104674),(1617,517972787999858726),(1618,138548129792081),(1619,85771571306524),(1620,76473745605103084304244904),(1621,8412544060559849750675),(1622,851281496925184150),(1623,130857656164570),(1624,138553096110160),(1625,9187577528183787217063),(1626,1094498966211616915),(1627,133602945056915),(1628,1179729),(1629,9187577528183787217046),(1630,9150657044280012767398),(1631,7158160953349493571718),(1632,788210208736362608),(1633,9298276032309361516649),(1634,981863889845329936),(1635,9003105606939359002838),(1636,71939794188743396533059756),(1637,7158165463547801387146),(1638,71938244428025984411877514),(1639,9187523484988258820246),(1640,8120926295),(1641,9150675058121249792105),(1642,9150639029324163661929),(1643,76473561092627450245251228),(1644,39549157744366023161490262293113553030),(1645,1116991675178483832),(1646,878302542450212950),(1647,1035946125889290374),(1648,1049431082355728518),(1649,846779546229465235),(1650,968375087236792473),(1651,522480785270988887),(1652,1139541010403442861),(1653,563012083009323025),(1654,465521978879489530049099808910),(1655,124806650757288),(1656,8412557571359201657000),(1657,564559297457987292910505246854),(1658,1135041812513841332),(1659,1135040155125457008),(1660,544999334170386488),(1661,1099011914909573335),(1662,8966117539351138852999),(1663,8670969634171383144587),(1664,68915671624569631903293594),(1665,9187577548526832779416),(1666,1094478076094898346),(1667,1094477526137757831),(1668,68915671629080378624761991),(1669,2292159898610742275262896285294626),(1670,4464630029828476837910),(1671,1139547609755197624),(1672,8670987630975357599883),(1673,76473708765685620539818161),(1674,9298230999068712509610),(1675,8781492448434943303822),(1676,968375087236792467),(1677,1040432681274720431),(1678,56631426211878),(1679,1040449723772100783),(1680,517946396499173398),(1681,71939461931154746920763562),(1682,1121521114201645228),(1683,1139513522210095258),(1684,1094495120404078731),(1685,75264635254996223537774744),(1686,824242304827080728),(1687,810742502202212376),(1688,73753441168057331587858579),(1689,1053941280395296874),(1690,824254950418882710),(1691,846779546028318867),(1692,1026919682631098536),(1693,1139547611231748280),(1694,69521278372129897467019322),(1695,8043483057952845250653),(1696,1035926881885814886),(1697,8966167083895043580058),(1698,1071952929991475335),(1699,1139544311555645621),(1700,1139547609419391129),(1701,7583793199),(1702,265742617134940179),(1703,7158165463547801428106),(1704,16711983320),(1705,8634112104443983560718),(1706,101716705263788),(1707,837769598330101899),(1708,76473745663672971553325268),(1709,1099011913835569335),(1710,8744797145060078903469),(1711,14942425704639981224002),(1712,517972787194454103),(1713,68915671624570731414888598),(1714,15369650290),(1715,2434178864865948503441732438204450),(1716,307045703955184263452504293410),(1717,626472924476817976968210743453),(1718,7896017208799139078230),(1719,68727060914224),(1720,15053106169082238533698),(1721,991305),(1722,6863017558368784269427),(1723,16617236431784211581225751566692401181),(1724,10847144907794660253719),(1725,8121098288),(1726,74962182506741865060286606),(1727,1179736),(1728,98410317701146),(1729,6107537434),(1730,20771641885508747572701023550583504930),(1731,8966117539901095764115),(1732,8781708621766947094667),(1733,8781708649254805168267),(1734,8781690634858845749391),(1735,8389353552),(1736,9187573052624927580329),(1737,1179740),(1738,563012083009732650),(1739,7584153617),(1740,8966135553199758000274),(1741,37782879880570133077647386),(1742,68727060783121),(1743,8121000024),(1744,8388845585),(1745,4026982425),(1746,1139547611231649980),(1747,9664167983),(1748,2292159898610926742703633380810786),(1749,601704753445912548736354107530),(1750,50033282474013),(1751,112434676557185976996626482),(1752,10884029392041627942946),(1753,139103590629532),(1754,138548934541359),(1755,626466575550026989830371754123),(1756,309515236398254127625273671714),(1757,1103507265045233832),(1758,1135007167763120182),(1759,6107562013),(1760,68727060521007),(1761,13060808272824979218470),(1762,120960977617050),(1763,68727262109756),(1764,481918149437308975),(1765,168799994745461830155495944966730982686754),(1766,9335174031210683621558),(1769,13282196222757367849000),(1770,1089998668676251814),(1771,73451025250240728497700998),(1773,117657475661852),(1774,623997044361362754161677328551),(1775,139104060121269),(1776,589326863472449989976341733542),(1777,517972787932577842),(1778,1810649),(1779,1548336),(1780,1515697),(1782,136353804386417),(1783,64684283546847403920375894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575209,get4 s2575209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192446481b31611 0x26f63bd89bc9b9f 0x212a6e8c4cd1169 0x141c84917922e) (w 0x37ae19c87969bb3 0x24926f8c39d0f39 0xa2432a4df38472 0x37de5de83749beb)) (q (w 0x19ac0dd81af0aa1 0x37ee3358d8c9bf3 0x1eca5a8c66b16a1 0x16446634dfd89f6) (w 0x1882663c6630cca 0x6540aa4b97972e 0xfcc2804dff8a2a 0x12b408284aa8a03))) (q (q (w 0xb8c30b8644820b 0x31c60bc8c709c03 0x380e164847d0c6d 0x1a8a702ccef16a1) (w 0x3c7024e078666 0x336a702c4fb1a72 0x19ea547ca8f0592 0x247441f4e098586)) (q (w 0xb942b886429c17 0x251e09f89469c1b 0x196a707c4e90ccd 0x4c368465b88f6) (w 0x17b2708c00f0012 0x22d2709c25d0816 0x385640a876f0fc2 0x1e0441687f31169)))) (q (q (q (w 0x2134267881a9c2f 0x386e07a86769c33 0x167a4deccab1379 0x3cc70d4cab841e) (w 0x2fae3358bea9c37 0x190a70ec3390ef5 0x5bc5ee4e1f8c2e 0x101e20386aa97bb)) (q (w 0x34e2355c47715e5 0x5e46514af38406 0x1dec0098d989c43 0x211c67c884a9c47) (w 0x1dec6cc4e25907a 0x13ec27e8e229c4f 0xa3c14d85f89c47 0x1f540e588469c53))) (q (q (w 0x388e6778e229c57 0x26f2238c47708e1 0x14a466449bd82da 0x38146778c669993) (w 0x381664d883e98cf 0x38b60b3861b17c5 0x187c717cd030cc9 0x4c6778e269c63)) (q (w 0x3c00487709c4f 0x20bc7084e338026 0x38d61bf883e9c23 0x1f62719c8171c65) (w 0xb6c3504e378916 0xfe46628ca69c73 0x10e41048a8c994f 0x1cdc24588588873))))) (q (q (q (q (w 0x331671b871e951b 0x1d4a71bc4df0ead 0x204a71dc85309be 0x216271ec73708fe) (w 0xfdc4374e379c6e 0x1cb271fc5030a0a 0x19c3824e4188fe 0x391607e830e9c87)) (q (w 0x2bd2723c47f13d1 0x1dec4704af581fa 0x2cec2b9849c9c93 0x24122b9cd3b1192) (w 0x10ec54149058b2e 0x11d401a8b6c9507 0x37c0aa4e4b857a 0xfdc4274e4d81ae))) (q (q (w 0x214c4cd884e9c9f 0xffc24286b49ca3 0xd45c54e5387fa 0x11cc72ac7e911f2) (w 0x58c33e4e5788de 0x394672888508cfb 0x21d43868c2d10e5 0x246794c2d8e22)) (q (w 0x2f8a679c00f02da 0x28bc2fb4b019602 0x127a72cc6131192 0x127e23784750746) (w 0x18da531c61314c5 0x301c3e54e5b8aba 0xff41ff8a82980f 0x1574283850310e6)))) (q (q (q (w 0xcc233898a9507 0x2eee5dd82b688cf 0x2c22134c0c504d1 0x2efa584c8ff1432) (w 0x3976427884719ee 0x2032615c5a91855 0x207272fc73108fe 0x31ec4054e61929a)) (q (w 0x1c7c23f87c89cc7 0x1c5423f87469ccb 0x31ac0ca8bb69ccf 0x39ae30088729cd3) (w 0x107408788fb12ad 0x39be20e8a649cdb 0x3382738c0670e21 0xa7404c41bd837a))) (q (q (w 0xa7627c8cfc8133 0x34b25c3c0cb170d 0x149c6a14ce18192 0x10e62e4843899fb) (w 0x321a66ec01119b9 0x17344554c87889e 0x333e16d8cce9157 0x338a4efc5c913bd)) (q (w 0x99c2344ce38142 0x348e3788d2288d3 0x3782621c5cd1885 0xa4c6564d2d8cd6) (w 0xede28f83b6995b 0x34c20e8c14903a1 0x14842db4d3184ee 0x16e629085b88b6f)))))) (q (q (q (q (q (w 0x25e26a1c2df1b9d 0x23fc50c49798296 0x373e47f8ddc9433 0x2fda66ec01519b9) (w 0x58c6a14bf78b96 0x37761fc83e69a87 0x32fa6f0c0571761 0x397441f4cbf81b2)) (q (w 0x10046164e5d90a2 0x10fc1b78ac0985b 0x321a560c3c30852 0x37409581111822) (w 0x29940178b648257 0x1c1426886f494cb 0x8261048d3896cb 0x173a608c5ff17c5))) (q (q (w 0x162c28a4e738422 0x39de1ad85f69ceb 0x39e631b899b1985 0x2062042c4030109) (w 0x39ee22d8af106fe 0x3c009814f17a5 0x235a73ec16d0012 0x54a46bc1850b96)) (q (w 0x173465e4e7f84e2 0x11f43e44e818322 0x79455c8ba08f93 0x39e46694ab98b96) (w 0x23d46214e798c6e 0x167a621c1910b9a 0x39e47284e838b96 0x39e623e88129ca3)))) (q (q (q (w 0x27c2742c6370fb1 0xae24f8c35706ce 0x157c45a4e8781ba 0x1340e84e898ac2) (w 0x7460b18206809b 0xdd2103c41d0981 0x11dc52f46b18d62 0x3a2e0e582fe94bf)) (q (w 0x336a627cc4f0451 0x2032746c6a308fa 0x1f62747c85108fa 0x134441047c98f92) (w 0xddc0b788f69d23 0x17b44b0853a9d27 0x11bc239840306ee 0x3a561388d1892c3))) (q (q (w 0x27c274bc1d71a71 0x141a4f8c36306b6 0x142c4b04c2d985a 0x1f4473587d692c3) (w 0x2ea274cc7db0faa 0x2a3443787330aba 0x2ea6728848b10d6 0x127a74dc1510b8d)) (q (w 0x9d406b85fb088a 0x2f12222c4211356 0xb544404e9d87ee 0x1cca74fc6d10e32) (w 0x1cc439b872d1cd6 0x31b4735cba905aa 0x2b0c11189b49d43 0x1bc45fc889f0c4e))))) (q (q (q (q (w 0x189a4d1c9a304e6 0x9cc4e4851508d2 0x9cc4ba897c88d3 0x3a7c08684689d47) (w 0x2664482898088d3 0x11a400687e9013e 0x19b44d180011d46 0xefc2e744699d42)) (q (w 0x1cc418e8b22920b 0x2a9c74fc8530faa 0x11a663684691d43 0x3a9613880d712ed) (w 0x2ea43b482851b09 0x1c8439986011a96 0x2a34437886d0e2e 0x39ac2458483090e))) (q (q (w 0x16a43c54d858002 0x219443387290e5e 0x120c4358a8d10de 0x39ac317862d0916) (w 0x2fcc6c2478b9752 0x3744bb478b8f16 0x1e2c33682731346 0x1e2e750846988d2)) (q (w 0x1ad45588a9f0f35 0x1ca438b87210dc2 0x3314546886f10da 0x1e2c2458483090e) (w 0x4fc616446988d2 0x240c4b98aea8f17 0x1e2e3c5846890db 0x21b245ac7ff1169)))) (q (q (q (w 0x2414336486d818a 0x20742648103098a 0x27944f485030ea6 0x21b43c586d110a6) (w 0x2cac1a5410388d2 0x140c6b88d5f1442 0x207404285e69207 0x27a428584c90ea6)) (q (w 0x20fc423850313ca 0x214c67b884f17e6 0x25da042c1030f16 0x40e068846f157e) (w 0x1fbe3be87ef0b69 0x35ea45ac78d1169 0x31d24b9c0010472 0x40c7474abf81a2))) (q (q (w 0x11a44b98cf7109e 0x314a081c08508ee 0x1e143fb88411a16 0x18ac3008c2b0dc2) (w 0x25ce24384830a46 0x15743b4c5a90ed1 0x21225d4c8091016 0x1ae23b4ccd30ed2)) (q (w 0xd34712879b1ae2 0x14741298ce50582 0x179c2f5814d06aa 0x34423784030ed2) (w 0x11dc54f89731752 0x25821aac48708fa 0x215c73c884d01a2 0x11dc5f98355108a))))))) (q (q (q (q (q (q (w 0x211c2018ae48d73 0x3a3c5f980d108de 0x1ae441f8cf7109e 0x11a404284770206) (w 0x268c0648ea2810b 0x21623480850cda 0x56443986030d6d 0x215c1fe83ff0632)) (q (w 0x352c3c687ff108a 0x240a081cdc10a0e 0x20fc67b86310ac6 0x40c3c087f310a6) (w 0x39446cf82d3059e 0x40e04280011d32 0xc743e287630b69 0xff42908201116a))) (q (q (w 0xb4c16788950bb2 0x120c4408d4b0c5e 0x395a2b1c239090e 0x11dc23e802501a2) (w 0x40e04284690206 0x1f9a35cc3190695 0x135c3188655155a 0x39443ad82cf09b6)) (q (w 0x33dc41f87f30f02 0x1e2c429831d109e 0xd52318c0851d32 0x2a447c435597e6) (w 0xd54422475b857e 0x5bc239837711ee 0x34423b846f0eb6 0x18c4234847d004a)))) (q (q (q (w 0x211a1aac103010a 0x20fc4278c6917e6 0xddc3ad816f06aa 0x94068846f08e6) (w 0x40c318847708fa 0x2c2a081c08508d2 0x50465c43558aba 0x141c4f287530c63)) (q (w 0x11a455388530ed3 0x1f1609f8cb88f17 0x2143c585630001 0xaf43cd864e8ac7) (w 0x1b8428e816f0d6a 0x2194433853511ee 0x25323ffca9f0aba 0x206441e831d099e))) (q (q (w 0x121c24187ff0fa2 0x34423b847306ee 0x302a3ffc47d004a 0x1ffc426882307ee) (w 0x11cc1bb856317e6 0x94068846f083a 0x40c3c5847708fa 0x385a2b1c469010a)) (q (w 0x22740ff83cb02e6 0x18b430586590a72 0x44ce8dc70c56 0xc7441f84870906) (w 0x14d20b9c4cf0faa 0x371c31586590afa 0x5cc5f98847133a 0x1f5440e831d099e))))) (q (q (q (q (w 0xddc2b18853107e 0x11bc2398403083a 0x11dc23e802501a2 0x11a404281030f16) (w 0x9c44ba8aea810b 0x366432e84c48207 0xc4c28a805d1372 0x36da0b9c9c9061a)) (q (w 0x50a1e5c30f0672 0x9cc0b9446980ee 0xf2c0ee8db682e7 0x5ce00681728797) (w 0x50a2b1c0dd18d9 0x4e40378055167a 0x1c642b1810d0afb 0x2a9c2458c6d1d4a))) (q (q (w 0x70410b4563810a 0x35fa315c3130c17 0x99c574478b827e 0xc3c18681e903ba) (w 0x22d659a830e8fff 0xc3c186827102a1 0x25863c585629207 0x8540b783231101)) (q (w 0x32445a81c10472 0x37ba191c5630002 0x43464288b581a2 0x158c4b0847d0646) (w 0x42407e86e48647 0x74c1874563821a 0x343440e8bb100ba 0x344068173109e)))) (q (q (q (w 0x15f405a80dd05aa 0x5ce19180850e62 0x2144a38de70ffd 0x5ce0b980c91d46) (w 0xc54591886d0e61 0x5cc36880151206 0x42436841738646 0xc8c0b987ff821a)) (q (w 0xc8e4768d4a82e7 0xb4c16785211941 0x31541fe886510ce 0x8e46a588951102) (w 0x8e444a486d8aba 0x2a0c3018872928f 0x219443685210906 0x8e40bd83ff18aa))) (q (q (w 0x5ee000864d0aba 0x8e409e88751129 0x5cc042817b0646 0x11bc012417b8002) (w 0x234a191c47708fa 0x1c62436c10b175e 0xd52469c09f116a 0xb5417649618472)) (q (w 0x4ec386873112e7 0x4fc3984975827a 0x2e0c59189491347 0x1f544ba87530636) (w 0x42c07c888292eb 0x254fc3230a06 0x5ce0bd817312ea 0x4e444c80c91bd9)))))) (q (q (q (q (q (w 0x26fa0bdc17300f2 0x804629497589a2 0x1ad43cd867b0696 0x21cc16982cf0876) (w 0x157443288671cb6 0xb046b442cf9b3e 0x147447c82bd0bbe 0x219c47b89f502de)) (q (w 0x21d428248658aba 0x1d3c40c813f09a2 0x11cc1bb886510d6 0x11dc23e802501ba) (w 0x43407d810f154e 0xffc1674865801a 0xb3e283850307fa 0x5ec042864d10c9))) (q (q (w 0x219620c85fa82f7 0xd2400982c10569 0x22d469383150672 0x1c9440382711206) (w 0x31aa15ac8b10fbe 0xc541a482c11d2a 0x122c15a89f11206 0x2b9a15ac2cf08fa)) (q (w 0x141c281823d07fe 0xb7467248f78696 0x23dc23e886b1012 0xce469c874f033e) (w 0xc4c69383150676 0x1aec00a82711206 0x1de43f58825104e 0x3a4c3ad42b5856a)))) (q (q (q (w 0x35c4d5832308e6 0x209e55f87188fd7 0x11f424580250fd6 0x1c223f5c2cf08ee) (w 0xd343a782430282 0x346440c82c11b5a 0xc8c20180a9083e 0x11f4435802501a2)) (q (w 0x1fac35d87d1154e 0x5cc04282b50fd7 0x38c177408582f6 0x209c635815b02be) (w 0x31d215ac44f13e2 0xb3c23e848b11a6 0x2140bd81090d76 0x2782042c17b0fd6))) (q (q (w 0x226405a880d1d1e 0x5ee41f80790272 0x141c23b86fb1d1d 0x34c09c80771972) (w 0x2140b9817b0da2 0x36fc040811e82e7 0x4fc386831b1706 0x220c18d8b230e62)) (q (w 0x43c3ea8753103a 0x206076810d01f6 0x27c0538109153d 0x2140b980810da2) (w 0x21618a8aca8103 0x1d5c53f8d6f1095 0x21646a588eb062a 0x2b1a08fc8510472))))) (q (q (q (q (w 0x142c2c28daf0b5a 0x7040f488551096 0xc3c142825304e6 0x352c18a8881061a) (w 0xf2c0cf88350f12 0x210c41b811f0c9a 0x2eea08fc8510f52 0x220418482c10382)) (q (w 0x1bb41388d4b062a 0x21443d48239023e 0x5ce6e08858823f 0x10d42b0855f1ba1) (w 0x100444485dd0a0a 0xb3e09e871082f7 0x1e24410817b82f6 0xc5c18c88350ff6))) (q (q (w 0x1f645c187571a96 0x16b63d488510472 0x21842c485330429 0xeac1df884b122e) (w 0x1d5c2d684e9098a 0x21443d482391706 0x1ea442181730fb2 0x20408f87d910a2)) (q (w 0x1fec3c4817a82e7 0x352c18b8319106a 0x8e43ec8b830eae 0x241c408417b8f52) (w 0x2d2c26183ab083e 0x21640bd882109d2 0x8e45c18dc10eae 0x5cc37687d90f52)))) (q (q (q (w 0x2044218851023e 0xf2c6808e36823f 0x1c44df8227030a 0xd2c11882430e22) (w 0x214441b830f062a 0x1c608f81e30102 0xc541a482c11201 0x1c437687fd1206)) (q (w 0x9fc68540718102 0x360c17d83ff085e 0x36fc6d683490a06 0xc6c2688b8301e2) (w 0xc742678ae2823f 0x132c74441739562 0xfdc4df85dd099a 0x1e241a58319062e))) (q (q (w 0x214442188350ff6 0x20441080710fb2 0x5ec12182ce82f7 0x1e24410811f0eae) (w 0x1c43ec88350ff6 0x920bdc08110a2 0xeac02b89071132 0xd22217c4c9098a)) (q (w 0x10bc4df45339bea 0x1c4428884302f6 0x1e444c40718102 0x267c00e845c82f7) (w 0x241c4df84790946 0x2a9c32d837f178a 0x20d43c4882107ee 0x204403886ed0112)))))))) (q (q (q (q (q (q (q (w 0x22604088511086 0x10be13a84230bf9 0x2f1463680631689 0x204404483f7154e) (w 0x1c437688511086 0x11dc37d40898102 0x35c1fb8aa70b5b 0x214403886ed0112)) (q (w 0x22608680718102 0x208408f80fb0ead 0x1f6441a87fb0f12 0x21440388089021e) (w 0x42437640898102 0x196e03880810112 0x1e2408f80f90ead 0x20843ec88350ff6))) (q (q (w 0x1c404486ed10a2 0x1bb408580810cb6 0x1c603880810112 0x10ac1b5843d1901) (w 0x52c0a685ec8103 0x52e2058de28113 0x1cba040c08116d9 0xb4c568465b8276)) (q (w 0x196e32d875085a7 0x30a237dc7e916d9 0xc746e347a98276 0x1fae1ea83c08fd3) (w 0x2ec2413c2d512d1 0x664481805d001a 0x2c64481486b9286 0x234e1df8bb09113)))) (q (q (q (w 0x8aa0e6c1cd0579 0x3446948eb9482 0xc3c02a889891a7 0x240e0a989dc91ef) (w 0x2d2248bc0a9140d 0x43c43649ab8522 0x27c60fa826290db 0x21b215ac2b51161)) (q (w 0x29465a486d889e 0x29fe22189ec940f 0x13ba54fc50b1699 0x10f41ba4aad9322) (w 0x273663689cc957f 0x21aa15dc2c10575 0x103c20348f791ee 0x103e06b8956880f))) (q (q (w 0x3a5a563c92119ad 0x2b46116822f036a 0x2992571c03508e5 0x78c1894a65800e) (w 0x186630c886495cb 0x219613a84210bf9 0x2772573cbf505dd 0x4545d84b1984e2)) (q (w 0x35c5b74b3d801a 0xeee1dd84c09693 0x2dbe1ad835708d9 0x31ac15f80c905dd) (w 0x57c0ad814f02a6 0x5547268a429753 0x107c4974a438a32 0xeee1dd88b8925f))))) (q (q (q (q (w 0x321c139810d119d 0x1fbe2d487ee9173 0x3a6a467c0d5136d 0x222a4dbc15502ba) (w 0x90c51c488b821e 0x2ec6198894c9473 0x2e22488c17d1221 0x17e25c4c85b16de)) (q (w 0x25b6322899512da 0x5ac0b282e711fd 0x20345d888129777 0x2da25d8c7471016) (w 0x30ae1ae835b002a 0x206a04ec09d015d 0xac23940af9cc2 0x11cc1c88c2d805e))) (q (q (w 0x2532629c0dd1132 0x16a42c38b1d05ea 0xc7405742f58762 0x315606d8b66815f) (w 0x13ba635cd81146d 0x86a640c36906d6 0xf6c5564c8582f2 0x1d42556ca270a26)) (q (w 0x1ac217ac75305ea 0x140455b46b191f6 0x14843be88471096 0x29cc74f48fb8cb2) (w 0x1e1c2d4840310a2 0x29ec18e865911f6 0x132405784c905e2 0xc9c0788c6a815f)))) (q (q (q (w 0xbc409d8e9e91f7 0x2ade280860894f7 0x219c55b4c6b8ef2 0x12a41a88c6b0aba) (w 0x2a8427e89ed0806 0xc7432c865714f6 0x219c0b9885090cf 0x13242798c81155a)) (q (w 0xa143194867815e 0x68430485b50cae 0x1db434685110a6e 0x272c28085dd0906) (w 0x132437083f713ae 0x20543f0857b0bbe 0x2ab440c855d0ede 0x219c410881d015e))) (q (q (w 0x16d609e8d92815f 0x2ab426488fb05ea 0xdc418e8a1c85eb 0x13f44f6843f09de) (w 0x2bc17a8c810992 0xbd60508766815f 0x17da304cd5112dd 0x11b432bc6410a7e)) (q (w 0x2bc509881c8dc3 0x2bc5098852815f 0x2072057c4c90f22 0x2c3c3a847e187ee) (w 0x3745b448678f0e 0x263a4b7c8cf08de 0x3764239498f8712 0x45e62980dd022e)))))) (q (q (q (q (q (w 0x1d243d9831b0679 0x273c39747499042 0x140a4e7c7871096 0x13244e749d797fe) (w 0x273e09d84c913ae 0x38fc539840310cd 0x28764df881c90cf 0x211a433c4c910ce)) (q (w 0x13243c38a7b937e 0x13b427586b10806 0xe1c24889d68d63 0x1324358881714ea) (w 0x1ac6057886709da 0x25bc20189cf10cd 0x13f417886b10a2a 0xf6c54884f08d63))) (q (q (w 0x1d4a433ca270a26 0x27b42018b0f137e 0xda43ca496f8992 0x45c4b787488f2b) (w 0x219c3ca82f1119e 0x38fa358c0af0d62 0x1ac43a4c4c90276 0x25be06f8ad28d63)) (q (w 0xd1a358c4fd0d61 0x150c23943478472 0x11822a1c0dd0cda 0x14fc5c684730526) (w 0x150c45388e10c32 0x184c4ca86411192 0x229c2fc4461919e 0x233c2308515022e)))) (q (q (q (w 0xbc43ca88c90c26 0x1d9a08bc0af0d62 0x145463c85f90842 0x45c53a856f1736) (w 0x19046a888c905e2 0x45e05786b10c26 0xb9c336858b1bbd 0x1822230c0dd096e)) (q (w 0x14fe50a86130f2a 0xe945cd849108c1 0x45c29f84ed14ea 0x19044ca8d511192) (w 0x13f405786b10c26 0x7f41a640af9bca 0xd941b384ee822f 0x2bc66e8c2a86cf))) (q (q (w 0x3a8a057c44f05e2 0x31d2230c97d15c6 0x124622780dd1172 0x13be38481790df9) (w 0x14fe13781d70ef5 0xc322a1c69915fd 0x30fc29fc30f0a7e 0x64c59f458b8a86)) (q (w 0x65406f897c8c33 0x1d9e0e083108d63 0x155a453c3f7108d 0xc2a2abc5cd0312) (w 0x150c44b810102a2 0x173463145438d32 0xfa41d888a6919f 0x63415b49cf87d6))))) (q (q (q (q (w 0x260a4ebc2731a4a 0x8e45854a278b52 0x16d626485b49543 0x704556c063042d) (w 0x13ce2da84f2956f 0x16d627e80fd1829 0x1f52569c1e302a1 0x2e82571c7d112c2)) (q (w 0x2bfe1a48231062a 0xf561ed83d511bd 0x356a53fc43f14fd 0x1f52585c43f0892) (w 0x2c3e05784c9137e 0x2cfe41f81790f79 0x112453589951a55 0x11dc5394c3f887e))) (q (q (w 0x1e1c20185031c7e 0x132450e84c914f6 0x29ce4df87bc943b 0x265a629c86709e5) (w 0x11cc1c88029185a 0x252415480b50f22 0xb240bc89250462 0x1e462648851107e)) (q (w 0x1e424cbc13f1ce1 0x1e463ca84c9137e 0x1f043dc89610f79 0x2fcc27880010f22) (w 0x1e5450e8c5314fe 0x258657f834c8f23 0x1d263a484fd0f21 0xa234c4690271)))) (q (q (q (w 0x28bc2344791836a 0x17dc5c78609092e 0x2c3c60085151522 0x13cc3a487950c26) (w 0x2a462218c3e943b 0x1bc0adc07302b5 0x34ec6aa81b9010e 0x56a0dcc53d19de)) (q (w 0x1dec51781390afa 0x6e447085f7171e 0xcd45dd8143173e 0x173c3098b8d0672) (w 0x184c50e866d1a62 0x2a4427883dd07b2 0x56e2798749161e 0x29fc4708e1d1719))) (q (q (w 0x1d243098b0f0a2a 0x39220dcc79509e6 0x2e3419c857d99de 0xb8c0dc86e1087e) (w 0x125c6a888c9132a 0x1d243098b0f02b6 0x26520adc4fd09e6 0xcd419c8cef1bca)) (q (w 0x314c3ca8a7f171a 0x184c0ad84b7161e 0x56e27e874909e6 0x6a0dcc0e51735) (w 0x25b40dc866b1742 0x35ac58085c50a2a 0x231c45b86410ade 0x33ba0dcc6130676))))))) (q (q (q (q (q (q (w 0x12dc2df859117ae 0x13b46b589930372 0xcec4638a750c26 0x56c27684eb0232) (w 0x4662798b0f0e92 0x16653380591a09 0x46458786b10921 0x1be402c82b482b7)) (q (w 0x14542e789b9183a 0x19b4139844f02b6 0x2db20adc119161e 0x3144328a430a92) (w 0x1c00684450842 0x13f408c866d02b6 0x44338ae2818b 0x1f6406284f317e6))) (q (q (w 0x1574742415b815e 0x11dc38f87d505aa 0x1c43e8896f131e 0x56c2768a75142a) (w 0x1f3c062811909e6 0x56e27e80af0fb2 0x3742308b770571 0x219c27883d504e6)) (q (w 0x3142798b0b0f2a 0x299a062c11902b6 0x56c062833b01fa 0x31627e84f30232) (w 0xcd419c89d719dd 0x2f04358815500b2 0x56e3098d5b0842 0x34944648a2f0571)))) (q (q (q (w 0x356c0ad85151bd6 0x2c3c3098bc104e6 0x3162798119018a 0xa9c31a80b508e1) (w 0x26643b08357125a 0x94c0058011002a 0xd6c2fb85ff0bfa 0x17dc30987fd06ba)) (q (w 0xd741ad87c706ce 0xae2057c0af018a 0x3164bf8cf117ae 0x3140c28bdb0579) (w 0xac11740c58cd6 0x46613882b302a6 0x39da0adc2b90f7d 0xdfc22e41b986ba))) (q (q (w 0xb6016819c856b 0x202a1b3c0631789 0x200a222c3b11aa6 0x2992230c819178a) (w 0x122435a402b8056 0xa5c1734471890a 0x2f4c0ed85188923 0x173412386190452)) (q (w 0x2bec4c5855489d7 0xf4c2ed44ed8ae2 0x1762279c3fd0a0a 0x133428246b19182) (w 0x2d8c11346e187de 0x15da37cc1e3022a 0x13e45a447499736 0x19ec51085328f8f))))) (q (q (q (q (w 0x1c37d45339ae2 0x21960d583b68df7 0x169c328866710ad 0xaf2433c4c9062a) (w 0x11cc32483a5142e 0x25b600d849705c2 0x25be06380c30d9d 0x24d24bfc10d1641)) (q (w 0x352a4c9c5cb03ca 0x4f43aa49d78662 0xd240d08a20943b 0x12d41e04a43869a) (w 0x2aec46f83d50e8a 0x19ac2df8ad717d6 0x1d1627d88d2896b 0x44c469c0a30785))) (q (q (w 0x63c138814e91bf 0x3a532c2bd0572 0x29fe0f18bf1126a 0x25a2548c1910ab1) (w 0x4ac15e49698c02 0x36c08484fd1a0e 0x2d840b089268257 0x2694464492796be)) (q (w 0xb6415c4abb9cb2 0xaac5ee845c95c7 0x102c2574aff8cd6 0x2c2e14986649603) (w 0x1a8a587c61f0c8a 0x3362590c02515b6 0x34e25a4c00f0012 0x2b725b0c2e505c6)))) (q (q (q (w 0x9743ea4b7797ae 0x18741d08424971b 0x2e6e11d867a8743 0x4e24e3c54f138d) (w 0x1c03e8977014a 0xf2a4bbc0d3001a 0x102c22e4b9f821a 0xb7c0c28d2c9743)) (q (w 0x224e449834c97af 0x154247dc4d511f5 0x19ac65e8dfb1906 0xf5e33583d697bb) (w 0x32aa222c44507cd 0xf9a616c66b03b6 0xcdc7034c3f8756 0x2c1e1498b0698a7))) (q (q (w 0x16a44098339185d 0x193c3224c638b4e 0x58c0b3824a98d7 0x204c01c86a29903) (w 0x318e2d385a918c6 0x2822017c02f071d 0x19ac2b887df13a2 0x19042488648871f)) (q (w 0x9bc586830a8923 0x144c4058c630a12 0x28265fd816316aa 0x41188b0d0451) (w 0x14f42a08d4b0696 0x318c5048315160e 0x2d5428485131016 0x1e8a504cbfb02c6)))))) (q (q (q (q (q (w 0x2ec432a82c309c2 0x204c1a58241134e 0x318c0f983390e8e 0x1dac40286a318a6) (w 0x202c18a86290bbe 0x16140e08b5689c3 0x1e8e2d4834b0462 0x34ec1d1802f15a1)) (q (w 0x14243d1881311ca 0x15c446781890aae 0xc54403880b09c2 0x30b42e344e18b9a) (w 0x13842898dcd03ca 0x2fec3d885cd1802 0x16a432a44e19412 0x13846a58798961b))) (q (q (w 0x184c5f144e1862a 0xe3c50a4b559026 0xcbc299438f8a26 0x141c28183ff0b52) (w 0x34ec324881308ee 0x202c6a5834d0582 0x1dac4028239071e 0xe3e2b8819f0fba)) (q (w 0xcbc4d8804d0b09 0x67c2d487a30656 0x202c2848b550002 0xe3c0008d91119e) (w 0x2fec0b082f1100a 0x1854632404d89c2 0x77c01b88f107ae 0xe3e2898a150b92)))) (q (q (q (w 0x19ec2ec86db1ba5 0x352c1a6832b058a 0x340a1ebc23912a6 0x1f7c3d1c8c90932) (w 0xb9a467c613100e 0xf6c4678c6b0932 0x204c3098da5185e 0xe3c4058c6307ae)) (q (w 0x20145fd87990472 0x201c3d887df0ed6 0x7cc27086290a5a 0xe3e504804d0d46) (w 0x202c1ebcceb1025 0x1c0c47188cf985e 0x14c1188247041a 0x173429f8d3703ae))) (q (q (w 0x138402686a3071e 0x2fec40387df1412 0x288c1fb8890809b 0x1e621c7c8110b9a) (w 0x20443d8838f1be6 0x12f4213404d809a 0xc342fe89eb014e 0x2ae21c7c26f1c52)) (q (w 0x12f61078beb041a 0x12dc270c8bd12c1 0x2fec3ef81e50b8e 0x22f41a648918cd6) (w 0x238c00183d691c7 0x8c46b681b50e06 0x1d1c31887248007 0xd2c1a68331058e))))) (q (q (q (q (w 0x14121ebc7b112a6 0x26ec29985030f56 0x201431483d7047a 0x67c2ef87dd0ed6) (w 0x162c38143d78b52 0xc1c12183010e8e 0x189c4928961134e 0x1f7c1eb8811117a)) (q (w 0x19ac5fd88070f62 0x202c00188091026 0x2fec1c781611122 0x298c11443d7809a) (w 0x23845f1830117b6 0x238a2c5c1610c26 0xc5460846318486 0x22f42ae83490c66))) (q (q (w 0xc1eb858b1022 0x20240b088911016 0x2fec1c7866b009a 0x1a8c0eb84e08007) (w 0x1f7c335838f0006 0xb411443d797f6 0x167c467402d8456 0x82c6b6820d0e06)) (q (w 0x75c1eb802d0462 0x2fec1c780030d46 0x204a001c66b009a 0x315c401858f1b3a) (w 0x14fc1858703097e 0x201c10582470d16 0x2fec28a81e50cd6 0x9bc6f3830a87af)))) (q (q (q (w 0x1a8a25fcbfb03ca 0x4dc1e843d787ae 0x18c443c86430be2 0xf5c5ed81ad036e) (w 0x8c425f8d6d0e06 0xc28a81e50cd6 0x8aa0d6cbfb009a 0x14540f281ad0262)) (q (w 0x19ac0268bfb0006 0x6b672985048007 0x141408d80670105 0x1d1c38184011a96) (w 0x2e64392813b027e 0x20e3d887990472 0x19d208dc0a904f5 0xa941548281011a))) (q (q (w 0xd34120823d0692 0x1dac40282c107af 0x12fe5fd82f10f62 0x13860f285cb12c1) (w 0xbc43b5880507ad 0x204c2ad84a487af 0x202c35e88c90c92 0xf5c45e866d0b96)) (q (w 0x1ec44078003097e 0x1a8a1ebcbfb0106 0x145c5598645136a 0x150432444bf8b8e) (w 0x83c114802d0b3e 0x59c0b08add0416 0x20c0f285cb097e 0x1c9445e82c117f6))))))))) (q (q (q (q (q (q (q (q (w 0x1ac225fc7b1058e 0x19142ff8655068a 0xb0425f880b0b52 0xf5c2ef8813117a) (w 0x2acc404458b8d7a 0xce442e8b2118d2 0x7fc3cd86670dc6 0xe5c4e585dd0b4e)) (q (w 0xfdc283848d073e 0x2fec26484d909ba 0xb243ee876b100a 0x162c35e864d0586) (w 0x1ec4163872507ae 0x162e3a389bf117a 0x50438188c11b2d 0xb1c39286bd0b16))) (q (q (w 0x162e3d882c1117a 0x12ba2c7c4d10959 0x167e1d88b4d0bca 0x3b40e081111006) (w 0xa94129830d0616 0xd2427083151016 0x20c1eb858b0fbe 0x200a1ebcbfb0f62)) (q (w 0x2ec22c5c4fb12ea 0x18c63a3881309be 0x203c404850b1b5d 0x1af435188c91566) (w 0x18c43268339066a 0x1c9438186eb0282 0xb0c15082430f36 0xb0445e82c70592)))) (q (q (q (w 0x2fec18a83490696 0xf5c3d8876b100a 0x17fc5df46758af6 0x5845598be31012) (w 0xbc11646b18af6 0x17344e985591ada 0x203c28588091a92 0x1412017c57b0a32)) (q (w 0xa84264834d0ba6 0x1a8c2d386b10cce 0x2b740e081d70b0a 0x2fec1eb80830f62) (w 0x2f8a358c80f0d7a 0x1ac23d5c1670c3e 0xf5c0b78083005e 0xbe2bd87ab0d7a))) (q (q (w 0x2f6421384b90a7d 0x14542fb824505ca 0x1344648da50c26 0x20c40386bd005e) (w 0x1412017cbfb0af6 0x19ec35b887b07fa 0x120c243832902b2 0x2bbc1a48241047a)) (q (w 0x201440888bd124a 0x1363d887dd0ed6 0x141a0d6c1ad0a05 0x21ec358c3ff0912) (w 0x8f4194867b035a 0xb1c4d683490482 0x2014026802f0e4a 0x19d43d887dd0ed6))))) (q (q (q (q (w 0x3254360402f9bb6 0xbc38182430802 0x90c675402f8cea 0x6b43588532809b) (w 0x26b45218241047a 0x1c0c0a08725058e 0x204c31885a9009a 0x1f743b58805005e)) (q (w 0xbe2bd83d70f62 0x6dc69d8de715b9 0x2b5c56d8b21036a 0x2fec0f282290462) (w 0x202c2e583d702de 0x12fa026c083005e 0x13ec40188130812 0x202c2e5866d0006))) (q (q (w 0x8c41a68083005e 0x5bc5fd81e50452 0xbc40585cb07ae 0xe2c4c541418106) (w 0xdd42b78c270c92 0x145c25a8d231a1e 0x5bc0f288070fbe 0x50402683d507ae)) (q (w 0x2fec041802f1016 0x344425987ea835b 0x172c0f281ad0b4a 0x20c5fd802f1016) (w 0x50402683d702de 0x202c0418bf30006 0x24943d84003805e 0x5bc0f282290462)))) (q (q (q (w 0xc40885cb07ae 0x2fec041802f1016 0xbe0d485688007 0x2032026c2a10ad9) (w 0x30f42fd40038006 0x2f640b1826f0a7e 0x5061d885868107 0x10fc25c80a7084d)) (q (w 0x1eec205877e835b 0x11ec35a438b8f66 0xfc435a43d588f2 0x3c42c743d787ea) (w 0x8bc49a819c87e3 0x12ce121834a87eb 0x115a25ac31d0cb1 0x144c5a84405880a))) (q (q (w 0x19ac2e68070897f 0x1fd43ff88888a67 0xce47084569831e 0x15a60c28569066a) (w 0x33c470882930571 0x1ffa2b6c185105e 0x373c72e4587831e 0xd2416082b904a6)) (q (w 0x260428b8e83062a 0x15b410782050b0e 0x22222b4c5690322 0x1ffc2b487f5031e) (w 0x15b615e8569831e 0x8a45ed820b1c21 0x19ac46d45878526 0x15b40f185690b0e)))))) (q (q (q (q (q (w 0x2bac6604587991e 0x163e2c3856917ea 0x3972318c07b15a1 0x15a431846759a26) (w 0x1b44417856d04ce 0x163a318c58704e2 0x20bc6788ae90602 0x173472e856d04ce)) (q (w 0x15a44be86310b96 0x19d45f3458f84a6 0x39742c781d70672 0x25f431885cd0b96) (w 0x1b4413382530ad2 0x2f9a2c7c58704e2 0x75c160834d0462 0x15b42c782df1c22))) (q (q (w 0x161c13886d104ce 0x15a62b482bf0ad2 0x36436887ff15c9 0xabc2b6c56901a6) (w 0x36429945878ad2 0x1e408c458f8ad2 0x15b4159858f045e 0x32fa08cc5690fea)) (q (w 0x15a43fa811903c6 0x15a43fa8d4e8233 0xa6c659456d8b0e 0x61418483cb1432) (w 0x161c2b4882f0566 0x143ff89810232 0x15b40f1807911ce 0x2bc41dd881c8537)))) (q (q (q (w 0x190c23b893b15ee 0x82c70881b70c92 0x89c133866b061e 0xa6c15b8879045e) (w 0x1e44068981109e 0x15a405a80dd0ffe 0x3400281190b0e 0x1f6208cc56d03c6)) (q (w 0x7a452c429b8592 0x97417f430992fe 0x15a611c82148797 0x12d432a843b0c19) (w 0x25c41e1456d863a 0x39122c3c00d0226 0x33445a458f8676 0x19d619d8a028c63))) (q (q (w 0x38ca358c1e91495 0xc2a360c2dd05b2 0x244c263477f8672 0x172c61b47b1898a) (w 0x21ee1fb8a46900f 0x54c3fa8baf19c2 0x1894681489184e2 0x10a421e86448c4b)) (q (w 0x11fc379442999ea 0x140c64f8458916b 0x22f61bf8ba088b3 0x2462448c0d91121) (w 0x13ec43548c189f6 0x398c2528e3c90d7 0x156c45189671cbe 0x2e7c3bd8b0303ba))))) (q (q (q (q (w 0x1433685cf09da 0x4bc28c80c901ba 0x99c15782b31122 0x163c0a1412f84e6) (w 0x1dec0db82491606 0x89c44485cf8416 0x9cc09781e300f2 0x1415982af04ce)) (q (w 0x224408680c90022 0x149c24e8646825f 0x4bc1b6852b06e6 0x4be06480dd055e) (w 0x228e0008b350d61 0x20744068e5f15e1 0x4bc39d88a3109e 0x37415980b504e6))) (q (q (w 0x2302097c8910192 0x13b45cf84290c4a 0x9c447f866d120a 0x1415982af04ce) (w 0x4343a285190192 0x9cc06e84fb167a 0x1be2214c891025e 0x378447f84290b9e)) (q (w 0x4bc43584fb0602 0x9cc06e80c9021a 0x14157826704e2 0x1104215412f9122) (w 0xc0611c885284cf 0x2ba214c1e51d05 0x1dd2276c66b1556 0x12c64c885f70962)))) (q (q (q (w 0x214a2e7c26b15c5 0xfdc72f462587ee 0x1cee1ce88648df3 0x1d160d7890d1a71) (w 0x6342a08e1f19dd 0x2e9c5f4486b9a4a 0x6442e68bd3000a 0x151e2a38a169123)) (q (w 0x25f2451c12f0579 0x232a019c0350066 0x2604102874519de 0x1d1614981af04e6) (w 0x5440aa835b1331 0x233e6828ce31197 0xae415f874514cd 0x59c5ef474584e6))) (q (q (w 0x23c60898b1891c7 0xada482c3671905 0x3447848a39146 0x1ec06c813891e3) (w 0xb7c45149138222 0x338c09c49198316 0x8262948208926b 0x81a49dc2391c55)) (q (w 0x184c2fb420789f2 0x1b5e27d86d69323 0x12c2497c4f9125d 0xb6413444b189da) (w 0x13b627e886c84d3 0x18623e3c0070f8d 0x13f42c546198b9a 0x21b627d8b2c8b17))))))) (q (q (q (q (q (q (w 0x2c4a467c059119d 0x1c08149b596de 0x22e600288b88207 0x237a4c7c369131d) (w 0x3458c48df801a 0x12f625e84289407 0x27424f6cb6f13d9 0x2dbc63c49d18a9e)) (q (w 0x285e0b68b489413 0xba34dc1490d35 0x43447b402f8a3e 0x290e0868a7e91ef) (w 0xc221a9c353080d 0x172c1de4309801a 0xe8631c83a0877b 0xaf42aa846713f9))) (q (q (w 0x101e2b8818d05be 0x119e0f285cb0455 0x263a525c62900e1 0xb6c654498f86da) (w 0x23de27d88f694b3 0x1bea53fc4f91711 0x1e452146fb81ae 0x25b6068896c9487)) (q (w 0xe821dec1e50779 0x31c60943a18c26 0x2ae62b885149557 0x2b9619c833519dd) (w 0xe340aa4ae98cca 0x39b44ab84750216 0x16c257bc41d09f2 0x2bc3304325864a)))) (q (q (q (w 0x16c629585291066 0x319a222c44508c1 0xe942a344618cd6 0x2c0e033870c8a8f) (w 0x1922589caa70ea5 0xfdc3cf45458a8a 0xbd617a85fa9633 0x11fc71e84cf0e4d)) (q (w 0x2c8622785070a0a 0x264a30ac6150cad 0x189a32bcc211246 0x12f45f684bf1aae) (w 0x144c2308e8103b6 0x12ae20184aa897f 0x189e4918d150455 0x199a2a1c33b0a85))) (q (q (w 0x1c4a491c33919d2 0xb2596c6ff1562 0x19ac2308b3d83b6 0x19ac3138b509693) (w 0x19c40ec822e8c4f 0x31cc4114b558cd6 0x1666429859916df 0x36944c3820f0ef5)) (q (w 0x90c4494b8991c2 0xa6e14d87ac9127 0x2e863de82c910a1 0x261a5d8caa710a1) (w 0x2b325dfcda5041e 0x6d45614bd98592 0x216246bc18511ae 0x1f6a5efc6170c36))))) (q (q (q (q (w 0x23a647487410662 0xd325f3c61b18b1 0x2ee42634be985a2 0x8242d24bb9898a) (w 0x125c237459d8b3a 0x2fee09e86fe97d7 0xda608c3f70fa9 0x17f2609c6171422)) (q (w 0x130c5b3809f02aa 0x10744fb83bf08de 0x3aa613c4fd040e 0xd4435f43a98752) (w 0x17ea616c3e50792 0x186c4d581b9157e 0x5b44f587769357 0x1dec0048cef0026))) (q (q (w 0x20fa0b6c9ab001e 0xfcc6b84777978a 0x1a6a4d5c5030a0e 0xbec17c804b03ea) (w 0x27ae1608e8683eb 0x341208ec39b0239 0x3a8a55fc05903da 0x2d41534c379a0e)) (q (w 0x25ee4bd8538987b 0x314e3dd89251095 0x9bc7168cc70615 0x1fac2d04c57866a) (w 0x316630989948b43 0x15f2631c2c70e4d 0x365c3874c6598b2 0x5044234c67909e)))) (q (q (q (w 0x209c3934c6b903a 0x2e82413c8031042 0x1d3a639c3491a96 0x21ce3a9875710e6) (w 0x28c263cc2390bb5 0xa5c5854a3185c2 0x25464a880ae9617 0x3c4647c31b05f9)) (q (w 0x1c27e8c0e992b 0x140c6538506981f 0x328669a8d62993f 0x1692167c2cf0ead) (w 0x13840f2835d06b2 0x70c33944e18b96 0x70e16182c5164a 0x7260e480691909))) (q (q (w 0x160a653c0bd1a99 0x15f21e3c3c7079e 0x232462c8d510526 0x26d44e945839b4a) (w 0x144c27e838718c2 0x24541a44ca98b92 0x854150889c922b 0x32ae18e81cb1b92)) (q (w 0x32ce3e9850b0fa1 0x21f2618cc310f75 0x17245ea4cb58396 0x330627c8e6e97ab) (w 0x160a663c89707a1 0x184c3d14583977e 0x2d0c63083748f47 0x2114198874e9687)))))) (q (q (q (q (q (w 0x20c4673880498c3 0x335e291851d102a 0x1d1264ec0071939 0x26646cc80a70146) (w 0x174c25a499984e6 0x257266ccab10a0a 0x64c6be495d82c6 0x6ec65e4ba7974e)) (q (w 0x33464e41bb8aa2 0x42c0888b72819b 0x2cba57bc95715ee 0x2cbe6498a4303c6) (w 0x27b2385c2430e15 0x13f41b5848f0832 0x17e42108a48891f 0x1c4a524c6131322))) (q (q (w 0x29246d24c938486 0xbd617a86469493 0x19c2548c5cd1521 0x1bfa65ec15500f6) (w 0xa58fc13f163e 0x2d405d813909fa 0x5345a6877c99c3 0x29c40014ce58292)) (q (w 0x15b6375856c99cf 0x161422f879b0bc2 0xc7458685a90642 0x15b63cd856c99d3) (w 0x33a42f08df10bb1 0x10ec190858508be 0x12d41e6831d161a 0xe7451e43218b52)))) (q (q (q (w 0x176416283cd0642 0x2c3421d889d12a6 0xc862d484b5063a 0x116a1cec58107c9) (w 0x104c33b83e9003a 0x17b44d884a30126 0x1ad41cc839f073a 0x10ec41a87fb0f12)) (q (w 0x16a425a831d161a 0xe6636487d9039e 0xd7c2b3850b076d 0x1e6c25a85d50732) (w 0x5643ec85a90ada 0x20d41208789047a 0xd7c1eb8a5a86bf 0x1e6c2b6825d1272))) (q (q (w 0x1fec3c4832119d2 0xc74586843b106a 0x1f6442585a9096a 0xd7c1618acc86bf) (w 0xdfc4e0435f8fb2 0x19ec5108b268733 0xede0c98d44873b 0x260a1ebc9bf109d)) (q (w 0x213c6a587a710ce 0x1ad21ebc3d70f4e 0x140c28384cb07e6 0x2fa2209c6e108e2) (w 0x11f422d4581846a 0x30fc263445b86fe 0x1e7c08e83488bab 0x294a2f0c4df13ca))))) (q (q (q (q (w 0x18be0d5839f0c5e 0x199a364cbf307ad 0x4241e847a78b26 0xf5c3fc86cf16ce) (w 0x219c03d8c3890cf 0x2a9c427486787ae 0x25bc06d880f18fa 0x1c3c2688a1c913b)) (q (w 0x237c2818c1f103e 0x1b3c06a880f18fa 0x219e4b78867113a 0xf5c3fc8833165d) (w 0x1c23fcc10d000a 0x173453b8313025e 0x43400680050ff2 0x1fe61eb886703c6))) (q (q (w 0x219e367809f11a5 0x56a44ec13b0e65 0xb0412980b50546 0x234e17082b882b7) (w 0x25be121813d0e1d 0xbc447782c7069a 0xbc442788ef113a 0x26c6120834c913b)) (q (w 0x20c4046815b04c6 0x25415a880e82b7 0xb4415c826301ba 0x56c4b7834d0582) (w 0xc64477813b0e66 0x20c4140889d0f7e 0x210412982f1109e 0x192204ac2ff05fa)))) (q (q (q (w 0x1324562415b8c9e 0xad614688be84c7 0x56a168c0c916f9 0x156c553885508ee) (w 0x1fc6338243112a 0x2a9a44ec84f07f2 0x213c27e880f18fa 0x1c3e44e870f027e)) (q (w 0x914540489d8d92 0x302c53683770a5a 0x1db435684a10762 0x122c244880f10aa) (w 0x212409d873318fa 0x134442b8755113a 0x20c43fb84cf099a 0x141c282843508ee))) (q (q (w 0x70411347558e1e 0x1f5c3678095006a 0x3b41eb86d7021e 0xeac0318b4b098a) (w 0x13241bb886107d2 0x1d5440f870f0a0a 0x159c29789ca812b 0x25a297c5ab152e)) (q (w 0x19bc07780ad04b6 0x36c3df88670086 0x12343b684e301ba 0x1fdc3c283970706) (w 0x207c32684351062 0x1fe43eb80b5101e 0x43c43340978e1e 0x21841d584c501b6)))))))) (q (q (q (q (q (q (q (w 0x11cc2368403012e 0x141c23b880f012a 0x210429786290992 0x1d5440f866d0b9a) (w 0x1c3c282884907ae 0x113c5708906812b 0x17344208245012a 0x141c23b83d70cda)) (q (w 0x207c38785050992 0x105c49b40958eaa 0x1c3c41983ab0982 0xddc54240978b4e) (w 0x334c4e5809710c2 0x207c28284c908ee 0x1ccc23e880f0eaa 0x1c3c28388550916))) (q (q (w 0x1c3c04a83d71802 0x2c341448348812b 0x35c404bc79b1442 0x1fdc2828507073e) (w 0x215c4a98a5b0352 0x1e144188849012a 0x256427870f0d92 0x2df415e80351495)) (q (w 0x1efc16080d108e6 0x11dc1eb8925069a 0x11f440780950462 0x1c3c283848b0e66) (w 0x177442740ad90aa 0xb0411886490ab6 0x25411880ad069a 0x256727850708ee)))) (q (q (q (w 0x2fda056c0770459 0x82c69140ef8326 0xb542408ac48707 0x346c1c1830a87af) (w 0xe0e2e681910452 0x2c32236c5c91bad 0x7f41a444818c02 0x131619d893c8983)) (q (w 0x2ba271c1911145 0x252297c6f119f6 0x267c25445ab97aa 0x132c266876c8d93) (w 0x12de25b80948d9f 0x201a387cb710129 0x2432399c35d06b2 0x4c41164755825a))) (q (q (w 0x1cc405d87bc8f0b 0x1c3403387768f7f 0x13f45b581388eef 0x1fde2958dba8faf) (w 0x2523fcc4fd08dd 0x2f7c04a45fd8bfa 0x18862ef8620901f 0x17f240fc97905f1)) (q (w 0x179620185090bca 0x2523f6c54f0fd9 0x32e45e24831915e 0x73c1da85889067) (w 0x17e62fc8094839f 0x210659888371485 0x21264258c0d1041 0x2ecc09f84b30e21))))) (q (q (q (q (w 0x7f4153484f90a2 0x26043e0884f0196 0xc3c18a831304a6 0x210433588db016a) (w 0x1d443488509083 0x61c1a58231044e 0x89c335894e80eb 0x213e03d820b1266)) (q (w 0x225c427807519b5 0x2cc418783151082 0x4e203ac7fd0626 0x1ec06c884f018a) (w 0x1c03a883714ae 0x2d6437640c5861e 0x1f5c4084841818a 0x2a43fe8b670296))) (q (q (w 0x25442180c50dda 0xf0a427c25300ea 0x213c410885589f6 0x31437680a91096) (w 0x197c32c8858909f 0xdfc408892f0992 0x336c4c9806307d6 0x10a41d585a7041e)) (q (w 0x210c42788071842 0x1bb413680750a2e 0x83e4208315018a 0x2cc45bc85331485) (w 0x20dc03a820f018a 0x13ec5f940758626 0x83e03b89da818b 0x25232cca5d0129)))) (q (q (q (w 0x31145d34841981e 0x19ac0038d9916d2 0x21da427c51309fa 0x12fc148877506d6) (w 0x624289866b195e 0x215e27e846d16a6 0xb9a313c1db0c4d 0x170c5d187a30036)) (q (w 0x2b945748663041a 0x14941ae866b19de 0x91c50b45c389fa 0x1252433c66b0492) (w 0x335442344958cd6 0x134c2d9865290d3 0x16ce1998cee89a7 0x69c12e82c303e9))) (q (q (w 0x13be03384ee83eb 0x25243bc5131825 0x177c13e441d883a 0x9ae135809484fb) (w 0x252137c26f0129 0x186c04a46178c2e 0x17de2fb80948c37 0x2522fdc5fb0129)) (q (w 0x177c31145138a26 0x225e44b80948c47 0x25228cc5df0a31 0x17d404a45f18be2) (w 0x17be2f780948beb 0x10aa13dc5df04f5 0x184c04a442b8bbe 0x106620c80948c27)))))) (q (q (q (q (q (w 0x109220dc41b0129 0x108c04a44258bbe 0x108621080948847 0x2522f9c5f30129) (w 0x9dc04a427384e6 0x9d613a809484ef 0x145a44ec8c50129 0x177c4b245178bbe)) (q (w 0x23164e48094915f 0x252477c9870129 0x287c04a492f92fa 0x21c643880949267) (w 0x25249bca3f0129 0x216c04a442d885a 0x24f62ef8a1a90b7 0x29ba4a7c9a50129))) (q (q (w 0x1dd404a49658bbe 0x1e4e3c980948eeb 0x2524b7ca250129 0x2cec04a49799622) (w 0x261e5b9809492fb 0x23e24d2c5df1715 0x2f0404a48f98bbe 0xde01b80949383)) (q (w 0x2524e4c5df16f1 0x177c5d249db971e 0x287660180949437 0x25250cc5df1431) (w 0x238404a4a1f9666 0x28965fc809491c3 0x25244fc89f0129 0xa7404a49df93be)))) (q (q (q (w 0x28f667d8094853b 0x25251fcd070129 0x341404a49b99372 0x295e561809494a7) (w 0x25252ecc2f0129 0x356c04a4a6f952a 0x2a1669d80949503 0x252535ca6b0129)) (q (w 0x34a404a4a9596d2 0x28de51b80949587 0x2523cbc7970129 0x255c04a4ae199fa) (w 0x2c466a3809492af 0x2b7a593cd310129 0x369404a4adf8bbe 0x232646480949667))) (q (q (w 0x252508ca110129 0x373404a4b3b9b32 0x2d4e6c380949697 0x2525b4cd910129) (w 0x177c56e4b719b56 0x2dce714809495bb 0x2525bcc5df172d 0x388c04a44398872)) (q (w 0x2c262ef8b089717 0x39725c7c5df1ca9 0x15cc04a4b978bbe 0x298e53180948ae7) (w 0x74233ec5df0cf9 0x10bc04a41d18bbe 0xae2ef802a885f 0x2023adc5df0eb5))))) (q (q (q (q (w 0x103c04a40818bbe 0x23de2ef88f6881f 0x25245cc8b90129 0x2bc04a4a07940e) (w 0x81e1038094815f 0x25202cc0590129 0x37ac04a453f8a7e 0x29fe53f8094974b)) (q (w 0x2525e0cc2b0129 0x311404a48fb91f6 0x1e463c8809497ab 0x2525efc5df1ba9) (w 0x177c56049819302 0x2fa671380949583 0x2525bbc5df16ed 0x264404a4bf79ab2))) (q (q (w 0x6e60dc80949323 0x252472c8e50129 0x177c2754abb9576 0xe3e1c7809489d7) (w 0x252041c0830129 0x177c1844a6794ce 0x21ae43580948613 0x252258c4b10129)) (q (w 0x1d1404a48cb9196 0x233e46780948e8b 0x2a2a53bc5df14ed 0x233404a4a8b8bbe) (w 0x99e2ef8266919b 0x252019c0330129 0x177c47146158c2a 0x2ee62ef8bb891c7)))) (q (q (q (w 0x2525dfcbbf0129 0x150c04a4bf998ae 0x15f62be80948a87 0x252601cc650129) (w 0x254404a4c0f984e 0x2f9e5f3809492a3 0x2525c4cb890129 0x2afc04a44bf897e)) (q (w 0x304e62c8094957f 0x2520b6c16d0129 0x235c04a4c27986e 0x2926524809491af) (w 0x252615cca90129 0x2bdc04a47a38f46 0x2d0e5a1809495ef 0x3272617c5df19ad))) (q (q (w 0xbd404a4c378bbe 0x3362ef80cc85eb 0x2522c1c5830129 0x13d404a4c39998e) (w 0x46e2ef811a89eb 0x252247c48f0129 0x32dc04a45df9332 0x30fe66080949333)) (q (w 0x252236c46d0129 0x380404a452f8a5e 0x173e2e78094988b 0x252427c84f0129) (w 0x170c04a485790ae 0x25643b80948b87 0x5642b581f910f9 0xf4c1cf86b70db2))))))) (q (q (q (q (q (q (w 0x1fec3c48c790bba 0x15420fcc239106a 0x19ac3bd8cef0a4e 0x76c098822e87a7) (w 0x1f522b5c1910cd6 0x76c3fb47fb910a 0x6c409f803e90ef 0x28404d800701d6)) (q (w 0x26c1d4403f855a 0x38e4324827d007e 0x13f4239403f85c2 0x2945f780128137) (w 0x2bac15f82df05b6 0x296069800d057a 0x16c42f9877f19e5 0x88c3788b1113b6))) (q (q (w 0x61c2da89670832 0x1c4aa8a8b08ee 0xd44da8c150222 0x1c120c3c00509fa) (w 0x10c40d8cc0b0486 0xb041a6834911e6 0xddc014809901d6 0x125c4c784730c12)) (q (w 0x36c2da8cb90286 0x305408885cb0b9a 0x312c304422389fa 0x50c24b898f048a) (w 0x305408885b5000e 0x88e11185cd09fa 0x88c4fb84970285 0xd32111c4fd0b6a)))) (q (q (q (w 0x3ac1608e250362 0x220c23b84730052 0x32e42ff8099193e 0xdbc2158a248053) (w 0x172c33289ff0606 0x11cc1bb802881d7 0x1c0758c9f08ee 0x13242e585cd0016)) (q (w 0x129c4fb40299852 0x32e42828cb90052 0x36c2da82230286 0xa627e8c150222) (w 0x3074146830715cd 0x2a1c11340eb857a 0x2c42111c3070363 0x2f94004849f0856))) (q (q (w 0x38fa13ec007118e 0x6fa13ec27d1852 0x75c182827d0076 0xbac0fe81b1043a) (w 0x1bc42da857501d6 0x305408885cb0b9a 0x36c014813f030e 0x11ba075c4fd00f6)) (q (w 0x27da0d8c6390742 0x6c413381bf0c7a 0x6c60038be311c2 0x11dc3f084ab08dd) (w 0x6fe61485030a0a 0x11d401d83890361 0x23843d582670012 0x75c18281bf17c6))))) (q (q (q (q (w 0x1bc40768007043a 0x2201dc5cd0b96 0x31041238749160e 0x16d401d82270616) (w 0x61c2e68c150222 0x4fc075807b1776 0xee27e80db0052 0x1fdc0048c330c85)) (q (w 0x89c62082470e92 0x30545dd803b060e 0xa409f81870b9a 0x3ac27e807b01b6) (w 0x307416082228053 0x30540c38029057a 0x29c427e807b01b6 0x287c569830e8053))) (q (q (w 0x17f420184ae8077 0x1bbc46a83b101da 0x54c0aa81111842 0x3ae084810d0052) (w 0x3745c38da3169d 0xc5407581110102 0xa427e8109021a 0x54c18584fd1802)) (q (w 0x434014810915a6 0x13f409988dc81d7 0x4cc60083f48267 0x4ce075802909fa) (w 0x2e1a0c3c4fd1835 0xc540998c051b46 0x2d3c075835b0616 0xa4084810d030e)))) (q (q (q (w 0x2e1c16382a68363 0x4cc60281bf816a 0x3ac1ad81b104a6 0x4240868187169e) (w 0x167c15341338052 0x17f405a8b87058e 0x4cc0e0830711ba 0x1bbc46a80ed09fa)) (q (w 0xd6c0aa81111842 0x4340c38b4f01d6 0x1562075c0290212 0x1aec16385cd1296) (w 0x237428580b5170e 0x7040a8858906ae 0x3ac27e83b114ee 0x4ce0148155053e))) (q (q (w 0x4cc3b88c1914ed 0x4ce14f80eb0052 0x94c0a981bf11b9 0xd6c0a841b189fa) (w 0x4cc0d883130bfa 0x4ce014815501d6 0x7943998a771871 0x3ac01481330dde)) (q (w 0xa640594133853e 0x2ac07384470242 0x377438940e788de 0x308c602412196de) (w 0x11dc32341b1844a 0x6c60d8866c837f 0x4cc06a84fd0272 0x39a099c02901d6)))))) (q (q (w 0x35413b8a1f0842 0x61c3b040e789fa 0x4e401481b0843b 0x87407584fd01aa) (w 0x14ba099c0290266 0x48c59789270cba 0xa420e88c11aca 0x13f446d80790022)) (q (w 0xc3c189817b1392 0x6c6075813303c6 0xaac37e84b30f79 0x4f4520822702de) (w 0x236c05a8079124e 0xc3c18a831304a6 0x3ac099817b03c6 0x14c4fd0052)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14362787926),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,96217066496016),(13,14966702233),(18,14362820694),(19,109962371203209),(20,138552895037615),(21,8191336271652905345139),(22,71939572589096243238879400),(23,277330306866150144393750085666),(25,896319142465953906),(27,9187577556224219463794),(28,1139547610761617589),(29,58639839069350577686233202),(31,42041886221535592520729387290466631795),(36,103916131229862),(38,7301964596777753263759890567290920),(41,71938244396500788295458962),(44,846779546564911218),(50,56630217678855),(56,1117019166324744326),(58,74961887160650264221007992),(64,569519521498012310903213572211),(65,4949472510749969303799839336030322),(66,1548473),(68,7718191139),(74,1121525515335147634),(75,1012672735236750122826550542370),(76,134700644655253),(77,118761685827734),(78,954879131560116373),(82,75264044810563227898503310),(86,1071953480082833553),(87,121510666362994),(88,1135026962529230864),(98,15772377263),(102,6863013050369298194547),(103,71939757254709658328088714),(115,968376734557823090),(117,118210050777243),(119,8671010148973494280327),(129,8486344547653704138899),(130,284756435575738605669514952710),(139,136351656902704),(140,102816619552880),(141,950359589014364275),(142,136128234695661932878741025752085136908314),(143,34155844162791870029905949),(144,9298212975318850830350),(149,7932942225992777425031),(151,1121499123834839191),(153,118210050777226),(160,59380809293866),(162,80273610948643),(165,4243233078744281964594),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(172,14905419600110310195234),(173,136904768684080),(174,873793445264703622),(175,873797843311214726),(182,5132014196880713635240889820708978),(185,68727060783163),(189,968374536943911051),(191,10846928735012546469894),(192,10847144907794660253702),(193,10847144912192706764806),(195,968374534997622918),(203,819750800968704134),(204,120409141239978),(205,1035923583082487942),(206,1035927981128999046),(210,891353100192596835057327996998),(214,121510397894811),(216,120410953179311),(220,16376160370),(221,9150657044280012906662),(222,128103306305670),(223,1121530463204606041),(225,960671695807917995167299452962),(226,2170465435547780508135207559380998),(228,463903200903553035),(230,6789226060327208894534),(231,58830449238027),(232,6863017558368448749683),(233,1548344),(234,10994736881380184383498),(240,2271877479334687806636249575604240),(245,837765199746654346),(246,1053937981860438154),(247,1053944578930204810),(248,1053944579064422538),(250,2332739577933629964770504813715502),(252,337580048697650298455405906063481494691880),(254,136351656902713),(259,990912328974811250),(260,130304208887976),(263,986384535997563025),(265,130845172359183),(270,968354193495605302),(290,1139547610359202005),(294,11879694480),(295,9187519002281500024982),(305,1139477232420061240),(306,14352080331592878678034),(308,100617461899411),(309,100617462112370),(311,102816485367922),(313,102816619585650),(314,100617327632498),(315,102816350888050),(316,950361788171845811),(317,819754100241612915),(321,112434676557185976996888658),(323,648596970684858415),(333,1116994974383554617),(334,986407080079450226),(344,5050894465311299362994449282572462),(346,8523229028602338467990),(349,824256598410469415),(359,136347495137296),(360,1040432681274695833),(361,8120508433),(374,3758481425),(378,616567892599378012461369319538),(384,138546787000367),(388,8670811987839701573747),(399,136905572950073),(400,170161124172583240076407416432733221945378),(401,8191300226913437425753),(402,563013732276854829),(414,8120664119),(419,62126433959983),(425,2332724718724998253256490438705158),(426,66528037625904),(431,74962034730071763123576887),(432,14794739153262386675778),(435,78621994311760),(449,69823841746828046554751146),(450,168800160858396484364908356664655144878146),(453,70730204047590304023756826),(455,8338932741693915963506),(456,126457260597382),(460,56630687752217),(462,123617277191998415179104281),(473,247615514129579596624601300998),(475,1071983716652630151),(477,8634076146574324023435),(478,9298217483319410811034),(480,119860459298954),(481,8634076146023963771018),(483,58830449418317),(485,517946396431958042),(488,1058448728716075162),(489,69823694141348060060778662),(490,15052993573043837698114),(491,1139531660124676121),(502,1135011022027235484),(504,50032745603101),(506,71939572589095693147291782),(514,16617195864489124568339110882378334214),(515,1121523315976364201),(516,14563647579),(519,68916852360312683276427378),(520,8597223194669492920470),(521,1837523629655998489),(522,1139544861915447469),(525,120410819158130),(526,120410953375858),(528,118211661160562),(529,120410684416114),(530,981902380739747955),(531,981902380739747986),(532,1062978719843836079),(533,981901281160478835),(534,8670915580528077717550),(535,1017933924591100018),(536,138548935000125),(540,1058472919582482546),(546,8634112174271494750222),(550,9335079425928473149594),(556,8191340741713736687638),(557,66527366406166),(559,68723436568618),(560,8670974137219241312424),(562,7545932871587363591546438876299346),(563,1058448728581857422),(564,8191142584434073731222),(566,8671010163816297185394),(568,15052993573043099418649),(576,4612231017211802509372),(582,2434136767347830231678982132613144),(583,1121522765482598514),(584,9187523502580377649304),(586,8523400165387843002538),(588,9187505488733100589209),(589,12214534198),(594,68727060914280),(597,116004651491354),(600,1099002568859426930),(601,7583793169),(602,68726725247035),(603,9335174026812032729202),(605,15435874392),(606,8670987650767372279981),(607,5030619483347772706353516765315186),(608,136351656902716),(610,1139531664554434669),(617,563013732679770189),(624,129205167054904),(625,9187518983037966016687),(626,9335079443522806939842),(629,69823362077433436214272115),(630,986406528176316550),(631,8486322008206566809615),(633,7583932464),(634,8191340775807120490610),(640,8120926281),(646,1135043460169924701),(647,194621209362531),(648,194621209395299),(649,129208120270962),(650,15705358563),(651,15436898419),(652,15705333875),(665,1117024111509758086),(671,68915708536074926610923634),(673,76471716269595242729095282),(674,9187555036026388283559),(675,15637995687),(679,130857454854339),(683,1121523314097250473),(689,102814740168732),(690,544992186337779753),(691,58830449516621),(692,62125561430054),(693,8671010168765240697005),(694,20771621605576233810990787261303758882),(697,626472923849565622568469332082),(699,128108541313192),(700,136355079848104),(702,76473745596093685287944306),(704,3154452505),(705,1139547609688113266),(707,8634076146022420430995),(709,122603130503197),(710,120409074057386),(711,139100771664029),(713,15906463915),(716,1135035763588562958),(717,8670992143371883397274),(718,8781708649256550039720),(720,71939794188740649901441162),(725,1058472919313989746),(726,968358592347054160),(728,1139536614437609586),(729,8375673092609590755485),(731,277331515939561726010775109666),(732,307042076882487431396084695084),(733,901257829432726517331750387754),(736,8781708637711677890730),(737,42041886290872627686137295575790714994),(738,130307833036971),(739,9298230999068712468650),(743,824258247879999602),(746,8191340772504491393038),(751,8338910223695779127410),(752,309515235402075895101768572954),(754,97863179329587),(759,134705409843314),(760,134705409581170),(762,124808731189362),(763,134155586912370),(764,134155586650226),(765,134154512908402),(766,124258908258418),(772,1121530463070650568),(773,94011465785358),(774,13724918087124272185396),(775,112434676561689027270869044),(776,13724936103172250435636),(777,139104933027954),(778,75264155639667351533183090),(779,136905640812658),(780,1040428282691068039),(781,139104664068210),(784,9335169523759611019379),(785,1117027411990839411),(786,16912449617),(787,76170997623372407459143853),(789,6899884008966661201934),(791,277330306792439746886575341625),(792,824242854582894678),(797,139104059367485),(805,1121523865061097589),(807,1515568),(811,71939757254718454488228009),(812,842266599142613106),(813,128649974218776),(823,14351864145614343323654),(824,71939720181062681064751242),(825,14315123789751604543522),(826,139100771729565),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,8523233532751855820915),(831,3186959),(832,3350807),(833,3186971),(834,47834259185689),(835,14647165183078376472610),(836,14794739135668052885538),(837,1071985917487882413),(838,3187043),(839,4827693863230753725883793372717190),(840,3186983),(841,1810512),(842,3350823),(843,2150183023526277184971203076702218),(844,846779546028187787),(845,262473513392659557448776220682),(847,626472924144776597936163848386),(848,1139547609419415733),(849,963869287847886934),(850,614054529363309102598229131288),(851,3350841),(852,80273610948709),(853,968382781602865235),(854,3187015),(855,14647165200672710262850),(856,129205234262155),(857,481941791085092944),(858,15052993570294320398402),(859,14942313105852063088706),(860,3959816237),(861,1035908187906162790),(862,1777777),(863,2150183033198864495656684560629826),(864,8043613682685285965914),(866,3187027),(867,1121523865060548665),(868,2028468768838557370937257641525254),(869,12416163899),(870,120960977551514),(871,14315123812294747291714),(872,80273610948720),(875,120960977551547),(878,16617195862012337758510142966942851078),(880,745549),(882,702641815480746012),(886,1116972981198831736),(887,1053922586415644778),(888,16040878255),(892,117657945448529),(893,8486502191233452327059),(901,1053921485226065969),(903,1017933926738837618),(908,684627416971264024),(921,129205704024239),(925,297137347494756763937762803746),(926,517970588104065111),(930,842273745968218226),(932,8597218688323166732438),(938,122608097370293),(941,7785363769252576936051),(942,67101803149186385772101766),(944,819735405792378934),(946,837749804301860922),(947,846779546229489707),(948,84121029050456),(950,14315123807345938333762),(952,981864992377716826),(954,9003029041347177382002),(955,8486150853831225376815),(957,1026919683100868776),(961,3959881757),(962,1071979318673268902),(963,58830046847058),(965,1253464),(967,1135006073687965820),(968,9335174024059965218930),(969,1121515066753458290),(970,121510666248348),(971,8670816494190054449266),(973,15089945614031377539106),(974,297140974714950986839901093940),(975,8389263389),(976,1026942225639629000),(977,5132066192780362879432480383238258),(978,20771621605574722358532351492748804162),(979,1139531665628430507),(980,138553096085597),(981,1139547610627408053),(984,76170517976490847184847002),(991,819738702582046743),(994,1253457),(995,1035948325248360595),(996,1117010367815032890),(1003,1035946125889323158),(1008,14630469713),(1011,2454431560583041301546289728946210),(1012,68727262109755),(1013,121510666264714),(1014,130857454559334),(1015,579393721486876025016562384936),(1019,134702188298408),(1020,118761685926038),(1021,102265051283517),(1023,102814740168816),(1027,1058470170803527855),(1031,1103481422830567538),(1039,16616688734915927820970547124394606598),(1043,9150566962936650039386),(1048,1139547609016713330),(1049,79171750125582),(1056,1035946121862733938),(1060,9150639022727563444238),(1063,4766938252561950457015919296176242),(1066,1053962723422060682),(1067,337599158784320571014081258056686817558642),(1069,986407080079966322),(1070,13429788191944845393964),(1071,56630687907854),(1072,7583907910),(1073,136347495514182),(1074,297137347494716231541116469282),(1075,68916999776635988869259406),(1076,1117021365884239977),(1077,75264155689190452209442930),(1078,120410617757883),(1079,136349643309145),(1080,1058473471284658290),(1081,9150620974243925131292),(1082,126453501706321),(1083,9039963040448148496552),(1084,1058448728514674830),(1085,7584014361),(1086,463901001410535466),(1087,828762948495417479),(1088,7583760431),(1089,119857237327965),(1090,85769423659067),(1091,130857723322563),(1092,58639839069354977142194310),(1093,1058467972988493963),(1094,481917598943272974),(1095,8120885328),(1096,69823804974938738677637293),(1097,544997683292143633),(1098,66528037437488),(1099,7158178972145177116786),(1100,118209782169742),(1101,66524144877606),(1102,9187451427393482580082),(1103,76171477238698530483658866),(1104,981853445559246938),(1105,1121499123901980838),(1106,8523395679932774670486),(1107,15704342609),(1108,139104596893867),(1109,1044962122311065775),(1110,1121523864993988761),(1111,9298280537014675341427),(1112,963850593868234838),(1113,1134987379708313724),(1114,684626314170916880),(1115,9187505488733838868674),(1116,968376736503914610),(1117,16980418780),(1118,517970588104056854),(1119,1040432131183337622),(1120,120960977617083),(1121,1117010367546597430),(1122,8670811988389457387634),(1123,16980418748),(1124,1139547609419415666),(1125,56524034345510701504708722),(1126,15369388146),(1127,6936818045460558168178),(1128,999919526350078094),(1129,1121496924475826326),(1130,102814740168794),(1131,8670811988390866919538),(1132,999895334879674507),(1133,999901933358727307),(1134,122060220686486),(1135,8634076146022420242579),(1136,1139547610090455154),(1137,9334894774494520754291),(1138,1139547610493419634),(1139,1040432130981970062),(1140,138550948626493),(1141,1071952929991278652),(1142,1035930179346415677),(1143,1139547610761887858),(1144,76473192153242926384005267),(1145,1135035759427665981),(1146,130857387450534),(1147,66195625441946407068024947),(1148,6863013045421294633075),(1149,563012631691485213),(1150,8781492448984833335435),(1151,16711983288),(1152,102816686727315),(1153,5132029044302060292531397067882630),(1154,71939683238031634981380176),(1155,62129319895114),(1156,136351858475181),(1157,8486484158686758821927),(1158,102816753819802),(1159,8633918497494601515146),(1160,140212951860149181358312424294993061101578),(1161,8191340759862054609031),(1162,136349642883127),(1163,116010826260627),(1164,1121499123834757255),(1165,122056126611479),(1166,463924643527843887),(1167,1071985919098314891),(1168,139104597278893),(1169,1139531664554606765),(1170,8120623152),(1171,5111635216467800335646038409986182),(1172,8523395679932774801543),(1173,62129386684433),(1174,136352528539703),(1175,842273746773524594),(1176,139104060407989),(1177,1121511768218574962),(1178,8191201148271659737230),(1179,101167351881842),(1180,517946946456313882),(1181,1053944570674798635),(1182,1040433780785995891),(1183,71939498793112749145948328),(1184,824241198402494478),(1185,122060489121946),(1186,12416065583),(1187,66528037437487),(1188,9664077871),(1190,563012083009683516),(1191,626472923923375135006473601138),(1192,995413728706117746),(1193,563012083009585200),(1195,8412701704137785655410),(1196,999917328870744214),(1197,999919527894032538),(1198,12148154512),(1199,851282596235452572),(1200,8781523980229539086392),(1201,136351858401432),(1202,67103500542410331765948531),(1203,138553096110168),(1204,4612231017210057261081),(1205,136903694032953),(1206,9187514494831434252441),(1207,76472675608380615521681522),(1208,1053958323832209555),(1209,66523607801873),(1210,7584047133),(1211,8486502173640662081680),(1212,74962071826278523992588402),(1213,6789226060327276044358),(1214,124259378307186),(1215,129205167079563),(1216,842273747041992818),(1217,7584186415),(1218,139104060383445),(1219,68312389450507019835555954),(1220,1103503417425625244),(1221,119311374540934),(1222,9335110969269954388122),(1224,1139547610090717298),(1225,1058448728514699406),(1226,136905573990569),(1227,1116976828280856591),(1228,100616455217266),(1229,563016481593032760),(1230,68725584314442),(1231,247615514018863101733507317766),(1232,1067475172176052429),(1233,9731702808),(1234,569508639874179046496250413171),(1235,8389066781),(1236,120409141239986),(1237,1837537374155505730),(1238,3691380761),(1239,1004402780179947574),(1240,7583760425),(1241,7584055384),(1243,76171108344353298612043910),(1244,1099002566443196530),(1245,62129655570505),(1246,8412544060560386654376),(1247,925788),(1248,9335174021861613166706),(1249,3154460689),(1250,544983388365709337),(1251,8781695141208057888968),(1252,6899902034917157068915),(1253,7584186472),(1254,1117010365533347869),(1255,128648967929870),(1256,8781695141208057913558),(1257,1071983720075436198),(1258,117570471157442691406618630),(1259,68727060422685),(1260,1810520),(1262,76473192009122789901680778),(1263,8671014676764995158130),(1264,56630755123222),(1265,463919145969704985),(1266,8389328925),(1267,1040432130579177622),(1268,8389353560),(1269,118209782366265),(1270,8486502191785355919560),(1271,517964540790104090),(1272,2312442299146564760276648040136722),(1273,9298001285247925452954),(1274,544997684231815238),(1276,1121530462130856089),(1277,109413756493959),(1278,1121523865061089449),(1279,1139544861848600780),(1280,56630755123282),(1281,76473192009125538680750227),(1282,120960977617098),(1283,124255217016946),(1284,8597218688323234226386),(1285,8670969634721743126733),(1286,134698563764284),(1287,16643981404),(1288,1121520564311597170),(1289,1810545),(1290,15772475614),(1291,71939498793112199188775054),(1292,76171514150199426809127027),(1293,569508639874179046496250486899),(1294,616562452064250361556197621874),(1296,15089999657227509891106),(1297,1949915),(1299,68727060914223),(1300,8191340772507713495179),(1301,2028456387322249135360833805762570),(1302,124806851911818),(1303,119861331779735),(1304,1121523313090437255),(1305,1053937981860438159),(1306,8389533787),(1307,53801811172330366824841242),(1308,7584186385),(1309,981886983818403975),(1310,1099002568590942322),(1311,842274297670066290),(1313,8781677102617205268619),(1314,8523395679382683443335),(1315,5839126553),(1316,626472923849592661209804882034),(1317,1035949972367917177),(1318,2028466291749552949036331521163270),(1319,247615514129584102970457473038),(1320,134697892724818),(1321,846779546565165170),(1322,8523395679932774531207),(1323,842274297670320242),(1324,9335174024060367970472),(1325,563012083009781840),(1326,1139547610761625714),(1327,999917324843294803),(1328,136903694680181),(1329,9335174024060434964594),(1330,58639802162356030840946826),(1331,846779546565034098),(1332,901257829432717505183217172523),(1333,1121511768487010418),(1334,12027736550504988753992),(1335,1139534962686836850),(1337,12214566966),(1338,9335079443521531822237),(1339,6899902032168378056819),(1340,563013732679901276),(1341,15704342620),(1342,999917878961135687),(1343,571997215002210520882378014834),(1344,1098993770350174322),(1345,307045703955184262902748741698),(1346,1139547610493157490),(1347,1450040),(1348,48384350699527),(1349,981904029939548275),(1350,1135043455740772441),(1351,9150404814659709632569),(1352,1040455772025577647),(1353,8191327264457341984921),(1354,8338874179505261527154),(1355,6241755206),(1356,123615616849935886723506194),(1357,102158438020457321854566470),(1358,136904768422032),(1359,517972787932651562),(1360,7584153647),(1361,134697892593714),(1362,15772475607),(1363,925784),(1364,102158511920029105136517204),(1365,999895334879699079),(1366,78618302996522),(1367,12175328519692197920838),(1368,8389091376),(1369,1121523315305160857),(1370,1071953479478657070),(1371,94017841135663),(1372,1121524965713928361),(1373,5132066192780547351371318876627058),(1374,134704335314994),(1375,70729097265501268822294642),(1376,579423041849184339849221587059),(1377,986406527370879090),(1378,1139531660124684344),(1379,9335151500564874297500),(1380,13282196222757367775281),(1381,1515580),(1382,8389091384),(1383,1712220),(1384,589328374371474593181169139854),(1385,7158178969948368552070),(1386,3691323409),(1387,1139539913106481325),(1388,1139544860908806325),(1389,1139547609687875765),(1390,6936818044912748806259),(1391,1062978718233084019),(1392,1049459124130234482),(1393,824258249557745814),(1394,1139535512979595432),(1396,9335151504415446753448),(1398,968376736504135827),(1399,66528037503032),(1400,517963990832963606),(1401,1026919682966642856),(1402,102816619602077),(1403,69823878784448974503985266),(1404,1139539913106366621),(1405,1121523315305275561),(1406,517963990832963654),(1407,571996610686293628677475680278),(1408,517963990765748250),(1409,79172353777679),(1410,111608014364759),(1412,623997043918442713819720876147),(1413,139102986379445),(1414,563013732679901244),(1415,1139547609688113333),(1417,10469703708),(1418,999917325112164487),(1419,100066094661648),(1420,8389533725),(1421,563009333223710749),(1422,58830046847002),(1423,102264849793082),(1424,1135026963066052688),(1425,8120664089),(1426,14315123789751940145186),(1427,9003065053099081228402),(1428,3959857177),(1429,14905419600110645796898),(1430,1135009370342817808),(1432,102816485294234),(1433,1139547609687883890),(1434,12684501039),(1435,1139531114798727325),(1436,50033282228250),(1437,8338910223695174844530),(1438,589330491578065396123341004968),(1439,1035927977369919527),(1440,1058449279075868826),(1441,71032915325061543570718834),(1442,120406792102030),(1443,981904030141407378),(1444,4766935776681871868239871544254632),(1445,9335174026812368273522),(1446,58830449500202),(1447,842273196279382070),(1448,8670987650769452613770),(1449,8191345281054136230002),(1450,70730388533078430749868174),(1451,1040428282691272873),(1452,103366643761299),(1453,626466576841461225469494444186),(1454,69823878784448976383066262),(1455,1135011021960085660),(1456,9187505471138766872729),(1457,6899906535768877908119),(1458,981870490338172944),(1459,873796744135131270),(1460,9187537021625127215218),(1461,8486502191235264069775),(1462,8486502191235264069766),(1463,1135035763588563019),(1464,539806541559686229030786383986),(1465,124257498996850),(1466,136123914136696357036982884273683326713862),(1467,6936818046562150465651),(1468,9335169523759611011187),(1469,68727060520977),(1470,1040432681274695830),(1471,71938244391981243870298246),(1472,71939609680754869359984774),(1473,3959816221),(1474,8781690629910171271334),(1476,626472923923406661850783613042),(1477,8412719699296049758322),(1478,837732760126152755),(1479,569516196250901509626647462003),(1480,4280162589091381600311),(1481,15369437304),(1482,517946396499173414),(1483,76171477274750962304417842),(1484,62126098341913),(1485,123616354638624696366809105),(1486,136905573990457),(1487,9335079424828693086347),(1488,136351656575033),(1489,71938244450550581296488621),(1490,9335110950026084720754),(1491,9150657044280012824711),(1492,9150458859502760444038),(1493,120410684416142),(1494,139102919409821),(1495,100615448510550),(1496,16643981400),(1497,963870386017198219),(1498,6789090952341407989849),(1499,873799495061913738),(1500,67103463626397585247453299),(1502,139101979648157),(1503,1139547609687761010),(1504,107214867447922),(1505,463901001410535438),(1506,56630687957006),(1507,824256600088977543),(1508,999901931882307726),(1509,97318323159193),(1510,873797845257437327),(1511,532370438769445160685260710023),(1512,102816283992218),(1513,8781690634858845749382),(1514,9187537010630480781426),(1515,75263860392666485421891753),(1516,68727597391927),(1517,1071958427885191337),(1518,74961924229805188339589286),(1519,1044962120431878259),(1520,995415378779332754),(1521,1139544861848338604),(1523,1139531664151781490),(1524,68916815462319288170643570),(1525,9187478466036227055766),(1526,1139539913509036205),(1528,8781492448434943377550),(1529,15772401839),(1530,833262149740863630),(1531,76473745587107379573063794),(1532,76473561083635644623134834),(1533,102265117949968),(1534,1116978479696125980),(1535,1117012564556595289),(1536,15503966383),(1537,76473745596113477034147954),(1539,981886983817895994),(1540,71939572602610340723024042),(1541,58829979648070),(1542,58829979648014),(1543,71032509456158976296632434),(1544,12482912314),(1545,1139547609419292786),(1546,999917326521548935),(1547,118209245298823),(1550,968374537145409671),(1551,720913),(1552,8670987648018593210506),(1554,968374534997680271),(1555,69520134538887693346193522),(1556,138553096110173),(1557,8671010164368401842290),(1558,262473514905490751869279600710),(1559,119861129666661),(1560,8634112154473641828406),(1562,1139513522210095274),(1563,6863013050369096867955),(1564,581890458266250536891381235826),(1565,8781708627814932406441),(1566,83016886444082),(1567,986406525491798130),(1569,1040432681274704047),(1570,1121515066619011186),(1571,1116992772810154000),(1572,76473561164692741804105885),(1574,1067475718978773158),(1575,71939720181063231424790694),(1576,8781704123665549222057),(1577,1117021362663014448),(1578,968380584526274698),(1581,75264044968212307621019794),(1582,15638143161),(1583,486447590205251631),(1584,1135033560404377661),(1585,981868287690743863),(1588,517972787932479526),(1589,1053962167089201194),(1590,136353804386393),(1591,117657945710681),(1592,468430991934283823),(1593,136351656149039),(1594,67102135172563114608607318),(1595,5839069206),(1596,62129655382063),(1597,1053925882802675799),(1599,1071953480082833547),(1600,12148154542),(1601,1071984816164249742),(1602,463901001343385614),(1603,968376736503939206),(1604,9187478466036227449016),(1605,846779546430816403),(1606,103366643851411),(1607,32438411829274),(1608,1044952773643403353),(1609,1134986279256989745),(1610,50031738830877),(1611,12214476854),(1612,119311374590104),(1613,56630687686673),(1615,119857237590104),(1616,68915671624572380950765718),(1617,517972787999858726),(1618,138548129792081),(1619,391845606865551379),(1621,4612167936026800947247),(1622,103916131229846),(1623,130857656164570),(1624,138553096110160),(1625,8634112156672665083962),(1626,3948067134974747607087),(1628,1179729),(1629,9187577528183787217046),(1630,589330189235948041871939485834),(1631,873798944500670602),(1633,9298276032309361516649),(1634,1116994972370542650),(1636,71939757268233651349733548),(1637,7158165463547801387146),(1638,71938244428025984411877514),(1639,1121523862846480534),(1640,8120926295),(1644,68727060791355),(1646,13087727702),(1647,1035946125889290374),(1648,6715308475241908609047),(1649,103366643605651),(1650,15704219683),(1651,15973400662),(1654,465521978879489530049099808910),(1655,124806650757288),(1656,8412557571359201657000),(1657,1026919682631073959),(1660,544999334170386488),(1663,8670969634171383144587),(1665,9187577548526832779416),(1668,68915671629080378624761991),(1674,9298230999068712509610),(1675,8781492448434943303822),(1676,968375087236792467),(1677,1040432681274720431),(1678,56631426211878),(1679,1040449723772100783),(1680,517946396499173398),(1682,1121521114201645228),(1683,1139513522210095258),(1687,810742502202212376),(1689,1053941280395296874),(1690,824254950418882710),(1692,1026919682631098536),(1694,69521278372129897467019322),(1695,8043483057952845250653),(1696,1035926881885814886),(1697,9335174016363987919017),(1700,1139547609419391129),(1701,7583793199),(1710,8744797145060078903469),(1712,517972787194454103),(1714,15369650290),(1715,2434178864865948503441732438204450),(1719,68727060914224),(1720,15053106169082238533698),(1721,991305),(1722,6863017558368784269427),(1723,16617236431784211581225751566692401181),(1724,10847144907794660253719),(1727,1179736),(1732,8781708621766947094667),(1733,8781708649254805168267),(1734,8781690634858845749391),(1735,8389353552),(1737,1179740),(1738,563012083009732650),(1739,7584153617),(1741,37782879880570133077647386),(1742,68727060783121),(1744,8388845585),(1745,4026982425),(1747,9664167983),(1748,2292159898610926742703633380810786),(1750,50033282474013),(1751,112434676557185976996626482),(1752,10884029392041627942946),(1753,139103590629532),(1754,138548934541359),(1756,309515236398254127625273671714),(1758,1135007167763120182),(1759,6107562013),(1760,68727060521007),(1761,13060808272824979218470),(1762,120960977617050),(1763,68727262109756),(1764,481918149437308975),(1765,168799994745461830155495944966730982686754),(1775,139104060121269),(1778,1810649),(1779,1548336),(1780,1515697),(1785,66528037232687),(1787,76472970760795992041562269),(1788,1040455773703315625),(1789,8523413698179507732623),(1790,122607761047606),(1791,8634098644228005576842),(1793,66527433515063),(1794,1035889492785225745),(1796,123616354661145993307029538),(1797,8486006730946567921711),(1798,1121530463137374361),(1799,1139540462795194525),(1800,98967590600816),(1801,4243192539750297198647),(1802,539769061058762446553242501160),(1803,33853022344527157685223464),(1804,1135035763588415581),(1805,122407096840672632358789126),(1808,4243233079294842822703),(1813,1053944574902657067),(1815,76473745668169972097417368),(1816,76473745533047689356681368),(1817,981883686357368922),(1818,126451354099783),(1820,1139547609419407541),(1821,138548935000157),(1822,1135024764043100249),(1823,16644243548),(1824,1035911484024758359),(1825,981863889644150799),(1827,68725584355353),(1829,69521425950599285541626006),(1837,544997684231733304),(1839,117657945636953),(1841,1053959970750283865),(1842,963872585039945786),(1843,963856092365529116),(1844,8523269561548874596490),(1849,131407344877615),(1850,131407546204387),(1852,1135024762164027481),(1853,8486484121852985401366),(1854,589329282578656984473988858024),(1855,7158178974346951868550),(1856,9150625516330956480680),(1861,481917599077490714),(1862,9150548929847785488473),(1863,136353804058713),(1864,1117012562409136157),(1866,968376736571383955),(1870,62129319895054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c5fa8abb0981 0x4433685b10de2 0x6c459889c90196 0x13f446d8079062a) (w 0xc3c014833902f6 0x3e075813303c6 0x13541938d9b05f9 0x79c1fa402981e2)) (q (w 0x3ae2e5800500f2 0x53a099c0fb11b1 0x13f460a88dd11b2 0x79c28c8bd282f7) (w 0x4241368d268363 0x89e28585848447 0x1f42133c47d1041 0x176213ec7d318d2))) (q (q (w 0x2962156c5db0e76 0x38843d642eb82c6 0x36a2181c7d30fa2 0x2ca4265832787fe) (w 0xdbe28189ad0a0e 0x140a1d0caa70fa9 0x1d0c1b743a9980e 0x1c5439c873f0e96)) (q (w 0x36ba1b7c4d11106 0xb1c69043f58dce 0x3a2a20cc7310f7a 0x1404082444784ba) (w 0x127e07889ee820b 0x126a253c1d711c5 0x92405644c188ee 0x36e2056c1890b9a)))) (q (q (q (w 0x102c2f544d58356 0x223c74887568a03 0x1346d7452f8a0a 0x1a2433d86e70db6) (w 0xa92026c2c3058a 0x23922bac2a71af2 0xe8c5c2459f8ade 0x2bc412e87ca8747)) (q (w 0x2f346c445b1854e 0x58c0ce81970b92 0x2844ab45b582be 0x17ce4c3870f140e) (w 0x13f426184c914e5 0x4442f9465d883a 0xa7232ec65d0f6e 0x42c3b046db8982))) (q (q (w 0x81c261805b0db6 0x1d8202dc41d09fa 0x16544a8809f021e 0x13d451185490a2a) (w 0x16c260829d10b6 0x1afa02dc4fd0cba 0xdac4ef409f952e 0xbec1458610840f)) (q (w 0x98613080f30bd6 0x271a2a4cc83142d 0x38421b6c36d0a4e 0x156c2b885a71396) (w 0x340c32186611242 0x26bc6d6873e8c23 0x1be4281465d9bfa 0x358469946db8a0a))))) (q (q (q (q (w 0xb2c4cd470f9c66 0x2ec57888231042 0x266c15185ea8597 0x1cd42058af10c02) (w 0xa8e38e87270e6e 0xa8c1658dbd1bf9 0x127a151c00318da 0x1c54393871f09a2)) (q (w 0x127e09d87408597 0x1f2c3ea83f71b7e 0x146239cc71f09f6 0x22fc5e983d30ad6) (w 0x24f416e80c90322 0x15ae00d84fd0cd6 0x11e407980bf0d91 0x26cc4f782a708f6))) (q (q (w 0x12a2364c25d0816 0x2fc3018afd149a 0x27bc15385eb01e6 0x214a301c25d0816) (w 0x20e43c682c10d92 0x15ae16c856a8d93 0x15ae2b586cb0f85 0x1b2c27d87a90d91)) (q (w 0x15ae27e80250ad6 0x13ec2b58acd1045 0x2b3439b456b8582 0x15ae39c82c10ad6) (w 0x1cc4553879b07a9 0xd241a683170dc2 0x1c9c39087170e52 0x1462364c0250582)))) (q (q (q (w 0x8b41148dfb03b6 0x2e5432e46cb8cd6 0x24fc09d86cb02de 0x231c00d84fd0cd6) (w 0xb041708a87062a 0xb041a482e505c6 0x1ce427e84fb0d92 0x4fc4ae465d8ad6)) (q (w 0x644365893e8d93 0x1ce633582dd0e43 0x2d5c62885910c41 0x231c39c82e91bf2) (w 0x4ec1a042e98cd6 0x1b2c1e947399212 0xb740648191117e 0x6c27e82e90e72))) (q (q (w 0x8a42c88bdc85d3 0x10fc21246cb8cd6 0x16442bc89c6884b 0x4dc07c822b0f2a) (w 0x13f427d866b0156 0xd8c2bc87ec887f 0x30c21f47398cd6 0x1b2c0c987390b6a)) (q (w 0x6c27e852d17c6 0xa54212816702c6 0x2c2c14b828d1bbe 0x37a417482d90526) (w 0x2b12149c4fd09f6 0x31b439a829593b2 0x13f4160865d0526 0x79428c42938ad6)))))) (q (q (q (q (q (w 0xba60da8df916ae 0x109645f830711cd 0x10fe0eb81e50e1d 0x10fc11583ed16ed) (w 0x129c50b43ed9852 0x109400183ed1b66 0x19ac07e8135026e 0x6c17484fd09f6)) (q (w 0x36cc22641378eaa 0xfb403b8d92884b 0x13ec33584251852 0x6c3aa82e9061e) (w 0xfb627e8003026e 0xcdc677836d0025 0x13f4335827b07da 0xc4c3aa801b05d2))) (q (q (w 0xf4a009c137061e 0x4c0c884950416 0x6c1748313061e 0x34e2009c1370eaa) (w 0x4c0eb8cef06da 0x19ac00d82e90eaa 0x2204398401389fa 0x4de16082e90e36)) (q (w 0x1cdc2828d5d0c75 0x220451a80010692 0xb9c697873107ee 0x4c3938755026e) (w 0x4e27d82c10526 0x15bc56b8bbd0d3d 0x31b464884c90e2a 0x2a9c2828dbf0e6e)))) (q (q (q (w 0xfdc391872b146a 0x13ec39380130e62 0x28d4398413789fa 0x34ba149c7270e6e) (w 0x11dc64886a10ae2 0xfb6553873087a7 0x2d64734442587a6 0x14642c886b115ba)) (q (w 0x1884311836b138e 0x1c5221fc4fd0cd6 0xc3433a80ed1672 0xa46148843e889b) (w 0xa442ad89cb0e61 0x169c28184c90cca 0x1094636844d16f2 0x1c94393840b0e46))) (q (q (w 0x13f40098293026e 0xf4c281429189f6 0xcec38a84d1139a 0x1c9c09b82930522) (w 0x4de00984fb09fa 0x274467780ad1971 0x6c27e866b0c92 0xa442b88e108523)) (q (w 0x2a9c283885315b6 0xa4628184c9099e 0xa4e55389e910a5 0xb4414881d711c6) (w 0x2a9c27d881d0036 0x109612185dc8523 0x384221fc81d0e0a 0x214a226c61f094e))))) (q (q (q (q (w 0x24fa226c44d1b1e 0x1324129861f1246 0x14142f580b10462 0x19ac22684250bba) (w 0x32e421f840b0bfe 0x13ec27e80030ab6 0x19143248ab3027e 0x23fc168829108ee)) (q (w 0x4344e442918036 0x64c43c8518884b 0x64e335807b174e 0x113600d813110f1) (w 0x624679813117e1 0x5540848b31089a 0x19ac65781e51842 0x30a2226c01b09f6))) (q (q (w 0x4fc6c98a170446 0x424098813b17e2 0x2f740c48739029e 0x64c226851906da) (w 0x13ec335852d0522 0x6c168842509fa 0x10fa098c013026e 0x208423b86490ab6)) (q (w 0x1c141fc888f0a0e 0x64e18c8dca829f 0x4c27d813f029d 0x13f40718131004a) (w 0x13446d68b1e829f 0xa465308b908447 0x88c3a0873f0eae 0x13ec64f847708fa)))) (q (q (q (w 0x102c009801b05a2 0x38c0988025029e 0x2f4a071c13b09fa 0x1ec03c821f02aa) (w 0x2dfa0a7c4fd0cd6 0xdb20d8c8f50362 0x4fc071421f8a4a 0x88e6d68b1281c7)) (q (w 0x88c73384d10db5 0xe82111c0030816 0x11fc2d8436d9cca 0x1ecc3938c630176) (w 0x88e001836d0446 0x3242226c0e30285 0x365c1a6855b0582 0x397c253c8b50486))) (q (q (w 0x19ac10f87208ad7 0x2502174cc4305d2 0x25cc3158811025e 0xba43cc8067046e) (w 0x9438180fd15ea 0x113407184fd0e4a 0xba60338940846f 0x13f411b856b1afd)) (q (w 0x15ac001423781c6 0x15ae60f86f2889b 0x1c1437e80bb15e1 0x1134001856b183e) (w 0x8dc27e80e309f6 0x8dc108824c846f 0x82c1db868e849b 0x6441288af31146))))))) (q (q (q (q (q (q (w 0x1f7c001802515f6 0x31b44ae8e5f094e 0x19ac27e821f08ee 0x934000823701c6) (w 0x55461042379afe 0x1ce40af40ef81de 0x14643d58ba702bf 0x109419a8c8d01de)) (q (w 0x219c05684fb0a5a 0x1dc33584fd043e 0x4f411140ef846e 0x38c07784fd09f6) (w 0x4f411b40ef846e 0x94661486da849b 0x38c27d80ef049a 0x1eac0af40ef89fa))) (q (q (w 0x34e41288335191a 0x88c47e8d1708ce 0x19ac11584fd09f6 0x3bc30c813d00ee) (w 0x38c335821f0a5a 0x3be11b80ad09fa 0x57e38e847f0935 0x2bfc32286bd0f7d)) (q (w 0x384c5c885090bfe 0x9741608c630816 0x38c1b6800302be 0x1efa111c4fd09f6) (w 0x97411182a71102 0x3bc0af800106da 0x88e07184fd0006 0x2ec5788b991cbd)))) (q (q (q (w 0x20720afc00302be 0x4dc0af822b90f6 0xc07184fb0446 0x3be077800109fa) (w 0x4de3e089d907ad 0xa9c41385e30d09 0x4dc05d8c6d15e2 0x1cd41318602826f)) (q (w 0x1c5c394871d0e3e 0x31b400181310e4e 0x38c07782a303fa 0xa8c09b84fb09fa) (w 0xc0778c6d03fa 0x3be07184fb09fa 0x31b44ec83d71761 0x25a44408852826f))) (q (q (w 0x1434281415f85aa 0x4de636813702be 0x4dc0afcaa71019 0xec4232413798da) (w 0x14146c78a6d0946 0x1b9c34686ad0df2 0x122424283610eda 0x18a429686e102be)) (q (w 0x2b5a0afc8050fba 0x1a8c0ef85bf0b42 0x88e0128e39173e 0x38c09b815f1005) (w 0x214a0afc4fb09fa 0x17ac55385ff0c22 0x2bc405a82b904a6 0x936205847f13d2))))) (q (q (q (q (w 0x932128c7e10a0d 0x38c09b822b02ce 0x57c27d80ef09fa 0x140c09e88828457) (w 0x8dc0af888108fe 0x8ae11582c109f6 0x39f2126c8a30cf9 0x87c16f82db1a4a)) (q (w 0x141c57887e084c7 0x38bc09e89668547 0x2d415c8cad0fee 0x101c4de847f0546) (w 0x8ac131815f043e 0x13ec0718237026e 0xdb633584fd01de 0xa8c05a8411199d))) (q (q (w 0x63412642a388fe 0xdb428c82a308c2 0x4dc0af822b04c6 0x38c27d84fd0cd6) (w 0x140d8413781de 0x87c05282631996 0x8bc27e84eb11ea 0x1dc33580ef0322)) (q (w 0x333415a40a5846e 0x3a0428c81e7176e 0x13ac1178a17014a 0x64403b80ad11ea) (w 0x8dc33584fd043e 0x37dc1e940a581de 0x1914590856f0c3a 0x11dc63686f91922)))) (q (q (q (w 0x1c8c39282cb07da 0x409b80130262 0x19ac27e821f09f6 0x19b4009c0a501c6) (w 0x3be00080a58b9a 0x1672098c5a9044d 0x13ec4684137960a 0x6c61608b9282bf)) (q (w 0x5ac46682791ac9 0xb2423e8aee83cf 0x89e06f8c36843f 0x149c29288ab00e2) (w 0x20bc50988ba8457 0x9366a58000846f 0x1f3c11b81730f1d 0x20bc0b5816502d2))) (q (q (w 0xb04584822a82e7 0x1e3c6e08acd0002 0x13e441787cf046e 0x5940b48173102e) (w 0xcf40d8417382d6 0xc740b987b7159a 0x5a43e782370f1e 0x35c20b9c16b02ca)) (q (w 0x146c2d480971376 0x20bc12087e50ee6 0x20ac2e581368363 0x370455880010362) (w 0x20bc3e7852519b2 0x5a40b282370f1e 0x5cc351813782d6 0x5ac0b481651a82)))))) (q (q (q (q (q (w 0x17240b48cc882e7 0x2a3a0d8c1730a4a 0x14ac15282c10c86 0x5bc0b5816902ca) (w 0x149429385c90aa2 0x22ac3db825d0f6e 0x1f3c29385250362 0x6fc28341b182e6)) (q (w 0xc8415283270582 0x15443db816f04ba 0x14ac29285cd1156 0x1f943b985270a36) (w 0x135c240883702e6 0x20ac4a68b0d0c0e 0x20bc3e7831d0362 0x5a40b282370f1e))) (q (q (w 0xc74417824d02d6 0x5ac0b282370f1e 0x35020b9c7cf02d2 0x372400088ab026e) (w 0x79c46686a304a6 0x25342678817147a 0x20bc293852b0a4a 0x59411b878f063a)) (q (w 0x5cc3e7816902d6 0x172c6e08000826f 0x94c22f81c10b8e 0x5cc09b882b119a) (w 0x8dc3c7882f0a4a 0x1f3c0b4816b02ca 0x5ce17088ac826f 0x20ba0d8c00f026d)))) (q (q (q (w 0xffc26a41bf937e 0x146c3288c790bb2 0x352c11c87e50ee6 0x20bc0d880011102) (w 0x19a441d41e7837e 0xc540df84c903ce 0x14ac0d880011a96 0x141a0d8c82f0a52)) (q (w 0xa24193879b07aa 0x1dcc28d83490696 0x6c4351882f0fca 0x5943c784db09ae) (w 0x132445d816b02d2 0x1494214882b161a 0x1e3c09b882f0a52 0x5a40b284c91176))) (q (q (w 0x6c6417824d02d6 0x174030809d024d 0x4f446086d70276 0xdc40b4816b0332) (w 0x6c418a810706e6 0x133c26f88170e9a 0x4dc26488bb0f1e 0x6fc0b2816b02d2)) (q (w 0x27644087d480c3 0x9ea093c2b31675 0x29dc48781ed02ce 0x59673c8858826f) (w 0x1b3c13f82f704c9 0x12a415482ab0122 0x1822048c589095e 0x110430441698c26))))) (q (q (q (q (w 0x28c517842706d6 0x18dc300816482d7 0x13bc10b41b18c66 0x1841ba41bf842a) (w 0x8ae03084e483cf 0x22da004c0610011 0x18434f423780c2 0x98e030894e849b)) (q (w 0x25e2132c0610931 0x18453a427f80c2 0xace030877a8547 0x2d72165c06116b5) (w 0x18462d42f780c2 0xc9e03087a08643 0x34221b6c06119e1 0x1844ab437180c2))) (q (q (w 0xdd60308d3886e7 0x103a1e9c0611715 0x18456843d780c2 0x1046030853e881f) (w 0x2d82213c06114fd 0x18450b444180c2 0x11960308be8889b 0x2e7a233c0611485)) (q (w 0x184579448180c2 0x20e03080828933 0x3282253c06119e5 0x1842be44d580c2) (w 0x13ae0308c0289cb 0x5b2277c0611711 0x1843d1416d80c2 0x14960308af68a37)))) (q (q (q (w 0x17ca293c0611685 0x1842a4452980c2 0x18603082228a57 0x359a111c1c105f9) (w 0x25341a4834b0876 0x13242c1453f961a 0xdc4451454988ee 0x2ac21b8c16705b6)) (q (w 0x154618e8acd03ea 0x1a5a2b5c0131429 0xd3c430457d83ee 0x1d121a7c7f306a2) (w 0x13ec44543518222 0x16c64be87748b43 0xdd22dac7f711a5 0x2e022f1c3711232))) (q (q (w 0xccc64545f38b92 0x2bc42ff831e8667 0x104218fc5eb054e 0x133c31245b38b66) (w 0x141c301c5030fc2 0x184648c80088c0f 0x18dc31a8605005d 0x18660888b14805f)) (q (w 0x36c039c0730271 0x354459461d8222 0x2cc4226462181b6 0x172c0f2899317e2) (w 0x18960b08b3c8c47 0x2acc32489051031 0x11fc393801b05ca 0x19ac3f08aa708ee)))))))) (q (q (q (q (q (q (q (w 0x30ea315c4fd1006 0x18ac40e463b8cd6 0x9240db8a9c8c57 0x1e12124c01b05ca) (w 0xb940b0866b113a 0x194423b878a8ca3 0x2a12124c01b0492 0x9322b9c5731572)) (q (w 0x19ac1d1849d0886 0x184c0dc8c131932 0x13f41248573035e 0x13f44be8bf6849b) (w 0xe8c12685148747 0x214599424d9826 0x1ef2042cc130886 0xd246a58731058e))) (q (q (w 0x352c4f0883e8ca3 0x2a0415e8025016a 0x298c114842d0ca2 0x2ccc2c88315010a) (w 0xdac221843d130a 0x1e441d184770cd6 0x92464c824d0a4e 0x304c30981b909fa)) (q (w 0x1ef43df82a8810b 0x13f40018881167e 0x1984091834086d7 0x2f6c31d85910cc6) (w 0xb0416f836b0002 0x21424e83a7150a 0x6e41d1824d0a4e 0x19ac60986131932)))) (q (q (q (w 0x9240b0816309fa 0x93627e85b0810b 0x11dc1a0caa710a5 0x25fc28a436b810a) (w 0x13f42ef827316e2 0x10241b5442d926e 0x391c400436b8c56 0x2ac473244098e46)) (q (w 0x44f48e5f0472 0x110e71e89e0887b 0x10245eb843d108a 0x295c15e8025016a) (w 0x2bec324889d036e 0x18ac0b084fd05be 0x6de1b580850492 0x21427e8e3d0681))) (q (q (w 0x391c00140858492 0x134c1ea440989fa 0x1cc42818dc71442 0x67c20487290e2e) (w 0x13f400189950bfe 0xdac0db834f099e 0x21631580850492 0x34003813d0eb9)) (q (w 0x19ea0cfc0d301f2 0xd242c082330502 0xb1c4d68413054e 0x195c23241b7869e) (w 0x13f41c7866b097a 0x9fc31c80368493 0x30ac43885ab032a 0x13f40028a55071a))))) (q (q (q (q (w 0x13443f0427f8a26 0x21cc1b5c5030a0e 0x1f041aa87b88813 0x10d40fc43558472) (w 0xb145d883f7137e 0x220414283551be6 0x1a433741f998e6 0x1f52034c34f00d6)) (q (w 0x86c0e082f30616 0x2341408b2500d2 0xaa4152892504a6 0x1ef459f88511742) (w 0xc540fc882d0f02 0x1cf441f406b98e6 0x7e627d881d0026 0xd3c20985810cf5))) (q (q (w 0xd563988781105a 0x45e5338b4b022d 0x85405c86950305 0x45c5788413135a) (w 0x1f543a98c6b01fa 0xcb40fb820110a6 0x55c19783190466 0x1284398880d105a)) (q (w 0xd3c72f83150a5a 0x1ef43df82a68173 0x1f5407e850114ce 0xc5c140828b0ea6) (w 0x2e41aa82cd0652 0x2e618a8731101a 0x14541d383270b81 0x2a1446488a90a36)))) (q (q (q (w 0x19ac3098bbf0962 0x55e1b88610822f 0x26420c1c339061d 0x2754367416b82d6) (w 0x210c2578c0d063e 0x11543dc88250ef2 0x13fc60586b30702 0x11ec23e87870762)) (q (w 0xa42140c34f0816 0x30840ed87d10882 0x20f442180eb16a2 0x13ec00985170e5a) (w 0xf92148c4fd0006 0x267a18fc4a909fe 0x2fc617831f0112 0xa441bf845d017a))) (q (q (w 0x11fc23d847d08ee 0x13ec140840b08f2 0xa4627e80030026 0xfe4032808d0181) (w 0x17fc37e86810a02 0x1b84322813f0d6a 0x2d4422e81db0882 0x1ee43dd837f01d6)) (q (w 0xa443da88c30e3a 0x102c00985170502 0x11fc23d84fb08ee 0xd3c27e800308f2) (w 0x8c36e817e8183 0x14ec0d28561028e 0x1b4c36c85110a6a 0xdfc35a86b70d2a)))))) (q (q (q (q (q (w 0x8e1a783ad0762 0x8c28f851d0a69 0x11ec23e845d063e 0xc108837f08f2) (w 0x293a0bfc0c109fa 0x91c1178cb900c6 0xa5c6778b490932 0x5bc0a386410c92)) (q (w 0x14d429d851f0ab6 0x14b427d866b0a12 0x69627e800306fe 0xdc2fe887716a1) (w 0x21429680eb034a 0x18c4e7403789f6 0x2a54003819d0ce2 0xdfc33581d703b2))) (q (q (w 0x14542fb85fd0fee 0x363c426419d8a5a 0xb41238cb91816 0x17f42fb87f7033a) (w 0x21401b85151322 0xdfc29684fb0cd6 0x218a01bc4fd0006 0xc1bf884b0762)) (q (w 0x68c488419d89fa 0xaac142831901ea 0x70417c82ff054e 0x17f45a887c904a6) (w 0xd3c27e84fb0492 0x18bc109834c8347 0x267c43083eb0dc2 0x142429a853b02fa)))) (q (q (q (w 0x1e240ce80eb0346 0x114c01b87c1106a 0xdfc0bf8403081a 0x11f433584770a5a) (w 0x13f4001847908f6 0x203a01bc34f0182 0x81a0bfc5ff0fd2 0x5fc2fc877510ae)) (q (w 0x213c5e98189097e 0x19ac28982490f92 0x13f4001847d09f6 0x24456a818082ff) (w 0x1a44022850f00da 0x1154424868d0cfe 0x12bc27f86cf0702 0x20d423d8787063e))) (q (q (w 0xd3c23e884b0762 0x1b4228886280db 0x210c0bf884b0762 0x11f410884fb0f82) (w 0xdc06084fd0006 0x32e409f8e5e80db 0xc228886107ca 0x128c53d409189fa)) (q (w 0x1f6a048c0910762 0xf4c5f8866f01e6 0x311403180450d9e 0x160c5908c0d1072) (w 0x132427f838101da 0x1e1c4ce831f095e 0x11ec33584770762 0x5fe1a784fb010a))))) (q (q (q (q (w 0x141426485831c31 0x244672817f114e 0x13ec27e800308ee 0xf4a048c0c100da) (w 0x2d2c28980950c4e 0x21120bfc4fb010a 0x91c52e88751b1e 0xf4c5a4820b041a)) (q (w 0x2440bf872d188a 0x30401b806d010a 0xc27d847708fe 0x2a8472f403789fa) (w 0x1ada036c4fd0ab6 0x95c1a68b2b0dc2 0x17fc16080850a02 0x1b432086490922))) (q (q (w 0x11e438e87290e2e 0x6c636847b08fe 0x13ec23b80370002 0xde1a784fd0006) (w 0xfe4285809f0a09 0x4fc2ad87050a6a 0xc1bf88150c92 0x13ec27e80131032)) (q (w 0x103c5aa406d869e 0x206c0318c6902de 0x38cc5f687e1088a 0x206428b866b1a92) (w 0x36e432a409185ca 0x190445085ff0ca6 0x31a429a81750ab6 0xd3c40a876f0a16)))) (q (q (q (w 0x76c68a8624813f 0x38cc411809f1036 0x1b4172809105c6 0x4c28b881906fe) (w 0x1ecc27e80030cd6 0x56a036c01b09f6 0x1a2c1e083690aee 0x5fc07586250462)) (q (w 0x24627d862b0cd6 0x8c43e583151745 0x19ac1a68acd0692 0x136c329409f8fc6) (w 0x191470a85ff0b5e 0x27c16082c50586 0x27e40d81f31046 0x10fc2a0807716a9))) (q (q (w 0x12c43f085150b86 0x23942c186130ab6 0x38cc3d98091013e 0x1b462284fb0c56) (w 0x11e441087270036 0xdc23e847b08fe 0x11dc27d84fd0006 0x53468e8778806f)) (q (w 0x3b451b406d828e 0x9cc3cb8bd1062a 0x27e72088088123 0x19ac610891f1391) (w 0x34f426281408183 0x1d3c33780f50096 0x267426886cf108a 0x1e1c26488250ef2))))))) (q (q (q (q (q (q (w 0xec45448b010816 0x20f440c8afd06f2 0xc7a07ac34f1012 0x102c04580f508aa) (w 0x206440483b11602 0x4ec04f40f5907a 0x13443a780f51cf6 0x2064404840b0f0e)) (q (w 0x6cc45140f5907a 0x28aa0adc2df13fa 0xdb461a417f869e 0xe342d541818012) (w 0x25ba018c27f0062 0x220c257833b01da 0x100c4ce88530f0e 0xe3427e80db08ea))) (q (q (w 0xc4423881d0762 0x4543684031815e 0x1fec1a441138226 0x42c06a83728313) (w 0x1efc72f8458833b 0x6760ce880d0216 0x13240d1c7c50a09 0x108c085819d0986)) (q (w 0x17ec18e8a0c833b 0x1f54429842304ea 0x20c47478502834b 0xf5c26184c9034a) (w 0x108c0ce82750216 0x225c2cd85fc833b 0x131c0ce8015000e 0xf0c006810b0846)))) (q (q (q (w 0x13ec211810b001a 0x18c65c85d4833b 0x2d9c0858139027e 0x2a4003800d002a) (w 0x76e72f8502834b 0x42c26181f38992 0x81e27d81a50152 0x545b382f70f8d)) (q (w 0x42c0548007001a 0x1c17b8b6c841b 0x545b382070216 0x13ec0548007001a) (w 0x1ac2708000840f 0x42c103830c8427 0x1f409f80b28493 0x57c14c844b024a))) (q (q (w 0x230400680070156 0x1ef46d187308157 0x16340558cbf0186 0x92418a800d002a) (w 0x2152055c2110216 0x34055800107a2 0x397c60f40ab8216 0x4f409d80b38e1a)) (q (w 0x294419883e824b 0x674006800700fa 0x2eac031841f101a 0x160470b42578156) (w 0x136411982cd072a 0xd2452383ef08ae 0x1cc472f81db042e 0x95c107813f0002))))) (q (q (q (q (w 0x18c0e081250ea6 0x107c4068bab0b1a 0x42c05584030146 0x2ae1038249062a) (w 0x49645f88d300e1 0x81e055813b0311 0x8ec2838d770a09 0x20b43c08cb91706)) (q (w 0x4fc3a9834f0e1a 0x92616182c50276 0x924406841f17d5 0x1f5414f82071742) (w 0x81e27d80c30156 0x2d1403e81a50249 0x30c10387bd027e 0x49627d800d000e))) (q (q (w 0x22fc160819f0311 0x2ac10687c71a32 0x385a0d2c0d309f6 0x136426e823307e6) (w 0x1d4c0ed8b83148e 0x13ec000819f0b02 0x1cc405587d51652 0x81e0d2880d024a)) (q (w 0x83c106ccb9148d 0x34c0d2880d040e 0x69609287310216 0x1efc60f85ad1019) (w 0x10643868cb9016a 0xb1c3c18753027a 0x49439881a50f7a 0x67405587d50216)))) (q (q (q (w 0x4ec4418d928157 0x2662092c0ab027e 0x220c281419d8322 0x104a103ce5f034b) (w 0x26b456a8b291736 0x20b43c0813d0e1a 0x2ac40e81250e62 0x29bc177420f869e)) (q (w 0x397c0fc424991c2 0x4f40594257901a 0x16b428340b3824a 0x34c059813d1972) (w 0x2ce07c820f0f7a 0x6946d684fd14bd 0x3e63a9881d040e 0x3e2107ce5f06d5))) (q (q (w 0x2cc3a9820f01aa 0x385a059c1250156 0x12241f78329065a 0x14142c08da3090a) (w 0x4f43a988830a06 0x1cc4006800700fa 0x13f409c80ab024a 0x3c00080d50212)) (q (w 0x86a03ec0b30faa 0x5bc1a483150ece 0x9c474a8aed0582 0x4031807d0f7a) (w 0x35427e800f0272 0x1f605987d50212 0x140c42986751105 0x207413880f993d2)))))) (q (q (q (q (q (w 0x397c05987d50156 0x3e2107c12500fa 0x83c3df8af1112e 0x1c03e880d1cbe) (w 0x2ac40e800d002a 0x1f605987d5024a 0x2ce1d88a691699 0x19da07cc34f0389)) (q (w 0xd3c33c4125869e 0x83e1a78384838b 0xd8213ac34f0d5d 0xd3c35b427f869e) (w 0xa461a7876c8503 0x19ba14cc34f0d69 0xd3c54c42cd869e 0xbde1a787a485cb))) (q (q (w 0x1afa193c34f0f39 0xd3c3f34329869e 0xd561a78b74865b 0x16e21b0c34f1ae1) (w 0xd3c70d4371869e 0xe161a78a8286f3 0x11c208fc34f023d 0xd3c2464395869e)) (q (w 0xf061a783d4874f 0x26aa08ec34f0239 0xd3c20943d5869e 0xfae1a7862e87af) (w 0x36e2206c34f0bc1 0xd3c40f440f869e 0x104e19d81a4869f 0x214c20989d91665)))) (q (q (q (w 0xaa2209c9e90942 0x10663de8001167e 0x10f63de82c7001e 0x17e46da861300d5) (w 0x1c341298509027a 0x2cfc17682a50a76 0x11cc1bb800f0002 0x13f4163843d016a)) (q (w 0x363a176c7bd107e 0x44c1b9443d9972 0x13f461f8618887f 0x58417386468897) (w 0x23942138b5f0892 0x2c8c4288419046e 0x1cc418a8123058e 0x32c2c681991662))) (q (q (w 0x2b844ad87f5001e 0x1074261843f016a 0x2b0c4c087bd09fa 0x112c08980ab0da2) (w 0x44e09e87528157 0x32e2176c03305d9 0x302c4418419827a 0xe4455288470f0e)) (q (w 0x100c1bb80ab103a 0x109e27e846f08e6 0x211c34c88830f0d 0xcf41098001062a) (w 0x1c43de8ba100d6 0x190221fc81d10a2 0x7a42d385a30bde 0xeac1d6884705ee))))) (q (q (q (q (w 0x100c416899d0f0e 0x160c42984cf0c52 0xe1c1d2843f0826 0x207436884270726) (w 0x11bc2018421015e 0xe1e05584fd08e6 0x5a442987c51b1d 0x181a0b4c0ab103a)) (q (w 0x211c1d8831f158a 0x5a44288ba10426 0xcc1c482ed0e62 0x100c05783870062) (w 0x13f4239846f06ee 0x32e2018c0ab103a 0x11dc283836b0226 0x1cc2018c0ab0062))) (q (q (w 0x1e0441681b70196 0xc405a80ab103a 0x37400780010f7a 0x13f41c740318062) (w 0x44e27c84f48157 0x33820b4c51f07d5 0x23dc02c4213853e 0xbb627e8a1c80b3)) (q (w 0xef21c3c00f179d 0x186c5fc438997da 0xd241218c46871f 0x2dec37e43a58696) (w 0xef63de87ad0f86 0x1eec3e98bd91095 0x107426143eb909a 0x14542fa8a448827)))) (q (q (q (w 0x245c5a3442189fa 0x109e3c9893305b6 0xb0421fc1d30f2d 0xb6454685028893) (w 0x3f461484490f1e 0x1d1449781af06a2 0x74c55f44498fb6 0x32fc45f444b8582)) (q (w 0x37fa1c1c38303c6 0x24bc3a2810d0212 0xe0c22589630192 0x227c28a82731002) (w 0x28b422443838fb6 0x9cc44f838312fe 0x233c15c43838fb6 0x2162224c273147e))) (q (q (w 0x2f4439b886b1646 0x10b409a80c9062a 0x9cc52b82b90892 0x10b627d84fd0bbe) (w 0x42409a8dff125d 0x34945e8843f021a 0x177c21682c10706 0x9cc17884fd09f6)) (q (w 0x177c31e8472885b 0x22cc6ff80331372 0x24bc3a2810d0212 0xb6c3c7843f085a) (w 0xb04178838305be 0xcdc08689f2885b 0x34c06c88cf1166 0xd44216443f84e6))))))))) (q (q (q (q (q (q (q (q (w 0xb6c16f878f087e 0xd2a178c2f10706 0xc4c0f180010602 0x11244598315021a) (w 0x9cc1788937147e 0xd46221881285e3 0xe0e40987370176 0x2f12216c0370a0d)) (q (w 0x36fc411443f80ce 0x110e1fc813b0eb2 0xf744598ad300bd 0x44436b8aab0f62) (w 0xf0202fcb451002 0x141c11d823f1c12 0x21345c183af0692 0x1f6c1fc878d1072))) (q (q (w 0xca41e485048477 0xf9441c847b08f2 0x15ec283881306fe 0x128402f88e90476) (w 0x10b41f283ab0886 0x4ec3ac837f053e 0xfe41c1843f0002 0x204c1fc83671026)) (q (w 0x57c4038b6e80bf 0xf9400080630756 0xbc428b8c9b178a 0x204c1bf852d07f2) (w 0x332a11dc05f0f86 0x4e41708b45021e 0x141c27d88591c7a 0x204c4008b6f111e)))) (q (q (q (w 0x63c111822e847f 0x43c07f88b311d2 0x13ec09c80ed0216 0x1b9c130410b8fb6) (w 0x114c172827f0046 0x141c1e0847b08f2 0x42c41183ad111e 0x4031823f0b96)) (q (w 0x1f6c64d8bc507ca 0x1e3441c80b50476 0x1f0c409837f07f2 0x15ec11f402380be) (w 0xecc00080630652 0x2f1403283e5152e 0x11e4282845d1936 0xd4463b89e10192))) (q (q (w 0xdfc02f87c30046 0xfe4409878d1072 0xb9454b83c08047 0x210202fc0bd08aa) (w 0x12c17d40bd81a6 0xc64026404b85f2 0x2ac41a5834d0a16 0x1e044168847124a)) (q (w 0x88e16686728217 0x50211dc1e50be5 0x2f040a8423f8b52 0x1c8c071813885cb) (w 0x92071c0b50176 0xaac05a80e302f6 0x9740e083cb01da 0x1564110816f0eca))))) (q (q (q (q (w 0x5542e6815106ae 0x38c2f981f081c7 0x5441ab8155053e 0x7c42e480ce81c7) (w 0x55407187af1522 0x38e0a8835906ae 0x2a440f8843903d5 0xd5c0aa80e305ca)) (q (w 0x307a071c15106b2 0x4f438c870108fe 0x34fc3c342e58276 0x21b43b8840b05ca) (w 0x1bbc66e835906b6 0x54407188cb03be 0xbc643687e285cb 0x7b4071856b1195))) (q (q (w 0x5440aa83571522 0x8ec3d542e585ca 0x154a194c33506ae 0x7942e481970af2) (w 0x7b40528a6e86a3 0x58c194835102ce 0x5441b1835705ca 0x9ba1b3c0e302aa)) (q (w 0xd440f68367014a 0x5540b181670652 0xb940a8835706c6 0x15e42aa432981c6) (w 0x17340f68161032e 0x75c0d984a6832f 0xd5c5c0854f0ab2 0x54407181550367)))) (q (q (q (w 0x65a1a8c32905ca 0xd8c0aa83510b92 0x65e172815106ae 0x3b433384c90959) (w 0x7b448783b1040a 0x6cc37785c50b9a 0x65c4c8827b0476 0xd5c1ad81550ee2)) (q (w 0x38c172815106ca 0xd641ad886d0652 0x17f20cbc0e302a2 0x6ce1ad81b304de) (w 0x5540d980a51701 0xb94071815106ae 0x4dc0a088d4814b 0x4de45986ef0b52))) (q (q (w 0xc1c1e181410ee1 0x1b442d481370bfa 0x19ac2e485cd0dde 0xb940cb88b3014a) (w 0xd6c0aa81c101c6 0x246c15540a582a2 0x19ac642817900c6 0x1bbc11f86d081c7)) (q (w 0x1dc407180010e66 0x18ca09bc66b1286 0x17fc368855d125a 0x20044c887fd0bee) (w 0x17f41298307026e 0x29435d88cb0ec2 0x5440aa835b0382 0x85411c86d0826f)))))) (q (q (q (q (q (w 0x29435d81c102f2 0xec417841418002 0x65e377850b0b12 0x2d409c8307057d) (w 0x21b466e8771117a 0x15a410b816f00c6 0x5043d786d10472 0xd641ad81c10002)) (q (w 0x1aec09b866b02a2 0x1ccc0cb4141814a 0xd6c0e081370282 0x29435d815106b2) (w 0x20045098666826f 0x29435d81c10262 0xd942e286d10dde 0x172c0f7820502a2))) (q (q (w 0x26442994131826e 0x17f4129845f1002 0x7040988bc106b6 0x4dc3b2815102aa) (w 0x20044c880708263 0x2f042fe825308be 0x5063b2835b02aa 0x38a0cbc9451ae9)) (q (w 0x1d8412e83cb01da 0x1b440cd8141032e 0x40f5816702c2 0x19ac09b87650262) (w 0x29435d81510382 0x33e06781f081c7 0x4c638c847f0e79 0x40bc85690001)))) (q (q (q (w 0x1aec0e087610da2 0x4c43b84137814a 0xd6c436801b19ba 0xd64067813706b2) (w 0x38c05286bb02aa 0x4c6071866d02a2 0x6c45883990e31 0x232c3b0866d09fa)) (q (w 0x5441ac80e3019e 0x29435d813102aa 0x5540c38a94819f 0x74202413186b6) (w 0x1ff422d847d1ae6 0x11418e88011322 0x17f412982ff05f2 0x4c4458837f0dc2))) (q (q (w 0x1aa40a281c10eca 0x29435d835b02aa 0x1fd2098c1510ee2 0x1bbc45883b1120e) (w 0x1aec0988733001e 0x33c0a88771014a 0x1ba46c782608263 0xc7c14083e1133e)) (q (w 0x1b8423e847b08f2 0x1cf420588bd003a 0x5140c388b106fe 0x4ec39141378d52) (w 0xf5c38c41418426 0xaac0be813b038a 0x3cc07886e50282 0xf2c12e80ed008a))))) (q (q (q (q (w 0x7943b281370ec2 0x7040988a9f0fe2 0x29435d86a9028a 0x544067877100c6) (w 0xcc4206834a81e7 0x3fc64786e48263 0x13ec0e0894301da 0xd641ad886d0eca)) (q (w 0x3ce0a880f3026f 0x22c209bc13702a1 0x1aec1d8885f001e 0x1ccc37780f3014a) (w 0x4dc3b880cf02a2 0x2f141fb87f4819f 0x1aec0a880f319ba 0xd6c0aa8a95014a))) (q (q (w 0x1c02079c151019e 0x1b442d38a39027a 0x1fc464a86e5110e 0x33c3b280f3153e) (w 0x29435d80e30382 0x2960a881370ee2 0x33e3988e351389 0x2192071cb8d0f79)) (q (w 0x2a9c14280f3873e 0x17a20a0c34b069a 0x19ac6c541458a62 0x80c105830e832f) (w 0x7ae15a8b7c8367 0x198c24a833912bd 0x64462688a91892 0x80e5f6862683e3)))) (q (q (q (w 0x17742ed82010281 0x8ee0ad8d428427 0x8fe4e787e107d1 0x98614b828d0bf5) (w 0xaa146c94318a9 0x2a2c23a402b89fa 0x126215ac4fd0136 0x6d6116822f036a)) (q (w 0x13f446e895903cd 0x8be1af8858845b 0x160a172c0a70855 0x13f423a42f1892e) (w 0xbfe27e8a9285f3 0xa3627e828d0b19 0xfb2183c2c70551 0xb0432488ad08ee))) (q (q (w 0xca62de88ee863f 0x11ba198c6bd0225 0x31a21a8c41f01aa 0x1be200fc01f0042) (w 0xd5e349802189fa 0x142c2ed8ac90bad 0x31ec33385a70bce 0xa0457c833f0db2)) (q (w 0x141426884cd0e2a 0x1ca463787270816 0x84392847b08f2 0x17fc27e8c6d0c26) (w 0x13f471e84fb06ae 0xda010c4fd1cbe 0x11dc27e8c6d0476 0x31b430f80211a5e))))))) (q (q (q (q (q (q (w 0x34ba010c4fd1c7a 0x8ee4ca8b0f1242 0x8ec26486f90a09 0x13f46368e3d0042) (w 0x824529402188ee 0x6b4535420985b6 0x198c10485c3121a 0x82625884fd15ca)) (q (w 0x1c9c11dc6f91b1d 0x2010c4fd0042 0x13ec010433f83ae 0x41c0988e668043) (w 0x9cc27e8bd101da 0x163c2c58e66820f 0x2a7c36f81c10166 0x27c73182750a16))) (q (q (w 0x38f400980610dc2 0x122463684770cd6 0x20140128003090a 0x8423f84fd1006) (w 0x11fc27e88030476 0x940ad84fb0042 0x31b423b847f0006 0x2c92030c02109fa)) (q (w 0xdfc04f40b380d2 0x232430982088477 0x1e4c3518bbf0413 0x13f4001802502b6) (w 0x24bc0488dfe84eb 0x133c0848135021a 0x1a8c5e888030bbe 0xc139815b0f26)))) (q (q (q (w 0x11fc13a8e3d004a 0x13f423b8c6d0042 0x1a8c13a8e3d020e 0x1dac402879302b6) (w 0x11dc23f8003004a 0x18401084fd18da 0x18610485828043 0x160c472856f0455)) (q (w 0x41e2ab80008123 0x179209ac31d1b45 0x2474155815b84a6 0x1cf43dc420982f2) (w 0x6a470b42758f66 0xa2c1e6843b07e6 0x141c31b863503f6 0xd341a48aef0a06))) (q (q (w 0xa2e0108bb105aa 0x64427e851317b9 0xd7e311800086af 0xd962d983370821) (w 0xa2e145802107d9 0xb6c64c89170641 0xa2c27e87931266 0xd9e27e84268643)) (q (w 0x2ee13a80bb1cf5 0x8427e8aa704ad 0x7e655381f884af 0x2c2a13ac8910001) (w 0x32640b6438393b2 0x2a144648d030ade 0x59c01084fd0706 0x5b612b828b0c2e))))) (q (q (q (q (w 0x2140b680210525 0x8412882570516 0x844ec8bbe82db 0x27a41a082938516) (w 0xa2c04283d30042 0x9420b6c25702da 0x5b627d816d0042 0x141c614813d1949)) (q (w 0x94601089e90a06 0xfcc54d86c50521 0x140c2838a9709ae 0x208c1c1c37f0683) (w 0x94440188151032 0x5b4149802109fa 0x13f41b3825188ca 0x13ec12b828b010a))) (q (q (w 0xea41b787e08733 0x141c2648be715b2 0xa2c30b80210a06 0x21144f187c286df) (w 0x20621d4c4fd0006 0xea44f488150706 0x13f4001802106de 0x94412b816d0732)) (q (w 0x95c145808509fa 0xc841b7416d89f6 0x27a439b82931a5e 0xa2c0108727010a) (w 0x8627d825702da 0x24c20b6c34503e9 0x18c426a41f58b7a 0x94601084fd004a)))) (q (q (q (w 0xcca12bc21f1039 0xb8427141018202 0x13f412880028517 0x30406484d484a3) (w 0x30627d80210036 0x32469a8bcb032d 0x2945a841978042 0x34d42308269032e)) (q (w 0x80c06680210192 0x8400d80130a2e 0x65e01b81f8819b 0x13ec27e8025019a) (w 0x33425e80c0819b 0x4c28b80210036 0xd6405285a48183 0xb740e840cd802a))) (q (q (w 0x94c0a542038042 0x11f4746884b15c6 0x6c10184fd004a 0x16d44fc414b8042) (w 0x9439e84770296 0x13f4064801b0406 0x142c0e6414b8042 0x52c40d86c106fe)) (q (w 0x8427e80c9004a 0x78c08a80748297 0xec448341cd8dda 0x3a3c13382039096) (w 0xfc584426988fa 0x9a417088d31aea 0x9407a802108ee 0x52c0b381f909fa)))))) (q (q (q (q (q (w 0x3d401080c9004a 0x25820a5c4fd09f6 0x19ac3ef8a650582 0x8426a81d709fa) (w 0x29941b1857683f3 0x11dc13482e10c92 0x8400d8d3509fa 0x59c23381f9154e)) (q (w 0x3d40a5811909aa 0x6c33584fb0192 0x30427e80130042 0x4c0cb80028027) (w 0x37042a8401389fa 0x3d6461849a8183 0xada0a5c35308b9 0x840c882d904d6))) (q (q (w 0x6d45be41978026 0xa8c132859e83f3 0x4c0108bbf177a 0xa8e18e853e8527) (w 0xdc010813f193d 0xb6609d8020856f 0xdac5d8821f0ea5 0x12c433243218936)) (q (w 0xcce0098b730c36 0x94190c0370641 0x6c0cb813b09fa 0x53c0da43538042) (w 0x6740dd8cbd18fe 0x19ac1ab819105a2 0xd4c19080130042 0x13f401280210036)))) (q (q (q (w 0x3242e7414f85b2 0xb6415b80130042 0x1e2408f87568643 0x99c23e8e8f106a) (w 0x1022133c0250f92 0x140c2648ac70bfe 0xc840a784fd04ce 0x30a41338502829f)) (q (w 0x210a0a7c4fd029e 0x80e41088510406 0x53e010813b029d 0x9342a086c9189d) (w 0x185c17180950c86 0x4c3358167188a 0x2560a780210036 0x7c4126c0370a05))) (q (q (w 0x6e426482930f2a 0x8400d8613177e 0x53c042809507a6 0xb8416840958026) (w 0x99e01b896683e3 0x53c010801b03e2 0x7d204ac2d9012a 0xdc132851513b2)) (q (w 0x841b38c450666 0x53c30981b9012a 0x91c6bf41f18026 0x45c1708c09006e) (w 0x6e40f883d31152 0x8400d866b0c26 0x4c0a7808509fa 0xdc4b38095812a))))) (q (q (q (q (w 0xb64009814f06ce 0x1dc447d88b2822f 0x21fc49b86e50eca 0x6e6009802105c2) (w 0x6e403c81d911d5 0xf4c010801b0cd6 0x4c0a78085022e 0x30a4126809511d2)) (q (w 0x256010813b012a 0xcd430d808315d1 0x99c00984fd0156 0x8400d8163032e) (w 0x42432c4083812a 0x11940eb83b702ba 0x14b400984fd0e72 0x279a08bc66b08ce))) (q (q (w 0x14ba0a7c0210192 0x58405682511972 0x19ac0418467022e 0x20e04a80210036) (w 0x4c0b183650155 0x53c65c842c82bb 0x3f40ae8117015a 0x254010801b0106)) (q (w 0x184c2e183a28107 0x186009808500c2 0x13f4009838f12cd 0x1844b340ad812a) (w 0x20c1458037015a 0xde01080950036 0x29ac0808b471889 0x186009802109fa)))) (q (q (q (w 0x119419b80fd0821 0x20c042803700c2 0x8400d801309fa 0x235c28a4037812a) (w 0x18600984fd0bbe 0x9bc28a812d07a1 0x552041c0130156 0x9cc5e389810212)) (q (w 0x4c01084fd0bbe 0xb409681b2810b 0x13f423281d7010a 0x19ac04184670026) (w 0x4c03082b68027 0x8400d8095006e 0x1ef2009c0210276 0x15d200dc73f1632))) (q (q (w 0x13ec00940219b62 0x14440e286d48027 0x86c49d8218805b 0x6440f581f8806f) (w 0x14141f084ac80c3 0x2160098bf28107 0x3440c8875b0645 0x223c5ff8001004a)) (q (w 0x20741fb8aa7128e 0x225204ac0131042 0x2bba055c2430802 0x1772056c7d90536) (w 0x182068c3f70282 0x29f460540618b9a 0x45e0098a148203 0x4b628f85210bb1)))))))) (q (q (q (q (q (q (w 0x5061f784db0a09 0x1a720a7c39507a9 0x24943ec4125824a 0x576042800082ab) (w 0x820cbc0130cd9 0x6ce18c83170482 0x283a0dcc6b901a1 0x11ac3ad41c599a2)) (q (w 0x147c29089ca83af 0x6ce0d9833c83d7 0x19ea0f8c5cd0001 0x1e020fac327064a) (w 0x8ba0fcc1470ad2 0x83a123cba10592 0x2a9c4df8483090e 0x9360f583f7041f))) (q (q (w 0x24941648df30365 0x20943bc87b904ba 0x8c38941b3907e 0x59417f8a8c84a3) (w 0x1aaa0b2caa708ee 0x17b457781b1016a 0x1f0c12e82c9054e 0x330c4fa837702ca)) (q (w 0x216442688530a16 0x16ec2c24165908a 0x1b8c3758daf05e6 0x6c618b83190cf6) (w 0x71e0e381ff0b09 0x6c40d481a11945 0x6a62858349069a 0x20a0d8c3970531)))) (q (q (q (w 0x1bac307408389a2 0x9ac0da41ff8cf6 0x172c0c78c1d057a 0xeec0a940df81be) (w 0x303a133c0130bfa 0x2a9c4df84770992 0x148c29086548517 0xa9e0098e4a8527)) (q (w 0xbc215bc0131801 0xb144d842d1815e 0x2b342ad86c685b3 0xb8e18e8a5b161a) (w 0xbc619482370b05 0xb7c0c284630579 0xaf62c184ef1322 0xac600984930561))) (q (q (w 0x156215bc2b70001 0x98c04841d783ae 0x79c20d861485e7 0x26dc0ca85ab13a6) (w 0xee41df85270122 0x101c2178a110b3a 0x7420f3c5c90a26 0x21428a41d185be)) (q (w 0xa7413340859322 0xa2c23b84c90a2a 0x99e20e8aa7137e 0x98c14eca090c81) (w 0x98e009841d0c26 0x142c0d481c70099 0x20a42a8884c809b 0xc8622f88448353))))) (q (q (q (q (w 0x2942109c2130695 0x4c4f686090806 0xb1c2ad831e8647 0x5343bc8b950a6e) (w 0x1340854325828e 0x27fc4d08660809b 0x17a42f685ff0806 0x1df46ca878c864f)) (q (w 0x282a199c149029a 0x125c08943378026 0xd5e54b829886a7 0x332016c14d0059) (w 0x1f52066c00b0022 0x1f2c37f87db1b3a 0x68e0d18e3e86c7 0x26fc1bf81eb1859))) (q (q (w 0xd9623d847907ee 0x12ea062c0c50001 0xefc5dc43678e7a 0xdae009800d021e) (w 0x714286847d0c0d 0xa76009829c86df 0x100c2ad8a5b0505 0xe0e314829d0c82)) (q (w 0x17fc2f381011551 0x9fc36286e70706 0x159c19183930522 0x30444df8477086a) (w 0x1f343ea8cb30742 0x52a080c013089e 0x17c54b83b5003e 0x241c74e89bf08f6)))) (q (q (q (w 0x1f541d08c1106fe 0x52e03687cd0fa2 0x3a4414583650049 0x26fc1fb857b1b7e) (w 0xe0e1b28aa68523 0xb405f820908b9 0xdfc48e81c9194e 0x1d4a016c57b02f2)) (q (w 0x30443f088530052 0xa66148505137e 0xe3e55385490a09 0xd021cacd8f0f65) (w 0x137c58d434193d2 0xc9e00983268733 0x9e647082791321 0x131a1d0c0131149))) (q (q (w 0x4c09c43a38026 0xea6009898c8273 0x25921d6c0131489 0x4c49443af8026) (w 0xed60098b6a8767 0xb2a1dbc0131451 0x4c50442cb8026 0xeee0098c748773)) (q (w 0x33fa1e1c0131791 0x4c64443c98026 0xf4e0098b528797 0x1c21eec0131495) (w 0x4c04040718026 0xf8600988da8103 0x2b021f2c01308d1 0x4c3a443e98026)))))) (q (q (q (q (q (w 0xfbe00986fa87db 0x237a200c01312ed 0x4c2c344058026 0x10260098458880f) (w 0x244a206c0130f61 0x4c49a44118026 0x10ae0098aaa884f 0x4ca216c0131771)) (q (w 0x4c12741338026 0x10be009861c849f 0x1ca0cfc013033d 0x4c20940738026) (w 0x4e00983508827 0x1f6c37f8da10e81 0x2e540a2863286a3 0xc9a0a2c25d0c02))) (q (q (w 0x614000432784ba 0x10e62e58000830b 0x20f2c1e50001 0x1ec000418f831e) (w 0x8a6114800080f7 0x20f6c21103d9 0x64400041e383c6 0x1e603c80008323)) (q (w 0x203bc0770001 0x8840004225844a 0x92e108824a8443 0x66a0ecc1d90001) (w 0x1bc4000419b8422 0x110e1088970887f 0x2225c2111349 0x8444ee44519392)))) (q (q (q (w 0x11661088a1a88ab 0x2029c0530001 0x21e4000445b9842 0xe1e1c3800088c3) (w 0x2233cbf50001 0x5c0004469983a 0x11ae63f8000802f 0x2237cccb0001)) (q (w 0x239c00044719976 0x11d6455800088e7 0x2c9a241cd1f0001 0x2da400044858422) (w 0x12261088b8e890f 0x28ca246cced0001 0x84408144918422 0x124e44480008207))) (q (q (w 0x224ac2111205 0xf9400043e187c2 0x1276108890e87cb 0x25b21f7c21107dd) (w 0x113400044a38422 0x129e5a08000889b 0x2256c9270001 0x84420043d187a2)) (q (w 0xe261c480008803 0x2258c2111405 0x46400044bd917e 0x10a621480008233) (w 0x3202203c211080d 0x104400044bf8422 0x130e68d80008823 0x23c2215c42b0001))))) (q (q (q (w 0x84461344c58422 0x134e65e8000898f 0x226acc390001 0x1d400044df982e) (w 0x13862a1800080eb 0x2271cad30001 0x14ac000417b82f6 0xee01d800089eb)) (q (w 0x2075c0eb0001 0x1094000400f801e 0x4ce0998000884b 0x20cfc211033d) (w 0x6d4000419d833a 0x7360e68000836b 0x2108c2110561 0xaf400041d183a2))) (q (w 0x18603080008563 0x2042c0850001 0x37c0004227844e 0x3361ae80cc8003) (w 0x141a06fc4d11639 0x4ec09e8cb910de 0x57b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,71032324826547965316186158),(1,14362787926),(4,98967590600839),(7,14429937710),(9,120411020517523),(11,80273945772048),(13,100066028134454),(15,517972787932028935),(16,16949685325883951595234815622439567394),(17,1135024762163879953),(18,14362820694),(19,109962371203209),(20,1135026965348319339),(21,981902925864427635),(22,71028598223926864126599215),(23,20106906190680672175045437277662969890),(24,118210050277488),(25,896319142465953906),(27,1053944570540507150),(28,1139547610761617589),(29,58639839069339031471800366),(31,42041886221535592520729387290466631795),(36,103916131229862),(37,32989308665867),(38,318524900906106980498855746269598240399394),(41,71938244396498038509682734),(44,8080520683831348519046),(45,986406528108871734),(47,247616118666294397380174561303),(48,1040432129304018990),(50,56630217678855),(52,1751926095852224527),(53,136354878373935),(54,15435751459),(56,136354878382214),(57,84672462856327),(58,74961887160647514367918126),(59,9731956782),(60,9597706286),(61,9597673518),(62,1204336),(64,69521278376613707965841523),(65,50029725433871),(66,9335174024062179360814),(68,7718191139),(72,76473745609625927599800434),(74,74961924193756048274645082),(75,1012672735236750122826550542370),(76,134700644655253),(77,118761685827734),(78,102258474156079),(79,1035945572240769113),(82,94018043199622),(85,8121098257),(86,9150422830153770663994),(87,121510666362994),(88,1135026962529230864),(89,30225064172451617707278351),(92,69823361973817104646250543),(93,69521278227975674916429849),(94,1035946124077326450),(96,37783175123059153626947639),(98,15772377134),(102,15973834947),(103,8486186887577724444727),(104,4427727540526499856418),(111,58829979230234),(113,837769593967476787),(115,968376734557823090),(117,1058472368484212782),(119,15503089710),(121,297137347494792792734781767714),(122,136353804632118),(124,264949393471234821048244518918),(128,616564870211037482795062353978),(129,8486344547652093501487),(130,299616249814139143052050251782),(131,1121523314097201198),(133,70726403703052546991382576),(137,986407080079573106),(139,1925351),(140,102816619036718),(141,950359589014364275),(142,16617216149372794319487497537677664282),(143,4169414570652834480157),(144,9298212975318850830350),(146,1346594981489491974),(147,559614792110191595643278082162),(149,7932942225992777425031),(150,7584129072),(151,1121499123834839191),(152,563004931284639770),(153,86321730248750),(154,68723436609561),(155,986382336437338246),(156,10335993998),(160,1024077),(162,37783396492993585377378359),(165,69520097334609384357445687),(167,1837537374155407385),(168,873792345753075846),(169,873796743799586950),(170,1116994966062030896),(171,1121499123834781831),(172,14905419600110310195234),(173,6644457523),(174,1925166),(175,120409073827982),(178,76171477274750962908422203),(180,4132543599405718667321),(181,626472923997193637048391753842),(182,284758249259471809359626248238),(185,1121523864993980569),(189,7932852137505340932142),(191,247614305093047990154204168202),(192,76471457997162163891142791),(193,1139513521673158810),(194,100616656707630),(195,968374534997622918),(196,102265051283512),(199,100616522227758),(200,127005875298350),(201,1382809556954823312633823113249390332305801250),(203,238),(204,120409141239978),(205,1035920284480225327),(206,1040432129102463022),(207,100615851237423),(209,2031708),(210,119857237327960),(212,76170960229920369300398126),(214,121510397894811),(216,15052993573043636371527),(217,8486321995566747009083),(218,8781483443983997845550),(219,30226503045510964816584726),(220,4427727540527238086690),(221,9150657044280012906662),(222,128103306305670),(223,8486322008206633984042),(225,960671695807917995167299452962),(226,16643752023),(227,481939040158228525),(228,463903200903553035),(230,614087780800692615215955509294),(231,58830449238027),(232,9187316318854703898670),(233,1548344),(234,10994736881380184383498),(235,4827785482279489265126480918397043),(236,95119232557102),(237,117657945636956),(240,2271877479334687806636249575604240),(241,102815813951534),(242,129205167022126),(243,75264303281177233081163890),(245,925797),(246,1053936882281431087),(247,1053944578930204810),(248,16040910894),(249,121510397411440),(250,37361029564200593801983878021142968745771122622498),(252,3154460707),(254,136351656902713),(255,20605488388510002600108034998592143394),(257,9150639029331210207319),(259,981902376981168240),(260,3800421137985172791318),(262,9664389145),(263,37481165029084381049552976),(264,75264192600716640523984943),(265,4427727540528647372834),(270,968354193495605302),(271,66528037494839),(272,94019452526638),(273,247603725516224686323537100806),(274,131403116306478),(275,7932937721840172687406),(276,1071953479747289134),(277,1139532216458084546),(278,968390482211733654),(279,76171477274726773384159287),(283,1121515618656944322),(285,8486466127795508142151),(287,128657490755598),(290,1139547610359202005),(291,76171477274726777544450103),(292,76472896852210410891444338),(293,97318323159087),(294,558512881831592039),(295,1121523315238314134),(296,1135024763506229351),(299,981851245260759095),(304,115461137539186),(305,76473745605122327905321074),(306,1121515617918664857),(307,69521315270126044640591985),(308,74962034874235878325821527),(309,100617462112370),(311,102816485367922),(313,102816619585650),(314,69823804974938738677620782),(315,102816350888050),(316,76473745587089785239273586),(317,819754100241612915),(318,70730646787462470421659686),(319,1805998431794724936),(320,1824012830304206920),(321,112434676557185976996888658),(323,648596970684858415),(325,8670956121172403437681),(326,66196621566119241565003914),(328,41210834715966204923639323567359467549),(329,8389435452),(330,139096341807160),(332,1837523629186318408),(333,1116994974383554617),(334,9187577553474769576146),(337,309521281802300121994276331554),(339,8486470663287348846742),(342,2434168959531839468935591106019362),(344,5132066192175863080629072191963182),(345,98968060395688),(346,8043748798918967836787),(347,1892398),(349,824256598410469415),(350,16644284528),(357,9335038905077571535002),(358,1751918947952836614),(359,136347495137296),(360,9335174017465445458034),(361,8120508433),(364,7583752233),(369,75263601827462591661342779),(370,981901281160552563),(372,824241198402494481),(373,1139547610358931637),(374,75263971167721363864731762),(376,76473745627640875797987442),(377,76473745609625927532691570),(378,616567892599378012461369319538),(379,2535598340524258100406781188079688),(380,118211594469526),(383,972895730301067417),(384,138546787000367),(385,579425458483194323611368767535),(387,30239120105494),(388,8670811987839701573747),(399,1121523864992948248),(400,9298194897142962077738),(401,75264118746180302953930850),(402,75264118741621718282330147),(403,626468390156403618884769767479),(404,9335174026811630264434),(406,299613227610234533879222730786),(408,986406525961388145),(409,138554169499683),(411,1058466873409683661),(414,8120664119),(415,102815948431406),(416,4612199483766395822150),(419,62126433959983),(423,2028389531003566467373077434023942),(424,1135009371148910650),(425,9187464955233519714418),(426,16616587303057544092882480982233595910),(427,15052993575242659594310),(431,1058448727105191982),(432,1837537374155546696),(433,1135026965348220986),(434,4169441598849749295191),(435,1035891142321438807),(437,1058466323317743731),(438,842273747646120104),(439,138555109883991),(440,37480722275694266527842348),(441,986406526230118514),(442,98967590625448),(444,14942272559708702466054),(449,508965038922088535),(450,37481165033591828967620696),(451,64986588923837544903270446),(452,8670987630975223283758),(453,70730204047590304023756826),(455,1139547602573729872),(456,126457260597382),(458,981884782714159158),(460,68726724976669),(462,123617277191998415179104281),(464,1040450275608158358),(465,120410617757850),(466,1116992772810612796),(467,297135835857889432578000748568),(468,1139539913039519898),(470,1040449725516931207),(471,8117553798412569755763),(473,1040450275608289415),(474,1035946125889290383),(475,986403780672577675),(476,1049465171511795922),(477,6752183951195412414550),(478,1135009372893741110),(480,1837523629521952844),(481,102814606057614),(483,58830449418317),(484,1058466323049701515),(485,1121514518809747640),(488,1058448728715903022),(489,990912327095312498),(490,224308761493592),(491,224307083698201),(494,126456119214201),(496,102814404665390),(498,702646214466912302),(500,70730241085215083955568755),(501,9298276034512546087018),(502,1049465171444301974),(503,1035946124077326383),(504,50032745603101),(506,120897157294488381219569714),(512,1035928529475338287),(514,1053962721878532243),(515,1053962721878499375),(516,986372986695770134),(518,9298145413631751454874),(519,37782621630646255477915682),(520,986391135013363758),(521,990912328974418034),(522,1139544861915447469),(524,1286225),(525,120410819158130),(526,120410953375858),(528,70730536237639808068935794),(529,120410684416114),(530,842273195205484590),(531,846779544618819726),(532,1062978719843835950),(533,84672664100910),(534,8080637785666051260531),(535,986406528444670087),(536,138548935000125),(540,16040943662),(542,9664700507),(543,16040878126),(544,1121498023584948377),(545,1053958323831988271),(546,8634112174271494750222),(547,4243233054552609906714),(548,846779546632380530),(549,569508639874070957905364803631),(550,8781460921587948699694),(552,6899902023371278147630),(554,76473192009122788559372335),(556,569508639874070957905968783407),(557,8670987648018592907310),(559,68723436568618),(560,1058448727910498350),(562,8043744285425212391538),(563,833259400894464046),(564,968374537145081902),(565,1071953479478632494),(566,8671010163816297185394),(567,7158165463545855164462),(568,9187577528183787012142),(569,1040432130646196270),(570,1044962122311065646),(576,1139513522344231051),(577,1040449723772100654),(578,9003065053097269018671),(579,9187537021624724111406),(580,569516196250901509625036562479),(582,465521978879489530048764035118),(583,1121522765482598514),(584,1053936882281472047),(585,58639839069354975732744238),(586,5132029044302060202455005937057839),(588,98967926169768),(589,12214534198),(590,8633918497493259206703),(591,102264849514524),(593,9187514494831434080303),(594,68727060914280),(595,1058449279075696686),(597,116004651491354),(598,5111635216467800313120342752149550),(600,76473192009125537338515503),(601,7583793169),(602,68726725247035),(603,9335174026812032729202),(605,15435874392),(606,1040432131183132718),(607,12148154415),(608,14564114486),(609,1040432681274720302),(610,76473192153242926383783983),(611,69520134538887691735285807),(617,589330189235948036922794917934),(618,581890458266155952502844833838),(623,118207835856942),(624,76471716269585345580777518),(625,7158178967747667476526),(626,9335173996571838972018),(629,9335174016363585175666),(630,986406528176316550),(631,76473745587108476802629746),(633,7583932464),(634,8781699616766514282542),(649,129208120270962),(650,15705358563),(651,15436898419),(652,15705333875),(653,626472923665098192828168077426),(658,8523382168581922013298),(660,8338914727845095194738),(663,1117012564825006160),(671,309521281802300121994276339746),(674,9187555036026388283559),(675,15637995687),(680,37783175091530654948974638),(689,102814740168732),(690,544992186337779753),(691,58830449516621),(692,62125561430054),(694,20771621605576233810990787261303758882),(697,626472924144713527747822157938),(702,2150183024433192946639856491315210),(704,3154452505),(705,1139547609688113266),(710,120409074057386),(711,139100771664029),(713,15906463915),(716,1135035763588562958),(720,129207382007947),(731,277331515939561726010775109666),(739,9298230999068712468650),(743,824258247879999602),(751,8338910223695779127410),(753,9187320822454533054599),(760,134705409581170),(762,124808731189362),(764,134155586650226),(766,124258908258418),(769,138553095553105),(773,94011465785358),(774,13724918087124272185396),(777,139104933027954),(784,1135025313731919996),(805,1121523865061097589),(807,1515568),(808,100065759166511),(813,128649974218776),(825,14315123789751604543522),(826,139100771729565),(829,15089887040847405711394),(833,3186971),(835,14647165183078376472610),(836,14794739135668052885538),(845,262473513392659557448776220682),(850,614054529363309102598229131288),(851,3350841),(856,129205234262155),(857,481941791085092944),(862,1777777),(870,120960977551514),(872,80273610948720),(875,120960977551547),(880,745549),(886,1116972981198831736),(892,117657945448529),(901,1053921485226065969),(908,684627416971264024),(930,842273745968218226),(941,7785363769252576936051),(948,84121029050456),(952,981864992377716826),(955,8486150853831225376815),(961,3959881757),(971,8670816494190054449266),(973,15089945614031377539106),(975,8389263389),(979,1139531665628430507),(981,1139547610627408053),(991,819738702582046743),(995,1035948325248360595),(996,1117010367815032890),(1003,1035946125889323158),(1013,121510666264714),(1015,579393721486876025016562384936),(1020,118761685926038),(1023,102814740168816),(1066,1053962723422060682),(1070,13429788191944845393964),(1072,7583907910),(1076,1117021365884239977),(1078,120410617757883),(1079,136349643309145),(1085,7584014361),(1086,463901001410535466),(1088,7583760431),(1089,119857237327965),(1090,85769423659067),(1094,481917598943272974),(1095,8120885328),(1097,544997683292143633),(1099,7158178972145177116786),(1100,118209782169742),(1101,66524144877606),(1105,1121499123901980838),(1111,9298280537014675341427),(1112,963850593868234838),(1113,1134987379708313724),(1116,968376736503914610),(1118,517970588104056854),(1120,120960977617083),(1121,1117010367546597430),(1122,8670811988389457387634),(1124,1139547609419415666),(1127,6936818045460558168178),(1129,1121496924475826326),(1130,102814740168794),(1136,1139547610090455154),(1137,9334894774494520754291),(1138,1139547610493419634),(1140,138550948626493),(1142,1035930179346415677),(1143,1139547610761887858),(1145,1135035759427665981),(1146,130857387450534),(1148,6863013045421294633075),(1152,102816686727315),(1155,62129319895114),(1157,8486484158686758821927),(1162,136349642883127),(1167,1071985919098314891),(1170,8120623152),(1173,62129386684433),(1175,842273746773524594),(1180,517946946456313882),(1182,1040433780785995891),(1184,824241198402494478),(1186,12416065583),(1187,66528037437487),(1188,9664077871),(1193,563012083009585200),(1201,136351858401432),(1205,136903694032953),(1210,7584047133),(1213,6789226060327276044358),(1215,129205167079563),(1217,7584186415),(1218,139104060383445),(1220,1103503417425625244),(1221,119311374540934),(1224,1139547610090717298),(1227,1116976828280856591),(1233,9731702808),(1235,8389066781),(1236,120409141239986),(1238,3691380761),(1244,1099002566443196530),(1247,925788),(1248,9335174021861613166706),(1249,3154460689),(1259,68727060422685),(1260,1810520),(1264,56630755123222),(1266,8389328925),(1269,118209782366265),(1271,517964540790104090),(1272,2312442299146564760276648040136722),(1273,9298001285247925452954),(1277,109413756493959),(1279,1139544861848600780),(1280,56630755123282),(1282,120960977617098),(1288,1121520564311597170),(1289,1810545),(1292,76171514150199426809127027),(1296,15089999657227509891106),(1299,68727060914223),(1302,124806851911818),(1304,1121523313090437255),(1306,8389533787),(1308,7584186385),(1309,981886983818403975),(1315,5839126553),(1316,626472923849592661209804882034),(1318,2028466291749552949036331521163270),(1319,247615514129584102970457473038),(1321,846779546565165170),(1323,842274297670320242),(1325,563012083009781840),(1326,1139547610761625714),(1333,1121511768487010418),(1339,6899902032168378056819),(1340,563013732679901276),(1361,134697892593714),(1362,15772475607),(1363,925784),(1366,78618302996522),(1367,12175328519692197920838),(1368,8389091376),(1369,1121523315305160857),(1370,1071953479478657070),(1371,94017841135663),(1374,134704335314994),(1381,1515580),(1382,8389091384),(1383,1712220),(1387,1139539913106481325),(1389,1139547609687875765),(1390,6936818044912748806259),(1391,1062978718233084019),(1394,1139535512979595432),(1396,9335151504415446753448),(1398,968376736504135827),(1399,66528037503032),(1400,517963990832963606),(1406,517963990832963654),(1409,79172353777679),(1414,563013732679901244),(1419,100066094661648),(1420,8389533725),(1424,1135026963066052688),(1425,8120664089),(1428,3959857177),(1430,1135009370342817808),(1432,102816485294234),(1433,1139547609687883890),(1434,12684501039),(1435,1139531114798727325),(1437,8338910223695174844530),(1439,1035927977369919527),(1443,981904030141407378),(1445,9335174026812368273522),(1446,58830449500202),(1447,842273196279382070),(1457,6899906535768877908119),(1458,981870490338172944),(1459,873796744135131270),(1463,1135035763588563019),(1473,3959816221),(1482,517946396499173414),(1483,76171477274750962304417842),(1484,62126098341913),(1486,136905573990457),(1488,136351656575033),(1490,9335110950026084720754),(1492,9150458859502760444038),(1493,120410684416142),(1494,139102919409821),(1495,100615448510550),(1496,16643981400),(1497,963870386017198219),(1498,6789090952341407989849),(1503,1139547609687761010),(1504,107214867447922),(1505,463901001410535438),(1506,56630687957006),(1513,8781690634858845749382),(1514,9187537010630480781426),(1519,1044962120431878259),(1520,995415378779332754),(1521,1139544861848338604),(1533,102265117949968),(1534,1116978479696125980),(1541,58829979648070),(1544,12482912314),(1545,1139547609419292786),(1554,968374534997680271),(1556,138553096110173),(1560,8634112154473641828406),(1566,83016886444082),(1570,1121515066619011186),(1571,1116992772810154000),(1577,1117021362663014448),(1582,15638143161),(1583,486447590205251631),(1584,1135033560404377661),(1585,981868287690743863),(1588,517972787932479526),(1590,136353804386393),(1592,468430991934283823),(1593,136351656149039),(1595,5839069206),(1597,1053925882802675799),(1602,463901001343385614),(1603,968376736503939206),(1609,1134986279256989745),(1611,12214476854),(1612,119311374590104),(1615,119857237590104),(1619,391845606865551379),(1621,4612167936026800947247),(1624,138553096110160),(1625,8634112156672665083962),(1626,3948067134974747607087),(1628,1179729),(1631,873798944500670602),(1634,1116994972370542650),(1640,8120926295),(1644,68727060791355),(1646,13087727702),(1647,1035946125889290374),(1649,103366643605651),(1651,15973400662),(1660,544999334170386488),(1665,9187577548526832779416),(1680,517946396499173398),(1682,1121521114201645228),(1695,8043483057952845250653),(1701,7583793199),(1719,68727060914224),(1721,991305),(1722,6863017558368784269427),(1734,8781690634858845749391),(1735,8389353552),(1745,4026982425),(1747,9664167983),(1751,112434676557185976996626482),(1754,138548934541359),(1759,6107562013),(1760,68727060521007),(1761,13060808272824979218470),(1762,120960977617050),(1764,481918149437308975),(1765,168799994745461830155495944966730982686754),(1778,1810649),(1779,1548336),(1785,66528037232687),(1791,8634098644228005576842),(1793,66527433515063),(1794,1035889492785225745),(1797,8486006730946567921711),(1798,1121530463137374361),(1799,1139540462795194525),(1803,33853022344527157685223464),(1804,1135035763588415581),(1813,1053944574902657067),(1816,76473745533047689356681368),(1818,126451354099783),(1821,138548935000157),(1822,1135024764043100249),(1824,1035911484024758359),(1825,981863889644150799),(1837,544997684231733304),(1839,117657945636953),(1841,1053959970750283865),(1844,8523269561548874596490),(1849,131407344877615),(1850,131407546204387),(1855,7158178974346951868550),(1863,136353804058713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd340b782311569 0x3044107435d972a 0x13e63e687d10faa 0x1f467c8523041d) (w 0x1ec03b81511972 0x8c4066835d0452 0x24940d9843901d6 0x19342bd829f00d6)) (q (w 0x97444d816f0592 0x83e326857b09f2 0xd7412180770e21 0x157c1b84229869a) (w 0xd2c2ee85db0632 0x10d4114816d82da 0x1ac5d885050872 0x210c41a857b053e))) (q (q (w 0x83c3ec885107ee 0x4fc37f420f8c9a 0x396c114c0ab198a 0xa6c3ec87d50fa2) (w 0xc5c0ff429b853e 0x24941a48241047a 0x87c67341ff8592 0x62227cc439053e)) (q (w 0xb2427c82bd857a 0x157c100837089f3 0x90c4958a39074a 0xa4421a82cf00fe) (w 0xfdc2bd8bb10a0a 0xd94001407f90a2 0x193403f428b8516 0x10e4066829f041e)))) (q (q (q (w 0x1aa03fc4f91086 0x211203fc07f053e 0xd2418e8853049a 0x1fc2bd82c90536) (w 0xa7c09f83a4819b 0x245442c831d10a2 0x3343ec8859063a 0x2af41dc407f80fe)) (q (w 0x2ba066c6490c8a 0xd52107c2f104c6 0xaac6538149017e 0x15f2131c17910fa) (w 0x1f445e1887d008e 0x1de46e542918ec6 0xa4412e831904c6 0x352c16c8881050a))) (q (q (w 0x146c59942638472 0x352c44083150582 0x148c28e85e8859f 0x1b7c192868685e3) (w 0x8041e7885d0522 0x156c2ee85d90a42 0xa1411c864d063e 0x147c63888248403)) (q (w 0x2204100800304c6 0xa7c5cc8d4b05b2 0x332100c64d0c52 0x2fc166431f892e) (w 0x1cc418f8003194e 0x70c0e482c1058e 0x2cfc0718b950556 0x1e04416883f0faa))))) (q (q (q (q (w 0x297205fc29f0402 0x352c16783150b7a 0x142410780031c16 0xa7c05f84b71782) (w 0x2fe03f815d0af6 0x7dc0ea808d0249 0xaa4023801d0292 0x2f0c43e8b95054a)) (q (w 0x5c46e5401d82f2 0x97418c8b95062e 0xd1c00e87d10ef2 0xb0c148401d8472) (w 0x27411c8d4b05b2 0x192a023c7cd0faa 0x100c29c85eb0ab6 0x2d404d87f906ee))) (q (q (w 0x90c5fd408d8556 0x38e4d3834d0e82 0xb1c38f8b19093d 0x2fc3ed87d501c6) (w 0x90c03b871281c7 0x10d40b6834d06ba 0x214c1fb8aa7137e 0x15ec1788551108a)) (q (w 0x38c12e8439017e 0xc24b808c81c7 0x98c39b8179011b 0x37045cc82c1108a) (w 0xbc4314829f1102 0x133c07b412584ba 0x16dc04584b50732 0x8cc11a82c30d06)))) (q (q (q (w 0xaac0a081c91272 0xc745588acd0386 0x214c3c0883f167e 0x11c12e82f1024a) (w 0x1fc2bd829f01c6 0x100c50240e3817e 0x214c1458aa681ef 0x5b6250857b108a)) (q (w 0xb400180cb06a5 0x370409a883f0e62 0xa7c5e080bf02da 0x1fc0ae804701c6) (w 0x4f4058402d8af6 0x2f0c4df875900ce 0x214c1808823023e 0x1fe3c68839108a))) (q (q (w 0x50426785b70969 0x207411982350586 0x37045588acd0f02 0x574023802d00fe) (w 0xd42016c0bf0af6 0x19ea023c13b027e 0x2ca45ca831902ea 0xbc41eb82c71b46)) (q (w 0x26b439b407f84ba 0x23a46d140bf9562 0x5b612b882081c7 0xc5c0d081470041) (w 0xd241a68b950632 0x1c32010c25d05e2 0x45c0164171827a 0x304411c8212805b)))))) (q (q (q (q (q (w 0x64a0bac7630faa 0x22046a582d90586 0xa641cb8aae8327 0x40400141a18d86) (w 0xb43e9829f0296 0x93441e41018536 0x210a0a5c8471096 0x13240d141c98366)) (q (w 0x52c0e4850b064e 0xb4080864d053e 0x1c2c09e875083ab 0x334160834d0f06) (w 0x2a9c23b83650006 0x3362508847107a 0x36bc22982891a41 0xa0414e86e90006))) (q (q (w 0x140c1e3839b08ee 0x10cc2ff84c90a0a 0x17b42f483270806 0x193412e82f1053e) (w 0x4fc38442018c52 0x6e416382430e5a 0x534285883f0042 0x75406686290402)) (q (w 0x404016825d053e 0x8f418b8222819b 0xd240a3817d011e 0xbc45ca8d21069a) (w 0x302a047c2d904ba 0xb1c41083a706f6 0xfdc0e7808f0c5a 0x17b421982f1154e)))) (q (q (q (w 0x142c2b3825d0bd2 0x80a0a6c29f0392 0x385a0a6c14d043e 0x15943028d73038e) (w 0x159c0a688510216 0x17a42f684330346 0x97414f81c90a16 0x47c32d414b8296)) (q (w 0x211c41e881b00fe 0x1fe12e82f10efa 0x36bc23d82810dd1 0x23c14e82c30006) (w 0x26fc0e784770ace 0x100c21985ff154e 0xa7c28585ed0bd2 0x536314825d05e2))) (q (q (w 0x1b8460584cb0361 0xb0c1fb89bf0f36 0x8425d81b91032 0x974178814d0ef2) (w 0x20fa0a6c07f0c52 0x9741788781009a 0x52c314807f029a 0x404016864d019a)) (q (w 0x7240a2822e809b 0xa7c5cb824702ca 0x23a03fc25d005a 0x2a9c0e78477173a) (w 0x142c2f485ff0bda 0x8f4079408f84ba 0x21140dc82c3094a 0xccc04780210976))))) (q (q (q (q (w 0x192010c6290352 0x78416683d50736 0x19ec21980931c2e 0x24e416182c50ce6) (w 0x5042f685e9039e 0x142c18e8acd038e 0x1e0441f88530216 0x6a4178807f0042)) (q (w 0x404016804d04ba 0x1a2412f83f48043 0x15a40fb801f01f2 0x15846a582c3006e) (w 0x1f5404e81790aba 0x1f4465983030fa6 0xb414f87630f9a 0xb04046401f8042))) (q (q (w 0x74397826302f2 0xbc414f8847107a 0xb4010801f04ba 0x37cc5cc884b0c52) (w 0x760168021108e 0x5e465a83451729 0x242a01bc25d1b92 0x5dc2d383791c1e)) (q (w 0xb642b482ad02b2 0x6cc47682391102 0xc5c18c8037107e 0x111c6e481f9062a) (w 0x974178801d0396 0x1934010829f003e 0x211c09283ea803b 0x74010802d053e)))) (q (q (q (w 0xdc190401f8202 0x40400f825d0396 0xadc00ec021003a 0x6e409f8c92803f) (w 0x5240fc40218e6e 0x1362968174806f 0x1962d4832f0559 0x743ea8df30099)) (q (w 0x8e4629404d803e 0x37cc068407f908e 0xc6401b852d0472 0x2522046c29f18e6) (w 0x1d4c4288925027a 0xa7c639831b011a 0xbc40c98846811b 0x198a047c03704ba))) (q (q (w 0x169c16680931546 0x19cc1568177008a 0xb644408569111a 0x72c01b82f10472) (w 0xc6418b8315088e 0x5c2022c25d1b92 0xc6c02287531386 0x18a404781cb1b92)) (q (w 0x193412e852d011a 0x134016801f003a 0x211c060884c808b 0x342047c25d05e2) (w 0x74296808d0c52 0xdc6e4831910a6 0x9740e5845f0602 0xb40268045011e))))))) (q (q (q (q (q (q (w 0x8a4056401d803e 0xa3c3d5401f8fb2 0xb414f88e104f2 0xadc28a4045803a) (w 0xa7c00f804d808a 0x1832046c7d5005a 0x23e53c8503086e 0xffc283839f14b5)) (q (w 0x2884375808f081e 0x7c314853f0656 0xa7c16c87cd0ec6 0x1f5404687db003a) (w 0x55200fc02d0fa6 0x2363ea801f0472 0xc5452e85a71305 0x74046808f9a96))) (q (q (w 0x140a046c01f0faa 0xff4162840f05ee 0x254c4408d4b07fe 0x1f6c2d48df30472) (w 0x1f343b1801d011a 0x7c3ea802d0fa6 0xfec2bf83e6803f 0x2364e18a3900ce)) (q (w 0x212a049c55d03fd 0x20a43be886903fe 0x1c1c37b8092813b 0x24e49282430e12) (w 0x1d3c5fe874b0709 0x1e0c049813f027a 0x90c4d640938592 0x4f41bd8711074e)))) (q (q (q (w 0x1b8426587571816 0x20840d1811f07ee 0x20d442187891762 0x27400185290126) (w 0x7c326829f0a2a 0x1172049c02d003a 0x132402f83ab01ee 0x68c1fb837f120e)) (q (w 0x210c3c48bb104d2 0x24c227821f106a 0xb4c70b405f805a 0x1334265870d1ae6) (w 0x14a40d1813d103a 0x2e840c48515003a 0xc5c49281fb053e 0x7c0168851067a))) (q (q (w 0x10ec196409380be 0x223c7018635079a 0x24c0018e8f19a2 0x249419e81fb062e) (w 0x1e0441f88511742 0x17e00f829f00be 0x4f4379848b15dd 0xadc02f40938276)) (q (w 0x8e46f981b8813b 0x14b400f809d006e 0x2e8415e405f80be 0x17e02f809d853e) (w 0x13602f802d0099 0x20744778de50121 0x38ac62f8b4d0b4e 0x2f0400f808f108e))))) (q (q (q (q (w 0x1454284801d053e 0xb4026805f008a 0x90c04988e8808b 0x91c117834d0692) (w 0xb4022829f013a 0x5f41be8538809b 0xd3c3f785d1107a 0x15b415184d70d36)) (q (w 0x2ac41998cd9047a 0xb14161831d0526 0x12cc389405f959a 0x24e09d813f11d2) (w 0x4ec09e8c93017d 0x7414f85290052 0xb44268515003e 0x38f2014c04510a6))) (q (q (w 0x214c55380290126 0xa846e14029808a 0x12c2e886d5107a 0x17c2b6879b0546) (w 0xc741498ab10666 0x2072025cacd0586 0x17e294813f087a 0xf0423d847903e9)) (q (w 0xc1bf83410127 0x211c398814100be 0xb140258781107e 0x4d456682930586) (w 0xa7c28a8029063a 0xb4022801f003a 0x38a014c04d0c52 0x1c4c3c68021027a)))) (q (q (q (w 0x1e3442981b90486 0x1343148045003e 0x141a010c0290a5a 0x133c26d85d30342) (w 0x15b43cd82a309ae 0x2ac4314833319b2 0x2072025c31d0526 0x32c65c85251b1e)) (q (w 0x24c3b4405f827e 0x1cc40a0805f0006 0xa4c0258781108e 0x4d41a482c3058a) (w 0xb4022801d053e 0xc74014804d0c52 0x211200ec01f0042 0x8e46e0884d196a))) (q (q (w 0x70c12d80688043 0x2cfc5668c8508be 0x20b441f88531c56 0x7c14f80370042) (w 0x86016801d008a 0x11400f83330371 0x14b4016804d0c52 0x8600e82390042)) (q (w 0x96c15080b30435 0x1e0422f834904aa 0x38ac655831d105a 0x7c0108853108e) (w 0x76016801d008a 0x7e426808d0e25 0x1c7a010c47d0529 0x741de4029808e)))))) (q (q (q (q (q (w 0x220415d8568805b 0x36fc08e8502808b 0x2e0c3c184d101e2 0xa1403240478636) (w 0x2d1c5f085828097 0x1ef46e087c2809b 0x1b4202fc01d0f5a 0x842032ce69128a)) (q (w 0x4fc38e40698ade 0x126c055848b0dfa 0x24e00e87bd0f82 0x1c0c780d911f1) (w 0x24e04980ef00e2 0xf2a04ec3950f85 0xa0c1a684030582 0x9fc59486e70f36))) (q (q (w 0xc8c1c983a70532 0x1d7c3148c310ace 0x1eec26087bd0f6a 0x743d68435089e) (w 0x126c28282e3056e 0x1eec26087ad0126 0x743de8c9702ba 0xb409e801a8157)) (q (w 0xeba00dc01d0f86 0x241c3d9802d8756 0x1ef43dc82450d66 0xb8c3e182b70982) (w 0x2ac01285050992 0x130464b815d0f76 0x24c00e87ad0f7a 0x8c09f87128157)))) (q (q (q (w 0x3902011c8450e6e 0x1e7c1b2874f0276 0x141c52380231b1e 0x9643cd8356815b) (w 0xd3413e83930a3a 0xddc1c885e70bd6 0x192404d85ff0582 0x11dc21a80890c82)) (q (w 0x337c20185070a0a 0x13b40bd408981ba 0x222059c0dd0f8e 0x29c44c80771972) (w 0x1d6c0b780b30102 0x24c0e88cdf07da 0x2ac06e822702ba 0x75c31f87f88113))) (q (q (w 0x7c40c8848308ea 0x24c05580dd0112 0x35d2044c15d0a32 0xb8406488d3007e) (w 0x241c0168726807f 0xfc731809f0d66 0x9407782eb048a 0x25a016c47707ee)) (q (w 0x8c6b783610482 0x11ec264802d015a 0x2a9c4df81eb148e 0x9407783f700da) (w 0x2ac049815d0112 0x6440598080805b 0xfe11380dd11f2 0x2d40648e5f13c1))))) (q (q (q (q (w 0x31a40b788f900db 0x20fc71a815d108e 0xb403e803f004a 0x1772016c0ef0156) (w 0xfe11c888112d6 0x325c4a387c10982 0x20600e87bd005a 0x1fe43ad83a10911)) (q (w 0x37455384770136 0x872044c02d0102 0xb2c366841f00ae 0x23a46a540578456) (w 0x11fc18c86a48127 0x17740d582850f92 0x22046a58aa7128e 0x224012801d07ee))) (q (q (w 0x84a04bc02d0472 0xfdc11c89470f12 0xb5a055c52d014f 0x84c1e085610d4e) (w 0xfdc55385dd148e 0x22046a5828509e6 0x2ce01b8239025a 0x22401280970c52)) (q (w 0x268a044c02d003a 0x221465c80979646 0xad423b80ff0a0e 0x116401a88990136) (w 0x1f54016885100e2 0x374044807d11f2 0x25244a040bf8102 0x30606e8063184a)))) (q (q (q (w 0x3ec04a80470ea5 0x1b44060889909da 0x1e0404080bf127a 0x22403e87d5105a) (w 0x2c8c3984095805a 0x2fe09e813f110a 0x336012888f1972 0x2243ea8851012a)) (q (w 0x13641198e16812b 0x22143a983f30696 0x3fc2838503078a 0x26c15a8477046e) (w 0xd444c85811652 0x128c22584590e62 0x23e43ea87f5005a 0x254044807d01ba))) (q (q (w 0x2ac442940358102 0x226461280571292 0x1f543fa801d09da 0x2b3c043405780fa) (w 0x4f444c8883009e 0x1f41188949184a 0x3465818940809f 0x34409e88850695)) (q (w 0x151c0b98027009e 0x93c3688057056a 0x37447c8035127a 0x22403e87d5005a) (w 0xbea013c081012a 0x22140768a0102b6 0x4f4039853b1cbe 0x23e4225816f027e)))))))) (q (q (q (q (q (q (q (w 0x38d4702870d00da 0x9403e87d5107e 0x137426c8e16806b 0x76c63b823304b2) (w 0x2d41a58dc9034e 0x22143a98189027e 0x1c34037813d0272 0x43c4238e2b1386)) (q (w 0x1b4401287d506d6 0xb40138035127a 0x13e044807d0102 0x4f409d80b91b4d) (w 0x13c40e80470ea6 0x20b43ea8027006a 0xb404080890f02 0x224c58b873e804f))) (q (q (w 0x1ecc64b849b1b7e 0x1f0400e802700b6 0x1454524402d803a 0x16c05787af041e) (w 0xb400d82b7003a 0x7bc233402d804e 0x9ac1c3896305de 0x137c000846908de)) (q (w 0x2f4038800500f6 0x134a01ac44f19ba 0x120c03081bb00f2 0x7c408b8191033a) (w 0xd8a01ac0dd006a 0x99c1c78c29027a 0x113c66e8c11137e 0xcc2023c027017a)))) (q (q (q (w 0x13e013802d01ba 0x57417585150561 0x45588b6e80af 0x61c430824300f6) (w 0x4f409983770162 0x141423b8c290136 0x2bc02b83f70a0e 0xd406e8047009e)) (q (w 0x11e013802d017a 0xbb4000842108d1 0x10741538cdf076a 0x1ec03c83ba8003) (w 0x374023819d00c2 0xb6013844f005a 0x1d7c151838f0f85 0x1eec44787c10f6a))) (q (q (w 0x743d68c9702ba 0x11e0168025004e 0x80c18d80ff0ead 0x8601083490fb2) (w 0x8447480ff06dd 0x9ac0da84390692 0x11bc15f81390582 0x2c0c780d900f6)) (q (w 0x940388005000e 0xadc0138047005a 0x13a425c83e48043 0x11c417082df09de) (w 0x340c277404f8c26 0x13c06482af0ae6 0x14542fc80a9009a 0x57430982eb010a))))) (q (q (q (q (w 0x8c1718028809f 0x141c0568a4708ee 0x84027802507ee 0x8e013802d008e) (w 0x9d45088d8d0899 0x6440f88513090e 0x1ec03c81528053 0x41a02dc061097a)) (q (w 0x126427a82f51316 0x130c13585f50be2 0x11ac23981d91a4a 0x3645e984d300f2) (w 0x67447a802900b6 0x8401181f10322 0x86013802d008e 0x1ac558808f0f85))) (q (q (w 0x8e00e87ad0472 0xb044fd86bd0135 0x1c401080dd1102 0xa601080270046) (w 0x11dc28a89d9066d 0x44c15382ed045a 0xb624780dd083a 0x83c023ce73032d)) (q (w 0x4f41748b2c80b7 0x16c06e80618126 0x8c014844f19ba 0x8e0108239004e) (w 0x141c02f808f1185 0x84013801d192e 0x265c63640298046 0x3644a0850708fa)))) (q (q (q (w 0x8403883f70472 0xa60148023004a 0x17e314801d0165 0x8401180250052) (w 0xdcc1d684ec8047 0x29c0104029883a 0xa2011c0230a5a 0x23c00d402981ba)) (q (w 0x6e01380210046 0x6c06e808f00c1 0x9c01080230472 0x18603781388037) (w 0x6c012805f0045 0xd4066401b8042 0x1ef43ea802710a2 0x1d4a010c01d0036))) (q (q (w 0x32e4011c13d07e2 0x15c1d888531b1e 0x37400080af103a 0xb840b4897a8003) (w 0x397c23c8acd0282 0x38d403688530682 0x20fc0008025009e 0x743de87d5105a)) (q (w 0x5744238021004e 0x342000c2b70036 0x1f5405f80219292 0xd600e87bd01b2) (w 0x400e87bd00e2 0x2232027c01b10a2 0x1d4c09e89491606 0x207442383b107e2)))))) (q (q (q (q (q (w 0x743de8029154a 0x43c44140298faa 0x1b44037813d0272 0x223c2818cb9006a) (w 0x3a3c012885100fa 0x9c000804f0052 0x10640c440358036 0x32439882d5111e)) (q (w 0x13c0148025006a 0x6c3de802710a2 0x1ef201ac001003a 0x9c00e801b005a) (w 0x2524558402d806a 0x13e000801b0faa 0x3c451d84ab19bd 0x4f461287531132))) (q (q (w 0x1f440e84cf009e 0xd402d885301ba 0x43fa801d0f7a 0xb400d87d5004e) (w 0x13e0878060805b 0xbec1a580b713e1 0x160459489e105fa 0x1cc472f80ed110a)) (q (w 0x9c09f8073027a 0x20fc03687d5105a 0x3814386801d0f7a 0x6c01680250002) (w 0x13c09f820680af 0x1c3402b86d1027a 0xb4012806d1c0a 0x6c3de807d107e)))) (q (q (q (w 0x1ef2016c001003a 0x6c000801d0042 0x3b444282fc8043 0x13c3688073027a) (w 0x1fd401381e71c56 0x6c3de807d0faa 0xb401a8001003a 0xec4011404f8042)) (q (w 0x13c40e8117108e 0xb400d87d50042 0x79c093846c8043 0x7cc4ff40238a26) (w 0x32430980911932 0xd401680290046 0x36401380010fea 0x1f400e87bd0042))) (q (q (w 0x2794429404f8036 0x32472f8753009e 0x1ef401680290042 0x400d8027003a) (w 0x20741d883f0809f 0x83409e8753009e 0x3243988023108e 0xa4012802101b2)) (q (w 0x1f40008035005a 0x6c3de87f50faa 0x53a000c027003a 0x22f4396401b8282) (w 0x944422401d8e4e 0x8e02689908043 0xc4c228811b10a9 0x2012c0011662))))) (q (q (q (q (w 0x9bc000402784da 0xb619a80008053 0x201ac1df0001 0x794000404d83d2) (w 0x15e44b8000809f 0x202dc1150001 0x434000405f8222 0x1b607e800080c3)) (q (w 0x2040c1090001 0xc3c00040858616 0x23e18880008113 0x2049c30d0001) (w 0xc4c00040958676 0x29e13980008137 0x2056c33f0001 0x9dc00040b183c6))) (q (q (w 0x2de13880008167 0x205cc1dd0001 0xc1400040bd8672 0x33646a8000817f) (w 0x2068c8c50001 0x110c00040e3925e 0x3c656b800081df 0x2079cadb0001)) (q (w 0x270400040f7969e 0x3ee1db800081f3 0x207ec4510001 0x66400040ff88aa) (w 0x41e1e180008203 0x2084c45b0001 0xe4000410b88c2 0x43659b80008073)))) (q (q (q (w 0x2087c36d0001 0x321c00041118792 0x4564dc80008227 0x208eca530001) (w 0x29ac000411f94ae 0x49e3cb8000824b 0x2096c4850001 0x1234000413387a6)) (q (w 0x40e0818000826b 0x20a0c4930001 0xf840004145892a 0x52e48080008293) (w 0x20a6c5630001 0x1ffc000414f93e6 0x55624e800082a7 0x20accaed0001))) (q (q (w 0x129c000415b95ba 0x5a64bf800082cb 0x20b8c3d10001 0xe2400041739182) (w 0x5de202800082eb 0x20bcc6d70001 0x12c4000412b8256 0x5f6240800082f7)) (q (w 0x20c4c58f0001 0x10a400041198232 0x64e20380008323 0x20cccce30001) (w 0x1ac4000419d8612 0x68e43680008343 0x20d3cae50001 0x228c00041a98822))))))) (q (q (q (q (q (q (w 0x4be09780008357 0x20d8c4270001 0x233c00041b38e8a 0x6e653b8000836b) (w 0x20ddc6750001 0x131400041c39352 0xce0198000838f 0x20e4c8e30001)) (q (w 0x131c00041cb95d2 0x74626a8000839f 0x20eac5df0001 0x1d400041d79172) (w 0x766598800080eb 0x20eecba50001 0x16400041df8b1a 0x786270800080b3))) (q (q (w 0x20f1c4e30001 0x39c000403b8076 0x3e007800081cf 0x20f2c4250001) (w 0x178c00041e79cfe 0x55e0ab800083d3 0x20f5cb630001 0x57c00041ef885e)) (q (w 0x7c61af800082bf 0x20c1c1830001 0xc400041818302 0x7ce22480008063) (w 0x20e6c1cd0001 0x13a43d34001851a 0x1d4204ac095175a 0x1d4a0fac84d1632)))) (q (q (q (w 0x1e0441688530262 0xb7c0c281aa8263 0x7de1ee86ec830b 0x42204ecc970139) (w 0x4220fcc439123e 0xb9207ec1f901fa 0x3f2084c7f9048a 0x38644df40fd8a2e)) (q (w 0xdd416d81aa83f3 0x7ee0c280ad0442 0x7fe05681e903c5 0x8065d58225032d) (w 0x17c42a802507d2 0x31600780c503ca 0x3d423e836702d9 0x3c07e80030406))) (q (q (w 0x1ec0f840c5818a 0x732075c0eb03a2 0x3c23e8c6d0856 0x87c71a416d80be) (w 0x5b42018bb108ae 0x71426481331b8a 0x17c007800301ea 0x74c0494133818a)) (q (w 0x4e40fe8c3d04a6 0x1f20b6c07b0856 0x78c0f0852f07ee 0x314007800302da) (w 0x3c07a41cd8266 0x1d418a833c81eb 0x3140b681cd0076 0x87c067407581ea))))) (q (q (q (q (w 0x31623e8c9f027e 0x208442580df0ead 0x1d4076806d018a 0x4cc007800301ea) (w 0x30c0f1407582ba 0x1d41b78002818b 0x1c203ac00f0266 0x4e2067c0750352)) (q (w 0x3d603880d900f6 0x202c40180df0e8d 0x14bc1fb81188267 0x1ec0c7810b0266) (w 0x1b4030808103ee 0x33c00780f501da 0x197c2e3407580ea 0x46c0ba81911b8a))) (q (q (w 0x5c40b281d90a2e 0x17c21c804f01d6 0x78c1008854809f 0x13c02f802503ca) (w 0x39446484ac804b 0x38423b81df0276 0x2d40bb840903c6 0xec007800302be)) (q (w 0x78c0ef40cf80be 0x1e442a80570846 0x17c03a8025019e 0x8ec2044025809e) (w 0x432067c00308ba 0x2d40674095812a 0x10ac42a815f0806 0x13c012800500f6)))) (q (q (q (w 0x3aa012c05f001e 0x32e4222404f81fa 0x18c0078025009e 0x2ea072c13900ee) (w 0x31404d40bb88fe 0x39405a8b67003a 0xc01280bb03ca 0x2c340fc40c5801e)) (q (w 0x17e4090807d0bfe 0x18c03b88e11676 0x3c0a4813900ae 0x12b203bc03b062a) (w 0x2cec02b80790276 0x15e00780c303c6 0x38405980a30bf9 0xec03b816b00ae))) (q (q (w 0x14540078075018a 0x7201dc025009e 0x1be4301401d8176 0x2d400e80231642) (w 0x1c03d842b0272 0x1d402785150076 0xee012800f0006 0x3b40668d3f13dd)) (q (w 0x13e040806100da 0x110401e8bb5193d 0x25d4393403d827e 0xf402bc2070e2a) (w 0x1eac5f180090132 0x7201ec0bf00da 0xf200ec0b5018e 0x13c00e80bb015a)))))) (q (q (q (q (q (w 0x56a01ec00f0006 0x220c07982431bce 0x32e428284c916ca 0x1dc09f805680ef) (w 0x2ec0368075007a 0xc012803b02ba 0x4fc382403d801e 0x14144f783f90e4e)) (q (w 0xc05d803d1852 0xec03680ed004a 0x4fc37c403d801e 0x30a428285031972) (w 0x57428a803d0046 0x1b4012800f00ea 0x57a012c03b0102 0xee05881fb197e))) (q (q (w 0x77c097814903cd 0x4e201dc1a90076 0x6ac00b81ff03d6 0xd2c16082430296) (w 0x7a200bc1190692 0xc540448141015a 0x5e0128075002e 0x22c201ec14b08dd)) (q (w 0x8c409a807b009e 0x3c1a4834d062a 0x15e160808100c2 0x119421f820b00a5) (w 0xb6c02b81d5023a 0x184040803d03fe 0xec0c2800f002e 0x24a007c075004a)))) (q (q (q (w 0xadc0074017862a 0x7240ec82b2801f 0x13456f40258136 0x6340d5403b877e) (w 0x1fac56f403d85be 0x55c01a80f10b7e 0xec32f808880a7 0xee02685a100b6)) (q (w 0x6aa01ac0350305 0x220423b82c10a8a 0x153417c4057954e 0x16e06b80ef02b2) (w 0x1d60ca838d17bd 0xe72016c02d0f55 0x6e00d8233046a 0x21541d1805d0135))) (q (q (w 0x66c0b18a1880f3 0x3c44082c10356 0x5440cc804480f7 0x352c18a80850382) (w 0x12a2022c1e7001e 0x5fc5268a4f079a 0x5440dc40858702 0x7bc11b80130133)) (q (w 0x5e2009c05f0006 0x8ac0dc814500ba 0x3c02f819303de 0x36fc1fb81528147) (w 0x1fe2056c0cd029a 0x3fc5b3811b0d7a 0x2cd404940b1801e 0x3c058800d04f6))))) (q (q (q (q (w 0x368a058c117005a 0x1cc43de827b002e 0x36c039401780fa 0xb400b80b10167) (w 0xe3405640bf822e 0x2fc0948081056a 0x3c00180690146 0x512034c1170a32)) (q (w 0x17c0e383e903de 0xe3415a40a3801e 0x2032056c05b030e 0x28c056805780ae) (w 0x3c01e817d175e 0x1a2056c197022e 0x4a034c0ad027e 0x4e02f83a90076))) (q (q (w 0x24c18a8d4b00f9 0xee06a87d70152 0x67401d80b30131 0x2e6438c40a9801e) (w 0x20403080f702a6 0x11dc55381a4815b 0x2b605680db0212 0x39cc00980a9027e)) (q (w 0x1a40078003032e 0x2f420a4013827a 0x4ac08481570c7a 0x309444c811302be) (w 0xfa054c3ef01ba 0xfdc01fcaa708ee 0x65c73980a9101a 0x4e00780690026)))) (q (q (q (w 0x45c01680b1002d 0xa1c02a8024802f 0x32c24b81391566 0xc009800f002e) (w 0x1c13d80fe802f 0x3c00b8025800a 0x53200bc117005a 0xad202ac0cd1b7e)) (q (w 0x20402a838d01b6 0x32e4001801700be 0x28c40a140178026 0x45c007817b028a) (w 0x39a2034c03d02fa 0x61c03a83b318ba 0xf40be805700b6 0x3c08b8197002e))) (q (q (w 0xee01d81b8802f 0x2b406d84970211 0x62401d805f00aa 0x252400181bf0382) (w 0xac0a8403b9972 0x50c0c48095009a 0x39cc20084a31132 0x2032015c00f032e)) (q (w 0x1b40a1403f807e 0xec01f84a30056 0x3c0098cb9002e 0x1bc5d981388027) (w 0x3c0a28017827e 0xc540e0815a8057 0x18c11c8d4b042e 0x1f407f8b670272))))))))) (q (q (q (q (q (q (q (w 0x94007802b001a 0x37c38a4025801e 0x2a9c5cc8c6318f6 0xe2c09f82071102) (w 0x4f401280ed00be 0x369a012c44f001e 0x9ec049802b862a 0xa1c5b381388077)) (q (w 0x3fc003803f801e 0x136007803b001a 0x70410b82131605 0x32e46d3831502b6) (w 0x3c01b80251292 0x514097807280ab 0x15e007817b01fe 0xb0402dc881040d))) (q (q (w 0x2040278e691462 0x3c09e80a300ae 0xf40be8117089e 0x704556813880af) (w 0x1a407f8189025e 0xf40be8117001e 0x2043278e6880d3 0x5f402b894900d2)) (q (w 0x45c0168055007a 0x4c314800f0a5a 0x8e46f3819880ab 0x182c0ef4057801e) (w 0x46c509817280d3 0x1a4013823900d2 0x8e402b813900c6 0x674007809900fa)))) (q (q (q (w 0x24c18a8650804f 0x10b42c9803904f6 0x9c003813f0372 0x9e009844f001e) (w 0x7604c801d00e5 0xc540448ab70361 0xe603e82391a96 0x3c0ce8027003a)) (q (w 0x92013c0550026 0x1c52012c013005a 0x85c48580bb0106 0x56a02bc2390ad2) (w 0xb0402b81c11c62 0x81c6a58881062a 0x9c076805f027e 0x113c007813d004a))) (q (q (w 0x50a012c0550026 0xa1c04c81bb020e 0x6fa013c00f007e 0x1c02bc1b90382) (w 0x9e007819d004e 0x154013802d0099 0x9e00780251292 0x1b40df81c100ed)) (q (w 0x944a4802700be 0x1b42012c055001e 0x4bc09c4027808a 0x9a026c16900de) (w 0x1ca034c04500fa 0x39cc026806901b2 0x3c02a8025032e 0x17c029804e809b))))) (q (q (q (q (w 0xac0d0404f80c2 0xae0078e7300d2 0x134015803502ad 0x940cb8e73009e) (w 0x4e007801300aa 0xbe40318377047d 0x3540c980ef0272 0x21a012c00f0132)) (q (w 0x22bc2b881bd0496 0x1034231841707b2 0x1cc2015c0fb0d9a 0x27428282c707ee) (w 0x1440158c291b6a 0x340dc805d0172 0x940378139027e 0x2cc09e8013001e))) (q (q (w 0x23ca012c003022e 0x352c44085990096 0x4f409c80630472 0x264050807d0326) (w 0x18a4007803702aa 0x5c08b852d0026 0x7b2015c025089e 0x6e413d803582ce)) (q (w 0x5c015800702aa 0x3c012844f022e 0x3c01f8154802f 0x2c0c0a38212804b) (w 0x32e44a48217042a 0x14b431481b90382 0x5c0078025001a 0xd401d4025822e)))) (q (q (q (w 0x9400280070372 0x5e0078017022e 0x966a5838318c1 0x12840128e3b03b5) (w 0x2cc001813d003a 0x67401c8099027e 0x5c009800f0af6 0x96023800e803b)) (q (w 0x1b4200ec017003a 0xae3b888b3146a 0x6e404d800d007d 0x252400b81bf0382) (w 0x15a006c00f003a 0x7400680071292 0x4c2003c00f002e 0x360368c29137e))) (q (q (w 0x1c00bc0ed00be 0x8e403e40078026 0x18c06e89410182 0x194007401d9132) (w 0x5bc2b48206806b 0x70402e8049085a 0x4bc04d8093029e 0x4f40378139027e)) (q (w 0x24c05c810e8073 0x25241a583150112 0xd401dc01d0072 0x3c0038013007a) (w 0xf61608db4806b 0x2dc069819f0572 0x25240318940807f 0x12606c80730272)))))) (q (q (q (q (q (w 0x4c007803f006a 0x2c0c10c4035800e 0x25240d5807b02de 0x9c01d803905be) (w 0x1c01a803f003a 0x3c024800f0026 0x1e0098017000e 0x21ba009c0ab00d5)) (q (w 0x2524119802f027e 0x2e844288d73069a 0xdc035852d0026 0x112009c00f000e) (w 0x3c6a5831500b2 0x25c6d340178026 0x21443688059062a 0x1c007801700fa))) (q (q (w 0x2ac03840178026 0x9e0098007001e 0x12bc04583e30109 0x2bc457e84cb07be) (w 0x3a3c0e2888f0816 0x2074021801d101a 0x20b43c088510da2 0x3c00b802700fa)) (q (w 0x40200bc013000e 0x352c10b83150382 0x3c0248016803b 0x193c09540178026) (w 0x251c2978810804f 0x2a9c636813f1972 0x2ea40078239004e 0x1b400980610102)))) (q (q (q (w 0x9e003801700be 0x214440e88830209 0x3b4013882d0f02 0x2ea400c806d00be) (w 0x4c00b80610102 0x82438e4007800e 0x33c204809f08fe 0x7c42940138006)) (q (w 0x311c0468ba0802f 0x664a4807f069a 0x4942c881ad011d 0x69c17386630052) (w 0x184c4648c130b06 0x72c277401f896e 0x184c2b98d03004f 0xbe00382f28053))) (q (q (w 0x73a00dc01b1359 0x3e408b8d25145a 0x29c0b4800f03ba 0x32fc0d94035800e) (w 0x1c053805f03be 0x36c09b8000806f 0x107407383730222 0x28d4310400180be)) (q (w 0xe606a80db0ee2 0xe601c8b350341 0x3c09c8ab70135 0x36076800c8077) (w 0x8e43eb8bd50075 0x1c552800f0062 0xc40078039001a 0x1c0008aa5041e))))) (q (q (q (q (w 0xe8c5ea81de801b 0x23bc0c484f100be 0x39d42cb8c99130a 0x65c25b801f0b2a) (w 0x4c007401f9696 0xc1a009c0b500be 0x8e400e4039967e 0x57c031800f003b)) (q (w 0x1cc43df80388077 0x3c009803b0f7a 0x3408b80138006 0xee1fb8b208073) (w 0x1efc01fc1b71039 0x1ef4398882d0f02 0xe401dc00f0076 0x1c0068003003e))) (q (q (w 0x3c08b806a801b 0x379c332400d801a 0x8e4309802f015e 0x7e00780070062) (w 0x1c02f8a130825 0xe6163809c805f 0xe439b8a270e5d 0xc4007802f1102)) (q (w 0x11c006801f000e 0x2f8a00fc00d001e 0xb04173816103a6 0x1c309802d0052) (w 0x84a006c00d003e 0x8e41fb887b0e2e 0x1e0400d88528053 0x6e3de8731105a)))) (q (q (q (w 0xa429680130075 0x3c314800d0036 0x3a006c01f0006 0xc400681fd1102) (w 0x17c2044013800e 0x20b43c087bf007e 0x31b444087bd0e62 0x340fe80130006)) (q (w 0x2b2c08f400d801e 0x1c0be818d0027 0x12fc02080868037 0xd0c1b483d902c6) (w 0x45428a801b09ee 0x106c09181431312 0x14418a807902f2 0x344102805d0922))) (q (q (w 0xdc0ef81c3000a 0x34053800f00be 0x22040184005800e 0x1c053800f13d6) (w 0x16445f086688037 0x6040d3829704c2 0xae4081818b05de 0x754516807101c6)) (q (w 0x77401a81170036 0x34053800f02d2 0x92200dc005000e 0xae40408dff035e) (w 0x75c06e815501c6 0x1c00680a7001e 0x7cc0c681a6803f 0x145402d82c1023e))))))) (q (q (q (q (w 0x6ec00d801f03aa 0x1c00680a7001e 0x30a44df401b800a 0x37401881b300da) (w 0x1b401e401f800e 0x29c00781b30572 0xa6006801b000e 0x14540cb854b0025)) (q (w 0x6d4516831502d2 0x7c0ea802901b2 0x1c00680a70036 0x16fc52e4005800a) (w 0x311460984eb034e 0x1c25b8005000e 0x38342738026801b 0xb4048861304ca))) (q (q (w 0x72009c005000e 0x994472401b80ce 0x8c52e853d07b6 0x13941688bbf017a) (w 0x65c0168e0d025a 0x1400780130c26 0x254c00b4013800e 0x4ec65c823903ea)) (q (w 0x5e0078005027e 0x4fc09d84311b4d 0x4c00b800f000a 0x4fc00c4013822e) (w 0x4c08b8005001e 0x9944ec83288027 0x1c002800d08ee 0x4c00781971ce6)))) (q (q (q (w 0x5e09f8004801b 0x34009806b001d 0x4ec0008cb0801b 0x60068007000a) (w 0x1409d801b0de9 0x2f1200cc00f13ae 0x363c00c88191c86 0x3c00080030042)) (q (w 0x4c00680171972 0xc43bb80028003 0x5c0038cb90002 0x92000c00f0026) (w 0x49a000c0010026 0xbfc0ea851503a6 0x24019819501d2 0x20416082dd1752))) (q (q (w 0x234c2e7806100be 0x32407181b30572 0x140038001014e 0x2001c00b0003) (w 0x44000400586b6 0x2600a8000800f 0x292000c3590001 0x2e00380030012)) (q (w 0x141401581891a7d 0x2c0d186d107ee 0x140048003000e 0x2) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h31 h32 h39 h48 h55 h59 h61 h79 h80 h95 h96 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2575209 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4102,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),(R u48 Z2031 48),Z2966⟩,⟨Z369,(R u18 Z1293 18),Z2233,Z3430⟩,⟨Z650,Z1478,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3905⟩,⟨Z940,(R u39 Z1764 39),Z2719,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1167,Z2106,Z3013⟩,⟨(R u65 Z446 65),Z1343,Z2276,Z3553⟩,⟨(R u80 Z709 80),Z1507,(R u34 (R u18 Z2560 18) 34),Z3926⟩,⟨(R u18 Z971 18),(R u34 Z1814 34),(R Z2750 u125 125),Z4028⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4155,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1200 32),(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z533 u15 15),Z1394,(R Z2323 u125 125),Z3665⟩,⟨(R u80 Z814 80),(R Z1547 u96 96),Z2624,Z3945⟩,⟨Z1023,(R Z1900 u103 103),Z2789,Z4048⟩⟩,⟨⟨(R Z296 u66 66),Z1254,Z2198,(R (R Z3224 u125 125) u128 128)⟩,⟨Z562,Z1430,Z2348,Z3816⟩,⟨(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),Z2654,Z3984⟩,⟨Z1059,(R u39 Z1962 39),Z2921,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),Z2070,Z2977⟩,⟨Z406,(R u18 Z1303 18),(R u48 Z2241 48),Z3491⟩,⟨(R u79 Z656 79),(R Z1494 u95 95),Z2488,Z3912⟩,⟨Z950,Z1781,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4013⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1177 u95 95),Z2114,Z3071⟩,⟨(R u65 Z452 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3613⟩,⟨(R u80 (R u79 Z751 79) 80),(R u32 Z1512 32),(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),Z2755,Z4032⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4159,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1214,(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u79 Z544 79),(R u32 Z1401 32),Z2329,Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2632,Z3951⟩,⟨Z1037,(R u34 Z1910 34),(R u127 Z2843 127),Z4054⟩⟩,⟨⟨(R u39 Z316 39),Z1264,Z2207,(R Z3229 u128 128)⟩,⟨(R u80 Z610 80),(R Z1442 u96 96),Z2365,Z3848⟩,⟨(R u82 Z912 82),(R u98 Z1735 98),Z2670,Z3992⟩,⟨Z1069,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,Z2083,Z2991⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2253,Z3498⟩,⟨(R u79 Z660 79),(R Z1498 u125 125),Z2513,Z3916⟩,⟨Z961,(R Z1795 u103 103),Z2733,Z4017⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u34 Z2122 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R Z510 u66 66),Z1375,Z2303,Z3637⟩,⟨(R u80 (R u79 Z759 79) 80),(R u32 Z1516 32),Z2598,(R Z3936 u120 120)⟩,⟨(R u82 Z999 82),(R u39 Z1866 39),Z2762,Z4039⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4163 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1234 u96 96) u120 120),Z2172,Z3197⟩,⟨Z548,(R u32 Z1411 32),(R u48 Z2333 48),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),(R Z2642 u123 123),Z3956⟩,⟨Z1044,(R u34 Z1918 34),Z2872,Z4059⟩⟩,⟨⟨Z329,Z1273,(R Z2220 u123 123),Z3318⟩,⟨Z628,Z1447,(R Z2377 u112 112),Z3868⟩,⟨Z922,(R u98 Z1740 98),Z2682,Z3998⟩,⟨Z1075,(R u39 Z2014 39),Z2947,Z4094⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2093,Z2997⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),Z2265,Z3519⟩,⟨Z671,(R u32 Z1502 32),Z2539,Z3921⟩,⟨Z965,(R u34 Z1802 34),Z2742,Z4023⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4151,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1191 32),(R u34 Z2132 34),Z3111⟩,⟨Z521,(R (R Z1390 u95 95) u123 123),Z2309,Z3644⟩,⟨(R (R u79 Z776 79) u95 95),Z1535,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3941⟩,⟨(R u82 Z1010 82),Z1886,Z2778,Z4044⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z555 79),Z1423,(R u48 Z2342 48),Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1692 65) 98),(R Z2646 u123 123),Z3960⟩,⟨Z1052,(R u98 Z1942 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4063⟩⟩,⟨⟨(R u79 Z340 79),Z1282,(R u48 Z2224 48),Z3327⟩,⟨(R u79 Z645 79),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u127 Z2420 127),Z3899⟩,⟨Z935,(R u39 Z1751 39),(R Z2699 u120 120),Z4005⟩,⟨(R u18 Z1083 18),(R u48 (R u39 Z2020 39) 48),(R (R Z2960 u123 123) u125 125),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4114,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),Z2064,Z2968⟩,⟨(R (R Z377 u16 16) u136 136),(R u18 Z1297 18),(R u48 Z2235 48),Z3441⟩,⟨Z652,Z1479,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3907⟩,⟨Z941,(R u39 Z1765 39),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1168,Z2109,Z3015⟩,⟨(R u65 Z447 65),Z1344,Z2281,Z3559⟩,⟨(R u80 Z713 80),Z1508,(R u34 (R u18 Z2561 18) 34),Z3927⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),(R Z2751 u125 125),Z4029⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,(R u32 Z1202 32),(R u98 Z2154 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u79 Z539 79),(R u32 Z1395 32),(R Z2325 u125 125),Z3670⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R Z1552 u96 96),Z2626,Z3947⟩,⟨Z1025,(R Z1901 u103 103),Z2799,Z4049⟩⟩,⟨⟨Z300,Z1259,Z2200,(R (R Z3225 u125 125) u128 128)⟩,⟨Z565,Z1436,Z2354,Z3817⟩,⟨(R u82 Z907 82),(R u98 Z1730 98),Z2655,Z3985⟩,⟨Z1063,(R u39 Z1965 39),Z2922,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1113 82),Z2076,Z2978⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),(R u48 Z2242 48),Z3493⟩,⟨(R u79 Z657 79),(R (R Z1495 u95 95) u125 125),Z2499,Z3913⟩,⟨Z951,Z1782,Z2727,Z4014⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1179 u95 95),Z2115,Z3085⟩,⟨Z455,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3632⟩,⟨(R u80 (R u79 Z752 79) 80),(R u32 Z1513 32),(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨(R u18 Z985 18),Z1852,Z2756,Z4033⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4160,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2161 98),(R Z3123 u128 128)⟩,⟨(R u79 Z545 79),Z1404,(R u48 Z2330 48),Z3726⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2633,Z3953⟩,⟨Z1038,(R u34 Z1911 34),(R u127 Z2847 127),Z4055⟩⟩,⟨⟨(R u39 Z319 39),Z1265,Z2211,(R u127 Z3260 127)⟩,⟨Z615,(R Z1443 u96 96),Z2374,Z3849⟩,⟨(R u82 Z914 82),(R u98 Z1736 98),Z2671,Z3995⟩,⟨Z1070,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1135,Z2086,Z2992⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),Z2257,Z3505⟩,⟨Z663,(R (R Z1499 u95 95) u125 125),Z2525,Z3917⟩,⟨Z962,Z1799,Z2736,Z4018⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1184 32),(R u34 Z2125 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R Z511 u66 66),Z1381,Z2304,Z3639⟩,⟨(R u79 Z761 79),Z1532,Z2610,Z3937⟩,⟨(R u82 Z1000 82),(R u39 Z1867 39),Z2767,Z4040⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4164 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,Z2174,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z550 79),(R u32 Z1412 32),Z2337,Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),Z2643,(R Z3957 u120 120)⟩,⟨Z1046,(R u34 Z1922 34),Z2875,Z4060⟩⟩,⟨⟨(R u79 Z331 79),Z1274,(R Z2221 u123 123),Z3321⟩,⟨Z637,Z1452,(R Z2378 u112 112),Z3895⟩,⟨Z924,(R u98 Z1742 98),Z2693,Z4002⟩,⟨Z1076,(R u48 (R u39 Z2016 39) 48),Z2948,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2096,Z2998⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),Z2269,Z3521⟩,⟨Z691,(R u32 Z1503 32),Z2541,Z3922⟩,⟨Z966,(R u34 Z1810 34),Z2745,Z4024⟩⟩,⟨⟨⟨Z173,Z4152,Z173,Z173⟩,(R u32 Z1196 32),(R u34 Z2134 34),Z3112⟩,⟨Z522,(R Z1391 u123 123),Z2313,Z3649⟩,⟨(R u80 (R u79 Z804 79) 80),Z1536,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3942⟩,⟨(R u82 Z1011 82),Z1887,Z2779,Z4045⟩⟩,⟨⟨(R u65 Z238 65),Z1247,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3221⟩,⟨(R u79 Z556 79),Z1424,(R u48 Z2343 48),Z3800⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1694 65) 98),Z2647,Z3981⟩,⟨Z1053,(R u98 Z1948 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4064⟩⟩,⟨⟨(R u79 Z343 79),Z1285,(R u48 Z2228 48),Z3328⟩,⟨(R u79 Z646 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u127 (R u79 Z2424 79) 127),Z3900⟩,⟨Z936,(R u39 Z1752 39),Z2700,Z4006⟩,⟨(R u18 Z1087 18),(R u39 Z2021 39),(R (R Z2961 u123 123) u125 125),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),Z2065,Z2969⟩,⟨(R (R Z378 u16 16) u136 136),(R u18 Z1299 18),(R u48 Z2236 48),Z3488⟩,⟨Z653,Z1481,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3908⟩,⟨Z948,Z1770,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4011⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1171,Z2111,Z3016⟩,⟨(R u65 Z449 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2285,Z3582⟩,⟨Z716,Z1509,(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),(R Z2752 u125 125),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4157,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1205,(R u98 Z2157 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z541,(R u32 Z1399 32),(R Z2326 u125 125),Z3697⟩,⟨Z830,(R u32 Z1617 32),Z2627,Z3948⟩,⟨Z1027,Z1905,(R Z2802 u120 120),Z4051⟩⟩,⟨⟨(R u39 Z307 39),Z1260,Z2201,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u80 Z597 80),Z1440,Z2361,Z3823⟩,⟨(R u82 Z909 82),(R u98 Z1731 98),Z2656,Z3986⟩,⟨Z1064,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2932,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4120 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),Z2077,Z2989⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2247,Z3495⟩,⟨(R u79 Z658 79),(R (R Z1496 u95 95) u125 125),Z2511,(R Z3914 u120 120)⟩,⟨Z952,Z1792,Z2729,Z4015⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4145 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1180 u95 95),Z2117,Z3087⟩,⟨Z460,Z1369,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3633⟩,⟨(R u80 (R u79 Z754 79) 80),(R u32 Z1514 32),Z2594,Z3934⟩,⟨(R u82 Z997 82),(R u39 Z1854 39),Z2757,Z4034⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4161,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1232 u96 96) u120 120),(R u98 Z2163 98),Z3177⟩,⟨Z546,(R u32 Z1406 32),(R u48 Z2331 48),Z3745⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2639,Z3954⟩,⟨Z1039,(R u34 Z1916 34),(R u127 Z2850 127),Z4057⟩⟩,⟨⟨(R Z321 u15 15),Z1267,(R Z2217 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z618,(R Z1445 u96 96),Z2375,Z3854⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1737 98),Z2673,Z3996⟩,⟨Z1072,Z2011,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2089,Z2994⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),Z2258,Z3506⟩,⟨Z664,Z1500,Z2537,Z3918⟩,⟨Z963,(R u34 Z1800 34),Z2738,Z4020⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1187 32),(R u34 Z2128 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z512,(R Z1388 u95 95),Z2306,Z3641⟩,⟨(R u79 Z763 79),Z1533,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3938⟩,⟨(R u82 Z1007 82),(R u39 Z1868 39),Z2768,Z4042⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,Z2179,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R u32 Z1413 32),Z2339,Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),(R Z2644 u123 123),Z3958⟩,⟨Z1048,(R u98 Z1936 98),Z2878,(R Z4061 u120 120)⟩⟩,⟨⟨Z332,Z1277,(R Z2222 u123 123),Z3324⟩,⟨Z638,Z1455,(R Z2379 u112 112),Z3896⟩,⟨Z926,(R u98 (R Z1745 u66 66) 98),(R Z2694 u120 120),Z4003⟩,⟨(R u18 Z1077 18),(R u39 Z2017 39),Z2958,(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4129 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1159,Z2102,Z3003⟩,⟨(R u65 Z441 65),(R u82 Z1334 82),(R Z2271 u112 112),Z3524⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1504 32),(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨Z967,(R u34 Z1811 34),(R Z2747 u125 125),Z4026⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,(R u32 Z1197 32),(R u98 Z2145 98),Z3113⟩,⟨Z528,(R (R Z1392 u95 95) u123 123),Z2315,Z3651⟩,⟨(R u80 (R u79 Z805 79) 80),Z1545,Z2621,Z3943⟩,⟨(R u82 Z1012 82),Z1888,Z2787,(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3222⟩,⟨(R u79 Z557 79),Z1428,(R u48 Z2344 48),Z3810⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1695 65) 98),Z2652,Z3982⟩,⟨Z1057,(R u98 Z1949 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4081⟩⟩,⟨⟨(R Z349 u103 103),Z1286,(R u48 Z2229 48),Z3357⟩,⟨(R u79 Z647 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u127 (R u79 Z2427 79) 127),Z3901⟩,⟨Z937,Z1756,Z2706,Z4007⟩,⟨(R u18 Z1088 18),(R u48 Z2025 48),(R (R Z2964 u123 123) u125 125),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),Z2067,Z2972⟩,⟨Z402,(R u18 Z1302 18),(R u48 Z2240 48),Z3489⟩,⟨Z654,Z1490,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3910⟩,⟨Z949,Z1780,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4012⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),Z2112,Z3017⟩,⟨(R u65 Z450 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2294,Z3587⟩,⟨Z722,Z1510,(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),Z2753,Z4031⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4158 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1211,(R u98 Z2158 98),(R Z3121 u123 123)⟩,⟨(R u79 Z543 79),(R u32 Z1400 32),(R Z2328 u125 125),Z3703⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2630,Z3950⟩,⟨Z1032,(R u34 Z1906 34),(R Z2805 u120 120),Z4052⟩⟩,⟨⟨(R u39 Z310 39),Z1262,Z2205,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u80 Z604 80),(R Z1441 u96 96),Z2363,Z3847⟩,⟨(R u82 Z910 82),(R u98 Z1732 98),Z2665,Z3990⟩,⟨Z1065,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4121,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),Z2080,Z2990⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),Z2252,Z3496⟩,⟨(R u79 Z659 79),(R (R Z1497 u95 95) u125 125),Z2512,Z3915⟩,⟨Z960,(R Z1794 u103 103),Z2730,Z4016⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4146 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1181 u95 95),(R u34 Z2119 34),Z3091⟩,⟨(R Z509 u66 66),Z1370,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3635⟩,⟨(R u80 (R u79 Z757 79) 80),(R u32 Z1515 32),Z2597,Z3935⟩,⟨(R u82 Z998 82),(R u39 Z1855 39),Z2761,Z4037⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4162 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1233 u96 96) u120 120),Z2170,Z3194⟩,⟨Z547,(R u32 Z1407 32),(R u48 Z2332 48),Z3756⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),(R Z2641 u123 123),Z3955⟩,⟨Z1043,(R u34 Z1917 34),(R (R Z2855 u103 103) u120 120),Z4058⟩⟩,⟨⟨(R u79 Z328 79),Z1268,(R Z2219 u123 123),Z3317⟩,⟨Z624,(R Z1446 u96 96),(R Z2376 u112 112),Z3866⟩,⟨Z917,(R u98 Z1739 98),Z2681,Z3997⟩,⟨Z1074,(R u48 (R u39 Z2013 39) 48),Z2946,Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4126,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2091,Z2995⟩,⟨(R Z429 u137 137),(R u82 Z1329 82),Z2259,Z3517⟩,⟨Z669,(R u32 Z1501 32),Z2538,Z3920⟩,⟨Z964,(R u34 Z1801 34),Z2739,Z4021⟩⟩,⟨⟨⟨Z139,Z4150,Z139,Z139⟩,(R u32 Z1190 32),(R u34 Z2131 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z516,(R (R Z1389 u95 95) u123 123),Z2307,Z3642⟩,⟨(R u79 Z765 79),Z1534,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3939⟩,⟨(R u82 Z1009 82),Z1877,Z2776,Z4043⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1239,(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z554,Z1418,(R u48 Z2341 48),Z3794⟩,⟨(R u18 Z890 18),(R u98 (R u65 Z1689 65) 98),(R Z2645 u123 123),Z3959⟩,⟨Z1051,(R u98 Z1937 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4062⟩⟩,⟨⟨(R u79 Z334 79),Z1280,Z2223,Z3325⟩,⟨(R Z640 u15 15),Z1464,(R Z2381 u112 112),Z3898⟩,⟨Z934,Z1746,(R Z2696 u120 120),Z4004⟩,⟨(R u18 Z1081 18),(R u48 (R u39 Z2019 39) 48),(R (R Z2959 u123 123) u125 125),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1161,Z2103,Z3004⟩,⟨(R u65 Z443 65),Z1341,(R Z2275 u112 112),Z3546⟩,⟨(R (R Z695 u16 16) u142 142),Z1506,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z970,(R u34 Z1813 34),(R Z2748 u125 125),Z4027⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4154 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1199 32),(R u98 Z2148 98),Z3117⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),Z2317,Z3661⟩,⟨(R u80 (R u79 Z808 79) 80),Z1546,Z2623,Z3944⟩,⟨Z1021,Z1898,Z2788,Z4047⟩⟩,⟨⟨Z244,Z1251,Z2197,Z3223⟩,⟨Z558,Z1429,(R u48 Z2345 48),Z3813⟩,⟨(R u82 Z903 82),(R u34 Z1719 34),Z2653,Z3983⟩,⟨Z1058,(R u39 Z1959 39),Z2912,Z4082⟩⟩,⟨⟨Z353,(R u18 Z1290 18),(R u48 Z2230 48),Z3382⟩,⟨(R u79 Z648 79),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u48 Z2446 48),Z3902⟩,⟨Z938,(R u39 Z1763 39),Z2710,Z4008⟩,⟨(R u18 Z1089 18),(R u48 Z2028 48),Z2965,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
