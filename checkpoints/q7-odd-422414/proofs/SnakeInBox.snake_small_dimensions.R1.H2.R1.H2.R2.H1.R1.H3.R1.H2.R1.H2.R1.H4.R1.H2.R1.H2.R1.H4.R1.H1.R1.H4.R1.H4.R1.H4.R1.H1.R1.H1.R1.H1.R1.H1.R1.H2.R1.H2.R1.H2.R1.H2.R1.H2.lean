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
private def s2576964 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 138550143057966) (lf 548871) (lf 548871)) (lf 90067113590792198824411146) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 112710479126669) (lf 16644874360) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 8043744303020015894674) (lf 9298276040563618513076)) (node (lf 12282159251) (lf 66524279136297) (lf 51133398278219) (lf 3277107)) (node (lf 1368227) (lf 1597507) (lf 958565) (lf 13087473688))) (node (node (node (lf 4764803079) (lf 119859250413626) (lf 4764803079) (lf 4764803079)) (lf 4094009387) (lf 14832738507) (lf 16040960177)) (node (lf 11745239183) (lf 133602810945683) (lf 16443449557) (lf 136905574121688)) (node (lf 50029725442067) (lf 1116994424494424216) (lf 999920078253801626) (lf 3162451)) (node (lf 56628003282983) (lf 1745097) (lf 1071984270166999238) (lf 13087506460))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 4966629390) (lf 63779392733266)) (node (lf 5570453523) (lf 7852204085) (lf 118211661586583) (lf 139104127525053)) (node (lf 12550627467) (lf 103366643761306) (lf 121510733455517) (lf 3309933)) (node (lf 127005338427527) (lf 127008023044231) (lf 16712016073) (lf 1597475))) (node (node (node (lf 5033385995) (lf 136353804124246) (lf 5033385995) (lf 5033385995)) (lf 1071953480082833550) (lf 50033618214931) (lf 66528306159701)) (node (lf 30238247673875) (lf 30790016876566) (lf 5973286937) (lf 3326217)) (node (lf 1237135) (lf 103916399665309) (lf 753752) (lf 117657408552976)) (node (lf 11342766217) (lf 13490512009) (lf 130307900334251) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 102815948431499) (lf 981896882577490058) (lf 16980484269)) (node (node (lf 918828891648401546) (lf 133056342933606) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284424723) (lf 1744981) (lf 2039929)) (node (lf 14429642887) (lf 3825541145) (lf 50583642456090) (lf 3350935)) (node (lf 10773348927599370633250) (lf 811075) (lf 2007269) (lf 15369175064))) (node (node (node (lf 2617434119) (lf 128655343566906) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 14027432077) (lf 15906709681)) (node (lf 360314359609671692) (lf 133603213598867) (lf 1761367) (lf 1121530463204868280)) (node (lf 10404368996933625331722) (lf 32439015923739) (lf 6241869909) (lf 3211609)) (node (lf 56628003266567) (lf 1876181) (lf 1071984270166769830) (lf 126454307012636))) (node (node (node (lf 110510650499207) (lf 16241279043) (lf 110510650499207) (lf 110510650499207)) (lf 26941189349391) (lf 663569) (lf 134706483716307)) (node (lf 12013723795) (lf 12148170901) (lf 972895731106496662) (lf 139104060407996)) (node (lf 120409073868939) (lf 4094124085) (lf 139103053717661) (lf 3309941)) (node (lf 8486285992611741450374) (lf 1646665) (lf 9150634525732254580904) (lf 14362632278))) (node (node (node (lf 11476770955) (lf 126458467762266) (lf 11476770955) (lf 11476770955)) (lf 3288719401) (lf 102158438002440724053245970) (lf 112434528969722038816768052)) (node (lf 47832446984199) (lf 100617327796375) (lf 119311441764505) (lf 3326231)) (node (lf 14966546575) (lf 139100906021021) (lf 63229100089443) (lf 126453501706256)) (node (lf 12416524425) (lf 15638143177) (lf 1071986469458493610) (lf 100067235512366)))) (node (node (node (node (lf 1335435) (lf 126456051843126) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 5436448843) (lf 1958123)) (node (node (lf 1140973575) (lf 136355146301546) (lf 1140973575) (lf 1140973575)) (lf 92484965266054652776169490) (lf 6241853525) (lf 66527500640313)) (node (lf 1253401) (lf 136901614297269) (lf 121510733439179) (lf 3260741)) (node (lf 1482921) (lf 1859779) (lf 57181517660230) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 12684992683) (lf 8707854109071898132620) (lf 130857723101360)) (node (lf 14027202705) (lf 8929061900174174208146) (lf 48384350765126) (lf 68727329235005)) (node (lf 14698127515) (lf 32438948806682) (lf 68725718605853) (lf 3162467)) (node (lf 88859811120682653817520134) (lf 6912811079) (lf 66527500754985) (lf 138548935098396))) (node (node (node (lf 900803498022609030) (lf 16912449603) (lf 900803498022609030) (lf 900803498022609030)) (lf 26391433527310) (lf 14027399313) (lf 134156727894226)) (node (lf 14161436819) (lf 16443187381) (lf 5973401685) (lf 1949918)) (node (lf 414364153013288972) (lf 68723570860085) (lf 1135028616763703452) (lf 3219847)) (node (lf 3825541159) (lf 5973352521) (lf 59380809351242) (lf 1335397))) (node (node (node (lf 13624270987) (lf 138553095848026) (lf 13624270987) (lf 13624270987)) (lf 11879702701) (lf 118211795902611) (lf 136905641320661)) (node (lf 100615582834835) (lf 828762948696850582) (lf 136903762026649) (lf 3260709)) (node (lf 1253521) (lf 1135011022429913244) (lf 133606435250403) (lf 138548129792016)) (node (lf 1400875) (lf 1663051) (lf 68726792478797) (lf 117659421818926)))) (node (node (node (node (lf 873787397950750854) (lf 138550679928886) (lf 873787397950750854) (lf 873787397950750854)) (lf 8633859947400709554314) (lf 7315529805) (lf 16040943791)) (node (node (lf 9961448974183116652550) (lf 138555109113976) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 100617462112403) (lf 14564368595) (lf 66527433523256)) (node (lf 119309428007061) (lf 136901614280857) (lf 122610245066907) (lf 3211591)) (node (lf 1876149) (lf 1646787) (lf 128108608643271) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 827459) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 5033746447) (lf 64329148555347)) (node (lf 3422740499) (lf 4094074931) (lf 122610110882003) (lf 68726725247036)) (node (lf 120407060603019) (lf 102816351084699) (lf 6241755165) (lf 3309929)) (node (lf 100616656707719) (lf 56630687883271) (lf 15638257865) (lf 12215148598))) (node (node (node (lf 1812062219) (lf 15369683030) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 63227757764691) (lf 1099011914909499570)) (node (lf 117110136316053) (lf 31339772796951) (lf 66526426882073) (lf 3293443)) (node (lf 14832607389) (lf 4094009373) (lf 1827035) (lf 95667175669776)) (node (lf 7046832169) (lf 3837319128084159971336) (lf 131407546245347) (lf 15704342563))) (node (node (node (lf 7453250302387237781643) (lf 15705350250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686289) (lf 120410953375891) (lf 139104933028053)) (node (lf 14429659287) (lf 3825655861) (lf 1117012018962530456) (lf 3211559)) (node (lf 319523) (lf 4026990640) (lf 1876069) (lf 95667712540696)) (node (lf 32438747488267) (lf 6107521035) (lf 13429788191944442740780) (lf 126455514972206))))) (node (node (node (node (node (lf 548875) (lf 102266795671606) (lf 548875) (lf 548875)) (lf 102816082665643) (lf 120410282221707) (lf 139104127639725)) (node (node (lf 112711552868493) (lf 16912449637) (lf 112711552868493) (lf 112711552868493)) (lf 63225610018867) (lf 8929188018558074372242) (lf 9150688575524852891828)) (node (lf 14429642899) (lf 66524279136281) (lf 51133398278171) (lf 3326259)) (node (lf 1400995) (lf 581699) (lf 1876195) (lf 117657945423896))) (node (node (node (lf 1543626759) (lf 12483076154) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 15906480331) (lf 16040927441)) (node (lf 11745222795) (lf 102816619585683) (lf 16443482325) (lf 136905574121656)) (node (lf 50031738724379) (lf 1531963) (lf 990912328639266970) (lf 3277139)) (node (lf 56628540153895) (lf 1876169) (lf 1071984270166999206) (lf 117658213859356))) (node (node (node (lf 9740205152083657170950) (lf 15436636262) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8707709976289488486540) (lf 1712209) (lf 63779392733234)) (node (lf 12013707411) (lf 7852236853) (lf 999917878962176198) (lf 139104597410012)) (node (lf 14698111115) (lf 846779546229620890) (lf 139103053766861) (lf 3342701)) (node (lf 127005875298439) (lf 1035945575462789314) (lf 16712016041) (lf 1335363))) (node (node (node (lf 5033517067) (lf 138552827412566) (lf 5033517067) (lf 5033517067)) (lf 1071952929991475342) (lf 63227757748243) (lf 66528306159669)) (node (lf 30238247673863) (lf 30239925518358) (lf 8120901657) (lf 3162383)) (node (lf 1826967) (lf 139100906021045) (lf 753744) (lf 119856431841296)) (node (lf 15637749927) (lf 14564335817) (lf 130307900137643) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 119858981978166) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 1053954476615417994) (lf 15906480301)) (node (node (lf 918828892453707914) (lf 136354877866086) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878470707) (lf 5973385299) (lf 66528306077785)) (node (lf 14429905047) (lf 8120639529) (lf 50583642390554) (lf 3178821)) (node (lf 1384611) (lf 1630403) (lf 1892455) (lf 126454038577176))) (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 15906611405) (lf 130857723298000)) (node (lf 360314359609671688) (lf 6863008549520194945170) (lf 48934106587207) (lf 2072701)) (node (lf 10537361555) (lf 32989308665898) (lf 6241869901) (lf 3244381)) (node (lf 56628540137479) (lf 1026937276964864194) (lf 1071983720075411622) (lf 128653330300956))) (node (node (node (lf 92919001391241) (lf 16241942642) (lf 92919001391241) (lf 92919001391241)) (lf 26941189316623) (lf 5436448785) (lf 134706483716275)) (node (lf 14161207443) (lf 16443154611) (lf 999917878962077846) (lf 1139544861982818492)) (node (lf 8043618171440365453450) (lf 4094124077) (lf 139103053652125) (lf 3342709)) (node (lf 8486322021408760414342) (lf 5436416071) (lf 1925227) (lf 14630469667))) (node (node (node (lf 13624254603) (lf 128657491050586) (lf 13624254603) (lf 13624254603)) (lf 3288719377) (lf 102158438020455122562727954) (lf 112434676543674628493180980)) (node (lf 10256632912558071889926) (lf 828762948696850582) (lf 136903762043081) (lf 3293467)) (node (lf 122056126677134) (lf 139100905971869) (lf 106993846205060452603936802) (lf 128652524994576)) (node (lf 15637881001) (lf 14564270217) (lf 1062978719843958954) (lf 102266258800686)))) (node (node (node (node (lf 1597579) (lf 128655075131446) (lf 1597579) (lf 1597579)) (lf 129205167022219) (lf 6241755211) (lf 1958119)) (node (node (lf 3154255887) (lf 138554169589866) (lf 3154255887) (lf 3154255887)) (lf 92487031301390908245950482) (lf 7852466261) (lf 66528238960728)) (node (lf 48932092846089) (lf 101717107875993) (lf 121510733439131) (lf 3293509)) (node (lf 1876137) (lf 598083) (lf 57181517660198) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 5436432455) (lf 130857454665904)) (node (lf 7674638247921714299016) (lf 8929061901273685835922) (lf 48384350765078) (lf 68727262249052)) (node (lf 102814874558611) (lf 103916399648939) (lf 8389369941) (lf 3309923)) (node (lf 100617059377319) (lf 6912925767) (lf 13282128667113555558440) (lf 11677319203))) (node (node (node (lf 900812294115631238) (lf 16913031292) (lf 900812294115631238) (lf 900812294115631238)) (lf 26391433494542) (lf 114912656949392) (lf 134156727894194)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 5973401673) (lf 3162371)) (node (lf 12684861595) (lf 68723570860061) (lf 1135028616763637916) (lf 83572547584016)) (node (lf 2751782921) (lf 7047094345) (lf 59380809351210) (lf 1876131))) (node (node (node (lf 11476885643) (lf 15435874405) (lf 11476885643) (lf 11476885643)) (lf 97318524493969) (lf 133605361361107) (lf 136905641320629)) (node (lf 118207768879251) (lf 101167352037526) (lf 136903761928345) (lf 3309861)) (node (lf 10537345169) (lf 1135011022429847708) (lf 8634112179769926238370) (lf 85772107743256)) (node (lf 32438747504683) (lf 6107537483) (lf 68726792478765) (lf 119858445107246)))) (node (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 5436448781) (lf 16040911023)) (node (lf 9731956875) (lf 133602945179827) (lf 14832804051) (lf 136905641238745)) (node (lf 14564139161) (lf 136901614182553) (lf 120410684874907) (lf 3162443)) (node (lf 1026919682631073954) (lf 1679555) (lf 128108608643239) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 1876035) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 5369315398) (lf 64329148555315)) (node (lf 5570224147) (lf 7852171315) (lf 119311441748167) (lf 139104664527069)) (node (lf 120409073885339) (lf 846779546229620890) (lf 8389369885) (lf 3342697)) (node (lf 127005875314855) (lf 98531217821732469624815622) (lf 15638257833) (lf 12482723875))) (node (node (node (lf 2885804043) (lf 126458199326806) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 63228026200147) (lf 133605831098546)) (node (lf 954862087250813074) (lf 31339772698647) (lf 8120901717) (lf 3326211)) (node (lf 8117414155484147122316) (lf 8389107757) (lf 1827031) (lf 100065222246416)) (node (lf 7046897705) (lf 14027399367) (lf 131407546245323) (lf 15704809578))) (node (node (node (lf 86321394720907) (lf 16241279077) (lf 86321394720907) (lf 86321394720907)) (lf 11879653521) (lf 133605092909203) (lf 139104933028021)) (node (lf 100615582834823) (lf 3825655849) (lf 1117012018962432152) (lf 3260711)) (node (lf 352291) (lf 491576) (lf 827491) (lf 100065759117336)) (node (lf 58827831894059) (lf 7181262859) (lf 16980484331) (lf 128654538260526))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218878664843) (lf 129207314768011) (lf 130307900154029)) (node (node (lf 112711552966797) (lf 16913309820) (lf 112711552966797) (lf 112711552966797)) (lf 63225878454323) (lf 8929206032956583854226) (lf 9298262528114529304756)) (node (lf 118209782145171) (lf 3825639449) (lf 51133398212635) (lf 3277117)) (node (lf 1466531) (lf 614467) (lf 1908965) (lf 119856968712216))) (node (node (node (lf 2617368583) (lf 15369453626) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 14832771277) (lf 16040927409)) (node (lf 11745222791) (lf 133603213631667) (lf 16443416725) (lf 136905573990584)) (node (lf 50031738707987) (lf 33539064487979) (lf 999919527894007962) (lf 3293523)) (node (lf 30239724199943) (lf 1745101) (lf 8781695141208057757862) (lf 119857237147676))) (node (node (node (lf 84122371432583) (lf 15704342595) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 663629) (lf 63779392602162)) (node (lf 14161191059) (lf 12416622771) (lf 8191327264458147414166) (lf 139104597409980)) (node (lf 14698373275) (lf 102816283967642) (lf 121510733389981) (lf 3285391)) (node (lf 6715398561535624495238) (lf 963880284776317062) (lf 15638012073) (lf 1597603))) (node (node (node (lf 9597722763) (lf 14630559834) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 63228026183699) (lf 68727329415253)) (node (lf 47832447000599) (lf 101717107957927) (lf 103972048106303450790821912) (lf 3162391)) (node (lf 1826959) (lf 103916399599773) (lf 720976) (lf 9664503824)) (node (lf 12416589993) (lf 15638077641) (lf 1071986469458690250) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 12214640694) (lf 1597575) (lf 1597575)) (lf 102816082649227) (lf 1053962173196812426) (lf 139104127393965)) (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 6241820755) (lf 66528306077753)) (node (lf 118209782145159) (lf 8120639513) (lf 50033282596890) (lf 3195205)) (node (lf 1482915) (lf 1663171) (lf 57731273482311) (lf 128653061865496))) (node (node (node (lf 4765048839) (lf 136351925076026) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 14832738445) (lf 130857723297968)) (node (lf 11879456911) (lf 8929061901273753084066) (lf 48934106587159) (lf 68727329366109)) (node (lf 10537361547) (lf 32989308665882) (lf 8389369947) (lf 3293533)) (node (lf 88858040197222780681601030) (lf 1630279) (lf 1908841) (lf 133051376877596))) (node (node (node (lf 110511187435657) (lf 16643981379) (lf 110511187435657) (lf 110511187435657)) (lf 25841409253391) (lf 5436416017) (lf 134706483585203)) (node (lf 12013756563) (lf 12685090997) (lf 999917328870719638) (lf 1139544861982818492)) (node (lf 1286173) (lf 4094124061) (lf 1135028616763703500) (lf 3252619)) (node (lf 1384489) (lf 5973286983) (lf 59930565173323) (lf 14631067738))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 3288702993) (lf 120410953392339) (lf 112434676557187076642734132)) (node (lf 10256777027746147745798) (lf 101167352135846) (lf 119311441666201) (lf 3178789)) (node (lf 1286297) (lf 139100905906333) (lf 106994141352965631956762658) (lf 133050571571216)) (node (lf 15637749897) (lf 15638012041) (lf 1071985919098699946) (lf 11677491246)))) (node (node (node (node (lf 1335443) (lf 133053121708086) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 7315497035) (lf 1958063)) (node (node (lf 3154239499) (lf 136355683172466) (lf 3154239499) (lf 3154239499)) (lf 92487031319405306755432466) (lf 5973385237) (lf 66528238960696)) (node (lf 119307280507017) (lf 136901614297257) (lf 121510733373595) (lf 3342661)) (node (lf 1482925) (lf 630851) (lf 57181517430822) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 14630469699) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 5436432399) (lf 129757943038128)) (node (lf 1204243) (lf 1482805) (lf 48384350666774) (lf 68727262249020)) (node (lf 120407060603027) (lf 103916399648923) (lf 6241820701) (lf 3342691)) (node (lf 96218610196615) (lf 5839052807) (lf 13282196222757233557544) (lf 11678277678))) (node (node (node (lf 900812294652502150) (lf 119861129461846) (lf 900812294652502150) (lf 900812294652502150)) (lf 25841342136334) (lf 1728595) (lf 134156727763122)) (node (lf 99516071190675) (lf 1499191) (lf 8120901719) (lf 3187075)) (node (lf 14832345243) (lf 4094074909) (lf 1135028616360984732) (lf 85771570872336)) (node (lf 7046766631) (lf 7047159881) (lf 59380809154602) (lf 15435874339))) (node (node (node (lf 13624369291) (lf 15436914790) (lf 13624369291) (lf 13624369291)) (lf 11879702697) (lf 133604958691475) (lf 139104664576213)) (node (lf 10268893319) (lf 100617260679318) (lf 1117012018962530504) (lf 3326245)) (node (lf 10470228112) (lf 1135011022027194524) (lf 8929260084949279064226) (lf 10200834072)) (node (lf 58827026571307) (lf 7181279307) (lf 59930564993069) (lf 11677769774)))) (node (node (node (node (lf 1006706695) (lf 13087752250) (lf 1006706695) (lf 1006706695)) (lf 8633913991695749628042) (lf 7315628109) (lf 16040960233)) (node (lf 96216999387275) (lf 102816485367955) (lf 16443416787) (lf 136905641238713)) (node (lf 7969822186296669536392) (lf 833265998702641304) (lf 999920078253867210) (lf 3244363)) (node (lf 1368103) (lf 1745091) (lf 131407277777095) (lf 102265050841116))) (node (node (node (lf 13355901063) (lf 1597541) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 5369315342) (lf 64329148424243)) (node (lf 3422773267) (lf 4094107701) (lf 119311441748119) (lf 139104664527037)) (node (lf 12550627475) (lf 103366643826858) (lf 105181121517887267174711324) (lf 3178861)) (node (lf 100617059360903) (lf 127008023060679) (lf 136904835915977) (lf 12483584058))) (node (node (node (lf 5033287691) (lf 128657222615126) (lf 5033287691) (lf 5033287691)) (lf 1071953480082866342) (lf 63227623530515) (lf 2007157)) (node (lf 954862087519248530) (lf 30790016974886) (lf 5973385241) (lf 3350935)) (node (lf 1269903) (lf 8389107741) (lf 6241853521) (lf 102264245534736)) (node (lf 11879653543) (lf 14564270279) (lf 131407546245291) (lf 16241279011))) (node (node (node (lf 95117487743115) (lf 16242221170) (lf 95117487743115) (lf 95117487743115)) (lf 797232803100295312) (lf 133605361344659) (lf 136905641074869)) (node (lf 118207768879239) (lf 3825655833) (lf 1117012018828214424) (lf 3162411)) (node (lf 417827) (lf 491568) (lf 860261) (lf 102264782405656)) (node (lf 58827026554891) (lf 58829979607051) (lf 15906726093) (lf 133052584837166))))) (node (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 129204361732267) (lf 1053962173263995074) (lf 16980484301)) (node (node (lf 774704907479523466) (lf 128658296356966) (lf 774704907479523466) (lf 774704907479523466)) (lf 63225475784723) (lf 8929206034056095482002) (lf 9298276040562678857908)) (node (lf 12282159239) (lf 8120639541) (lf 50583642456138) (lf 3326269)) (node (lf 1859747) (lf 680003) (lf 1941733) (lf 10201374744))) (node (node (node (lf 4764852231) (lf 126456320278586) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 15906513101) (lf 15906709713)) (node (lf 783705509597364358) (lf 133602945163411) (lf 9003002018649834406036) (lf 136904768684216)) (node (lf 50031738707979) (lf 33539064422427) (lf 1810525) (lf 3342675)) (node (lf 56628540203047) (lf 1876173) (lf 1044962122311188646) (lf 10469810204))) (node (node (node (lf 92918464454791) (lf 15705071722) (lf 92918464454791) (lf 92918464454791)) (lf 26941189349415) (lf 663625) (lf 63228495937586)) (node (lf 10403111059) (lf 12685058227) (lf 999917878962176150) (lf 139104597278908)) (node (lf 120409073868947) (lf 1548349) (lf 139103053766813) (lf 3277173)) (node (lf 8486322024707362447522) (lf 1035937878814244998) (lf 136904835670185) (lf 14362001443))) (node (node (node (lf 10403029131) (lf 15369715802) (lf 10403029131) (lf 10403029131)) (lf 3288719405) (lf 102157552558725185994768402) (lf 68727329415221)) (node (lf 47832446984211) (lf 101717107957911) (lf 136903762043093) (lf 3293463)) (node (lf 14966546583) (lf 139100906021037) (lf 1859683) (lf 15369109520)) (node (lf 15637815465) (lf 14027399305) (lf 1071986469458690218) (lf 16912769148)))) (node (node (node (node (lf 1204363) (lf 15369420854) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 1140973579) (lf 133056611369066) (lf 1140973579) (lf 1140973579)) (lf 63225878437907) (lf 7852433491) (lf 66528305946681)) (node (lf 7896026202252887867526) (lf 101717107974297) (lf 122610379350227) (lf 3227973)) (node (lf 1417385) (lf 1728707) (lf 57731273482279) (lf 133051108442136))) (node (node (node (lf 10134560903) (lf 138550948364346) (lf 10134560903) (lf 10134560903)) (lf 11879686315) (lf 15906480269) (lf 1071986469257216176)) (node (lf 14026940559) (lf 8929043885775664726162) (lf 48934106488855) (lf 68727329366077)) (node (lf 12550643867) (lf 32989308600346) (lf 6241869853) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 5839069255) (lf 66527500755017) (lf 136349911810076))) (node (node (node (lf 110512261243017) (lf 16644595832) (lf 110512261243017) (lf 110512261243017)) (lf 26391433527334) (lf 14027432081) (lf 133605898215603)) (node (lf 14161240211) (lf 12416622741) (lf 1777753) (lf 1958111)) (node (lf 414364153013288980) (lf 8389107771) (lf 995415378645057692) (lf 3187075)) (node (lf 3288670247) (lf 7047028807) (lf 59930565173291) (lf 1876003))) (node (node (node (lf 11476787339) (lf 136354072559706) (lf 11476787339) (lf 11476787339)) (lf 3288670225) (lf 133605092925651) (lf 139104933028083)) (node (lf 10268893331) (lf 101167352135830) (lf 136903762043033) (lf 3195173)) (node (lf 1286289) (lf 851282596235411612) (lf 106994141370980030466244642) (lf 136349106503696)) (node (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 1941613) (lf 13087653934)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (lf 8633913991695816810658) (lf 6241787981) (lf 16040943847)) (node (node (lf 3154239495) (lf 138554706460786) (lf 3154239495) (lf 3154239495)) (lf 102816619602099) (lf 7852499029) (lf 66528238829624)) (node (lf 14563877013) (lf 136901614297241) (lf 122610245066955) (lf 3162439)) (node (lf 1876141) (lf 11953940565911115726914) (lf 56631426072614) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 14631329882) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 5436399631) (lf 1990771)) (node (lf 1812127763) (lf 3825639475) (lf 47834259308566) (lf 68727262117948)) (node (lf 102814874558603) (lf 103916399583387) (lf 8389369933) (lf 3211625)) (node (lf 127005338443943) (lf 6912794631) (lf 16712016103) (lf 12214255651))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 50033618231379) (lf 1099011914909499570)) (node (lf 117108257235091) (lf 31339772796967) (lf 5973401625) (lf 3285391)) (node (lf 121506572230797) (lf 8389107765) (lf 14967070935) (lf 10939924496)) (node (lf 3825606697) (lf 5973286921) (lf 58830449360938) (lf 15436374118))) (node (node (node (lf 13624500363) (lf 15704342629) (lf 13624500363) (lf 13624500363)) (lf 11879702673) (lf 133605361377491) (lf 139104664576181)) (node (lf 12282175639) (lf 1515577) (lf 977398781112287384) (lf 3162407)) (node (lf 1335331) (lf 4094107697) (lf 8929278099347788546210) (lf 10939990040)) (node (lf 58827831877675) (lf 7181393995) (lf 13429720636300764741676) (lf 15369355310)))) (node (node (node (node (lf 2617319431) (lf 117660227125306) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 14027432139) (lf 16040960209)) (node (lf 9731956871) (lf 133603213615283) (lf 14832836821) (lf 136905641107641)) (node (lf 1269787) (lf 1116994424628740264) (lf 999920078253867162) (lf 3293515)) (node (lf 30239724216359) (lf 1679561) (lf 128108608413863) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 1876163) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 5369282574) (lf 63228563054643)) (node (lf 5570256915) (lf 3825639445) (lf 122610110881991) (lf 139104664395965)) (node (lf 14698111123) (lf 103366643826842) (lf 139103053766869) (lf 3244397)) (node (lf 127005875364007) (lf 118210990497927) (lf 136904835915945) (lf 548899))) (node (node (node (lf 2885902347) (lf 133055269191766) (lf 2885902347) (lf 2885902347)) (lf 1071953480082866318) (lf 63228026216531) (lf 68727597867123)) (node (lf 1237015) (lf 30790016974870) (lf 8120901705) (lf 3293449)) (node (lf 1826971) (lf 95509714816837451367415836) (lf 6174736464) (lf 13087408144)) (node (lf 12416524455) (lf 15638012103) (lf 130307900334283) (lf 16241680498))) (node (node (node (lf 95118293049483) (lf 16643981413) (lf 95118293049483) (lf 95118293049483)) (lf 1466419) (lf 8929206034056162730178) (lf 139104664330421)) (node (lf 118209782161559) (lf 8120639543) (lf 1794139) (lf 3162419)) (node (lf 811043) (lf 458800) (lf 893029) (lf 10201096216)) (node (lf 58827831861259) (lf 99740291233316286277107722) (lf 15906726061) (lf 136351119769646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa44dc4770985 0x138c3c5489d87c6 0xf8c27e489f9116 0x228e2b885a09143) (w 0xbba452c4ed0755 0x107c44e48a785ee 0x22ae10782629153 0xbca456c1a7049d)) (q (w 0xbba457c0fb037a 0xe442f248b181be 0x3f426548b3871a 0x22de0fd8250916b) (w 0x1e8a45cc4d50ac9 0xaa400c48bb82da 0x1d3c37f48bd830a 0x62414986ed0dff))) (q (q (w 0x22fe085816a8527 0xde2460c2ff05b9 0xb4434348c3869e 0xc60188054918b) (w 0x231e1ed83e30995 0x18b2464c3db078d 0x232e2f7861504e2 0x97c466c0710bd1)) (q (w 0x234616282aa919f 0x234e11882350d89 0x1a9a46ac5fb0c55 0x19bc32a48d789de) (w 0x236e2fd85e491b3 0x6246ec369067d 0x6246fc8330f92 0x623e6c8370f9a)))) (q (q (q (w 0x62470c7e710a6 0x1c523dec81d0f7a 0x238e37a83970dba 0x972274c4e91149) (w 0x1f4c00c48a5837e 0x62472c3ab0fa7 0x1472473c13f0286 0x1b0a474c38d071e)) (q (w 0x62475c5870b12 0x21823dcc8070f72 0x23be40488ed85fe 0xeaa478c1bf05e9) (w 0x135440b48f38a86 0x1b5c38048f59012 0x66a36bc6f1052a 0xe5a380c8590f92))) (q (q (w 0x162436247c98e16 0x1f9c0cd48f78b0e 0x1b7437a47e7910a 0xafc38a86dd8312) (w 0x19bc35242bf872e 0x23e62c486528deb 0x1bc1a248fb8b06 0x23fe0a2816a91fb)) (q (w 0xbd2480c479098d 0x1f32481c181030a 0x24160a28141027a 0x5aa483c20f04b9) (w 0xe3c26649098146 0x83c2f4490b8716 0x243e3378652921b 0x2232488c5710bcd))))) (q (q (q (q (w 0x19bc35049138b6e 0x245e2db885a922b 0x21a248cc1bf04c5 0x2476444891b88be) (w 0x247e1a7834d0f61 0x1ea2490c35d06f9 0x20aa491c827069a 0x2002492c7ad069a)) (q (w 0x224a493c79906ba 0x16aa494c7ab06ba 0x62495c38b0722 0x62496c7b50fde) (w 0x372481c90b1206 0x1624328492f8592 0x83412f49318b06 0x11c623884c69267))) (q (q (w 0x17220e4c1810391 0x24d6318862d07ca 0x24de2c285890d45 0x3c449cc2a305dd) (w 0xf8c1f486329277 0x1fc426a87fe927b 0x8c411f85e8927f 0x250e0fd832e9283)) (q (w 0x9ac1bf494586a6 0x25260f58934928f 0x252e0c78195063d 0x21a24a6c1e504f9) (w 0x624a7c80b034e 0x183a4a8c1090206 0xb3419f49538b0e 0x1d3c3694955858a)))) (q (q (q (w 0x62400286ed12af 0x256e0fa81fd12b3 0x1a5a4aec5ad0d29 0x27c3b1495f8cc2) (w 0x1a5a4b0c145120a 0x7ec12a496389c6 0x259e0ce859692cb 0x124b4c2ff1121)) (q (w 0x1912369c6d50da6 0x8bc10d46d58cbe 0x25b624d855492d7 0x25be17e82ff0f21) (w 0x1ffa0e3c181038d 0x1fa24b8c82d03f6 0x51428f497385fe 0x25de0d382e092eb))) (q (q (w 0x5aa4b1c30312c5 0x69c2cb497981be 0x61c2c1857492f7 0x1cc03a85ec8aeb) (w 0x1bc03885ec92fb 0x260617f837e92ff 0x1b0a4c1c5fb0bcd 0xd1c36349858cba)) (q (w 0x17ec36149878cba 0x262e17f884e9313 0x23ca4c6c28b0c8d 0x263e28e88f38a7e) (w 0x13124c8c4a10d05 0x264e00b84e901e6 0x261632085ef1309 0x1b1a4cac5130681)))))) (q (q (q (q (q (w 0x147a4cbc5270cba 0xb4c3614999828e 0x8dc12f499b8d92 0x77412f499d8462) (w 0x1b0c1698682933f 0xa2c19649a18d92 0x26960fd85d49347 0x1b224d3c5690bad)) (q (w 0x16e431549a98bde 0x26b62f7862a9357 0x14924d7c4a30d91 0x1c824d8c38d071e) (w 0x26ce38587218e9e 0x1c6a4dac5ad0b21 0x7c41a2471b8e9e 0x26e623b8524936f))) (q (q (w 0x26ee01d803f0999 0x131a4dec49f0755 0x108428f49bf87ba 0x18c40f385c89383) (w 0xfac1d549c38c56 0x8dc1b749c58942 0x272613f82f4938f 0xeaa4e5c18f0641)) (q (w 0xb4434249cd8936 0x1a5a4e7c6a10d4e 0x26142e849d189b2 0x274e162831c930b) (w 0x7224eac21104c5 0x276617789d783be 0x1ddc00c49db85ea 0x255c38547778f02)))) (q (q (q (w 0x15ca385c397000a 0x25624abc61b0c32 0x1a1a4eec2810512 0x624efc6bf05a6) (w 0x16244e7418b8316 0x159c32949e18d42 0x279615282f493c7 0xd124f3c5ad0d45)) (q (w 0x238c0c449e9854a 0x27ae132863491c7 0x1b0a4f6c4a10d85 0x69c42d49ef8cde) (w 0x215409187a293e3 0x15ce2c1857293e7 0x15462a883a50aa5 0x14822a9c477098d))) (q (q (w 0x22d24fac5430802 0x128c32849f789d2 0x27ee239851f13f3 0x27f635081eb0d49) (w 0x20024dfc9bf0999 0x1b5c0c449ff8d8e 0x109421680b28daf 0x244630b89109403)) (q (w 0x196a4e0c9c10a49 0xa641774a03854a 0x281e32f8696940b 0x1c2a504c52d0a0d) (w 0x16a2505c3f307f2 0x102a506c3e507b6 0x283e28f851d00ea 0x1a0a508c35d06f5))))) (q (q (q (q (w 0x183a509c2cb0c9a 0x51419f460f8856 0x175c1948646942b 0x16b432e8692942f) (w 0x202c22f88089433 0x18ca50dc5590ab6 0x115c3854a1d8b6e 0x16b43194a1f88c2)) (q (w 0xdfc34c82651443 0x182c1d54a23861a 0xcf2512c93d0c5a 0x1022513c2cb05a6) (w 0x28a61c683ab08da 0x98a515c52d0a15 0x18042f2499f933e 0x28be1528652945b))) (q (q (w 0x1d62518c5ff0335 0x12d2519c44902e2 0x28de26c8a3581ca 0x1cbc399856f0b21) (w 0x27f41628a309473 0x14bc2b04a3b8d4a 0x28fe10989e8947b 0x29060dd85bb0b45)) (q (w 0x1582521c4470ac9 0x17ec4004a4589c6 0x1582523c5610a5a 0x15643f94a498a4e) (w 0x24fc523ca471497 0x293e0ee81c8949b 0x394528c3b30969 0x295629686b294a7)))) (q (q (q (w 0x1e6252bc53b0ac1 0x14b4297880106d2 0x27fe29689ff14b3 0x195451d84cf148d) (w 0x28ee3fb87b50ce2 0x291e0dc831305e5 0x27fa52dc52d0ac1 0x295440049ff8a4e)) (q (w 0xe5a52ec65d0cea 0x156c52647158e2a 0xfc2d14a3b9476 0x28c64fe8a30949b) (w 0x1b42313c6270d41 0x297452fc6510bb2 0x298651d87f30bde 0x130a531c4430875))) (q (q (w 0x1fbc4734a65878e 0x176c36848e78f6a 0x130c01e84c694cf 0x29ae18b86a494d3) (w 0x297a536c3530659 0x298451d851d0946 0x299251dca3b14ce 0xf41794a5f94d2)) (q (w 0xc543534a61807e 0x299e267855e94cb 0x28ec537c5fd0755 0x72251dc7f70fde) (w 0xbb41778a718076 0xbbc0c88a7094e7 0xecc2584a7185da 0x1b4253bc93f14eb))))))) (q (q (q (q (q (q (w 0x7941794a798c22 0x29f626b856094f7 0x28c418c8a7f8ef2 0x127424c87b50d4a) (w 0x2004296846f0fe2 0xeac23987f30bf6 0x28ec3fb87ef0bfa 0x11bc3f8845514ee)) (q (w 0x1fdc3f785fd0756 0xbba518c7f91476 0x77c3534a778196 0x17b2540c5bf0b46) (w 0x6ec2d14a83842a 0xa6c3294a858b7e 0xfc42834a878ce6 0x2a2e30b86d09513))) (q (q (w 0xf12387c70f072d 0x2a362d085a3007e 0x1a82547c2d3067d 0x10245414a918b6e) (w 0xf140e285aa9507 0xa6c14f8a83000e 0x15c454685bb0336 0x11bc24e86530c2e)) (q (w 0x17fc2fe83ab08e6 0x28ec3f787f70f6a 0x2542518ca310ae2 0xbba4a8c7ef0f6a) (w 0x197435b4a3b8d3e 0x19cc14d86549507 0x2a562b385909527 0x130c26680ff09f9)))) (q (q (q (w 0x2a663898396952f 0x194432d82cb0d0d 0x2a761d985909537 0x16442cb81d50b69) (w 0x131c079877883ab 0x66a54fc4cf09c6 0xb1c4a0862b0b86 0x19543628421084a)) (q (w 0x2a86308866f13de 0x1c4a551c55b14f1 0x18ac1cb85ad1472 0x12c4221844708ae) (w 0x1ecc3f683b30abe 0x103c2e586370fea 0x2a84400852d0c22 0x1fdc51887ef0756))) (q (q (w 0x75251cc7f10f6a 0x1cbc39987390ade 0x134c26883970e26 0x2a8c3f883b31472) (w 0x18dc3fa87b30fda 0x1a2420787f90b96 0x28e63fb87ef0756 0x12d417b88b112e5)) (q (w 0x1b24325834706f6 0x157c29688010d86 0x156c3f8893f0766 0x110c20f84250bca) (w 0x29e451c87ff1386 0x1fbc1d587f91462 0x1b42458c6110fee 0x2a863088a398ab2))))) (q (q (q (q (w 0x1fca4d9c9b3072d 0x22c64588aa59542 0x1492553c4f10d49 0x110c5334aa98292) (w 0x16442d6862b0d42 0x19442b38a310766 0x29e436788b10ce2 0x14b43fc8aa30fe2)) (q (w 0xfc4091850a94cf 0x66c1b389410fd6 0x152416389fd0f32 0x27bc3628527093e) (w 0x1fdc3da8a671002 0x22c433886551462 0x29e45258a790d9e 0x2aae30889c294cf))) (q (q (w 0x1022556c4430ac9 0x2abe2f385e500ee 0x1d042fb822d0d6d 0x11141cb87130e5e) (w 0x1fb42af84470e27 0x2ac629685cb0fea 0x149c29686c31001 0x110c525855f1567)) (q (w 0x1b3c3fb893f1386 0x2ad65188a6714f2 0x19742448ab114b9 0x24fc52586751002) (w 0x299c4588a79156a 0x292e29385629163 0x22c653c855b1161 0x10ea52ec5ad0c59)))) (q (q (q (w 0x8c410a4a678766 0x16b43494ab18666 0x1ffc3f78a8d127e 0x1fbc51c8408956b) (w 0x179448883a500ee 0x22c430b8a310ae2 0x1fac1a786b6956f 0x1ed42df819b0416)) (q (w 0x2ae6165865d0fee 0x6454082a70389 0x168c546803f097e 0x2a6c2968ab90b42) (w 0x2ac432886c91002 0x1ed4488865b00ee 0xeac20087f30842 0x17943fb87ef156e))) (q (q (w 0x22c430b8a310ae2 0x1ed645886170da2 0x5aa458c5b70c55 0xbf41bf4ab1814e) (w 0x2ae619787ea956f 0xc22bac3910ae9 0x30c497403183c2 0x15ce0c38572925f)) (q (w 0x712158c1850561 0xe3c24041c58302 0x1a0e2c486828903 0x15da342c5890d09) (w 0xe2c1e14577830e 0xf161c583c48787 0x1212157c185055d 0x60c10a4485871e)))))) (q (q (q (q (q (w 0x85e0c18216842b 0x86210dc1830435 0xe3420442198306 0x11fe1c7847e8813) (w 0x121a241c38f0905 0x6040e54487871e 0xace0c282b28397 0x1a021e3c38b078d)) (q (w 0x61415646818b12 0xaae0c282aa855b 0x1a1a462c5891189 0x60c10e46878b12) (w 0x102e1c6840a843b 0x1032203c38d080d 0xe34454440d871a 0x17262c285c89153))) (q (q (w 0x26e2468c18511a1 0x16244e249b98aae 0x26462c48990938b 0x255a4b5c18312d5) (w 0x16245094957830e 0x277e25189de9427 0x19aa2d9c57d0b65 0xe0c1dd466b8b02)) (q (w 0xffe1c283fe8777 0x19b22dac57d0b69 0x1604334466d8b02 0xa560be82948cd3) (w 0x6b2148c17d0521 0x15fc2fc41ad82f2 0x17de2bf85f68bf3 0x119a235c38708d5)))) (q (q (q (w 0xe1c2344467870e 0x8060bd820088d3 0x6ba0d8c1790361 0x5fc2b641af82f2) (w 0x15ae0bf856a8adb 0x27522b7c17f0add 0x3ec52349d58146 0x23261c588c8948f)) (q (w 0x256a149c17d0525 0xe14505495b82f6 0x287e1c38a1e9417 0x1251ac4d71469) (w 0x1b6c00246d98db2 0x1b6e3768188800b 0x622376c6ef0311 0x1bcc0c446ef8de2))) (q (q (w 0x1bc638683968313 0x1cc21cbc711072d 0x1d3c38b46f38e9e 0x1b8e3a786e28e1b) (w 0x1bda372c74f0dc9 0x1d3c37e46f78e9e 0x1bb63a886ec8dfb 0x1c3a378c7510de1)) (q (w 0x1d1437d470f8e9a 0x1bbe3a286ee8df7 0x1b7a1cbc745072d 0x1cbc37346df8e5e) (w 0x1bae39786ea8dcf 0x1c92388c72f0e3d 0x1cbc39647178e5e 0x1b6639786d88e3f))))) (q (q (q (q (w 0x1b82392c72f1531 0x1c2437446e18e12 0x1c0e38487028dd3 0x12383c7090e0d) (w 0x60400c40058e12 0x6360c680188303 0x620c3c1870031 0x60c00c417782ee)) (q (w 0x6160c280188307 0x62384c7c30031 0x1f5c00c472d8fa2 0x1cc63ef80188e5f) (w 0x623a2c7970031 0x1f6c00c474d8fc6 0x663ab80188e9f 0x66a005c00b0335))) (q (q (w 0x540cd40118022 0x66e3e2819a802b 0x15aa2b6c3890ad9 0xe242b7456b8712) (w 0x15b62bd856c8adf 0x15ba2b5c57b0ad5 0x20fc3e9456f8af6 0x1d5e1c885728ea3)) (q (w 0x255a2bbc5830aed 0x127450947978b06 0x1f162c489de8f87 0x5da0c3c391030d) (w 0xe0438441778f82 0x1cb641e872c8e13 0x27520cdc83f0335 0x210c39747d18c32)))) (q (q (q (w 0x1cc642587308e5f 0x1d323a2c7a10e89 0x211c3a7474d909e 0x663af80188e9f) (w 0x29b23e9c3f714cd 0xb9c46847d78246 0x1f7e06886528fb7 0x1f8e008800b0309)) (q (w 0x1f7e32887df0901 0xdea41fc3f70a19 0xfdc2834957869a 0x277e215863093ab) (w 0x238a509c3d111c5 0x862533c5af0b62 0x275c17a4a6d80e6 0x2406589da93af))) (q (q (w 0xcfc11882189533 0x3c0678abb868a 0x2afe30389c2957b 0x196a4fcc49b13f1) (w 0x1b42560c653093a 0x8ec4a94ac38c26 0xcfa562c62b0c66 0xd6c36e4ac7825e)) (q (w 0xed41d7870a9593 0x41c08081869597 0x2b3e0658480959b 0x1c9a568c06f0431) (w 0x2c4964ad3800a 0x195256ac011002a 0x18345364ad788aa 0x2b66364833f067a)))))))) (q (q (q (q (q (q (q (w 0x278a56dc0090295 0x40417749e384fe 0x166c1764add854e 0x9fc4534adf8d46) (w 0x2b8e132837c95c3 0x18aa572c5b70c66 0x4c43cc4ae78c26 0x2bae22a851e95d3)) (q (w 0x2bb604883b7087d 0x1fea577c3ad0875 0x17343594af19516 0x1422579c5070c82) (w 0x1f5e35b87d70c7a 0x1b1a57ac5ef0bc9 0x3942594af7893a 0x2bee01b818095f3))) (q (q (w 0x1ce257ec3af1415 0x1c943a04aff8e4a 0x1cdc2d94b018bee 0x5142904b038dda) (w 0x29a4063892c960b 0x147c03a8b07898e 0x2c2e2368b098a3a 0x264e4c980fd1259)) (q (w 0x852586c6790d85 0x16dc5464b0f866e 0x2c4e22a84c69623 0x1a9258ac5ff0c59) (w 0x1adc17b8b178cba 0x1f5a58dca111633 0x2a623ebc5310246 0xb4c3644a9981a2)))) (q (q (q (w 0x2c7e1698682963b 0x2c8608f827f067d 0x2c7e3618b1f0d91 0x2c8e22a855b0985) (w 0x18b2592c4210bc9 0x4945654b2795c6 0x9fc22a832d0962 0x7fc2b38ac10ca2)) (q (w 0xd1c2ea85d10756 0x1b1c2f786070fd6 0x14ac24b8ab313fe 0x1fd43fb87ef0a4e) (w 0xfdc32e87b30fda 0x174411285f893ff 0x159c39f85d7044b 0x111c22286510e1e))) (q (q (w 0x141c2af845508ae 0x1fb43fa83f713fe 0x2b524ffc65d1002 0x16ec5934acb8fee) (w 0x19dc1a3836d1596 0x184c3038ab30d92 0x2b5629787990a4e 0x19442f785670ba1)) (q (w 0xeac33a846f1566 0x2c9e3fb87ef15aa 0x1b22234c9b308d1 0x157a52cc52714b2) (w 0x2ca625885070866 0x1b421ddc0270775 0x2cb63098b2b8ab6 0x1a5c34981db0b65))))) (q (q (q (q (w 0x2cc655187fa965f 0x1fec1fb85690ba1 0x2ca2599c5ef0bf6 0x3e42634b3588be) (w 0x2ce622a8b378ab6 0x2cee2a4854b0755 0x2ce44ea4b3d8d92 0x2d0654485e4967f)) (q (w 0x1ed42b8861708aa 0x2d1611b86c89687 0x27b25a3c6dd0e85 0x9e456549ed893e) (w 0x14325a5c27b1693 0x1c641dd4a17942e 0x1574378843d0876 0x73c0c4471989be))) (q (q (w 0x130c0658484969b 0x8b42fb4b4f8996 0x158a2fbc6b30d6e 0x16e42d04a339466) (w 0x1de25a8c3bd0c26 0x28ce3ff84e31466 0x15825a9c5ad1359 0x159c3214a339466)) (q (w 0x2d5e0b6892696ab 0x1e625acc0ff0389 0x138c3bc852f02da 0x1de25adca330ffe) (w 0x11243ac81731446 0x1fe430985650886 0x1ffc4008b3316bb 0x11240b987589667)))) (q (q (q (w 0x127452f4b5f8aca 0x268436183a113da 0x110c51186cf0c26 0x2ccc5af87790aca) (w 0x200431b87f70fde 0xecc5ae4b338ffe 0x2ccc3f8845f0962 0x14bc3cc85270ffe)) (q (w 0x28ce5ad8a330a5a 0x2aba599c0f90995 0x15c45a84b5d873e 0x1de459f8b3096bf) (w 0x18aa598c4cf09c6 0x24fa59fc3df07b6 0x18b2598c7ff1662 0x28c21f2c63107ca))) (q (q (w 0x9941bf4b5f96be 0x10f41dd843a96c3 0x22d61e088b48777 0x2d0a451c6171145) (w 0x1fbc30b857116ba 0x2cc42b04b4389fe 0x142c02c84409663 0x165c0148a0b0da6)) (q (w 0x1f24399856f096a 0x11842af84450e4a 0x1fe41d98b2908ae 0x12d4011844096bb) (w 0x15c42f24b63876a 0x19aa5b3c61716cb 0x19425b4c6990582 0x2d445934b6b88de)))))) (q (q (q (q (q (w 0x1fec1fb85d10ace 0x14b440085ef16be 0x2d7e0dd85a8964f 0xeac2dd8973077a) (w 0x197433a8acb0d2e 0x1b24559836d06d6 0x149c3fb87ef164e 0x200456a852f0f32)) (q (w 0x1ff43ff86130a5a 0x2c9e5988b5b1466 0x1a4a5b5c67516d5 0xb0c1bd4b6996d2) (w 0x1de25b6c6970cd6 0x1d645b6830d02e6 0x2da42c6843b0892 0xeac1e483970e8e))) (q (q (w 0x15cc1fb85d116d6 0x17bc2fd86070ff6 0x1fb43fa87f70fde 0x1e64294852b0ffa) (w 0x1fe429688010a5e 0x27ae22189ea8b1b 0x16b45b6c56506fa 0x2acc1a3865d0d26)) (q (w 0x1ffc593858d0d92 0x2cc429688010a4e 0x2ad22c6cb5b1466 0x1ccc39283c913fe) (w 0xfdc2e885670ada 0x1fd42f785fb0ff6 0x2004294852b0fda 0x1fe430987fd0a5a)))) (q (q (q (w 0x2cc45ad858d0fe2 0x2cfc5af49ff9466 0x1a5c1d585bb12e6 0xdac32e86751596) (w 0x27fc3648ab306da 0x1e6429387f70fde 0x20043fe8ad50a5e 0x2d6c3fc86130a5a)) (q (w 0x25ce3ff8a331662 0x17bc2fd85d50ff5 0x29641a38ab893ff 0x287c02d89ff0d92) (w 0x2d8c21d8441088e 0xecc25885010a06 0x1fd42c687f112e6 0x200429585270f66))) (q (q (w 0x16365ad8b310a5a 0x194a4b9c0ff0995 0x156450749ff8cee 0x28ce3f785fb0c0e) (w 0x74c00e82db0359 0xf6421f85950d32 0x1bec1cb84470b5e 0x62200ec7ed0fea)) (q (w 0x16bc15e872506b6 0x281c34986b503b6 0x74391846b0cbe 0x17bc51988010a6e) (w 0x1fcc3d987ed0fea 0x2ec24684550a4e 0x74e1d984b1096a 0xf6620b84130875))))) (q (q (q (q (w 0x1bee3678611141d 0x18ac3168b4b08a5 0x2c7c1d083a50df6 0x197416986930b5a) (w 0x1ffc3f786c90d86 0x17404880049467 0x114421f843b0eb2 0xe7c37d862b0886)) (q (w 0x1bee3d987ed0fde 0xbfc5b181ad0b2d 0x14743fd83f10ad2 0x110c4e186cf0c22) (w 0x11542c587ff0fee 0x1fc41d9893f0962 0x1740118004835b 0x6b255ac43f0876))) (q (q (w 0x2ec55a84550df6 0xecc49f84b50962 0x1be43f687b30fe2 0x16b42d786f10e2a) (w 0x197c503869303b6 0x11ac31b8a331002 0x74c1ec801d0e46 0x12d422a848d0176)) (q (w 0x1fb43fa83b30962 0x149c2c687f30ffe 0x62200ec93f0fe2 0xdfc15a83590616) (w 0x99413d8acb06fa 0x11aa0d6c7b30fea 0x74e25884b50176 0x1fe41acc5591585)))) (q (q (q (w 0x2ad439346f98fe6 0x12c425a80bb08d6 0x28c42dc88a288d7 0x742c686f88df7) (w 0x1bec2e887fa803b 0x15b40e983ad0866 0x1c943e487330e42 0x1fe43f687f5088e)) (q (w 0x102a37dc7fd0bde 0x111c39247278846 0x1b0c24e8b1e9573 0x1cdc5974a339466) (w 0x26cc0e94ad58de2 0xeac23987b4964f 0x6b2597c7f70fde 0x4c428f41ad84f2))) (q (q (w 0x1c3c395853c9663 0x2d2e22a86508e57 0x119a5adc5590a41 0x2d7e32186410182) (w 0x101420084e9160d 0x1fdc3f7851d0a3e 0x10042f24b078aae 0x155c3684b6f8bfa)) (q (w 0x2c7c2508b0a96e3 0x2dce2ab85fb1312 0x148423c81391259 0xdf25bac5570a3a) (w 0x6241ad86b50456 0x2dde3d987f5060e 0x10fc21d805d07fd 0x16bc3928b7696f3))))))) (q (q (q (q (q (q (w 0x281c32f86930b62 0x14cc29b87ed0fea 0x149c23b8b3096ef 0x2dee29d87990aae) (w 0x1fd42238b7715a9 0x197c29985370fda 0x1ffc5bd87fd0aca 0x2b5600e858d0fe6)) (q (w 0x27c1df80490081 0x165c0ce88e70212 0x159422484330eb2 0x15a42e883f10a42) (w 0x11b41d58b510ff2 0x181c3fd8577141e 0x1fbc51985ef0bf6 0x742ab85270fee))) (q (q (w 0x16343f98ad51002 0x184446a40498c6e 0x181c0d6863491ab 0x2da42d688d5141e) (w 0x1fbc39587250e92 0x1fcc29387ed0fea 0x14d457441ad9002 0x11142248759035a)) (q (w 0x147c3ff8443088e 0x1ff423b85570a4e 0x254426641ad8fe6 0x1d40d6843b075a) (w 0x11dc28e851f07e2 0x149c56a80490ffa 0x16343f9801d0aae 0xfc445a8b748093)))) (q (q (q (w 0x1fb43fa87f90e32 0x1de426d85570952 0x6b629384cf09c6 0x2c1c4fb84791259) (w 0x10042ab87f70fde 0x3f45ba4719880a 0x2de41d684cb0e32 0x155c0d685690ff6)) (q (w 0x1fd4387871d0aba 0x1de426f84db0fda 0x1fcc29384cf09c6 0x2d7c29d87990a6e) (w 0x14dc32f87c90e42 0x137c25487ed0fea 0x2d441d541ad89b6 0x2dcc58f85770c0e))) (q (q (w 0x1c6658587f70fde 0x200426785570ff2 0x18dc3ff8049035a 0x16343f98527003a) (w 0x1014587851e8e3b 0x17942f3849d0462 0x17ec4c48b1f0d92 0x15d440085270c22)) (q (w 0xeb426548b58b16 0x190434580f90b22 0x2c7c3038a0f08aa 0x155c3ff87ef1616) (w 0x1fec2b48637099e 0x107420985d092a3 0x22d44a887f29467 0x18dc0d688010e3a))))) (q (q (q (q (w 0x1fcc00e85570a4e 0x12427187790b1a 0x11dc58441ad8ffe 0x6b43fe471d8aae) (w 0x7402484cf0e3a 0x762c687f30a4e 0x1582024c6dd0e75 0x155c56141ad803a)) (q (w 0x1d042fb48b58fe6 0x11142b145f78e4a 0x1fd42e585f712a3 0x197c26d84df0fda) (w 0x17c44d98b5e8bef 0x1acc2fb87fb0ad2 0x1ff432f88b50ff2 0x135426f87ed0fea))) (q (q (w 0x2cdc3bc45f789b6 0x17dc23b84cf09c6 0x16343f9893f003a 0x2d6200ec7ff035a) (w 0x27dc26585a903ba 0x150c1de85b907ca 0x1fdc3f78b7311e6 0x17de2fd86110aae)) (q (w 0x1b2419b82310429 0x264c26248b58a3e 0x1fbc45a88f3167e 0x2c7a45ac5570fee) (w 0x101445a846d0a22 0x15d42f285e70802 0x17de30885fb0bee 0x1fbc5a888f30e31)))) (q (q (q (w 0x2b4a38cc5570fee 0x19043218b5f0182 0x165c02b868b0356 0xeb449687e90b22) (w 0x131c2618a6901fe 0x133c3d987ed153e 0x1fcc2ab84db09aa 0x1742060c4e30ef2)) (q (w 0x1c5436d83f50bea 0x68c02b80050da6 0x3f43f4892d051a 0xeb41db84cb01fe) (w 0x1a2c33185910b26 0x115423c86410c8e 0x1ecc3f687f50182 0x155c26d84df099e))) (q (q (w 0x15a427187790fe6 0x1fec2bb87190ff2 0x133c3f787fd0bee 0x6b42718779127e) (w 0x20042c687f30ffe 0x11dc59b401d803a 0x1fcc49f84cf003a 0x6b427187790b1a)) (q (w 0x24bc08e401d8ffe 0x16ac1ef85a28183 0xd141b3821881fb 0x1b1c326833e835b) (w 0x1a1c4628a708b1b 0x17de09d833e8beb 0x15c45b28421155d 0xd0416382ae8e33)))))) (q (q (q (q (q (w 0x130a496c345116b 0xfa446a492f967e 0x17ec497893f87c6 0x1924362492f8c22) (w 0x33c2414993955e 0x33417749b38a42 0x29c61a7837c93ef 0x1ada54fc4550961)) (q (w 0x34455e4ad38d1e 0x2b5606f8b12957b 0x33c574c40b0a41 0x2c1e5078483001e) (w 0xdea584c2a505d9 0x2cc2585c697130e 0x14ec258879908aa 0x2c3e2ac83b30ac2))) (q (q (w 0xeaa598c2f706f5 0x158a2a0c5450a82 0x2b965728b598886 0x1c6e5bc871b0f91) (w 0x23525b2c3bf0995 0x17425b9c4430b82 0x2d7c1f88b758d5a 0x2c3c09887210a42)) (q (w 0x14cc2ae87990f92 0x15643f687f50a76 0x111422385690fe6 0x20044938b1a961f) (w 0x1584267816f0f32 0x11243ac8b0f124f 0x1902587c01d1002 0x148422a83f116ea)))) (q (q (q (w 0x14ec3cc81310a3e 0x2c3c2b14b1b8ab2 0xd643fc85691636 0x2c3e40087fb0fe6) (w 0x1e6258dc53b0ac5 0x11243ac853b02de 0x1d64400801d124e 0x2c3c3fe49278892)) (q (w 0x37c5284b0f954a 0x2dde01f81c496eb 0x283c5bcc6070d85 0x191c32184550cba) (w 0x11541f8898496fb 0x255a4c2c51f0a42 0x1fa408382ef05ee 0x51447387eb0516))) (q (q (w 0x9fc0b78799130a 0x2b0c3fc856916fa 0x15643f784490eb2 0x2ddc2d047998ff6) (w 0xb141584b778b46 0x70c5bec2f505e6 0xd643f94b7f820e 0x132c1d987f09703)) (q (w 0xbd40ce803f0b2e 0x9fc14587e9020e 0xcb44c386429707 0x239c26787eb1706) (w 0x26142b2811f028a 0x1e645c087f90ad2 0x1fcc3fd85590ffa 0x158a3cccaa5161e))))) (q (q (q (q (w 0x249e29388e7924e 0x261e1de84eb0995 0xbdc552c4cf0d49 0x2e061bd8561161f) (w 0x1aec17b8b610c69 0xdfa5c1c6a10d4e 0x17045c14b8585ee 0x158c2b08443099e)) (q (w 0x249c479801d0a4e 0x1fcc3fb87ef0f32 0x7945a484528f33 0x1a8a493c62d0c56) (w 0x17041d54b8385ee 0x13ac27383aa970f 0x14cc268855e9713 0x16841ee8a8c9717))) (q (q (w 0x13cc27883aa971b 0x2a4425189ce971f 0x109444e4b918b6e 0x17044e7489d893e) (w 0x7945654b938742 0x18b433d86a7046e 0x17ec4c485b70d92 0x26cc28e4b958c2e)) (q (w 0x2e5e1668aca9367 0x2e6617b8b6107c9 0x1a8a5cdc34f06f5 0x28b25cec67b0622) (w 0xd9c3644a2d8802 0xd8c3634b9f8c06 0x28d43f44ba18cf6 0x2e8e18d83150ef2)))) (q (q (q (w 0x180436483370bd5 0xaba4fac40113ea 0x2e9619e8341019a 0x27d25d1cba31595) (w 0x15d24faca2d0d9e 0x27d43688a2d8c2e 0x1b6c37e820093eb 0x1bf62b486408403)) (q (w 0x4145d3c2a305e9 0x190432e8a909753 0x1ccc22f858b0ad6 0x1fb43fa83f30e4a) (w 0x1a842d685949757 0x1acc505865d0052 0x179425b85ef016e 0x2eac3fc85750766))) (q (q (w 0x134450483f10a12 0x1fd422f8b3509a6 0x172c3fe801d0f66 0x1b3c3cc88010a5a) (w 0xc443524b3594f2 0xd8414b833e9757 0x2cd42ad87f0975b 0x2a045654b3594f2)) (q (w 0x180c1b686c8975f 0x8bc54485e89763 0x1a9c33d81e51596 0x16dc548862d0a4e) (w 0x117c30b85fb172a 0x2cd43fe8799003a 0x2e562ad8a8a9513 0x2992544ca890fe2))))))))) (q (q (q (q (q (q (q (q (w 0x7943534bb38b7e 0x17ec30885c30c5a 0x8bc33d8aca976b 0x107c21086311312) (w 0x2ed42f28aaf0bce 0x15d43f785fb0c22 0x13fc00e8b351512 0xd1c1bd4a898f32)) (q (w 0x17c2f8870a955f 0x175c2e883b70762 0x16dc3fc85690b22 0x275422d84651456) (w 0x743d987ed0fea 0x14b43fd83f70ffa 0x297a59ac5ad0f32 0x17bc49386cf0c26))) (q (q (w 0xe9432e867d0d66 0x273c35086a70742 0x275422a845f0fe2 0x1ff400e87f70fde) (w 0x2cd43cc852d0ff6 0x72493ca891002 0x119400249cf8b6e 0x1c543f58a1703fe)) (q (w 0x1fd4295852914b2 0x17bc2eb87b30fda 0x2c8c4ea4a178ba2 0xedc1d887f1142e) (w 0x15a42c883ad0766 0xfdc3fe89cf0ff2 0x249c3cc8a890ff6 0x18245d74b238b5a)))) (q (q (q (w 0x110c5774baf8c26 0x2bbe309862b0b42 0x1a8433d8baf975e 0x190c192837a976f) (w 0x1a84353865d05ee 0x175c2f78a590fd6 0x2edc3fc85690ba2 0xfdc3f785770ffa)) (q (w 0x249c3cc8a890ff6 0x2eba52ccb23003a 0x1fec1fb87ef0aee 0x1a8433d87991512) (w 0x249e493801d1646 0x9fc19483450fd5 0x7c4350865d0c86 0x15a428585d7023e))) (q (q (w 0x2c8c52c89270ff2 0x1fec1fb87fd003a 0x296a3f5c7991512 0x1e643f58927899e) (w 0x2a26267856494b3 0x2bba591c44311a9 0x2e745428acb0c1a 0x1fdc3f78b890c26)) (q (w 0x296440087eb003a 0x184c5c64aef939e 0x1fbc2bb89cf0fd6 0x110c3194baf9516) (w 0xeb40ee843b176f 0x184c2d085a316ee 0x2a2c2bb8baf15de 0x2bc2577c9cf0fde))))) (q (q (q (q (w 0x2bbe3cc8aef07ee 0x1fac2678b230ac9 0x273c578ca591002 0x2e3425f85a09647) (w 0x2bbc3678b230aee 0x12fe3f587ef139e 0x2e243008ab30ac1 0x1e6426787f70fde)) (q (w 0x1fac52c88010d36 0x117c53a4aef803a 0xec450b85609647 0x15a44008591076e) (w 0x2bbc3fd8b3507ee 0x1fe459187f10b5a 0x1ff43cc84cf097e 0x1582577caf10fd6))) (q (q (w 0x1fae3f58af1899e 0xfdc1db83b1142d 0x9450b4b358ad2 0x10ec2208597088e) (w 0x296440087eb166a 0x2bbc3fd83f70ad2 0x1ff43cc84bf0ff2 0x2e3425d87b4897f)) (q (w 0x228c2b8861707ba 0x28ec32944bb8fde 0x1fae3398baa8f33 0x112431882790eb1) (w 0x82c19e4a178886 0x2a045bb4a3b854a 0x28c438c89ee94b3 0x2bbe3f786170b7a)))) (q (q (q (w 0x1fbc51888f313dd 0x9e431a4b358fee 0x2aca5d7c60b1757 0x8fc3634ab38c0e) (w 0x1a9c18b8a7e9773 0x147253fc52d003a 0x27ba5ddc42b0846 0x2eec5c44bbd8a86)) (q (w 0x15925ddc4770aae 0xc5c3bc8bbf89ae 0x2f0e152833e9783 0x1ed425d83c916b9) (w 0x1ecc3f687f50b96 0x2ca422a84bf0c6e 0x2dec2b04b29899e 0x12fc49387f3099e))) (q (q (w 0xecc54f865096bb 0x195254fc7f90ae6 0x11aa5bdc673053e 0x14cc5934b8b9716) (w 0x2e2c22384450ac2 0x2d743f886f90766 0x1fb43fa8801124e 0x133c25f86370f66)) (q (w 0x180452489ee8df3 0x133c3fb87ef1712 0x2d7625f86f9003a 0x1ed43fc845514e9) (w 0x1fc426783e915de 0x2ca4293898895df 0x1be400e866f15de 0x13fc5ae87f1097e)))))) (q (q (q (q (q (w 0x180c1668ba295df 0x157c29389ef0d8e 0x1a8c25d87f90766 0x1fcc59a83e916e6) (w 0x133c5ae87f115de 0x12fc37c801d0cde 0x149c55786c68977 0x273c35182f715e2)) (q (w 0x12fc37c801d0cde 0x115455989d495df 0x2e2457785730ca2 0x7433787f70fde) (w 0x12ec3fd84bf0df2 0x1fc45778a9e9567 0x133c3f78ab3153f 0x12fc37c801d0cde))) (q (q (w 0x2eec5de4ab38976 0x1fcc54f8aef9712 0x1be433784bb1566 0x12fc3fb87ef099e) (w 0x110c4d644bb803a 0x1be6296855f0d66 0x16dc54886130cba 0x10ea4d6c4bb003a)) (q (w 0x2fc2348447079a 0x27542f88a2b0916 0x17bc5a187fb07ee 0x1fd4350865d0d66) (w 0x7425f86370fda 0x273c4d6852d0976 0x2a7e5a589d4935b 0x158a559c7fb0ae6)))) (q (q (q (w 0x17942b385910866 0x28c422a850707e2 0x170455986110f6a 0x14b400e84bf0fde) (w 0x16b440089ad0ff2 0x11543248b409463 0x297a324c6110f6a 0x1fec4ea84550ab6)) (q (w 0x1acc2f785c10c92 0x12fc3f78a310cba 0x1fc429684bb003a 0x2e623dac801135a) (w 0x12fc29686490c22 0x122c1e68468935b 0x2d22518c55f0876 0x112431a875903ca))) (q (q (w 0x28ac05f8a310886 0x1fec1fb89d50be2 0x19cc35985ef135a 0x1ed435086a70cba) (w 0x12fc31b87ed0fea 0x200429684bb003a 0x13441f987248eb3 0x1154258850709a6)) (q (w 0x172c2b786510e66 0x1c2a3dac5670c6e 0x111c2228059004a 0x28ac220845708c2) (w 0x14b41fb89d50fa6 0x170432444578766 0x1ed432e86b30bde 0x16442ca84570ff6))))) (q (q (q (q (w 0x16b44e787f90766 0x12fc3d987ed0fea 0x72324c52d003a 0x1a9a3dac4bb0d42) (w 0x17bc25d801d135a 0x19243da865d0d66 0x12ac53149ad8a5a 0x1acc2f786f90c56)) (q (w 0x9fc16e46f98a5a 0x15cc22b865b139f 0x1fa437c86130ff2 0x11543538a7f05ee) (w 0x26b43fd83f713aa 0x1fd43f787b50cba 0x7425f87b30fda 0x1d64324852d0976))) (q (q (w 0x2a545b744579002 0x18443fc8b2f0766 0x19262d685b70b82 0x1b7437cc35706f5) (w 0x1de418b87e90346 0x135c207821f0e2a 0xeac56584d309a2 0x115423982c50962)) (q (w 0x1a94328865305ee 0x1fb43fa87f70fde 0x200425d801d0f66 0xecc25f84570fe6) (w 0x1de45ab86b48eb3 0x11ac21d84d70b9a 0x14cc31b87b30fda 0x200432e85910ff6)))) (q (q (q (w 0x16b41d985950eb2 0x16dc3fc86490ae6 0x149c38e87f10b86 0x12ec22b87f311ce) (w 0x1fbc00e85c1097e 0x111c2ae8b2688d7 0x16dc3fc83b308d6 0x14cc31b87ed0fea)) (q (w 0x1c743f888010a6e 0x1fcc00e88e70a4e 0x11ae25d84bf08ae 0xb7417080e70529) (w 0xd3c1ab86dd039e 0x2b2c10f837f06f6 0x1c543bc87030636 0x1fa42b284d309ae))) (q (q (w 0x1ecc3f687f51782 0xbdc35086730c6e 0x1c743f8846b0d4e 0x200429985370a4e) (w 0x7425d87f311ce 0x2b9a2e6c4bf08ae 0x74c1d987f90df6 0x111c2ae83970e46)) (q (w 0x1fc423585cd0886 0x149c29985370e3a 0x18dc3f687f511ce 0x12ec22b87f31002) (w 0xda42a74457897e 0x11ae33789ef0d8a 0x2aca2e6c6090d89 0x19bc35085b70fde))))))) (q (q (q (q (q (q (w 0x7422b84bf0976 0x1b1450b8b968c93 0x27ba37dc5fb0c22 0x11cc47983ab0c0e) (w 0x1c7432487f28e3b 0x158c37d85730ca2 0x1fdc3f785b70b82 0x19bc35286a113fa)) (q (w 0x7425f84bb08ae 0x1b1c11f8b968ae7 0x1a942b9852713de 0x12ec22b866f13fa) (w 0x1b6200ec01d097e 0xa945394457816e 0x12fe1a987d68977 0xeaa2b9c2350429))) (q (q (w 0x16dc0e44649893a 0xaec33646fb8b86 0x1d662b586410c8e 0x1de62ff82790c61) (w 0x29623d9c4d715f1 0xeaa3dac6a7062e 0x1aa23ebc8f3161a 0x150429047e98cba)) (q (w 0x24fc4f684f48fdf 0x1f0c36547f58bf6 0x1fde32f86b68d97 0xa4a3fcc3a10a9d) (w 0xeb42c847fb856e 0x1c943a486689003 0x239e21089bc8cd3 0x19a24d6c5ad0b51)))) (q (q (q (w 0x131a50bc2c30926 0x1942518c47b020a 0x29fe2378a598ce2 0x285e35c8a170d65) (w 0x1b4a54ac47b098d 0x27b41d54ab3817a 0x18ca49fc5fb127e 0xe9427a4acb83ca)) (q (w 0x17bc31744f5873e 0x2b9e15483448c5f 0x147a4e6c4211399 0x11cc3638659066a) (w 0x1c943a446598cea 0x2ace02c8ab295f3 0x1912586c4990909 0x181c58f4b278cba))) (q (q (w 0xc6c3534b1f874a 0x117c2594b298b7e 0x2cce2748b32965f 0x1c5259ac45f0961) (w 0xaec148c2910e06 0x1c0e37f82948577 0x1b1a5a0c67b0d49 0x22743504b438cf6)) (q (w 0x1aec3504b498d86 0x2d5e06884829697 0x181c361869b0c55 0x2dce250868496bb) (w 0xac25c5c2d30d45 0x2e5e17682f30202 0x14225ccc3fb0db1 0x32c0c04ba38246))))) (q (q (q (q (w 0x8341a04bbb8076 0x106c24a82be977b 0x5440a781d70452 0x2f0609587b8857f) (w 0x29a5e2c30d102d 0x3e43bd4bc7848a 0x2f2e10783449793 0x205c47a84e31791)) (q (w 0x2f362b885ec9793 0x158a5e7c3f70a15 0x4b45e04bd18892 0x2f4e10983449783) (w 0xdea149c0bd0525 0xc1c37c4bd5861a 0xdec16086b68df3 0x9a436d4bd786ae))) (q (q (w 0x10642fc4bd984ce 0x2f76182837a97b7 0x9a40c44bdf8692 0x5142924be184ce) (w 0xd04163834497c7 0x5400887b897cb 0x11243ad4be7901e 0x2fae09d834097d3)) (q (w 0x2f9a5f6c52f0a11 0x12643284be78016 0xda41a04bef8942 0x2fce13b845297e3) (w 0x97a5fac5670b41 0x9ac5384bf784ee 0x2fee2b88bee97f3 0x5aa5fec27104bd)))) (q (q (q (w 0x12025ffc13f01de 0xb1c3634c018932 0x9844b582629807 0x301613b826092d7) (w 0x2b3a603c1b70b45 0xfdc2eb4c098932 0x179c21184089817 0xe8427d4c0d8bda)) (q (w 0x2be45b444f989f2 0x2be64078be689f7 0x72a5f3c2a9067d 0xfa41d54c0f83c6) (w 0xa7c33986529823 0xcf40a082189827 0x305e0db825c982b 0x30661a080cd0679))) (q (q (w 0x251260dc2370c61 0x23cc28f49458246 0x307e16582ae983b 0x2eee2618bbb0995) (w 0x30860c782711269 0xdd2611c41f08a5 0xd12612c237058e 0x2c342654c2785d2)) (q (w 0x30ae06481849853 0x196c32882cb0555 0x30be1ee83c6985b 0x196a618c4cd098e) (w 0xb2c32d4c3388ee 0x256261ac4770ca2 0xaac32d4c378442 0x13f261cc477186a)))))) (q (q (q (q (q (w 0x8344964c3b8236 0x30fe0df82f2987b 0x31060c1818104c5 0x712621c2350c59) (w 0x31162d085ab03c6 0xdf2623c1fb049d 0x15cc2f24c49869a 0xfa42d445738bda)) (q (w 0x1e0c08187769897 0xef61de83aa989b 0x6440ef82b105dd 0x2562627cb7d0392) (w 0x153a628c1a90342 0x314e36386c50856 0x191262ac653066a 0x24dc4404c578516))) (q (q (w 0x316e14582dc98b3 0x31761c4857b12b1 0x132a62fc3f10bad 0x15ca630c3e907be) (w 0xe46174c638c22 0x2df2617c4cd098e 0x16aa632cc4f006e 0x1482633c0370072)) (q (w 0x237a634c1310a8e 0xcfa635c1070202 0x126c29041ad835a 0x43a636caa90906) (w 0x30aa637c007001e 0x31c617982ed020e 0x3072639c49b0905 0x26c41d0853f15ee)))) (q (q (q (w 0x31d62db85a295ef 0xcaa510c4431441 0x1b221a8c28106a2 0x24f45374c778c1a) (w 0x27260ce89c894df 0x190a63cc56910d5 0x19bc5174c7b8ad2 0x31fe2e0862a98fb)) (q (w 0x23440cc8c110d45 0xccc1554c118556 0x1b1421082c70bd6 0x17aa640c6010d86) (w 0x1b0c36285110666 0x265636089949907 0x32162f686cf0a41 0x176e2ed85170da1))) (q (q (w 0x265436383351909 0x1b4428786c6932b 0x176c4ca85dd0666 0x1f7c35188d11906) (w 0xe3c1d58b8907d2 0x194c32880d11902 0x11aa2edcbef0cde 0x6642c382ab1906)) (q (w 0x3446408bef0bb6 0x11ae33786530ca2 0x1f8c30183670d89 0x1a8446882c50b0a) (w 0x34423586a513fa 0x19bc3298651071e 0x179c21185ec88d7 0x17761d9843e8bb7))))) (q (q (q (q (w 0x1a8a4cac1a704a5 0x171c49e8c8183ca 0x82c2c387e30756 0x30442f285ed1826) (w 0x12e43ef8b6f0a2e 0xe3c5f78a790c22 0x12e6329865101a2 0x304630885ff0bcd)) (q (w 0x1102641c0f90639 0x5141a04c858766 0x32261058c10990f 0x234416285850fc6) (w 0x12e435289fd0d42 0x194c32880d1071e 0x322e1a7832a8973 0x21f4008800b0e61))) (q (q (w 0x4400587bc991b 0x5141a24c8f904a 0x96c30d81ca9923 0x60412e425b84be) (w 0x66c008800b0306 0x9740368afa9927 0x117c2844afb84be 0x323e00a8c8e992b)) (q (w 0x2bea64bc1410681 0x546494c999832 0x326664c83409927 0x126c2424c9b8406) (w 0x3ec17a4c9d8a26 0x185461040fb837a 0x194c56088c49843 0x327e30a825c918b)))) (q (q (q (w 0x18b4319842712a5 0x3bc09e816a9943 0x81405281829947 0x9c464f861504c2) (w 0x329e08d8b36994b 0x32a61a28231067d 0x168a655c0fd0789 0xb3419e4cad8ae2)) (q (w 0x32c60678654995f 0x32ce0f281df04b9 0x120265ac3671749 0x27042054cb78936) (w 0x26bc3414cb98a4a 0x2ee65dc86c2935f 0x25aa65dc7c30a26 0x308265ec263040e))) (q (q (w 0x26741a04cbf8c12 0x1864368499d8406 0x32be1628cae9983 0x1ec2340c9af0d01) (w 0xbd24d7c52d0a5e 0x46c5dd4cc38302 0xce40c182f5007e 0x156c4858073027a)) (q (w 0x6fc0534cc581ee 0xe942294cc7985e 0x1ebc27187729993 0x21bc27187849997) (w 0x333e30d86d0999b 0x3346263869f0ca1 0x18b2669c52f0f39 0x77c0e54cd58bf6)))))))) (q (q (q (q (q (q (q (w 0x335e12f825d014a 0x10f266cc3f70875 0x11ec6184cdb87ee 0x284051801899bb) (w 0xfc6144cdf814a 0x2940b54c299376 0x240a671c10919c3 0x11242b24ce58216)) (q (w 0x33a630c8c0c99cf 0x156c04d809f1205 0x18442f64ceb8216 0x16a630b85a899db) (w 0x156c084803902d5 0x33c6104834099df 0x26bc3d2853b10e1 0x1f94533888c99e7))) (q (q (w 0x33d62be865f0cc6 0x1d5a67bca790431 0x1b1267cc6110c26 0x15a44084cfb8cde) (w 0xfe41f98a1e99fb 0x33fe1b1833c87f3 0x22aa674c20f19d1 0x83c2f648ab8c32)) (q (w 0x2b5e32e8ad69a03 0x32da5f3ccb117cd 0x7041304cb18a26 0xec1304d0398ce) (w 0x30ac3678d05806a 0x153a683c2f305da 0x128c59d842511e6 0x342e30c8bfc9a13)))) (q (q (q (w 0x1482686c2071821 0x10a687c4050272 0x62200fc3d7003e 0x2ac111801f0dbe) (w 0xe84664401f8152 0x88e1d981d48153 0xb4c5138073067d 0x8ec12e4cc98596)) (q (w 0x86a688c6cf046a 0x32cc689c26100de 0x34560f281df031e 0x2faa68bc64b0ae9) (w 0x840214beb86d2 0x2ac2b2843f07ae 0x2c744c440218892 0x184c4d540438bf6))) (q (q (w 0x1b1468486c887af 0x16dc309862c9357 0x18d430985c8963b 0xd8c3624d098c62) (w 0x12ac0ea4d198cf6 0x34762fd86c49a37 0x147a68fc4510755 0x241e34d218276)) (q (w 0x1b1a5a7c485169e 0x2e246004d2386d6 0x349e0fd85d29a4b 0x34a61f483dd1145) (w 0xbba695c5bf0b45 0x1bfc36d4d2d918a 0xdc40ca83728dff 0x2cec1b686cc86e3))))) (q (q (q (q (w 0x34be2b4859686e7 0x31c2698c6150da1 0x135462c4d338302 0x135426b87909a6b) (w 0x34e627187829a6f 0xb2c32680d10561 0x34f61d985949a77 0x34fe09f81430301)) (q (w 0x350669b8d3910c1 0xbb26a1c3f71125 0x240c46f4d458596 0x246630d89189a8f) (w 0x352626183df14bd 0x1e3a6a5c4d70f19 0x1bc12e4d4d89ae 0x35461e384ca9a9f))) (q (q (w 0x233a6a9c3c70991 0x353c13048cf8422 0x22621780889a9f 0x328435184a114dd) (w 0x78c1304a6f8d4e 0x4f46a34d5583ce 0x355e08588bf0282 0x24e26acc5c31941)) (q (w 0x28c49949398202 0x133c3538d409267 0x161427b86a09ab7 0x35761d185890752) (w 0x1b226afc67f0755 0x206217808106de 0x10be1cf83a509ed 0x1e5a2bbc3910aed)))) (q (q (q (w 0x12f460447978722 0x32760678c9c9813 0x226a307c5870c1d 0x18445b7489b8aae) (w 0x243630c890c96df 0x31aa458c6131161 0x156c45f4c6b8216 0x31a62ac8c68917f)) (q (w 0x239a69cc4d51a71 0xe3c4e648e7871a 0x2ebe2278bae939b 0x1f8a5ffc55917fd) (w 0x186c60b47e3802a 0x32fe0cb8cbe982f 0x3352685c2071a15 0xe8c5c94cd58c22))) (q (q (w 0x31760bf8c5c9727 0x233a692c38f1a49 0x23a450748cf8c32 0x2a6e4988a9a941f) (w 0x2dfa234c38708d1 0x16043344b7f8012 0x1c761c7871c8cd3 0x2bda599c55b1665)) (q (w 0x65c1b94af78752 0x35660c78d5886e7 0x1962512c1971449 0x5e4628453f8a7e) (w 0x299e2be8a668cb3 0x2c1a628c66119e9 0xdc6634b0791d2 0x2060418080998f)))))) (q (q (q (q (q (w 0x1022041c61315c9 0x2b962f285e700ee 0x2f9a3f1c19b0fc5 0x65c6104be78552) (w 0x30f60078c3c9843 0x1c6267ac55b1aad 0x150c4fa47198c2e 0x206216808093eb)) (q (w 0x10fa4c9c38f1325 0x355e1d984490126 0x194a647c825191d 0x1ada6b0cac10d0e) (w 0x149c28f4d6386ba 0x15c452683c49acb 0x15a42c948a39146 0x2b6e0038ada949b))) (q (q (w 0x1d526b3c4490ee1 0x8d410d4d698892 0x254a6b5c25d1a9e 0x4045024d6d873e) (w 0x35be20f8408940b 0x1b426b8c52d1929 0xb1c1774d7382c6 0xe9c2c38ae49aeb)) (q (w 0x35e606682b09aef 0x35ee15880090391 0x35f62c285870c59 0x30826bfc3b31119) (w 0x185411f8231114a 0x6fc0d989349b03 0xd41794d838c2a 0x35b66b685c89b0b)))) (q (q (q (w 0xbd26c3c0cf0cb5 0x194a6c4c101054e 0xb2c6bc4d8b8eae 0x60a6bcc16b05de) (w 0x281400a4d8d8202 0x363e2978762940b 0x36462f280770429 0x8bc10a4d938bce)) (q (w 0x36564888b6700ee 0x1a8a6cbc1dd172d 0x319445f4d998b6e 0x6f40c04d9b8216) (w 0x367e5028d9d98e2 0x368635182cb05dd 0x31026d1c36f0d8d 0x543a64da5802a))) (q (q (w 0x369e440800b0022 0x27da655ccab0b55 0x156c48549f78202 0x3446f8c6b1b53) (w 0x217c32f88629b57 0x36be1d988889b5b 0x35c06984990239 0x36c624e84c681af)) (q (w 0x1526d9c207193d 0x35c4470405587da 0x31c19f4d718e62 0x29b6536833e9b6b) (w 0x18b26dbc0ff05dd 0xa944624db98bc2 0x36f630486c89b77 0x17326dfc45f0c81))))) (q (q (q (q (w 0x2c226e0c6090d02 0x22126e1c4bb03ba 0x2216440887d0cbe 0x2c0088015030d) (w 0xa5c3f14dc58b06 0x372600a81809b8f 0x80224ec49d0d09 0x18e0bd80630442)) (q (w 0x1942100c6ef0e09 0x11dc534470588ee 0x373609d85209b97 0x2fda554c4051551) (w 0xd946e34dcf8c2a 0xcea6e8c3450682 0x17aa19dc361052e 0xcf22f5c5e9145a))) (q (q (w 0xec1774a2d854a 0xbba6e9c2a51612 0x375601d81b91b8e 0x1b1a6ebc6810d89) (w 0x26f264ec7c3193a 0x131c266890b07ba 0x37662898480937b 0x1a126c2c0371b09)) (q (w 0xcea342c2a5052e 0x18642f6433b826e 0x35b66b68ca09bb7 0xbb26eec10505dd) (w 0x11546b24ddf837e 0xbcc0dd8dc69acb 0x2b5c35b4de185de 0x51c57d4ad78a12)))) (q (q (q (w 0x37961d985969bc7 0x1a8c6f3cb730d4d 0x37ae14582de9bd3 0x37b66578cb31b89) (w 0x37be18883151b89 0x28ba6f8c363067d 0x1dc4dc4a8f951e 0xd1c6434df380e6)) (q (w 0x4246264df583e2 0x41c3bb4c4d8952 0x543bb4df78202 0x1e2400587890022) (w 0x37ee55e86549bf3 0x54008800b0e9d 0x6cc1794dfd90f2 0x2c0c14dff8626))) (q (q (w 0x181c2294e01802a 0x1a8a701c62d0c66 0x2c8c40f4e058cde 0x16d2703c8271042) (w 0x184c5bb4aff95fe 0x382e30889829c13 0x1732706c5b71c11 0x7ec4094e0f8d3a)) (q (w 0x10942294e119006 0x384e34e862c88a7 0x1e3a70aca450ef9 0x14bc3e64e17948a) (w 0x86c12f4e198e8a 0x1cba70dc007006e 0x21d400880150016 0x323600a8c8c9c3b))))))) (q (q (q (q (q (q (w 0x387e40b81a71115 0x147a710c6130b45 0x155c23b89c1137a 0xf7c1f4889a9c47) (w 0xf6c1f1889a9c4b 0x226c2cc8d489c4f 0x38941d588e713f2 0x147c4e089b11372)) (q (w 0x30da714c4770aae 0x16e129824f00b6 0x23042c9865d13c5 0xa7c4ff49e38d2a) (w 0x38ae0f8824e986f 0x2dc716c28905c5 0x74416081889c5f 0x36d40c042c18b02))) (q (q (w 0xbbc01d82d31992 0xee16582d105da 0x1b1a62bc45f18ad 0x218c42a87a30a8e) (w 0x2a9632e8aa49993 0x38c62c485850d41 0x10f41d983f7110d 0x69c4434e33887e)) (q (w 0x38d612988b71026 0xe441c7839d1535 0x38e615286549c6f 0x38ee49989391b39) (w 0x272a5fbc0a117ed 0x35042b249cb832a 0x6d60da82609c7b 0x326271fc3f710a9)))) (q (q (q (w 0x14cc3924e41841e 0x2b261ab8ac89c87 0x1c52722c23f1931 0x290a723c5370a66) (w 0x14dc7214e4989be 0x392e31b8b969c87 0x39362d083db1519 0x93c12880250361)) (q (w 0x4ce09988de8363 0x6c2727c0bf08d1 0x26620d8c6db0dee 0x7c462f4e5188fa) (w 0x16ac63383c498bf 0x14b42b14e5381fa 0x395e29d87a29cab 0x391c569cad30ac1))) (q (q (w 0x1be41bd8e490dba 0x2b4e569837a9cb3 0x317e1a28c5f0a41 0x34aa72dc0a511bd) (w 0x18642b88d2b836e 0x9d413887009cbb 0x270c1ef862a9cbf 0x196c56084809cc3)) (q (w 0x399622487609cc7 0x2f42733c53110a9 0x5c43d187610a76 0xbf41bd4e6982da) (w 0x39a4736c7831cd7 0x39a640f834f1012 0x39be1b5836d0e01 0x2cea738c5bb19a9))))) (q (q (q (q (w 0x39ce30486c907ca 0x18ca4aec65d12b9 0x303a1f3c3ed07ce 0x350434b43ed806e) (w 0x39de2978ba29ceb 0x18b2247c48f0cd9 0x2e3c3534e798b86 0x39ee18d86070b86)) (q (w 0x22273ec6090e01 0xb2c0ad86cd02e6 0x3c06680c3032a 0x222156c2b3055a) (w 0x30c0ad81730482 0x34ec616800f019a 0xab436386c90c96 0x20240b68e6c8113))) (q (q (w 0x1e0c17e8b608187 0x19bc73a88608483 0x39a443186c70cba 0x1124030843c855b) (w 0x97404681f10662 0x67430a86d304c2 0x38c1378c5b0db6 0x1d8416f8ab701c2)) (q (w 0x1f1c42b883102de 0xcc2071c28b05fa 0x38c42f42b3824e 0x1e0c17e8241055a) (w 0xd2c1a3880902da 0x30e40f80c30692 0x1e8c40f82651891 0x19bc36340e38186)))) (q (q (q (w 0xab6477837a8483 0x36640e54d3b869a 0xdbc70d8191059a 0x27bc4c4823f1ad6) (w 0x268c42f4e1b8cde 0x202469d8e1b1cdb 0x1e8c1a68e6910c6 0x30c4f986cf01c6)) (q (w 0x38e698881f0ab2 0x34ec07182411cd9 0xd34698855913e6 0x202440f80c30f46) (w 0x1d82061ce6910c6 0xca42ea40e382de 0x6741fb88c10a16 0x17bc2fd8d6b10ba))) (q (q (w 0x2cec5b0881f07ca 0x2184293883310b2 0x386c69d87a29c37 0x39a4431880911de) (w 0x156442a86cf0186 0xdfa69dc81f1a62 0x9d4380867b1706 0x2cec13285c104e2)) (q (w 0x1e8a5c1c83310b2 0x9945c18e1b9892 0x24f45a583e49707 0x20cc42c8b3b0b82) (w 0x106c1148a129697 0x158417d82f9092a 0xdf40a781510ac6 0x1e8c4f9834d06f6)))))) (q (q (q (q (q (w 0x156469d8b831696 0x30c2938d310d9e 0x207c3e388571062 0x30e73488631012) (w 0x7ac30a8cd51a29 0x158a0a8ce7d029f 0x128451242298a5e 0x36643098a6f0d4e)) (q (w 0x20cc42c8917163a 0x7ec2b7441b90b6 0x8c01582550b2e 0x2f6437986e501da) (w 0xb8462d82810512 0x218a140c1a705ba 0x125640f88ef1736 0x164c52d83d50b69))) (q (q (w 0x18dc51c856f10aa 0x111c2da49f38d12 0x3b40158595087e 0x322c1718e2f0492) (w 0x27cc42f828b1346 0x1b7437986e50e76 0x99c17c82fd17b2 0x215c538837b04d2)) (q (w 0x69c344834f0f8e 0x27ce42d85cb0c22 0x164509c0970da5 0xcbc12a828917b2) (w 0x7ec1278c8b06a2 0x215c41889f310ba 0x216c0d3834f0f8e 0x165c1e785b486a3)))) (q (q (q (w 0x38bc19649f38b26 0xbdc20d4a258512 0xd3c538837b04ca 0x218c1a8858b10c6) (w 0x1fc4404881f092a 0x10ac1d543518186 0xb7220dc631127a 0x147a180c301033e)) (q (w 0x14b435b44958ab2 0x2e0e0fd832a9697 0x23bc5ea828106f1 0x20243e3885710c2) (w 0x217413f8b829a77 0x159c717c46b121e 0x19bc35185ad0b26 0x3352734c809034e))) (q (q (w 0x94c2ca82650b5a 0x62436c80230056 0xb8c42e81f903e6 0x217c1458b830656) (w 0xbdc17d82f91cd2 0x215c4188a2506f6 0x34ec40481a70f8e 0xd4406187f1103e)) (q (w 0x34ee1238378944b 0x17bc734c2651639 0x21740fd85d3049e 0x38be71785670ae2) (w 0x216a736cb8d1521 0x18044884e2f9c5e 0x2e0c0f88b8f10ba 0xb5c19586f50f06))))) (q (q (q (q (w 0x21641bd82f705fa 0x216c71788091066 0x207c06187f106a2 0x190c24786469c5f) (w 0x1bcc3a5856b091f 0xbec17c86db0dba 0x39d469d82dc9ceb 0xa2c5c1832b03e6)) (q (w 0x1f1c42b8e2f10be 0x30c3f88809103e 0xab434483510d56 0x125c3354a25944a) (w 0xa0427189630ac2 0x93c13486dd0e96 0x69c4608c5b064a 0x2772140c3490696))) (q (q (w 0x93c0118269012a 0x2304170832504aa 0xd2c3e388571062 0x194c4ae85a292c7) (w 0x17e24aec6170ae2 0x175c2e98d3b882a 0xc944ae885d1c5f 0x215c36e874304fe)) (q (w 0x39f61a487c70696 0x2cec34c80891a81 0x25742d180fd0b5a 0x20cc42c86170ae2) (w 0x28941a687a3068e 0xd444778861103e 0xcc403084568113 0x22442e81fb0bae)))) (q (q (q (w 0x1bcc2b68e7d05be 0x6940cf81890db6 0xd2c31b8963033a 0x23bc140885b0692) (w 0xd443558a2510c2 0x207c40480c30fe2 0x22641888570f8e 0x119c36c81f90565)) (q (w 0x190c32386610176 0x2f6c2ea40fd8e2e 0x1b6408880611c7a 0x7ec19880b701da) (w 0x1bcc3a180fd0ad6 0x62436d86dd0dce 0xb7c62d8301034a 0xa04044885f0516))) (q (q (w 0x20243e388571062 0xd4435580c30fe2 0x207c51283490696 0x1e0a044c8ef10c2) (w 0x1d5a07ecb8f156e 0x15242a387df0bf6 0x162c3378cfb0482 0x332424b85088503)) (q (w 0x2ec322865d0cda 0x7e419380230db2 0x1b7412782530e96 0xb8c17d83770312) (w 0xa0442f828b18b6 0x1f1c42b8831034e 0xd241a583470d56 0x2ee344834d0f46)))))))))) (q (q (q (w 0x159c2b88d2710b9 0x17bc2a485470fbe 0x216c3378cfb0482 0xddc6238e748503) (w 0xace145834b05ba 0x1754180c5471351 0x115e093806110aa 0x49405f8b271991)) (q (w 0x7ec19884570db2 0x1bcc3a5848f0ad6 0x67c0c486db0dba 0x217c14582b3034a) (w 0x215c41880bb0502 0xd2c1a386ab0f8e 0x1a241a687a30692 0x202440f8a250112))) (w 0x2261a880c30fe2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1425454),(15,1115158413742489773173568690765328274136637454),(16,9740097065692600344590),(24,109962371203209),(29,1103488573884522677),(33,139103993299125),(36,13318999609771288756258),(42,1049431082355728518),(45,136123914136696357036982884273683326713862),(49,247610677466957843638193053736),(64,9334975841487306236045),(65,136904700559420),(68,117660227911766),(84,14295900304),(96,534854176828931903333271257224),(107,527418073891008798754985894024),(113,117658280968208),(125,824256600088977543),(126,5050884557559301908366382370054192),(153,64684431138816591129526358),(167,9334890272544362193065),(168,5132036477986888258951936482861142),(187,80273610948643),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873797843311214726),(205,107214464712872),(214,76473192009122789901680778),(215,10847144907794660253702),(216,16949685320931284596141119062757670946),(218,8781442908838773768327),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981128999046),(233,102158438020457321854566470),(234,108807751447820059793752134),(256,11695686131284848214050),(266,837765199746654346),(267,1053944579064430763),(268,1053937981860438154),(269,1053944578930204810),(270,1053944579064422538),(273,108807751447820059793875016),(274,110016824859400576166346795),(276,6107562013),(288,1139547611231649980),(301,55012618834602977764950150),(320,42041886288392817307245550345910706223),(328,16617053857906804222975521130776256530),(329,282280554095039643588122443803),(330,11289920815357093109778),(341,837769598330101906),(342,1117010367546572860),(343,1089971177462849682),(344,1089973376486105234),(349,19441987887311658655405553198144315410),(351,1115162498626862568999740453831568170053509146),(352,14905496164052754554914),(384,1139531114865729645),(413,6899906541816393212043),(428,1892571),(440,138551150198940),(441,76473561164692741804105885),(459,14794739153262386675778),(477,12027736550504988753992),(478,69823878766432928203858114),(481,126458200129735),(482,117661167575174),(483,126457260597382),(491,129757875929289),(492,6241755206),(498,130857723044016),(499,130855374028937),(502,1049465169229701263),(508,247615514129579596624601300998),(511,12175328519691929477130),(515,128657491853515),(516,119860459298954),(517,128656552321162),(518,128657491845258),(525,589328375625997322975895371952),(535,119311374590104),(553,121510062260368),(564,282280555275775397087943393298),(565,9335174031210683580598),(568,8191327264458348347539),(575,1089990970954121427),(576,981902380739747986),(577,1089988771796639890),(578,1089990970819895442),(579,1089990970954113170),(583,112434676557185976996626482),(586,120960977617050),(590,1135041812513841332),(604,9187577560622870315190),(605,73450729886136926427529384),(607,563013181447299101),(628,8412692696941886718105),(634,136354006221005),(636,136354006220952),(637,20605488388510002600252167781001789506),(671,76473524226180694417252539),(672,8412710713539151020189),(680,138553297944732),(681,8966117539351138853014),(693,194620672491619),(694,194621209362531),(695,194621209395299),(697,71939757254709658328088714),(698,16242229475),(699,16242262243),(710,76473524199153047258488986),(724,1058473471284658342),(729,1621353597059530792),(730,1621361843598065704),(740,1117020816129196200),(742,139104597016749),(749,1071985919098724522),(750,56630687957006),(757,1090000867967975594),(762,623996742240588306150480822446),(763,986391685037965469),(764,1639378441399271468),(775,1135037413930541228),(787,1121530463540412625),(791,1071984268623085677),(804,9039931532844889342146),(812,2089335797133173826439968242941962),(820,297140974714950986839901093940),(821,13724936101522781667380),(822,13724936103172250435636),(832,9150688575525389566132),(833,1117027414004367540),(834,9298262511619103187123),(835,1135043461982617780),(869,76473708738656327737770163),(873,14351864145614343323654),(874,563016481592983602),(875,2312442300355490579888528234397714),(876,14942159955973048975366),(877,14315123789751604543522),(878,15089887040847405711394),(879,3318025),(880,3350793),(881,3186959),(882,3186967),(884,3350807),(885,3318043),(886,14499591230488700059682),(887,14794739135668052885538),(888,14499591248083033849922),(889,3187043),(890,1139547611231617208),(891,3186983),(892,8389599285),(893,1121524411998199942),(894,522480785875066962),(895,11326751249810657181730),(896,963869287847886934),(897,14352080331592878678034),(898,1099011914909573335),(899,3350845),(900,80273610948675),(901,2028448957264014187361744988487686),(902,3187015),(903,14647165200672710262850),(904,3318091),(905,20771540463556302896087042891721539650),(906,15052993570294320398402),(907,3318099),(908,73450951463264434129682626),(909,2150183033198864495656684560629826),(910,76473745663674071132037320),(911,3318109),(912,3187027),(914,14942313105852063088706),(915,130307833028746),(917,2515266406971510306941989988876316),(918,80273610948709),(919,1035908187906162790),(920,1089951383434608754),(930,702641815480746012),(934,1116972981198831736),(935,1053922586415644778),(936,125903880405126),(939,15705358563),(940,7545932871587363591546438876299346),(955,684627416971264024),(956,1071985917890502801),(971,16040878255),(972,75264598406563314047271062),(985,47834259185689),(986,616566079210716153310124294297),(988,819735405792378934),(990,837749804301860922),(993,136355885244595),(994,136355885326525),(996,14315123807345938333762),(998,981864992377716826),(1000,129204361674891),(1001,481941791085092944),(1003,626472924218563573681246240962),(1005,837771247530205330),(1007,9003105606939157643476),(1009,1026919683100868776),(1011,1135006073687965820),(1012,1121523865061097589),(1013,1121529912375042229),(1015,564567761377705758646892470426),(1018,1139547060938940630),(1019,563016481593065532),(1020,995415378108162204),(1021,282280554205729115229634494482),(1024,109408387129442),(1055,58829979664410),(1090,1135043461781430389),(1101,1094495120471548102),(1102,1026942225639678146),(1103,1117019161626460249),(1104,1117012018828288152),(1105,73451025250241279394758856),(1106,8781690611216795689130),(1107,100617260548153),(1108,1026940026280878283),(1109,1058448728514674830),(1110,463901001410535466),(1111,828762948495417479),(1112,136905037242576),(1113,130857723322563),(1114,73146911988722182323912850),(1115,481917598943272974),(1116,8120885328),(1117,117658012532764),(1118,8965991420966902775942),(1119,118209782169742),(1120,66524144877606),(1121,68723436617776),(1122,9298276039463032791218),(1123,999917328803635350),(1124,126457864577158),(1125,127555094290541),(1126,8781713157801831948427),(1127,1062978716488294539),(1128,837771247731761298),(1129,139104596893867),(1130,139103993397456),(1131,1121523864993988761),(1132,1139547611231568050),(1133,1139541563380875466),(1134,1139513522008596634),(1135,963850593868234838),(1136,1134987379708313724),(1137,2028448957264014187371642338213922),(1138,64080595611984007657504902),(1139,1026942225639629000),(1140,122060556427459),(1141,16980418780),(1142,1117010361103884343),(1143,1117010367546572857),(1144,1040432131183337622),(1145,9335079443522806939842),(1146,1117010367546597430),(1147,16980418748),(1148,133606032556210),(1149,16309330098),(1150,842270997189091467),(1151,999919526350078094),(1152,8191340775807120490643),(1153,67103315912804819283296390),(1154,102814740168794),(1155,8781708627814328426662),(1156,999895334879674507),(1157,122060220686486),(1158,1062978718233223343),(1159,1139547611231699122),(1160,1094504467595583658),(1161,1135044010932404326),(1162,1139547611231748312),(1163,1121524414682021974),(1164,1040432130981970062),(1165,8486484121853924925523),(1166,8929260079443331440723),(1167,138548934582331),(1168,8389001245),(1169,1035930179346415677),(1170,1089973374874959933),(1171,14563647579),(1172,1135035759427665981),(1173,130857387450534),(1174,8929066404872709161106),(1175,9335110969269685993673),(1176,16309330130),(1177,1071959527463968907),(1178,74962182529262065777246376),(1179,16711983288),(1180,102816686727315),(1181,842274297670213779),(1182,130856447975600),(1183,9335110972568355045570),(1184,1071985917487980717),(1185,481918149437284378),(1186,4612167953619255418909),(1187,3758481425),(1188,614090199279728354749085851824),(1189,136351858475181),(1190,833263249520951440),(1191,8486484158686758821927),(1192,753741),(1193,1135037413930401964),(1194,102816753819802),(1195,3959881757),(1196,2028404384168011861222355525255174),(1197,2170465435547780508135207559380998),(1199,544998782736703544),(1200,842258352066740240),(1202,481917598876090382),(1203,91816133935174),(1204,1117021357562339383),(1205,71939720181062681064751242),(1206,1135028616293875868),(1207,136349642858551),(1208,9150422825756194070571),(1209,8191327264457341984921),(1210,999920078253867195),(1211,463901551636111382),(1212,122056126611479),(1213,463924642386993199),(1214,1071985919098314891),(1215,1071985919098216587),(1216,8120623152),(1217,1139541563380875434),(1218,626464763378944796438863634530),(1219,9187519002281500024982),(1220,139104597401820),(1221,136352528539703),(1222,517967838720778295),(1223,626466576841461225469628711106),(1224,1117027414004408500),(1225,5132051340522759500811255714250940),(1226,463901001410535438),(1227,139100838338653),(1228,8191345281055680061587),(1229,139104060407989),(1230,8781492448434943377550),(1231,1071952929991499918),(1232,76473708765686722736128212),(1233,517946946456313882),(1234,486447588594638895),(1235,517972787932512298),(1236,139102986403949),(1237,76473265980763713637466300),(1238,1071983718196101225),(1239,138548934844507),(1240,122060489121946),(1241,73148203431966121018425546),(1242,128100017651782),(1243,102816283836459),(1244,1094495120404332698),(1245,999917328870465671),(1246,68916963067816319242567830),(1247,999917328870744214),(1248,999919527894032538),(1249,74962182529262065777508552),(1250,1103501219409182857),(1251,851282596235452572),(1252,100615380688935),(1253,136351858401432),(1254,1026942225236975816),(1255,98410049232934),(1256,544999332425170969),(1257,833265998635532440),(1258,58830046847058),(1259,69520060747405050101547142),(1260,69519986937908557633470598),(1261,8486326530506415587462),(1262,16616688732438838669006218255830958086),(1263,1071978221309370544),(1264,9298280542513307254996),(1265,73446708122085549928800294),(1266,1094477526070509718),(1267,136905573728361),(1268,1094477526070542490),(1269,129757941997617),(1270,139104060383445),(1271,1139547611231781084),(1272,8486466091509342396455),(1273,13282196221657587449894),(1274,76473487373224943644418235),(1275,101167351947411),(1276,133605831188693),(1277,8966135555399117086874),(1278,136905573990569),(1279,1139544311555596466),(1280,8154384215269987958920),(1281,1094498968359362743),(1282,8412544060559849750675),(1283,563016481593032760),(1284,68725584314442),(1285,247615514018863101733507317766),(1286,1071983718934585510),(1287,8634076146574324023500),(1288,8389066781),(1289,117570471139428292293156874),(1290,120409141239986),(1291,20771621605574722358532351492748804162),(1292,134705811759192),(1293,1004402780179947574),(1294,1121527164602810544),(1295,2028466291749516060052333485178886),(1296,130853695725649),(1297,1071971068644360217),(1299,134702725243050),(1300,68916704768357243251392650),(1301,68725584248858),(1302,1094478076094898346),(1303,1099011914909311159),(1304,8966117537701804040339),(1305,58830449516621),(1306,47833453879321),(1307,544983388365709337),(1308,1949915),(1309,8966176069101918019757),(1310,6107627549),(1311,8966176068551893532811),(1312,1071983720075288745),(1313,720969),(1314,8120926233),(1315,100616656593031),(1316,1810520),(1317,1810512),(1318,517972787999858726),(1319,1035925232752582790),(1320,56630755123222),(1321,463919145969704985),(1322,68727262249051),(1323,8389328925),(1324,1121529913046376658),(1325,8389353560),(1326,130857722839145),(1327,69521425955105635693035714),(1328,109413756493959),(1329,14026358854),(1330,1121523865061089449),(1331,2454431560583041301546289728946210),(1332,999917878962176135),(1333,1121530462130856089),(1334,70729097265498520043225259),(1335,41875732776547255377374840476235333804),(1336,8389091376),(1337,8486331036855090659496),(1338,56630755123282),(1339,950360688727310483),(1340,1925342),(1341,824256049930616982),(1342,6174728217),(1343,1121529913046393045),(1344,9187550532427432263849),(1345,134698563764284),(1346,9187550532427431993513),(1347,1121529913046130869),(1348,1777744),(1349,15772475614),(1350,71939646596776410226426050),(1351,73450582312183786861117594),(1352,136905574113496),(1353,1121529911972389045),(1354,8966117537701803770003),(1355,614085362801592058547415859383),(1356,1035943925054292115),(1357,9298276039463033012434),(1358,57181517660247),(1359,9003105606931707560027),(1360,1925339),(1361,1925335),(1362,136901546647641),(1363,1121530461929537689),(1364,8670969634171383144587),(1365,74962108737782171311931592),(1366,1712216),(1367,1548344),(1368,67101803149186385772101766),(1369,117570471157442691406618630),(1370,123615616849935886723506194),(1371,3691380761),(1372,14942313105852398665794),(1373,8633918497494601515146),(1374,1053958323832209555),(1375,626472622060904658466116313288),(1376,133605831123122),(1377,1892574),(1378,9298230998519359602892),(1379,103366643826845),(1380,15089999657227509891106),(1381,1071984268623159465),(1382,124806851911818),(1383,981902380739747991),(1384,1053937981860438159),(1385,68727597662268),(1386,999917878961135639),(1387,73448811145479500027363354),(1388,626468390156340608628134658222),(1389,981886983818403975),(1390,133603012305043),(1391,75264635322574957228515506),(1392,100615380738099),(1393,1450044),(1394,8781713157805590659276),(1395,1094477525197996179),(1396,70730351792736861997449354),(1397,999920078253408339),(1398,56630217678855),(1399,626472924476817990714052501698),(1400,1777756),(1401,37783212025555049519997010),(1402,1071985919098699885),(1403,9335052420825128337562),(1404,819754099772031030),(1405,71938244396500788295458962),(1406,2028466291749552949036331521163270),(1407,297137347420983308888509530152),(1408,269902968788159846498022473772),(1409,259998239548003133278107533346),(1410,999920078253801659),(1411,599233709365916789913845137612),(1412,1094477526137757862),(1413,1139531660124684344),(1414,1089990971155439762),(1415,136905572950073),(1416,75264413961645524971487426),(1417,999917878961684563),(1418,1071985919501140141),(1419,136903694680181),(1420,9187451394952519974969),(1421,8389263389),(1422,136905037242544),(1423,1139547061408727245),(1424,103366642786331),(1425,517970588104065111),(1426,8781713157805590683853),(1427,134697892593714),(1428,1121523315305160857),(1429,1949911),(1430,1892567),(1431,517963990832963606),(1432,1515580),(1433,8412683683694915371161),(1434,517963990832963654),(1435,118761685926041),(1436,118761685459027),(1437,9335079443521531822237),(1438,76473265980758765432438941),(1439,130857723044039),(1440,1139547609419415733),(1441,1139547609687883957),(1442,1139540462862213293),(1443,13466573562360965169186),(1444,626472924513747514806054297794),(1445,68727262109756),(1446,122105197364106410166902818),(1447,4908912643605202259445476209877192),(1448,127008761372873),(1449,130855843242089),(1450,124802355322930),(1451,1089988771796639923),(1452,1712220),(1453,120960977551514),(1454,76473745641151674814431437),(1455,102158511920029105136517204),(1456,1450040),(1457,48384350699527),(1458,8191327264457543041159),(1459,1094504467595583690),(1460,112434676561689027271131220),(1461,1139544311555875029),(1462,129757942054972),(1463,129207784661197),(1464,15973703895),(1465,1135041812513890484),(1466,83020040831063),(1467,71939646596776408078729384),(1468,139104597278925),(1469,1121529911972421813),(1470,8929061901822569136274),(1471,1089998115900416135),(1472,136905572974652),(1473,481918149437308975),(1474,1515568),(1475,9187528012779088347330),(1476,9187505488733838868674),(1477,1121523863249158325),(1478,71939646596776410427867330),(1479,9187505488733100589209),(1480,76171514204268464082493656),(1481,1135044011537137865),(1482,15772475607),(1483,8929061902373466046630),(1484,122407687177019236001398790),(1485,8389091384),(1486,1139547610493149365),(1487,1139539913106481325),(1488,1139547609687875765),(1489,414381199000559645),(1490,8929070911221921120426),(1491,842273746773524627),(1492,968376736504135827),(1493,1062977069368320145),(1494,842273747780214938),(1495,127557107556497),(1496,1139539913106366621),(1497,1121523315305275561),(1498,1139547610694746281),(1499,130857454403665),(1500,139104597278893),(1501,67103352950434546278785162),(1502,846779546028163211),(1503,5839126553),(1504,819741454247182390),(1505,1094478076094898330),(1506,1116992766971658265),(1507,648596970684858415),(1508,1116992773280178230),(1509,1058448728716075162),(1510,8966189605742276329642),(1511,58830046847002),(1512,753681),(1513,1058448728715903115),(1514,8120664089),(1515,8389361717),(1516,14315123789751940145186),(1517,1639378441399312428),(1518,4026966041),(1519,3959857177),(1520,14905419600110645796898),(1521,999919527894007995),(1522,102816485294234),(1523,1099011912359174291),(1524,100065222467638),(1525,1139531114798727325),(1526,50033282228250),(1527,133605831155925),(1528,1139513521471725722),(1529,941364485729689775),(1530,1071984270166769763),(1531,130853629149329),(1532,68723436544017),(1533,1094503917571219669),(1534,1071952930192834702),(1535,120406792102030),(1536,981904030141407378),(1537,1139544860908757171),(1538,1071952929722867854),(1539,8781695141208057569449),(1540,119861331779735),(1541,58830449500202),(1542,8781708649257623699594),(1543,1049465169229701254),(1544,129207784284330),(1545,1121529913046163637),(1546,70729097265498520043225243),(1547,1040428282691272873),(1548,103366643761299),(1549,1071986467646447789),(1550,626466576841461225469494444186),(1551,1103514961828012178),(1552,1117022465396433069),(1553,114912589840528),(1554,1135011021960126620),(1555,6899906535768877908119),(1556,599230082440861446846909923463),(1557,873796744135131270),(1558,8966135548799832473746),(1559,8486502191235264069775),(1560,8486502191235264069766),(1561,1094498968963571890),(1562,1094498968963571893),(1563,1139544311555645621),(1564,73450582456316567458594962),(1565,1117012018828214457),(1566,8929066404873044705419),(1567,1040432681274695830),(1568,71938244391981243870298246),(1569,1071984266475577515),(1570,71939609680754869359984774),(1571,481917598943272998),(1572,3959816221),(1573,8781690629910171271334),(1574,968357492902936600),(1575,599232499111764944048062873734),(1576,5111736709112615321188628100038700),(1577,9335151499467107565724),(1578,5132053817913626334644123978662043),(1579,4280162589091381600311),(1580,15369437304),(1581,517946396499173414),(1582,29922832695026112912244742),(1583,549711876443303821941792399458),(1584,1049460773398061206),(1585,8670987639222433071242),(1586,599232499111764944048062873743),(1587,1071983720074961031),(1588,139102919409821),(1589,100615448510550),(1590,4908892835657731691631724427624587),(1591,963870386017198219),(1592,873799495061913738),(1593,1089992620221554834),(1594,1121527164602957990),(1595,1139531665762648237),(1596,8634058074443668545626),(1597,522480785875066930),(1598,9335174031210079281335),(1599,1121527164938354889),(1600,1121530463204548777),(1601,7932933217693809836183),(1602,56630687907854),(1603,120409141239978),(1604,129207784399021),(1605,68723436568618),(1606,8929251051358054056050),(1607,837768498281513018),(1608,120409074057386),(1609,71939498793112749145948328),(1610,517964540790104090),(1611,103366643761291),(1612,71938244450550581296488618),(1613,71938244450550581296488621),(1614,76473708765672976156090523),(1615,96768768688294),(1616,9298230998519359340716),(1617,999901931882307726),(1618,873794546588500114),(1619,118211594363033),(1620,102816283992218),(1621,8781690634858845749382),(1622,8966189605742343676070),(1623,102816753819818),(1624,995413179554291858),(1625,1071958427885191337),(1626,76473487157030168680571050),(1627,995415378779332754),(1628,8634076146023963771018),(1629,76473708662090184122540187),(1630,71937949244090909535092874),(1631,1139547060603052205),(1632,15772401839),(1633,58639654561363699512197254),(1634,64986662719836433367130265),(1635,4503227309702921337917116584681610),(1637,1116978479696125980),(1638,1117012564556595289),(1639,15503966383),(1640,616567590146589204267715207318),(1641,837755298839748666),(1642,139103993397424),(1643,71939572602610340723024042),(1644,58829979648070),(1645,58829979648014),(1646,73450730043779953600913542),(1647,96217066496016),(1648,999895334879674503),(1649,999917326521548935),(1650,8191322743262038540422),(1651,720913),(1652,8670987648018593210506),(1653,968374534997680271),(1654,129207784521898),(1655,118210855911559),(1656,846779545893945483),(1657,138553096110173),(1658,7932942225440269975638),(1659,999894786331992202),(1660,1958115),(1661,1139547611231781052),(1662,8486321992267675230262),(1663,1139513522210095274),(1664,8781708649256550097071),(1665,8781690634856295686279),(1666,1071953480082710663),(1667,552179897212756986745675104394),(1668,9150648024434629542056),(1669,129204361732238),(1670,129207784300717),(1671,8670969634721742692491),(1672,1067475718978773158),(1673,589330187723269991831885406374),(1674,8781704123665549222057),(1675,134705611301043),(1676,1139547610761617589),(1677,7301964594057559489180127000682568),(1678,139104597401788),(1679,8412670175645214982289),(1680,8191345281055680061597),(1681,1139544860908757149),(1682,75264044968212307621019794),(1683,486447590205251631),(1684,1094503917571219657),(1685,9187550532427431927977),(1686,76171477315281164491440278),(1687,517972787932479526),(1688,1818799),(1689,7158165463545855164550),(1690,125906430140503),(1691,136349643120727),(1692,117657945710681),(1693,1639378441399263276),(1694,57181517570086),(1695,986394982230483078),(1696,136353804386393),(1697,1135035757280059467),(1698,1103483076057931942),(1699,67102135172563114608607318),(1700,70428415494743934782554306),(1701,1053925882802675799),(1702,1089954680358510679),(1703,1071953480082833547),(1704,69521425955105635021537414),(1705,69521204589670402100478086),(1706,1071984816164249742),(1707,56630687686673),(1708,9298280540314417889449),(1709,1044952773643403353),(1710,136904567341208),(1711,76473598022154291630325941),(1712,9298276039463032750258),(1713,68727262117917),(1714,999919524135018579),(1715,138548129792081),(1716,85771571306524),(1717,71939831077705953421156518),(1718,5111781310319537573181199966634152),(1719,119860794843274),(1720,623994925198989183559381213210),(1721,1949847),(1722,851281496925184150),(1723,1071985919300223194),(1724,606663767453115159190724329614),(1725,599232499111751435999570624679),(1726,15973785776),(1727,1135033558256771143),(1728,9150436341506637160621),(1729,74962108706231131907154087),(1730,101167351849095),(1731,1094498966211616915),(1732,133602945056915),(1733,1099011915446534322),(1734,7158160953349493571718),(1735,981863889845329936),(1736,589330793994185904398825521323),(1737,71939794188743396533059756),(1738,73450951463264431780536494),(1739,73146875104243433854083241),(1740,136905574113464),(1741,599232500181689616071511982226),(1742,7158165463547801387146),(1743,564559297605610788944709222538),(1744,9187523484988258820246),(1745,76473561092627450245251228),(1746,39549157744366023161490262293113553030),(1747,1116991675178483832),(1748,14430003350),(1749,878302542450212950),(1750,9298249001915302977622),(1751,1089997561311977543),(1752,9039904513996642492566),(1753,1058442681200779430),(1754,846779546229465235),(1755,968375087236792473),(1756,8781708652556762611883),(1757,76171477315281164759933111),(1758,139102986404013),(1759,522480785270988887),(1760,9335169527058145902765),(1761,73450729886136926427553966),(1762,124806650757288),(1763,8412557571359201657000),(1764,564559297457987292910505246854),(1765,8966117539351138852999),(1766,8191345281055143190685),(1767,96218677125262),(1768,68915671624569631903293594),(1769,1094477526137757831),(1770,68915671629080378624761991),(1771,9335169527061367193780),(1772,8154424767462272884882),(1773,1058470170803429546),(1774,968375087236792467),(1775,1040432681274720431),(1776,69823878640316744065187990),(1777,589325654546643882297691291803),(1778,56631426211878),(1779,76171514217785310546690228),(1780,9298280542513306992820),(1781,517946396499173398),(1782,71939461931154746920763562),(1783,1121521114201645228),(1784,1139513522210095258),(1785,1094495120404078731),(1786,120409073098795),(1787,824242304827080728),(1788,810742502202212376),(1789,73753441168057331587858579),(1790,1053941280395296874),(1791,824254950418882710),(1792,68915929865476964667949194),(1793,9335124485565119332496),(1794,1139547611231748280),(1795,69521278372129897467019322),(1796,8560329705972183711912),(1797,139103993348266),(1798,9187519004478308466856),(1799,9335174025709970989229),(1800,8633913996085943459883),(1801,9187582061473785389232),(1802,837753101695549498),(1803,1089954680828477532),(1804,8043483057952845250653),(1805,963856087936098352),(1806,1035926881885814886),(1807,9150620988537844391975),(1808,127558852821158),(1809,8966144560948835467414),(1810,1094502817254269129),(1811,1094495120404390089),(1812,8966167083895043580058),(1813,94011465785382),(1814,265742617134940179),(1815,13429788190844796633130),(1816,16711983320),(1817,8634112104443983560718),(1818,70730646769417284110114830),(1819,138555110088899),(1820,1099011913835569335),(1821,71938244446045332871446703),(1822,136353804386384),(1823,981902373692293195),(1824,71939757110586773737963695),(1825,14942425704639981224002),(1826,589331094712832148128977494186),(1827,15053106169082238533698),(1828,991305),(1829,6863017558368784269427),(1830,71939646596776410226499778),(1831,282280555275775397087943393307),(1832,8966117539901095764115),(1833,8781690634858845749391),(1834,8389353552),(1835,963856090553622614),(1836,309521583517034496562934644770),(1837,7895994673756424454230),(1838,9187573052624927580329),(1839,963869288183488598),(1840,74962182529262065777508551),(1841,8966135553199758000274),(1842,117657408553041),(1843,8043744255183340355613),(1844,136905037242417),(1845,4026982425),(1846,616567892820811010487478829250),(1847,9335016375532414804054),(1848,1139539913844588713),(1849,626469599377258588840022876317),(1851,50033282474013),(1852,1121527164938092713),(1853,76473745636652471689748633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576964,get4 s2576964 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576964 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1a05dc51b0bd9 0x7cc12740c391e6 0x7ce06882aa833f 0x18c2159c6750d8d) (w 0x106a1a8c5fb0c22 0x15dc2d3441b893e 0x2e6c40f44578b52 0x5b472b446790c6)) (q (w 0x16a62b88caa8b4f 0x2b4a373ce4317c1 0x218c40f834f0b4e 0x2184233830d0f06) (w 0xc4418a870088cf 0x25762e187008b4f 0x13924b1c2070bd1 0x17a2272c6f10e52))) (q (q (w 0x2e1a394c22f0476 0x289631886330c16 0x2894569c44f1a3d 0x33261a78b30970f) (w 0x1ae268fc29b14e5 0x9945ac86310bde 0x28e442a852d14e2 0x395e40f8863069e)) (q (w 0x39d613d82790e01 0x99412880930ec2 0xcac05e87fa9cfb 0x5bc3d147fb865e) (w 0xdea740c53b1cff 0x9a41338e838ff6 0x7ec743ca711d0b 0x18443f8885d1d13)))) (q (q (q (w 0xb5442b8e570c2a 0x18dc40f8863069e 0x2a0c5c04e8b8112 0xf3c72187389507) (w 0x15a4697859313e6 0xf9461185e89d1b 0x81c2ff8bf70c62 0x353c6828c2a9847)) (q (w 0x34160df8c3f05da 0x14b4747c34f1505 0x3a3403086589d23 0x9a4133832f0bae) (w 0x2e0c538828f050a 0x21742b48e8f03f6 0x20c4309861110b6 0x217c344834f10ae))) (q (q (w 0x207c72b86150fe2 0x119e745846710c6 0x1c046e082711b01 0x341a72bc30f0626) (w 0x1b12745cd83119e 0x3a3e33b8e8d859a 0x327a0a7c275029d 0x360e13882071b06)) (q (w 0x1c04746c2d11d19 0x3a4e42c85fb1b06 0x350474acaad1445 0x2b3a74bc8610f06) (w 0x1954177850f0936 0x1d5a567c29b0cee 0x3a6614d89ff1bbe 0x6cc683cd4f1a0d))))) (q (q (q (q (w 0x397c6828cbf0e02 0x3a6641986d11d32 0x38f274dc5690c8d 0x397c3b0830f0892) (w 0x1d5a71ec08904ee 0x3a3c4ff8d6b037e 0xf944d54e8f858a 0x360474fc6311d3b)) (q (w 0x2164747870102a2 0x2240a78e931066 0x360472b8e969b03 0x260a6c0c0891c7a) (w 0x1f4410881bf0aea 0x28140218d9d159e 0x3a2c6c182751cbe 0x20cc42c8a790bf6))) (q (q (w 0x15941328bb68fa3 0x16b4346868b06fe 0x216c2b485930c86 0xbcc61f827f033a) (w 0x217c74b80f705de 0x2243e8885d1d32 0x1a362338d8110c2 0x1a741b989570f45)) (q (w 0x397c0a8862d07ca 0x20cc17b83110b4e 0x2bc20a8c089103e 0x10c35287d18a4e) (w 0xdf2567ce5f0cf6 0xd1c3664bb7868e 0x133c2b0837d0a4e 0x2e7433d86290d4a)))) (q (q (q (w 0x360604482651cbe 0x1b0c2c9819d1ad5 0x133c2b485610a4e 0x2a1c2d686a510be) (w 0x216c3ab8b9d0cf6 0x217441980891a0a 0x24f438e84809ad7 0x1bd43288bef054e)) (q (w 0x360e42c866f0ca6 0x1c042c9860914b9 0x2e5c2b4819d0366 0x1d5c6b58d8310be) (w 0x20cc0448d0510b6 0x170c6cf4d6b90ba 0x2b3c31688cf1846 0x22441988590bf6))) (q (q (w 0x233c6c08d6a919f 0x546233868d02a2 0x2922346c2f716c1 0x3c446f48cf9a82) (w 0x9041f48b3a959f 0x1b22611c6f51c0a 0x5443f84d6b9496 0x1a344a48cd482a3)) (q (w 0x37024a4c5fb10b2 0x36546c0c701046e 0x367e2fd8e8d03ca 0xd441f28aaf1355) (w 0x21642fd89491b3e 0x252617b82451066 0x347e0c88d1f0111 0x347c2ba8d911305)))))) (q (q (q (q (q (w 0x17ec4a48245032a 0x10f268fc15108ce 0x2edc6b54d918126 0x1c040f388d50886) (w 0x367e13284670bf6 0x260c2e6864b14e5 0x367c0c7822f046e 0x2240a88467048a)) (q (w 0x1d841358bb68c97 0x262433a83ab089e 0x63c4d5836f1676 0x192c1a8893507ca) (w 0x17ec4a4883310b2 0x192e68f815108ce 0x1dc10a82311b81 0x192c2ba89830bca))) (q (q (w 0x17ec0a882451a3e 0xa6c4ff464b88ce 0x216459d8e1a9a3f 0x11441eb4d9f9066) (w 0x99413e8d9f1c37 0x2d641a84d9f8bf6 0x65402185271b3e 0x544122881f0322)) (q (w 0x8c44d54d9f88ce 0xd4473883e50e02 0x20cc42c8d951222 0x25246cb49118bf6) (w 0x360412289110112 0x2e5a6c0c2451222 0x26ac11889830b36 0x335473883e50e02)))) (q (q (q (w 0x367c4888d8106a2 0x20cc42c85fb0c96 0x5444a482450112 0x133c1f7464b88ce) (w 0x2cfc2e2804f0886 0x2cec38085630ac2 0x1b1436486770a4e 0x1d821f7c83310b2)) (q (w 0x1e8c049891182e6 0x252640f8c49116e 0x1a5434c84930cd5 0xfd426d853c8cd7) (w 0x110c2b1856507ee 0x175433585ad0c66 0xfbc38f874b0bde 0xddc3d18be10dba))) (q (q (w 0x3a0c1a3834d0692 0x7344a4826504ce 0xb543e388570e02 0x207c0fd86ab0112) (w 0x24c3b041cd8c6e 0x99413c88b707df 0x21640c78609126a 0x347c0e6453d903e)) (q (w 0x2d1c2fc41cd8112 0xd2c1a4830b0cd7 0x1c3a38fc37d06fe 0x1cfc2c884890762) (w 0x17e42d6844f0756 0x18b431883e50ec2 0x1c7c132826b04ce 0x349c2eb85ef082a))))) (q (q (q (q (w 0x14f40e6885f0ad2 0x216442b88311d2e 0x218435588330f8e 0x1d5c40f885b03f6) (w 0x34ec2eb41cd90ba 0xc2c0d8453d9a4e 0xdf41a5834906fe 0x22416a87c710ae)) (q (w 0x162c40f81fb10c2 0x17bc2b38d268e3f 0x16ec0dd862d0b46 0x16e422886329293) (w 0x1d840b88e96968f 0x73442e871f04d6 0x7360a884670c96 0x192e2fd8bb719f5))) (q (q (w 0x8543d1822f1ce5 0xdf403b8347069a 0x192c2ba89830bca 0x17ec40f883310b2) (w 0x215411487a28c97 0x26ac3eb8e6f0e3f 0x1d84221844f0b86 0x9ac1a88cd507ca)) (q (w 0x21642fd864b04ca 0x169a325c2451066 0x21643378c230b9a 0x68433549839066) (w 0x349c2eb824f082a 0x1e8c4c1885f0ad2 0xd1c1a5834d0692 0x2243e3885706fa)))) (q (q (q (w 0x68640f81fb0d56 0x308e0448b311b05 0x34ee20a87430bf1 0x360669385d70dba) (w 0x217c2b48b83050a 0x1f1c42b8c231b07 0x99440f81fb0d56 0x308e0d0826704d2)) (q (w 0x1d0c42f85690a79 0xd243d186dd1306 0x99c6118347069a 0x1d5c0fd81a104d2) (w 0x215c42d864b10ba 0x1aac044881f0f8e 0x1a9c45485e88a7b 0x8dc73e85a703e2))) (q (q (w 0x2d2433c8d6b10b2 0x17ec46a8cd50886 0x16dc5ce883310b2 0x1c02325c0890a7a) (w 0x99458e86091292 0x16dc5ce881f06fa 0x2a324a4c85d0112 0x16843808609167e)) (q (w 0x1e8c1408577150a 0x192c4a48347069a 0x14f42c585b7173a 0xa06044881f1066) (w 0x73229ecaf10d4d 0x54623381510502 0x1fc20e6ce1b1679 0x34ec69342818c2a))))))) (q (q (q (q (q (q (w 0xa142b489a70dba 0xdf413482671d06 0x1f1c42b885b1706 0x207c0fd808905aa) (w 0x1e0a325c2810c26 0x22dc18680931222 0x38a488c81f06fe 0x1e8c430891104d6)) (q (w 0x192c140881f069a 0x38e308885d0d56 0xcaa140c61502a1 0x192e1a3890f04fe) (w 0x244636e873b13e5 0xfec14782850cb2 0x217c2b489a71706 0xdf413482670c96))) (q (q (w 0x215c418885b0eae 0x7ec07186890f8e 0x217440f82810fe2 0xd1c23381510c22) (w 0x349a1fdc1510c26 0x269c1fb88550602 0x2244c1885f0ad2 0x3812180c81f03f6)) (q (w 0x33ec2e6861d0b4e 0x1e8c1a68d830cde 0x68413482670602 0x2243e3885710b6) (w 0x217440f81fb0d56 0xa043f883fb0c26 0x544233861101c6 0xb1c16682ec81c7)))) (q (q (q (w 0x6861fb89a482a3 0x2e5a140c1b3172d 0x29bc31643018cf6 0x119e17f837a87f7) (w 0xdd22d3c2ff0f35 0x33cc5e8461d846e 0x296c405464b8ab2 0x2264296886e8cb3)) (q (w 0x260e1018ca09293 0xbe417d826d0311 0x26024d2c37b06fa 0x5b43254a6f84d6) (w 0x2a1667985608c97 0x1dbc26a816d0ab2 0x44661464b8c96 0x371c0cd80150016))) (q (q (w 0x308e119815a967b 0xdd2661c4d514b5 0x34ee19f83450462 0x8fc6b5c2350681) (w 0x192e0b8864a9b07 0x36561c18387096d 0x67412582610039 0x1592125c265011a)) (q (w 0x9bc1bf4be997d2 0x26926cfc2fb1b2f 0x367c38a87251592 0x158c26984d10896) (w 0xd7a225c52d14b6 0x18142f442018402 0x9ec2e183fa8c0b 0x14ec2ac87a4934b))))) (q (q (q (q (w 0x8dc58e49af935e 0x359c2b14e1b847e 0x33ca72bc1711c7b 0x12d272bce570ab2) (w 0x158a737c3af09a6 0xd740b88d69135e 0x39cc4d78a829ce7 0x192e325816d1cae)) (q (w 0x1dba4d7c26b06f9 0x395e5e8856109aa 0x39ce3d78d691171 0x14ec44c8d671171) (w 0x158273ece571ce6 0x16dc4084e8389aa 0x3a3e22487689d17 0x13da749c4a30d09))) (q (q (w 0x1a94351849f07d2 0x170c13d86329d2f 0x25bc5e2877a9d33 0x196632c881892df) (w 0x9825e2c4490ec5 0x3802139c2730366 0x1a92700c19b0022 0x1f7a750c67b0632)) (q (w 0x27f46e24ea38cde 0x472752c66f121e 0x181c3644ea781ba 0x3aae59d83ab1d53) (w 0x1f8a5bbc1dd16ed 0x1daa756c27904f6 0xc3c59e4eaf8bf6 0x21f2758c2ef0626)))) (q (q (q (w 0xecc6974eb39262 0xcf275bc1a71d6b 0x21f46464a6d94da 0x371470085e6991b) (w 0xd9c6b54eb98d9e 0xe443008b8e9ad7 0x13c42df87df0eae 0x1f8c18d89fd1c0a)) (q (w 0x3aee2c3866f053e 0x3c5c78ea1055d 0xd0410c86070026 0x39ea75ecd6b0b0e) (w 0xd8c15787e3002e 0x24c3b64e7b8b0e 0x39ec2fd8ebc9d7f 0x12a46b58ebb1ad6))) (q (q (w 0x153c21286309cf7 0x1b141a084a3045e 0x3aee36783670d92 0x27bc1a385271701) (w 0x1d8a75ec66f19f6 0x39e43f14ec1935e 0x26bc1be876704ca 0x1b3c10c8c19068e)) (q (w 0x1d9e157800f003a 0x17942ba8af11651 0x149c251854f0842 0x23dc36486c50fc6) (w 0x22c273ccd190d9e 0x179c2048575083e 0x1d9c73c83330bd6 0x3af4157800f0d9e)))))) (q (q (q (q (q (w 0x1d9e73d8d191d76 0x380418d85c30d45 0x3a9273cc5870d7a 0x94273dc9ef0fa2) (w 0x3aee1358ea58126 0x117c4ea4ebd8ec6 0x1db43b5852f1d87 0xd42762c9af0eaa)) (q (w 0xdf42b182650886 0x3aec3aa852f1d8f 0x39ec00e8ebd1d8a 0xd1c1b381f11cf2) (w 0x1d9c19f8df1068a 0x57c2ac816d0c96 0x3a74512476782e2 0xd042e6822f0cf2))) (q (q (w 0x39e636783671ad6 0x39ca73dc3671b79 0x1d8a72bce570a5e 0x395c437880b14de) (w 0x1d6a74ec01d1ce7 0x9ac75ec76f05fe 0x3a72764c37d06f6 0x1d9e3b3816d02e2)) (q (w 0x1d9a4cbc9970ac1 0x178c39347678ab2 0x67475a472780ee 0x440c082ec9d3b) (w 0x13cc7014ecb8016 0x3b360ee81e30d4e 0x39e2767c3170d9e 0x1b2433c854f0736)))) (q (q (q (w 0x3b3c6e38d6b11a6 0x39e618b89370682 0x39e41b38ecd0fc5 0xa5c18b89370d9e) (w 0x3b3604982529cf3 0x5c41778e7905e5 0x5b42ac815f02c6 0x39e63b3864b062e)) (q (w 0x380c1d0893d1d4d 0x1f8c0f081dd03c6 0x1b3c47b8dd71ad6 0xbbc14b82a51276) (w 0x3b1476041e185e6 0x160c6f085749c07 0xccc70185fb0bce 0xa940f0834706ce))) (q (q (w 0x78600e86cf05de 0x1f8c1528d6b1bad 0x23aa6b5c8f7067e 0x37861d383a90a9e) (w 0xc3c59e83671ad5 0x5c46f081e10626 0x192c0b6815f02c6 0x7862ac8e790ece)) (q (w 0x192e3b8852d0ec5 0x1d9e3f18e010689 0x1c7a59ec72517c1 0x1d84224816d0ab2) (w 0x1c520f0c55b03c2 0x211238fc5390a6a 0x35ae1c3883513aa 0x78273cc3550db9))))) (q (q (q (q (w 0xc2c56441e182e2 0x3ac66e38eb09d4f 0x20bc2ac844b1041 0x1eec40d88230eba) (w 0x2a0c71e444b9006 0x15640b68cf3123e 0x2082225c0e30896 0x1564541c79d0452)) (q (w 0x38f63ae844902da 0x62404986df0041 0xd2c6cf87a70f2a 0x9ac1be834d0692) (w 0x3b1c3378e028dbf 0x1d8c1a6852f1702 0x1b7e00e86df0eaa 0x1e6c5c0c26b1891))) (q (q (w 0x4440b686df0eb6 0x112c71e8559003a 0x112e0b881e101c6 0x740b685591ce5) (w 0x5c422581e101c6 0x5c40f08e3c8897 0x380e13f832c8dbf 0x1d526dec36d1b79)) (q (w 0x38f61be834d1d9a 0x1d8c1a681230659 0x9fc71e826b0eaa 0x58c17982ef033a) (w 0x1b7c18b816d0ab2 0x112e0b8801d0896 0x28f236fc1bb172d 0xf2c0e94e3d89aa)))) (q (q (q (w 0x16042be86929ce7 0x5c472b88209d83 0x1d8a762c16d0ab2 0x38f63b787551c7a) (w 0x112445c8c490f5d 0x3b140b685591c7a 0x5c40f080e30896 0x5b42ac8e3c9d8b)) (q (w 0x74762826b02e2 0x78622581e101c6 0xbca225c1dd0c59 0x94c1bf819d05ee) (w 0x17bc0d08eae9c7b 0x7862ad81e09d8b 0x1aca763c5b70d4d 0xe2c2d047138e26))) (q (q (w 0x9e475c4ecd8722 0x398a75cc5fb06a2 0x3b3e1528dd3030e 0x179a099c1370265) (w 0x3b463678d830416 0x3b4e0088dc71be1 0x33c276ac34715c5 0x2b247234cf186ca)) (q (w 0xd8c1b387669daf 0x3b6616587e28ecf 0x90a76dca5b1031 0x170c3534edd868e) (w 0xdb42a58c769dbf 0x1bd40f18b9698ef 0x1f8c7654ee18d4e 0x25c64b888909d97)))))))) (q (q (q (q (q (q (q (w 0xc6c771c5c311ad 0x3b9e00383c69dcb 0x3112774c3671475 0x3bae1c8800d0716) (w 0xeaa3bcc6cf0ef1 0x77c2d14eed98ee 0x394a0f5c6cf03d6 0x1b3c6064e538d9e)) (q (w 0x3bbe2ac880a981b 0x3252778cd571115 0x21843d788950a5e 0x1d5c0e181869de7) (w 0x3b7e18d8ede9deb 0x3bde18c86730d49 0x175277cc1a71a79 0x135434c4efb9352))) (q (q (w 0x26d43534efd85fe 0x3bfe6e28c0c936b 0x3bfa780c3610e01 0x3bfe2ac8e010022) (w 0x369a2d3c5a70f5d 0x1b7257ccaf905fe 0x1b3c4d24f0385f2 0x134c52149a5926e)) (q (w 0x1f2c41a88e29e0b 0x8fc6504f0790ca 0x14b44354f098c5a 0x3444684f0b9126) (w 0x318a786c6510ca6 0x3c3e1c88013071a 0x1b62788c6731b31 0x28147654f13824e)))) (q (q (q (w 0x3c562e18e049d97 0x3c4a78bc23f0bcd 0xd9c3f14f13824a 0x3c6e33986a29e33) (w 0x143278ec4550a45 0x8bc70043fd87fa 0x2932790c1e71e3f 0x547314f23834e)) (q (w 0x135434b4f258fc6 0x221c6ab876a9e4f 0x209c6ab875c9e53 0x20b40fd88909e57) (w 0x3cbe0fd876a9e5b 0x3c92798c7e31cc5 0x194a799c5590ab6 0x3cde1638f3585a6))) (q (q (w 0x22643d7894510dd 0x27524a2c82d1122 0x295c6b44f3988aa 0x3cca79dc5651ace) (w 0x133c2644f339b8a 0x3cf607b82f28993 0x36da765c19b1d95 0x35da060c0ff0182)) (q (w 0x1b1a6bbceff1b8a 0x3d0633d8f3f9d2e 0x3cc600a8dc51e61 0x54008800b0f99) (w 0x138c4164f4390ce 0x1dbc27187529e8b 0x3d1e2b085630892 0x35a27a4c3111681))))) (q (q (q (q (w 0x2d9a6c7c4491b1e 0x22625b3cbcd046a 0x1df25e6c79309c6 0x14ec3d74f459e8a) (w 0x15842968d669e97 0x14b45e64f4d8aca 0x135c4314f4f9e8e 0x3d2c44c4f518f26)) (q (w 0x3d3e7a78f4c9e97 0xd027a9c4d70f15 0x5445cb4f55825e 0x1dbc77888609eaf) (w 0x21846d686b69de3 0x135c52d4f5990c6 0x2eb60978bac9eb7 0x13da7aec7e3121d))) (q (q (w 0x381437a8bef0b8e 0x18442fd8d928b8f 0xcfc57b8b569b27 0x2bde09d85471a42) (w 0xbcc266803f1861 0x2fbe5f78a9a96af 0x3d3c3258ccd19cd 0xe9427e4d219e8e)) (q (w 0x3d7e224876c9e9f 0x3d8641781fb1125 0x2a645be803f189d 0x1b7e0c886de9ec7) (w 0x440cd800b1b91 0x13341ee84fc9b93 0x334c4104f65898e 0x26446d8868299a7)))) (q (q (q (w 0x3d9e01f81c89b63 0x35ee5398d7b172d 0x207a4c2c5691309 0x352c42e4f2b9e56) (w 0x1df426b881e9ed3 0x1dcc26b87a29ed7 0x3dbe26b87849edb 0x3dc669981c318e1)) (q (w 0x3dce3d281a10f55 0x18d27bace151059 0x24c3b74f7792a6 0x1560f680549ef3) (w 0x31326e5c5571b95 0x3dc6fb4c4d81f2 0x38a62c28e289bef 0x2902160c1790581))) (q (q (w 0x4dc6784a418c26 0x2d9e30b8b66826f 0x33d2678c0131b55 0x18545fb4cf58952) (w 0x2d1e3098b4697ef 0x228a6d0c3111b41 0x3246da48a38c2e 0x2a3e14b8a8e9b57)) (q (w 0x34123cbc7971bd9 0x1b3c6834d058c36 0x24d66be89349a0f 0x37026bac2cd1ae9) (w 0x15fc5804db5832a 0x37061548dfa9603 0x26926f6c3151dc1 0x15fc33549a5831e)))))) (q (q (q (q (q (w 0x1fbe4d887ee8cd7 0x28924eec17d13b9 0x65c5c34a25832e 0x2bde1b48af6970f) (w 0x13ea1fdcd7d07f5 0x5ec00f44fb9d82 0x33c600b8cf0803f 0x106a6f6c1911bd9)) (q (w 0x9e45c3441b9afa 0x37ee224843c970f 0x31b2770c4490bb9 0x109431a4f7b80e2) (w 0x41c6c64f7d8856 0x126c1d28ae89b1b 0x20c2574ccb90906 0x3dfe1c18849166a))) (q (q (w 0x5740a28c2919e9 0x8d47004c298216 0x237c64a87309f03 0x50408f89051c32) (w 0x3e1633088e29f07 0x23cc3638b1f1abd 0x8bc10c4f878332 0x3e2e09187aa9f13)) (q (w 0x175a7bdc00f1ef5 0xe3c328463f8c7e 0x3e3e09187b09f1b 0x12d459783b310d1) (w 0x36566ca88309f23 0x4400a81811955 0x21a27c9c19b0016 0x241a7cac7a90246)))) (q (q (q (w 0x6127cbc1b30c32 0x135440f4f998546 0x186c4958d04903f 0x35fc6974d05837e) (w 0x24d27cdc893111a 0xf9c0294d6d9ada 0x225c7cd886287cf 0x3e7e30c85e69f3b)) (q (w 0x727d0c4d510c5 0xe7454b4fa39a62 0x42c1774fa58716 0x3ea62c7824e9f4f) (w 0x2c4a140c1910501 0x7ec1984b13899e 0x344e689825c9f57 0x3eb638084d51b4d))) (q (q (w 0x21ba40fc81f1059 0x27242cb4faf8a5e 0x132c22a83ad0c8e 0x67452649c9898e) (w 0x3ece1518ddc9f63 0x9743a882031c01 0x1d4615182e51a9e 0x3e961cc838f1f49)) (q (w 0x353a7dac5691391 0xa9c6ee4d4f8366 0x240608289009f6f 0x3e0a7dcc30d0eed) (w 0x2a3c6b04f83825e 0x2a3e1528a3f0eae 0x3eee15289d913c9 0x3ef6151810513b5))))) (q (q (q (q (w 0x390c5648be106f9 0x351a7dfc5611c8e 0x3fc7da4d4781fe 0x61c6dd8d329f6b) (w 0x16bc7df4fc19c6e 0xbc617b82f09f87 0x197c1bd834f1055 0x27645d34fc58d1e)) (q (w 0x1afc29049d98546 0x1d5c03b8a2f1cc6 0x1afe51f833f068a 0x28fe1a083671da5) (w 0x3b4a35fc2a50d7d 0x1afa51fca3f0412 0x2fc40ba46bf801e 0x2e9e0b5809b00de))) (q (q (w 0x2fc61a281f104a1 0xd0419f82a30305 0xc4c02780c09da7 0x2b3a027ca3f11e6) (w 0x4bc3a24acf81fe 0x240a7e3c141027a 0x13540718c6b1462 0x131c0714fc9899e)) (q (w 0x240a7e5c4cf09aa 0x1dda7e6c13f18d6 0x38a567c0c7159e 0xc344a34fcf8966) (w 0x3f4e23786549fa3 0xd126a3cd470eed 0xc827eac20f0546 0x34cc0c5818d0222)))) (q (q (q (w 0x3f5e2548fa51a8e 0x3b4a7ecc5470a3d 0xd2c5334fdb86d2 0xc345ea8bdf0d32) (w 0x2cc61a38b309fbb 0x24e27efc16f0edd 0x3b4c1a3837b05ee 0x22fa49cc74d109e)) (q (w 0x2c4c2844fe18146 0x4641904b138ac2 0xbd406981b3059e 0xa9c23d8fb71462) (w 0x1afc5474119820a 0x28c60858b12859f 0x13546a081711cc9 0x5d2732c5630ac2))) (q (q (w 0x13545914fb781ee 0x14bc3d487a30f5a 0x1d8c0b88ba69fc7 0x15947c8844901be) (w 0x3f8c42a886d09aa 0x39961678e6519e6 0x1a4252c4a502b5 0xd0419f82cb0d06)) (q (w 0x3d3429383690d8e 0x5b46a0816f0ac2 0x3d0a7a6c2cf1cca 0x267c19d8fe584e2) (w 0x185410680a31266 0xcec4a387f28677 0x3d343c28763061a 0xcee732816f02da))))))) (q (q (q (q (q (q (w 0x12141d084991aa1 0x42c7dd8c2f090b 0x354600788bf1fc2 0x5fc323433b8676) (w 0x10641484e6582fa 0x2bcc359864308ca 0x3d647d08dad06ae 0x2bce42f88571062)) (q (w 0x2ca04ec09d1b9d 0x4044ec404b8096 0x21742b48af29b9f 0x135426d84df10b6) (w 0x3d3667985610ac6 0x3d6670c8e8311bd 0x3d342b084d510bd 0x3d6415181ad19e6))) (q (q (w 0x3f5a7acc32305aa 0x198c1484fbd9f7a 0x2d432086470796 0x23842b4845f0962) (w 0x3c2c4318897111a 0x3dfc76085290a56 0xa462b0856514b6 0x14b42b48af30ac5)) (q (w 0x3e8442d885f10ba 0xa4426a84db09be 0x117c74d429185aa 0x212c13f872f15e7) (w 0x6b400b8833108e 0xc8c7ac82911fb6 0x34c453c833b1f7a 0x17b41c681848523)))) (q (q (q (w 0x3d667ea820f068a 0x31441bf822706f5 0x1a5c295889710a2 0x31462b08a5b0d32) (w 0xd141188d3119ed 0xcec14882a5067e 0x1a4c1858fc28523 0x33de32f8a070df2)) (q (w 0xa443e68d311b9d 0x35fc59a42918676 0x36bc25a433b912e 0x36be62780df165e) (w 0xa4407184d5001e 0x8b4282832e9f87 0x15a469385d70cd6 0x1f9444683070616))) (q (q (w 0x3d8444b8c511e16 0x15842958a5b105e 0x3f9e0858c4e9fb7 0x3f0e1488fc3001e) (w 0x1f741dc83cb143d 0x222459784b50966 0x12146184fe9965e 0x24227f5c10b090b)) (q (w 0x14ac7608fe901be 0x135402b85610aca 0x3fb60b6878c9fd3 0x365a7f4cfe901c5) (w 0x3f847f44d978616 0x1eea7e1cfc30522 0x3fa60bd817d0662 0x14047f48b63143d))))) (q (q (q (q (w 0x12d425983cb0a06 0x5b43c9450381c6 0x3fc66798fdd1fdf 0x20bc7f9c7e510a2) (w 0x3fd6295852909aa 0x3cae669816f1e55 0xd1c1358ec50d91 0x26c7948b83116e)) (q (w 0x9fc795816b011a 0x1d5c0078ff51cc6 0x140c06f852714b6 0x15842b28ec10a56) (w 0x15c00e80e309aa 0x2d8c092870a8a07 0x9fc1988f0507ee 0x209c44381fb1cc6))) (q (q (w 0x3c28187d51082 0x14a4760875700ae 0x38c26a85610a56 0x141477d4503803a) (w 0x7ec5c18331068e 0xc1c5f045058a4e 0xd1c45bc37b06fa 0x1f0c72486c70e4a)) (q (w 0x20bc08589db1862 0x296c00e881b0f76 0x14ac29485271d82 0x14a47f94ec58ac2) (w 0x3f747f64efb8a56 0x14143ec88450f56 0x3bec08589db04fe 0x14a4297852b1d8a)))) (q (q (q (w 0xa4400e8a5b0ac2 0x27542ae8cd89d8b 0x5b45e64efb9052 0x3cae7f687aa9e53) (w 0x33ca7f6ce7713aa 0x3ca67f6852d1e52 0x3ca47f685051e55 0x9fc1d68efb1cee)) (q (w 0x3f2c4ed84cb08aa 0x140c26784e30216 0x3bee148801d1f86 0x22344ed827f0a09) (w 0x3b1441388870216 0x140c77d8a5b0ac2 0x140e148801d1f86 0x3fc2282cabf0755))) (q (q (w 0x2afe2b085290a56 0x42281cd310a05 0x23545d889c30b8a 0x334c22185fb0086) (w 0x15842b2882f0a4e 0x270e412861114b6 0x1c943478be106fd 0x28242b184110e26)) (q (w 0x137c26d852d0df2 0x20bc2fd8e608e27 0x132c22a88c90e26 0x133c40f810b1f96) (w 0x208c40d87bb1386 0x7430885cb104a 0x193c4bf816a8e27 0x18440858fcb13b6)))))) (q (q (q (q (q (w 0x140c52d84d501c6 0x2afa327c2911f86 0x1ec2464c8510fca 0x3f2c22a8e7702da) (w 0x23247d08bcd0216 0xa442818713111a 0x286446a464f8c9e 0x159429384431312)) (q (w 0x2cfc1e347138ac2 0x1354071810b0996 0x193c2fd8713099e 0x193e14885030c22) (w 0x193a464c2751a9d 0xaea281c5031982 0x2cd432386410796 0x2a6461842bb88be))) (q (q (w 0x38c4e1c1050c9f 0x1594294852b0576 0x206c41182d50ac2 0x209c4148569016a) (w 0x207c08589c88577 0x15a43de82bb099e 0xaee41588271052 0x1e5450ccfdd0ee5)) (q (w 0x5ac053816f02e2 0x14bc2948daf0202 0x3dfc07185610a56 0x1b9451180ea957f) (w 0x2cd401583cb0f92 0x3dfc2218ec1165e 0x140c55f82ba9763 0x49c1fe4abf8522)))) (q (q (q (w 0xac1e587c90da6 0x221c05a8b2f166a 0x1f543978889123a 0xaec0718f7f157e) (w 0x14a476085650a06 0xaee14885610a56 0x140c15d89c31fad 0x132c7b18fca8577)) (q (w 0x13541fec0e30216 0xaee14882bb099e 0x2afe1538a990cb5 0x2232660c7570f7a) (w 0x5dc7ee4d4f9fea 0x37c0808df71b2a 0x1e543cf8a189b5f 0x5ac053816f02e2))) (q (q (w 0x14ac29785291b5e 0x1d5c55f872f0ac2 0xa4428182bb1982 0x2afe55f8fd69433) (w 0xaec3ab85031432 0xaec14885031f92 0x135452d833a8577 0x382c1188db48677)) (q (w 0x5b46794a199b26 0x20bc3f28ff09983 0x21442b085290a56 0x2d2a730ca5b111a) (w 0x3bee32f8ec5869e 0x15d450c833b07f9 0x15d450c8e61099e 0x353a1fec2bb0522))))) (q (q (q (q (w 0x1c4c26a856114b6 0x382c6b04d4f89aa 0x61c0c1818d030a 0xa446a780e29cc3) (w 0x4146184d4f8576 0x3c3c7308d4f08f6 0x140c14882bb07fa 0x1cc477d88e08577)) (q (w 0x2c7c20443fd8f7a 0x140e30a85fb0bca 0x140c204c4210811 0xc344e845038bca) (w 0xaee69882ba9a9f 0x1b3208cc1191fad 0xac615882cb058e 0xd1c7828725116d))) (q (q (w 0x17bc4d086c90912 0x105c0fd85690ba6 0x15842b2886b0a4e 0x20d467b88710e26) (w 0x21a443387cb10ca 0x22de26a886d1042 0x1a4c35a822b14cd 0x197c1a78a710df2)) (q (w 0x15942b084170a66 0x113439282c09cc3 0x299c3b186990b26 0x174c0f881f7013a) (w 0x191c32185ef08b2 0x219441a827f0562 0x15a441084d50f96 0x37c7c8409d90da)))) (q (q (q (w 0xb0674e82ea8563 0xad4187809d0562 0x288c7a1886b0f0a 0x39844388cbf0e26) (w 0x159429384170886 0x21a43e588350ac2 0x232426a886d1042 0x22dc00e87cd0c2a)) (q (w 0x6cc12e409d81c6 0xb0274ec61504ea 0x3a7400a8299061e 0x86c435878501e2) (w 0x21c465f87131446 0x20d42b28e610886 0x208443488670f96 0x185407184d510da))) (q (q (w 0x22dc00e809d001e 0xb0614882bb01c6 0x1be43fb84df0dcd 0x3bee1a78cf714e2) (w 0x3c1a4e1c9c31fcd 0x136c26f85370616 0x1fdc1bd86b50456 0xd3c5388e610df2)) (q (w 0x3c3e3e588350cbe 0x3a52794c0ff0909 0x18547948785199a 0x257c7ee87849e53) (w 0x158417b830f1466 0x272414c84cf05de 0x21ac74e85691e86 0x21c465f8a790436))))))))) (q (q (q (q (q (q (q (q (w 0x21a43e588351e1e 0x3ca4082800f1042 0xaec43682c11386 0x1c5c73942c18522) (w 0x1be41348be11f7e 0x15942b08a710a66 0xddc7d4495f89aa 0x17bc79386931a4e)) (q (w 0xd1c36386c90cba 0xa4a4e1c1fb09aa 0xcbc183830b04ce 0x270c1bd837d1706) (w 0x21c4389886b03f6 0x20d42b0852712be 0x18dc41087cb10ca 0xf2c2ca429389aa))) (q (q (w 0x1f2c41a8a671e0e 0x38c1498fa29393 0x2722149c86905aa 0x99c13487fb048e) (w 0x29c437c853306f6 0x159420b8865069e 0xddc12749c98ac2 0xbcc13f819d1706)) (q (w 0x3fc17b81fb1b6e 0x2c2c18687851467 0x2724438871310d6 0x18dc16a85610a4e) (w 0x390c35b49c990d2 0x1be41bd8be10d1e 0x39ce26f834f14e2 0x251c629816f0ec5)))) (q (q (q (w 0x21ac5c18a33068e 0x276c53c827f0f86 0x3f2c739887108de 0x744e48ccd0216) (w 0x20843e58865106a 0x3f8408c49c98526 0xaec16082931392 0x8c46c941198522)) (q (w 0x3c63642919c16 0x26c46438ed300ee 0xb065de8ed28577 0x3d64519c40518d9) (w 0x259c1794bbd9faa 0x217c67b886292cf 0x12cc6ca885b0f8e 0x21243ee8e589da7))) (q (q (w 0x3efa787c65f1cb3 0x19141e988490fba 0x3b042b28f0f0d26 0xc1c1be826904ce) (w 0x35fc2584f2986f6 0x9fc79488631e57 0x1dc1a08345068e 0x1cc467b88e09eff)) (q (w 0x3dfc39781770e12 0x14847608455157a 0x742b085270a3e 0x3e8e571825e9eff) (w 0x3c636807100ee 0x16b43174fa98c2a 0x26da317c6930d6a 0x223c39885d50546))))) (q (q (q (q (w 0x994317865f0d5a 0x15842b2837d0886 0xd1c30a852107e2 0x292408c89b10582) (w 0x15a42938c5e8d27 0x225c44985610546 0x3ea434988e1111a 0x26c47bf82c1068e)) (q (w 0x3c51946938232 0x1c2467b8730936f 0x28ce396872f02ee 0x7240f18a4f0c59) (w 0x148406585e305d6 0x1adc17b85270a3e 0xd14308865f06f6 0x3c3c31745e38546))) (q (q (w 0x110c132826704d2 0x178c43d856506fa 0x178e00e86111466 0x149c28f84551e55) (w 0x26dc2f188630ac2 0x18445de82bb068e 0x178e08c85750d26 0x223444b8e9b1125)) (q (w 0xd141a3827f1e52 0x148422a80770682 0x742b085270a3e 0x18be2f181191f7a) (w 0x3f5c10680711f45 0x149c28f852108f2 0x185416083470ac2 0x178c08c89b10c5e)))) (q (q (q (w 0x1b9c1be45e394f2 0x36b437c83470d6e 0xaec3e3883110ae 0x18be26f84d51f42) (w 0x1a4e1a0806f117d 0x26de08c85e30c5e 0xd1413f86451cb1 0x147c290845500ee)) (q (w 0x1adc35a85270afe 0x224c7da8bcc949f 0x1a3c527888d112e 0xdf41bd826704d2) (w 0x18bc7de89b7068e 0x178c2678119003a 0x149c5758640936f 0x36b442e87f70ad2))) (q (q (w 0x293e7d0885b10be 0x293c4808fe11fad 0x26c44db82c1068e 0x178c26a84cf0232) (w 0x745b8862e8583 0x4642f182c10c22 0x83c2028dda8bc7 0xb0430885e31eb2)) (q (w 0x1e0a160c1190aea 0x5ac06f80f70966 0x6140d645e380e2 0x178e22a85e28c5f) (w 0x12e3b6804b0f1d 0x19140bf83891f09 0xeac1e4804b0c8e 0x99c13585e308da)))))) (q (q (q (q (q (w 0xd1c13f837d04ca 0x1dc0358341068a 0xc343178a3f00e2 0x115455e83070616) (w 0x2c7c4758b0b1d82 0x105c221851f0a42 0x26c42b085650a4e 0x1c4c08c82c1003a)) (q (w 0xd4442e430b8582 0x2d7c2b185690886 0x2f6436e87210e3e 0x9a41bd868f060e) (w 0xd1c1be826504ce 0x20c442f87a310ae 0xaec57b885b0f8e 0x137c26d84d509fe))) (q (q (w 0x9fc6db878c8793 0x1a3c32086450ad2 0x1a4c1a3837b05ee 0xc4c02680c08bc7) (w 0x385c7af8a3f11e6 0x1362a3852710fa 0x178c43a804f113d 0x149c2a38563009a)) (q (w 0x149429084550936 0x29e427184cf1362 0x268430f804a809b 0x11542368a3f0c8a) (w 0x12e368851f11d6 0x158c6a484430c69 0x12c29385110d82 0xdec132826b0d1e)))) (q (q (q (w 0xd141a3827f06fa 0x1c403b806b0682 0x741e48fbd009a 0x26c418584cf09c6) (w 0x12e69882c10232 0x3b0476980df189d 0x1c445f8455003a 0x33da026c04b001e)) (q (w 0x224a027c6d502fa 0x13c060cf61134e 0x29c437c86e6809f 0xb063ea8827111a) (w 0x20ac44b87dd12bd 0xe0c1e582c1009e 0x15942b080e30962 0x28cc470404f9d82))) (q (q (w 0x13402784790617 0x147c290845507e2 0x7427f85610a4e 0xb02026c1190096) (w 0xe0c1e5804f8766 0x3b0428f84550962 0x38c2b085650a4e 0x101418543c9803a)) (q (w 0x292428f852108f2 0x12c00e804d0792 0x1bf4414404d8232 0x1adc1a788271056) (w 0x1a2c400430b9f8a 0x15a407f86410996 0x223444b88930f26 0x148422a85270616))))) (q (q (q (q (w 0x20a21e4c4cf0a4a 0xe242bd85691df6 0x144636a864102fa 0x21ec42487dd1ce5) (w 0x15ec16045e39056 0x178c32085110712 0xb0626f8fc50616 0x30644680c1112d)) (q (w 0x3fc3fb834f1e89 0x115428f8fcb0a4e 0xfc406085e30582 0x135407184e30792) (w 0x3fc20287768183 0x24042718fcb0a4a 0xb0626784d501c6 0x359a185cfc50d65))) (q (q (w 0x158c185879302e6 0x14842f785270aaa 0x2dbc30884e30bca 0x1c2477d87308617) (w 0x1ef4470872d02ee 0x101418543c98e5e 0x304160846d0792 0x133c26a80e31202)) (q (w 0x12c00e8575009a 0x34453b404d8232 0x136698804c8183 0x1e2c3c789850f19) (w 0x37c07f8fce8583 0xf2654c8c4e8617 0xf22288c2cb1805 0x115418682c10616)))) (q (q (q (w 0x1584293851f1616 0x1342ba8a190232 0x24047f3404d8096 0x13426a80e3099e) (w 0x12e69881190096 0x1361ee83e10239 0x38a160ca8f1f81 0x12c41e58383009e)) (q (w 0x13542b085651d82 0x34b2027c01d01c6 0x37c4848187030a 0xb0407189b10966) (w 0xb0407184d5009e 0x147c22a847d08ee 0x38e2027c1190096 0xb0419f847d0f8a))) (q (q (w 0x42c263430b854a 0x133c26a80e308ee 0x12c18583c98ac2 0x13e02785270232) (w 0x29e40d68df30d7d 0x5aa2f1c2a513d2 0x12cc06f852100e2 0x11542f1847701c6)) (q (w 0xbc4585461f8a3e 0x37c30f8181030a 0x11dc07184d50966 0x26c428f845508fa) (w 0x464025804f0bc6 0xbc429383c885e3 0x464025804f0bc6 0xc2c728404b9a62))))))) (q (q (q (q (q (q (w 0x296c470404f8582 0x217a08cc13d0f9a 0x135409988551e9a 0x12c16a8fbd0232) (w 0x46602581410646 0x13547e5810b01c5 0x21b467b88708583 0x3f6c760883510d2)) (q (w 0x38c0678fea85e3 0x3fa417884d50582 0x12c08f8119003a 0xb060a0804a8233) (w 0x4f43e68d7111bd 0x4f47eb42f1823e 0xb0602582c105e2 0x274178ca5b1f39))) (q (q (w 0x98c0ce800f0582 0x1cc08c861500da 0x1b60078feb0096 0x46626a8feb01c5) (w 0x1b6160800f00da 0xbc2185c3fd0f99 0x314417b82eb033a 0x1b418580c7019a)) (q (w 0x2082178c04b0582 0x21a443688711cc2 0x37721e4c8350f96 0xf2462882f105ee) (w 0xb04025830b019a 0x33c7e542f180da 0x138c0718d47159e 0xb0403682f109aa)))) (q (q (q (w 0x295c3a2406d8096 0xbc609f813111c2 0x1c2439781771cc1 0xf263de873111c2) (w 0x3f32178c14305e1 0x135407183fd8286 0x1b40a282f108fb 0x14ec741406d8096)) (q (w 0x1d147eb88e111be 0x25f4160813b028e 0x1b430885750096 0x38c19d809c8583) (w 0x3c7f582c1001e 0x15840958cf285e3 0x12c16082f10616 0x3f2c0678fd68617))) (q (q (w 0x135427180e3159e 0xb0402582f10616 0x25f409f83c885e3 0x60c05d430b8aea) (w 0x2b3c7d289011f96 0x133c26a84e301c6 0xb04178897d0616 0x15d4025806d0c22)) (q (w 0x5047eb8f8280db 0x2ee025813d0096 0x2ea160cfd711bd 0x27205dc04b028a) (w 0x15847f580bb1fc6 0x1cbc59182c0813b 0x27409687cd0e62 0x27605d81190096))))) (q (q (q (q (w 0x33430a89d713ed 0x2ec43d64119818e 0x38c45b852f0a52 0x395c5e242c1882e) (w 0x32fc10d8bf705e3 0x15842b282c1003a 0x31c618421b81c6 0x4ac08c821b019e)) (q (w 0x2d4007806d05aa 0x27406380cf1f96 0x276a04ec0bb0096 0x25f428141198c2a) (w 0x27430885fb1432 0x2ec03685750096 0xbdc69f82ea813b 0xcb41bd88e904fe))) (q (q (w 0x14e41a685271b5e 0x1cbc3a285610a6a 0x47c0a181310f7a 0x7ec4e1832e8437) (w 0xb063a787bd0e5e 0x2ec04e821b0095 0x149c58f8a0e8437 0x12c10d80cf0ac2)) (q (w 0xff210dc06d013a 0x86c025830b8952 0x2ec025847d013a 0x4d41b7421b813a) (w 0x14540c180430d92 0x25f42f28c21071a 0x18442fd8e0b1432 0x1b405d809d0436)))) (q (q (q (w 0x3f5a036c04b0aea 0x2b0406784810282 0x1b402582a51406 0x4b4679409d8eae) (w 0x3eac3d540bb91c2 0x4d613f812d19a6 0x1d5c05d82c11cc6 0x14bc293811f14b6)) (q (w 0x135400e82930ac2 0x229c79340bb81c6 0x31c06786570cba 0x38c3ab80bb019a) (w 0x274036804b1a62 0x2afc09a89da8177 0x743ab811f0216 0x47c0858b130a5e))) (q (q (w 0x1b44e480bb0096 0x361a04ecd31013a 0x51402540bb819a 0x1c244af40c7813a) (w 0x3fa447087bd0e5a 0x4d627f811f0286 0x4643e18cbb1b45 0x147422a84b301be)) (q (w 0x149c16080750272 0x347c26a811f0ac2 0x12c31b809d026a 0x38c368875700da) (w 0x2ec18580c7003a 0x12c0368757013a 0x297a025ca791a62 0x15a4605406d893e)))))) (q (q (q (q (q (w 0x27624c83aa80eb 0x1d347788d511b35 0xb3a063c04b0ffe 0x3de412841199aa2) (w 0x31c08c8a7912e2 0x1ffc3a6876f04d6 0x350451e40c78096 0x5c445f87af0233)) (q (w 0x21bc063809b02de 0x31e698804b0e9a 0x94444c8a1912e1 0x20b43ff826b17f2) (w 0x48c5188ef2826b 0x1dbc0b787af0a5e 0x15d44ec882d026a 0x4040b5808d10de))) (q (q (w 0x2b7209cc04b018e 0x4e410dc2a713ae 0x31e69880c70202 0x218209cc6930575) (w 0x22fc6a080df14a2 0x1dbc04d817102d6 0x4e41a3837d04d6 0x4d2149c7ff0e9a)) (q (w 0xb063ff876f1ef2 0x2f641dc84630da5 0x31245ef84b50966 0x1e446a080df10c2) (w 0x5c40b588bf0f5e 0x20b4160809b02de 0x1f842ba88950526 0x15c063887f109a)))) (q (q (q (w 0x12c44587ff0e9a 0x13e2f1804e8527 0x1ebc7ec84771de1 0x31c5388c491132) (w 0xb06025876f04d6 0x20b2167c10b1c45 0x2dd2160c04b0582 0x26c0b8816b1a82)) (q (w 0x13c16788610582 0x222c44087ff0526 0x34c4025874d018e 0x3c1438f8560809f) (w 0x21fc42688611a82 0xa4c23c8c2e8527 0x2f7c13382690dba 0x5c43d787911892))) (q (q (w 0x20b409a876f02de 0x21fc3f085751b9e 0x4040b5808d018e 0x86c02587ff009e) (w 0x24e209ac04f0202 0x2404071421b801e 0x86c2b284cf0bba 0x1124445808d018e)) (q (w 0x4040b580a10ede 0x13e025804f026a 0x132a063cbb91b45 0x8341a24135807e) (w 0xa4e33a8fd28437 0x196a160c0db02b5 0x6b2167c2a708f6 0x524636433b8546))))) (q (q (q (q (w 0x100c28e43b9801e 0xe3c1c584c28793 0xe9421189b287fb 0x11e403889028807) (w 0xc2c618816b0a42 0x3dc19044238216 0x6040c28d3305ea 0xf1a23ec18d0316)) (q (w 0x11e44cc450387be 0xf261e48a0e8bc7 0x33d4152814111f9 0x19e03380868c3f) (w 0x2302043c1a71181 0x40c54a46938506 0x1b560fd8eba8d7f 0x2562373c35d0fed))) (q (q (w 0xff41de46fd8356 0x274c32943bd9136 0x24da384c6a513fa 0x1c4e0cc8193063a) (w 0x35623e1c5b71719 0x38342db8e2103ba 0x189e31386cc9003 0xe441c780171859)) (q (w 0x31606280da8d9b 0x3a92440c5fb15c9 0x21c2453c7711ec2 0x21c245bc893179e) (w 0xd426548e99f1e 0x132c1e380358072 0x2b5a1e3c10b117e 0xe842a648fd9c06)))) (q (q (q (w 0x27543b54901873e 0x1d8a481ca7104d6 0x1154481886b0daa 0x5bc595861314be) (w 0x7448085510a4e 0x29a36ac55b1a62 0x19cc5484035806a 0x1b5655186d4814f)) (q (w 0xc8c3b8826b114d 0x2cb479c8a5e914f 0x21c448085271126 0x156c53c86d50ab6) (w 0x359c6c887708dab 0x24e60d382549207 0x19a24acc1e10da1 0x124c222844717ae))) (q (q (w 0x19a65a58a5b0ac6 0x257e13d82791e85 0x2aaa4c2c42513bd 0x26124ccc4250856) (w 0x354a394c4210e52 0x29924d0c0090192 0x48c47e49b78b86 0x5541e348fd86a6)) (q (w 0x166432841558ab6 0x1b52261c4c30d42 0x1fea36ac52715e2 0x24c00c49c385fa) (w 0x27545d187aa9393 0x131c0858c2c93a7 0x3b9c26549d78d7e 0x52e1e3810b0296)))))))) (q (q (q (q (q (q (q (w 0x1e94405834d08cd 0xe7c0a589d310de 0x2dac4eb854f08aa 0x1afc2938ac30eae) (w 0x29143c643c78646 0x15824e9c9d51122 0x149c4e949d9999a 0x11540b6852713b2)) (q (w 0x2b0c3ab89d713a7 0xf1e19186d5078e 0x131c61680c90cb5 0xf1e2ad83c693af) (w 0x27662fd861107c9 0x15c42158b6b0a9d 0x184428247198e32 0x126c2a783a7084a))) (q (q (w 0xe7c3fc49df94be 0xf1c38c89df0ff3 0xaac32949df8daa 0x2cec0cc85830b12) (w 0x3b544c9415582aa 0x17ec308892f13b2 0x1afc54581550a96 0x1b544ef83c70646)) (q (w 0xf1e0868b6482ab 0x132a0aac55b02a9 0x167608586d10b3a 0x314c26582cd1905) (w 0x234448782930b32 0x27f435086f50b3a 0x194a2ccc6bf0cde 0x16643ab814b11a2)))) (q (q (q (w 0x1fe437a866f0d7e 0x52e36a81550646 0x3524329847b0fb5 0x2cec2de8c610eae) (w 0x38c437a83230296 0x1b540aa866f0d42 0x1b442ec8e8c8297 0x1666085846b063a)) (q (w 0xb34308894106dd 0xc8c3fc8c53139a 0x126c37a8e310cde 0x318459985988b3b) (w 0x16742a58b3b07be 0x1bd40a58a8b1a92 0x19bc35089fd1c62 0x52e2ad86d502aa))) (q (q (w 0x5563fc87191331 0x21e20a5c7d10295 0x5521efc9311e72 0x15322ccc93f0a96) (w 0x1b322cec39b073a 0x12a4191814b19e2 0x28bc15285f48297 0x279409a8fba8bb3)) (q (w 0x1da40d3875a826b 0x1afe2ad8d308beb 0xcfc14f82030fc5 0x133c59c46d58682) (w 0x20a47ba856113aa 0x70c08689e48fb7 0x15444e98a9a821b 0x2346596875713f2))))) (q (q (q (q (w 0x19a426e822d1601 0x224c43b878d142e 0x158c6b589d507a2 0x19a634486370ac2) (w 0x24be22a8af114bd 0x103c48085270cd2 0x2cb43ab89f90a9a 0x156c468855102da)) (q (w 0x1e6660487988cd3 0xa542d8822d0dfd 0xad434a86b30d6e 0x2e43298d610cba) (w 0x69c46082e104fe 0x1fcc2ec880b05fe 0x18dc293886f0d7e 0x21c43e5886513f2))) (q (q (w 0x3f92116c8691042 0x185431589850b86 0x2cf214ac42b084a 0x158427084dd17ae) (w 0x219441a8785156e 0x18d22d8c16d0f96 0xd9434e833d045e 0x1e644db8f430976)) (q (w 0x202c1528a03145e 0x10ac14a87f30b62 0x304c2a6840f084a 0x19a44388821045a) (w 0x149c596875713f2 0xd0a116c5510296 0x186c695429583e2 0x37bc0dd82ec8a9b)))) (q (q (q (w 0x8340c145b1854a 0x9941a38c988bb3 0x1084486466986f6 0x29e411644218856) (w 0x1a7617f89e2845b 0x38e2036c49b00d9 0x38aa37fc49b0946 0x156c116479984ca)) (q (w 0x1ca63088728845b 0x2a7a3edc5270fb5 0x2a42468c8290eae 0x19bc468866f0fa2) (w 0x208411685270fb6 0x20940aa47db8296 0x3472468c14b045a 0x127c4d082ab058e))) (q (q (w 0x153c24d84a30526 0x8b43fc871911a2 0x2ccc7ba42938fb6 0x149c2fd8611167e) (w 0x52c4128b3b0a96 0xa4e3ed8293045a 0xbdc2fd8aaf19f5 0x1a82155c7d10dea)) (q (w 0xa4a468cb890b82 0xa4e11687db0556 0x302a155c3df10cd 0x24bc4ea43df83e2) (w 0x26c573874e9203 0x2804568815d013e 0x34243b581ed031e 0x2604132826b0c6a)))))) (q (q (q (q (q (w 0x224400e842b084a 0x18ba0aec5271202 0x2b4404f809b15ce 0x7b40c78a0112c2) (w 0x9ac31a8d090ec6 0x574437898104ca 0x185400e86cf0526 0x10ac15587f90a0a)) (q (w 0x1d5c5b5854f084a 0x5765968527045a 0x57440589011025 0xaac3fc85050d9e) (w 0x2dac2a784250a4e 0x5761168b2d0eae 0x5520f6c7190459 0x8b4036854f074e))) (q (q (w 0x5763fc815d03da 0x572155c66906fd 0x5bc7a3415d8ab6 0x5760ae852702da) (w 0x1f8c0c5809f02e9 0x30241b3816b174e 0x194462a870918a6 0x33e4036890f1826)) (q (w 0x1c4c3fc866f0c26 0x8b40ae82930da2 0xa4c3378d311b82 0x314a0c5c22d02ba) (w 0x1d5c036890f1e32 0x8b40ae866f0526 0x37147ae45058ff2 0x126c62983670cd3)))) (q (q (q (w 0x27f418c85050986 0x62c2778e310dea 0x8b40ae866f0526 0x1f444fe418b8ab6) (w 0x314c1b183671b8a 0xa4c0f687f900da 0x8b4337818b08d6 0x23420c5c55b02ba)) (q (w 0x152c337836911ee 0x62c1b488f71676 0x576116829302ba 0x156c2938ac31201) (w 0x52c41488210ff2 0xf1c561804a8317 0x7b42768e1483db 0x62c59d855b105a))) (q (q (w 0x8b40a58527104a 0x33144e5418b82ba 0x1cc7eb82191ba6 0x28bc3e28bc3145a) (w 0x1b446988cf9059e 0x2f0c0398a2c83db 0x5740f6818a80e7 0x5542a7418b8ab6)) (q (w 0x8b43fc871900da 0x5560a588250316 0x2a2c0258599078d 0x57411681551676) (w 0x52c41688250316 0x30ec17741558ab6 0x1084152810b026a 0x1bfc3fc87190a9e))))) (q (q (q (q (w 0x5740aa818b045a 0xda40978bc2826b 0x8b40ae8155026a 0x29e43ed41358ab6) (w 0x16c46e241558ab6 0x61c039836306ce 0x38e423d8c7d021a 0x3024177410d8cde)) (q (w 0x3ba46f786f50317 0xa9471c810d0eae 0x4d40aa866f18fa 0x1322086c22d02ba) (w 0x262c16f869701be 0x5c50187b90716 0x196c13f800d0026 0xe441c786510cba))) (q (q (w 0x1674328866f109e 0x4341c8838f103a 0x18246f3410d8296 0x4d658e8d990b6e) (w 0x5a471d87510689 0x9740de81b304be 0x97c00e414b8d9e 0x3e320aac08d0126)) (q (w 0x62c32b415d8722 0x1f7c3398f248317 0x8b601b81ca83db 0x97a149c08d0bb9) (w 0x2172167cc9f07da 0x21521e3c3f71c66 0x90a1f6c8690bba 0xb4424e44218406)))) (q (q (q (w 0x1c52235ca911d8e 0xc72261c4dd09c2 0x351435244c985a2 0xa646ee44ed8622) (w 0x141608284708533 0x1922276c4ed172d 0x152e35386a50b82 0x158a2ccc21f1919)) (q (w 0x2ff22cec4450a56 0x4ec6e845b18c2a 0xc446a28d988c93 0x1bfe0e8824e8caf) (w 0x306a384c6131439 0x19e454847138c12 0x1d4629d8d628e33 0x1f6e458823b0e11))) (q (q (w 0x2f42327c0090c9d 0x1bfc0d848d18a5a 0x1bfe26a855e8363 0x2f4a480c0a30b61) (w 0x109c2f5490d8282 0x1864107899e925f 0x250613387fa9263 0x1d2c38a83d316d1)) (q (w 0x99c13483070dba 0x15841be8b0b082e 0x212443d86ab0aca 0xd1c24484cf0fba) (w 0x2586250849f0d8e 0x165428082470ba9 0xf2c1e984b103a6 0x2f645f087210e4a))))))) (q (q (w 0xdec38483051112 0xdf4221841704ca 0x217c3c785650ac2 0x258444a8b8909e2) (w 0x1b0c36385ef068e 0x212c43e8989111e 0x133c3ee884910f6 0x127c2508489074a)) (w 0x12c3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1425454),(15,136127736052550021139351646821938815442958),(16,9740097065692600344590),(24,109962371203209),(26,67103352950421348783612042),(29,1103488573884522677),(33,139103993299125),(36,13318999609771288756258),(37,9150621010532305518713),(38,7416487435122425118868),(39,9150621010532305682566),(42,128103306305670),(45,136123914136696357036982884273683326713862),(49,247610677466957843638193053736),(51,774704908217745549),(54,69521425977623634031214786),(57,1094478076094898315),(58,517972787932651562),(64,9334975841487306236045),(65,136904700559420),(67,544992183452057647),(68,117660227911766),(78,8412692694742863511746),(83,1121529913381945525),(84,14295900304),(93,133605830647955),(96,116010826260627),(97,76473561128674390548431036),(98,954879131560116373),(99,9335151500564874297500),(107,527418073891008798754985894024),(113,14362820694),(125,824256600088977543),(126,5050884557559301908366382370054192),(134,133605495619799),(140,1117010365533347869),(153,7896048723000072126550),(154,75264561535575022621819053),(155,102815948316811),(156,4908892835656772393383698097070214),(165,552179897323437453387022852266),(167,1139512972722692265),(168,103916131229862),(170,1071953479746068495),(174,16376553667),(187,80273610948643),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,604188189753717388217981264050),(198,873797843311214726),(205,107214464712872),(207,265738769448411174),(208,486447589735489583),(214,76473192009122789901680778),(215,10847144907794660253702),(216,16949685328359529442341665865445228578),(218,8781442908838773768327),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981128999046),(230,626468995025182371654363488401),(233,102158438020457321854566470),(234,108807751447820059793752134),(240,14966702233),(245,1040455773703315625),(246,5050921699085469258634026959601832),(249,950361788171845811),(256,2515266397298923014271456770277404),(266,837765199746654346),(267,1053944579064430763),(268,1053937981860438154),(269,842270998598467723),(270,1053944579064422538),(273,108807751447820059793875016),(274,110016824859400576166346795),(276,6107562013),(278,1035927981128999055),(288,1139547611231649980),(293,130845172359183),(301,55012618834602977764950150),(313,8781474434036165386382),(320,8929061902373466005673),(328,9335110971466964222126),(329,78621994311760),(330,846779546229489707),(332,968375087236817043),(341,8781523980229539086392),(342,1117010367546572860),(343,1089971177462849682),(344,8486484141646006648919),(345,1139544311153205436),(349,4908892835657731628581331590660230),(351,1115162498626862568999740453831568170053509146),(352,4462655056206179551408873255616652),(359,71939683485736766212006058),(376,9150566931050275725393),(384,626472924550667999259517182118),(389,8191340775255217234054),(413,626468388938756412872705859722),(424,139103993200816),(428,1892571),(440,138551150198940),(441,76473561164692741804105885),(459,14794739153262386675778),(476,73148203427459771806474379),(477,12027736550504988753992),(478,4929197530902468817515855537144012),(481,126458200129735),(482,117661167575174),(483,70730646913550066519728142),(484,8634076146574324023435),(491,129757875929289),(492,6241755206),(495,94015425626203),(498,130857723044016),(499,8781442904988805308550),(502,8486484176278945136654),(503,963849490866233359),(508,247615514129579596624601300998),(509,623997044213797790079557959852),(510,122060287959235),(511,12175328519691929477130),(513,73148756843296081651089613),(515,128657491853515),(516,121510666264714),(517,128656552321162),(518,128657491845258),(525,8781645593914367295664),(528,71333560175304735186067596),(529,69521425973122233561178246),(535,119311374590104),(549,1071986469256896679),(553,121510062260368),(555,1089998668676251814),(563,8120664119),(564,282280555275775397087943393298),(565,9298280542513240146131),(568,8191327264458348347539),(574,9150458859502760444038),(575,1089990970954121427),(576,981902380739747986),(577,1089988771796639890),(578,599232500440088165882096926854),(579,1089990970954113170),(583,112434676557185976996626482),(586,120960977617050),(590,1135041812513841332),(594,74054823978158554413744268),(604,9187577560622870315190),(605,73450729886136926427529384),(607,563013181447299101),(609,15052993573043099418649),(612,1103483625746530456),(626,2434136767347830231678982132613144),(628,8412692696941886718105),(630,75264561468022127991382182),(634,136354006221005),(636,136354006220952),(637,2515318406800537372743199611224130),(641,128108541304966),(642,8191327264458348617875),(648,139102986346675),(670,136904768421980),(671,76473524226180694417252539),(672,8412710713539151020189),(677,75264044959201809361551544),(678,1121523315976298665),(680,138553297944732),(681,8966117539351138853014),(693,194620672491619),(694,194621209362531),(695,194621209395299),(697,71939757254709658328088714),(698,16242229475),(699,16242262243),(710,76473524199153047258488986),(716,1089970077145382957),(718,745549),(723,1116992773615460380),(724,73451025250240728497700998),(728,96218878656654),(729,1621353597059530792),(730,1621361843598065704),(739,626472924476808980763803721880),(740,1117020816129196200),(742,139104597016749),(748,7158178969948368552070),(749,1071985919098724522),(750,56630687957006),(753,8191345281056015605907),(757,1090000867967975594),(762,8486322008206566809616),(763,986391685037965469),(764,1639378441399271468),(770,8781708637711677890730),(775,1135037413930541228),(782,1135011022027235484),(783,8966085996559346000006),(787,76473745668173272511553724),(791,5132029044302060292531397067882630),(799,4243233067748024541226),(804,68916852234211894783967389),(805,1135026962529230864),(807,69521425950584441463292051),(811,1121523313090666662),(812,1135026965079326774),(820,76473745663674068514472104),(821,37480722140563735033741346),(822,13724936103172250435636),(832,9150688575525389566132),(833,1117027414004367540),(834,9298262511619103187123),(835,1135043461982617780),(838,1515697),(841,544998780521848870),(846,8965662612559271223334),(863,1761455),(869,76473708738656327737770163),(870,133603750527158),(873,14351864145614343323654),(874,73450656103665879947215002),(875,2312442300355490579888528234397714),(876,14942159955973048975366),(877,14315123789751604543522),(878,15089887040847405711394),(879,8929264565456276480169),(880,3350793),(881,3186959),(882,3186967),(883,563016481593065501),(884,3350807),(885,3318043),(886,14499591230488700059682),(887,14794739135668052885538),(888,14499591248083033849922),(889,3187043),(890,1139547611231617208),(891,3186983),(892,8389599285),(893,1121524411998199942),(894,140212951860149181358312424294993061101578),(895,66526628208720),(896,963869287847886934),(897,14352080331592878678034),(898,1099011914909573335),(899,3350845),(900,136904701509808),(901,2028448957264014187361744988487686),(902,3187015),(903,14647165200672710262850),(904,3318091),(905,1139541561568633005),(906,15052993570294320398402),(907,3318099),(908,1139547610426310869),(909,2150183033198864495656684560629826),(910,76473745663674071132037320),(911,15052993575241854238749),(912,3187027),(914,14942313105852063088706),(915,15906463915),(916,129207449002157),(917,2515266406971510306941989988876316),(918,80273610948709),(919,1035908187906162790),(920,1089951383434608754),(930,702641815480746012),(934,1116972981198831736),(935,1053922586415644778),(936,8389558301),(939,15705358563),(940,7545932871587363591546438876299346),(947,9335079425928473149594),(955,684627416971264024),(956,1058468521938624657),(971,8375664084311025746090),(972,97318255058982),(985,47834259185689),(986,616566079210716153310124294297),(988,819735405792378934),(990,837749804301860922),(993,75264413961645525172928706),(994,136355885326525),(996,14315123807345938333762),(998,981864992377716826),(1000,1810649),(1001,481941791085092944),(1003,626472924218563573681246240962),(1005,136904701509805),(1007,9003105606939157643476),(1009,1026919683100868776),(1011,1135006073687965820),(1012,1121523865061097589),(1013,1121529912375042229),(1015,68916963058801972490772634),(1018,1139547060938940630),(1019,563016481593065532),(1020,121510666248348),(1021,2312442300960211771139970346336296),(1024,623997044213806817622596436142),(1039,1117010367815032890),(1055,58829979664410),(1088,9335124487216131948748),(1090,1135043461781430389),(1101,1094495120471548102),(1102,1026942225639678146),(1103,1117019161626460249),(1104,1117012018828288152),(1105,8966176093294126874824),(1106,8781690611216795689130),(1107,9298212934635577892911),(1108,1026940026280878283),(1109,1058448728514674830),(1110,463901001410535466),(1111,828762948495417479),(1112,136905037242576),(1113,130857723322563),(1114,73146911988722182323912850),(1115,9298212975317508390938),(1116,8120885328),(1117,117658012532764),(1118,8965991420966902775942),(1119,118209782169742),(1120,66524144877606),(1121,68723436617776),(1122,9298276039463032791218),(1123,999917328803635350),(1124,1071957328373555339),(1125,127555094290541),(1126,8781713157801831948427),(1127,136354274656408),(1128,8389353489),(1129,139104596893867),(1130,139103993397456),(1131,1121523864993988761),(1132,1139547611231568050),(1133,1139541563380875466),(1134,1139513522008596634),(1135,963850593868234838),(1136,1134987379708313724),(1137,2028448957264014187371642338213922),(1138,64080595611984007657504902),(1139,1026942225639629000),(1140,9298140883638609731611),(1141,16980418780),(1142,1117010361103884343),(1143,1117010367546572857),(1144,1040432131183337622),(1145,9335079443522806939842),(1146,1117010367546597430),(1147,16980418748),(1148,133606032556210),(1149,16309330098),(1150,8965680620359905665053),(1151,999919526350078094),(1152,96218878656651),(1153,1134986279256670255),(1154,102814740168794),(1155,8781708627814328426662),(1156,999895334879674507),(1157,122060220686486),(1158,129205167079563),(1159,1139547611231699122),(1160,2434144198313054525625848377425954),(1161,1135044010932404326),(1162,1139547611231748312),(1163,1121524414682021974),(1164,1040432130981970062),(1165,8486484121853924925523),(1166,8929260079443331440723),(1167,138548934582331),(1168,8389001245),(1169,1035930179346415677),(1170,1089973374874959933),(1171,14563647579),(1172,1135035759427665981),(1173,130857387450534),(1174,8929066404872709161106),(1175,8929282592500579123370),(1176,1058448728514699406),(1177,1071959527463968907),(1178,9150657047029060337832),(1179,16711983288),(1180,463901001343385614),(1181,842274297670213779),(1182,130856447975600),(1183,9335110972568355045570),(1184,18943527329466054829178639826301567016),(1185,481918149437284378),(1186,623996741834705879037878665263),(1187,3758481425),(1188,1135043460169924701),(1189,136351858475181),(1190,833263249520951440),(1191,8486484158686758821927),(1192,753741),(1193,1135037413930401964),(1194,102816753819802),(1195,3959881757),(1196,15973335193),(1197,2170465435547780508135207559380998),(1198,9187528005080359206998),(1199,981883686692724826),(1200,9335142491718163513391),(1201,8781713157803979694253),(1202,481917598876090382),(1203,6789226060327208894534),(1204,1117021357562339383),(1205,71939720181062681064751242),(1206,1135028616293875868),(1207,136351656902713),(1208,9150639005139001606187),(1209,8191327264457341984921),(1210,999920078253867195),(1211,463901551636111382),(1212,122056126611479),(1213,463924642386993199),(1214,1071985919098314891),(1215,1071985919098216587),(1216,8120623152),(1217,623993719520219893410823528619),(1218,130856716443824),(1219,9187519002281500024982),(1220,139104597401820),(1222,517967838720778295),(1223,626466576841461225469628711106),(1224,1117027414004408500),(1226,463901001410535438),(1227,139100838338648),(1229,139104060407989),(1230,8781492448434943377550),(1231,1071952929991499918),(1233,517946946456313882),(1234,76171514118679727244124305),(1235,517972787932512298),(1236,139102986403949),(1237,76473265980763713637466300),(1238,1071983718196101225),(1239,4026916881),(1240,122060489121946),(1241,73148203431966121018425546),(1242,9187451427388851503174),(1243,136903694672041),(1244,1094495120404332698),(1245,999917328870465671),(1246,68916963067816319242567830),(1247,999917328870744214),(1248,999919527894032538),(1249,2312442300960211771134472653963289),(1250,1103501219409182857),(1251,851282596235452572),(1252,5387097863744825712655),(1253,136351858401432),(1255,98410049232934),(1256,544999332425170969),(1258,58830046847058),(1259,601707171592830304607492587702),(1260,139103993143472),(1261,8486326530506415587462),(1262,2028404386284037923462673126735878),(1264,9298280542513307254996),(1266,1094477526070509718),(1267,136905573728361),(1268,1094477526070542490),(1269,129757941997617),(1270,139104060383445),(1271,1139547611231781084),(1272,8486466091509342396455),(1273,13282196221657587449894),(1274,76473487373224943644418235),(1276,133605831188693),(1277,8966135555399117086874),(1278,136905573990569),(1279,1139544311555596466),(1281,1094498968359362743),(1282,8412544060559849750675),(1283,563016481593032760),(1284,68725584314442),(1285,247615514018863101733507317766),(1286,1071983718934585510),(1287,8634076146574324023500),(1288,8389066781),(1289,117570471139428292293156874),(1290,120409141239986),(1291,20771621605574722358532351492748804162),(1292,76473708765686172845818030),(1293,1004402780179947574),(1295,2028466291749516060052333485178886),(1296,130853695725649),(1297,1071971068644360217),(1298,75264413876067235104424109),(1299,134702725243050),(1300,68916704768357243251392650),(1301,68725584248858),(1302,1094478076094898346),(1303,1099011914909311159),(1306,47833453879321),(1307,544983388365709337),(1308,1949915),(1309,8966176069101918019757),(1310,6107627549),(1311,76472970648196653763477643),(1312,127008761110697),(1313,720969),(1315,100616656593031),(1316,1810520),(1317,1810512),(1318,517972787999858726),(1320,56630755123222),(1321,463919145969704985),(1322,68727262249051),(1323,8389328925),(1324,1121529913046376658),(1325,8389353560),(1326,130857722839145),(1327,69521425955105635693035714),(1328,109413756493959),(1329,14026358854),(1330,1121523865061089449),(1331,2454431560583041301546289728946210),(1332,999917878962176135),(1333,1121530462130856089),(1334,8633923006042299809964),(1335,66524144853009),(1336,8389091376),(1337,8486331036855090659496),(1338,56630755123282),(1340,1925342),(1341,824256049930616982),(1342,6174728217),(1343,1121529913046393045),(1344,9187550532427432263849),(1345,981886983817789498),(1346,138553096110168),(1347,1121529913046130869),(1348,1777744),(1349,15772475614),(1350,71939646596776410226426050),(1352,136905574113496),(1353,1121529911972389045),(1355,614085362801592058547415859383),(1356,1035943925054292115),(1358,57181517660247),(1360,1925339),(1362,136901546647641),(1363,1121530461929537689),(1364,8670969634171383144587),(1366,1712216),(1367,1548344),(1368,67101803149186385772101766),(1369,117570471157442691406618630),(1370,123615616849935886723506194),(1371,3691380761),(1372,14942313105852398665794),(1373,8633918497494601515146),(1374,1053958323832209555),(1376,133605831123122),(1377,1892574),(1378,9298230998519359602892),(1379,103366643826845),(1380,15089999657227509891106),(1381,1071984268623159465),(1382,124806851911818),(1384,1053937981860438159),(1385,1026937277300359313),(1386,999917878961135639),(1387,73448811145479500027363354),(1388,626468390156340608628134658222),(1389,981886983818403975),(1390,133603012305043),(1391,75264635322574957228515506),(1392,100615380738099),(1393,1450044),(1394,8781713157805590659276),(1395,1094477525197996179),(1396,599233709365912283561411625098),(1398,56630217678855),(1399,626472924476817990714052501698),(1400,1777756),(1401,4243233078744281964594),(1402,1071985919098699885),(1404,9150404814659709632569),(1405,71938244396500788295458962),(1406,2028466291749552949036331521163270),(1407,297137347420983308888509530152),(1409,259998239548003133278107533346),(1410,999920078253801659),(1411,599233709365916789913845137612),(1412,1094477526137757862),(1413,1139531660124684344),(1414,1089990971155439762),(1415,136905572950073),(1416,75264413961645524971487426),(1418,1071985919501140141),(1419,136903694680181),(1420,9187451394952519974969),(1421,8389263389),(1422,136905037242544),(1423,1139547061408727245),(1424,103366642786331),(1425,517970588104065111),(1426,8781713157805590683853),(1427,134697892593714),(1428,1121523315305160857),(1431,517963990832963606),(1432,1548473),(1433,8412683683694915371161),(1434,517963990832963654),(1435,118761685926041),(1437,9335079443521531822237),(1440,1139547609419415733),(1441,1139547609687883957),(1442,1139540462862213293),(1443,127007083331729),(1444,626472924513747514806054297794),(1445,68727262109756),(1446,122105197364106410166902818),(1447,4908912643605202259445476209877192),(1448,127008761372873),(1449,130855843242089),(1450,124802355322930),(1451,69521425950599285541626006),(1452,1712220),(1453,120960977551514),(1454,76473745641151674814431437),(1455,102158511920029105136517204),(1456,1450040),(1457,48384350699527),(1459,1094503917571096749),(1461,1139544311555875029),(1462,129757942054972),(1463,129207784661197),(1464,15973703895),(1465,1135041812513890484),(1467,589329584920792334981152489639),(1468,139104597278925),(1469,1121529911972421813),(1470,8929061901822569136274),(1471,1089998115900416135),(1472,32438747373585),(1473,481918149437308975),(1474,1515568),(1475,9187550521979923964049),(1476,9187505488733838868674),(1477,1121523863249158325),(1478,71939646596776410427867330),(1479,9187505488733100589209),(1480,76171514204268464082493656),(1481,1135044011537137865),(1482,15772475607),(1484,122407687177019236001398790),(1485,8389091384),(1486,1139547610493149365),(1487,1139539913106481325),(1488,1139547609687875765),(1490,8929070911221921120426),(1492,968376736504135827),(1493,1062977069368320145),(1494,102816619602077),(1495,127557107556497),(1497,1121523315305275561),(1498,1139547610694746281),(1499,1548336),(1500,139104597278893),(1501,67103352950434546278785162),(1503,5839126553),(1504,819741454247182390),(1505,1094478076094898330),(1506,119856431841361),(1507,648596970684858415),(1508,1116992773280178230),(1509,1058448728716075162),(1510,1135043455740772441),(1511,58830046847002),(1512,753681),(1514,8120664089),(1515,8389361717),(1516,14315123789751940145186),(1517,1639378441399312428),(1518,4026966041),(1519,3959857177),(1520,14905419600110645796898),(1521,999919527894007995),(1522,102816485294234),(1523,1099011912359174291),(1524,100065222524982),(1525,1139531114798727325),(1526,50033282228250),(1527,9298276039463033053394),(1528,6899884008966661201934),(1529,941364485729689775),(1530,1071984270166769763),(1531,11745443985),(1532,68723436544017),(1533,1094503917571219669),(1535,120406792102030),(1536,981904030141407378),(1538,1071952929722867854),(1539,8781695141208057569449),(1541,58830449500202),(1542,8670987650769452613770),(1543,1049465169229701254),(1544,129207784284330),(1545,1121529913046163637),(1546,70729097265498520043225243),(1547,1040428282691272873),(1548,103366643761299),(1550,626466576841461225469494444186),(1551,1103514961828012178),(1552,1117022465396433069),(1553,66497856833793073716871316),(1554,1135011021960126620),(1555,6899906535768877908119),(1556,599230082330054890412320186514),(1557,873796744135131270),(1558,8966135548799832473746),(1559,8486502191235264069775),(1561,1094498968963571890),(1562,1094498968963571893),(1563,1139544311555645621),(1564,73450582456316567458594962),(1566,8929066404873044705419),(1567,1040432681274695830),(1568,71938244391981243870298246),(1569,1071984266475577515),(1570,71939609680754869359984774),(1571,481917598943272998),(1572,3959816221),(1573,8781690629910171271334),(1574,118207634554904),(1575,599232499111764944048062873734),(1577,9335151499467107565724),(1579,4280162589091381600311),(1580,15369437304),(1581,517946396499173414),(1582,29922832695026112912244742),(1584,1049460773398061206),(1585,8670987639222433071242),(1586,599232499111764944048062873743),(1587,1071983720074961031),(1588,139102919409821),(1589,100615448510550),(1591,963870386017198219),(1592,873799495061913738),(1593,1089992620221554834),(1594,1121527164602957990),(1595,139101979648157),(1596,8634058074443668545626),(1597,522480785875066930),(1598,9335174031210079281335),(1599,1121527164938354889),(1600,1121530463204548777),(1602,56630687907854),(1603,120409141239978),(1604,129207784399021),(1605,68723436568618),(1606,1089970077414260850),(1607,837768498281513018),(1608,120409074057386),(1609,71939498793112749145948328),(1610,517964540790104090),(1611,103366643761291),(1612,71938244450550581296488618),(1613,71938244450550581296488621),(1614,76473708765672976156090523),(1615,96768768688294),(1616,9298230998519359340716),(1617,999901931882307726),(1618,873794546588500114),(1619,118211594363033),(1620,102816283992218),(1621,8781690634858845749382),(1622,8966189605742343676070),(1623,102816753819818),(1624,995413179554291858),(1625,1071958427885191337),(1626,76473487157030168680571050),(1627,995415378779332754),(1628,8634076146023963771018),(1630,71937949244090909535092874),(1631,1139547060603052205),(1632,138553096085597),(1633,68727597654103),(1635,4503227309702921337917116584681610),(1636,12416163899),(1637,1116978479696125980),(1639,15503966383),(1640,616567590146589204267715207318),(1641,981886983817895994),(1642,139103993397424),(1643,71939572602610340723024042),(1644,58829979648070),(1645,58829979648014),(1646,73450730043779953600913542),(1647,96217066496016),(1648,999895334879674503),(1649,999917326521548935),(1650,8191322743262038540422),(1651,720913),(1652,8670987648018593210506),(1653,968374534997680271),(1654,129207784521898),(1655,118210855911559),(1656,13087727702),(1657,138553096110173),(1660,1958115),(1661,1139547611231781052),(1662,8486321992267675230262),(1663,1139513522210095274),(1664,8781708649256550097071),(1665,8781690634856295686279),(1666,1040432681274704047),(1667,67404772608979124358602918),(1668,9150648024434629542056),(1669,129204361732238),(1670,129207784300717),(1671,8670969634721742692491),(1672,1067475718978773158),(1673,71939720181063231424790694),(1674,8781704123665549222057),(1675,134705611301043),(1676,1139547610761617589),(1677,7301964594057559489180127000682568),(1678,139104597401788),(1679,1139544311555612853),(1680,1135043460170186896),(1681,1139544860908757149),(1682,75264044968212307621019794),(1683,486447590205251631),(1684,1094503917571219657),(1687,517972787932479526),(1688,1818799),(1690,125906430140503),(1691,136349643120727),(1692,117657945710681),(1693,9298001285247925452954),(1694,57181517570086),(1696,136353804386393),(1697,1135035757280059467),(1700,70428415494743934782554306),(1701,1053925882802675799),(1702,1089954680358510679),(1703,66528238821401),(1706,1071984816164249742),(1707,56630687686673),(1708,9298280540314417889449),(1709,1044952773643403353),(1710,136904567341208),(1711,76473598022154291630325941),(1712,9298276039463032750258),(1714,999919524135018579),(1715,138548129792081),(1716,85771571306524),(1718,623996741982351913412191420584),(1719,119860794843274),(1721,1949847),(1722,103916131229846),(1723,71939757241207655136329896),(1724,606663767453115159190724329614),(1725,599232499111769452597506064552),(1726,15973785776),(1727,1135033558256771143),(1728,168797834445712715574075383027014320848930),(1729,130304678666394),(1730,101167351849095),(1732,133602945056915),(1733,1099011915446534322),(1734,873798944500670602),(1735,981870490338173009),(1737,9335110971466762797228),(1738,14361845782),(1739,8120508433),(1740,136905574113464),(1742,7158165463547801387146),(1743,3691323409),(1744,1121523862846480534),(1746,39549157744366023161490262293113553030),(1747,1116991675178483832),(1748,14430003350),(1749,103366643605651),(1750,9298249001915302977622),(1752,74962440810696296556298390),(1753,1058442681200779430),(1754,1139547061408465069),(1756,8781708652556762611883),(1757,76171477315281164759933111),(1758,139102986281117),(1759,522480785270988887),(1760,9003105611335123452051),(1761,73450729886136926427553966),(1762,124806650757288),(1763,8412557571359201657000),(1764,1026919682631073959),(1765,1094495120471548039),(1766,8191345281055143190685),(1768,68915671624569631903293594),(1769,1094477526137757831),(1770,68915671629080378624761991),(1771,9335169527061367193780),(1772,8154424767462272884882),(1775,1040432681274720431),(1776,139103590629532),(1777,589325654546643882297691291803),(1778,56631426211878),(1780,9298280542513306992820),(1781,517946396499173398),(1782,9335174016363987919017),(1783,1121521114201645228),(1784,1139513522210095258),(1785,1094495120404078731),(1786,120409073098795),(1787,100615448510488),(1788,810742502202212376),(1789,4966195214),(1790,1053941280395296874),(1791,824254950418882710),(1792,1026919682631098536),(1794,1139547611231748280),(1795,69521278372129897467019322),(1796,8560329705972183711912),(1797,139103993348266),(1798,9187519004478308466856),(1799,9335174025709970989229),(1800,8633913996085943459883),(1801,9187582061473785389232),(1803,1089954680828477532),(1804,8043483057952845250653),(1805,136904701354157),(1806,1035926881885814886),(1807,9150620988537844391975),(1809,8966144560948835467414),(1810,1094502817254269129),(1811,1094495120404390089),(1812,1094502817254269082),(1814,265742617134940179),(1815,13429788190844796633130),(1816,16711983320),(1818,70730646769417284110114830),(1819,138555110088899),(1822,824241198402494478),(1823,981902373692293195),(1824,71939757110586773737963695),(1825,14942425704639981224002),(1826,589331094712832148128977494186),(1827,15053106169082238533698),(1828,991305),(1829,6863017558368784269427),(1830,71939646596776410226499778),(1831,282280555275775397087943393307),(1833,8523413698179507732623),(1834,8389353552),(1837,7895994673756424454230),(1838,9187573052624927580329),(1839,963869288183488598),(1841,8966135553199758000274),(1842,7718191139),(1843,8043744255183340355613),(1844,136905037242417),(1845,4026982425),(1846,616567892820811010487478829250),(1847,5839069206),(1848,1139539913844588713),(1850,963869288183242838),(1851,50033282474013),(1852,123616354679154344234074141),(1853,139102986395821),(1854,1135043456009371735),(1855,117657475661852),(1856,963850043239669846),(1857,8120926295),(1858,282280554316432099319631700010),(1859,309519467896823148815030018090),(1860,309519468155257710382149976111),(1861,1121524412534538294),(1863,126453501706321),(1864,136897587011643),(1865,9298262516566905512115),(1866,130850004598809),(1867,9187577548526832779416),(1868,1121527163058987153),(1870,100617059385513),(1871,76473339803779250452398256),(1872,1139547609419391129),(1873,76473745663672971553325268),(1875,123617277286604795088936994),(1876,139102986543292),(1877,76472970760795992041685149),(1878,1026919683100909713),(1879,1139541007517171728),(1880,68915671624570731414888598),(1881,15369650290),(1882,517972787932618790),(1883,4243233078744013266991),(1884,626468692683024493252720263313),(1885,3154460689),(1886,1116992772810154000),(1887,1089950282311655439),(1888,8121000024),(1889,517972787194454103),(1890,68727262109755),(1891,136904701575352),(1892,1116992772810178607),(1893,8412544060560386654376),(1894,130857454854339),(1895,601704753445912548736354107530),(1896,8670987650767372263578),(1898,1548465),(1899,309515236398254127625273671714),(1900,1103507265045233832),(1901,1135007167763120182),(1902,8707655931444491026493),(1903,136903694557337),(1904,56630687440910),(1905,1121514517064655001),(1906,136903627448473),(1909,1071983717994905774),(1910,76472970760795992041562269),(1911,122607761047606),(1914,8634098644228005576842),(1915,1121529912375025817),(1916,468430991934283823),(1918,66527433515063),(1919,8670996657966157234344),(1920,64684505060910222651138134),(1921,123616354661145993307029538),(1923,539769061058762446553242501160),(1924,9298230998519359447216),(1925,1135035763588415581),(1926,9003105606937009922230),(1928,1121529913381683381),(1929,122407096840672632358789126),(1930,1139547611231355049),(1931,8781708649255677567146),(1933,1121529913448792245),(1934,990912328102002771),(1935,1026919682966642856),(1936,1049464069583937707),(1937,4243233079294842822703),(1939,66528238821432),(1942,9150639005135377129515),(1943,8633724777281158995984),(1944,73450656238788712510881960),(1945,8966144563145510060200),(1946,1094498966950027442),(1947,133605830926517),(1949,138548935262296),(1950,101167352037529),(1951,76473745668169972097417368),(1952,76473745533047689356681368),(1953,981883686357368922),(1954,1116994972370542650),(1955,136349643571292),(1956,1139547609419407541),(1957,1135043456009175133),(1959,1117012018358452376),(1960,1135024764043100249),(1961,1035911484024758359),(1962,103366643761309),(1963,8929075414271926919334),(1965,68725584355353),(1967,133050571571281),(1968,9298212957725321977899),(1969,599232500034174211926862971030),(1970,74961592138866218084008086),(1971,1035937327380496551),(1972,1053959970750283865),(1973,963872585039945786),(1974,963856092365529116),(1975,981868287691006039),(1976,8523269561548874596490),(1977,70730203930492863542321180),(1979,76170960756897610527539372),(1980,1116971880478531599),(1981,599230082477750442390086344843),(1982,127558181560496),(1984,1067478468093370536),(1987,626472622208429056065789198517),(1988,1053939631262097546),(1989,8633778846318163615771),(1992,8486484121852985401366),(1993,589329282578656984473988858024),(1994,8486484144393913065499),(1995,8670811988390934077609),(1996,7158178974346951868550),(1997,76170960747844225811013670),(1999,1062978719843737770),(2001,1071952929991278652),(2003,118209849516210),(2005,481917599077490714),(2006,9150548929847785488473),(2007,1117012562409136157),(2008,752164366870970471),(2009,968376736571383955),(2011,100615784161424),(2012,5608467799828595679289),(2019,102814740168732),(2021,8191300226913437425753),(2024,66523607801873),(2028,9335052420824926757018),(2031,136349978918928),(2039,138549002207256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576964 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x353426a8ea11129 0x267c008498b899e 0xbba4c9c20d133a 0x6fc2d54999862a) (w 0x273632f89d09343 0x156c6e98c2905e5 0xbba4e8c109027a 0x320431949d3861e)) (q (w 0x3b7a4efc6cf0b86 0x117c28649e3971e 0x280616686c693ef 0x1c0250ec67b0d4a) (w 0x3692518c0e31742 0x342c519c0110016 0x9c462185b0948b 0xc6c18c8e00949f))) (q (q (w 0x2a3e6578ba494ef 0x2a564358b831f15 0xee610c80770771 0x2a6e2db86131d99) (w 0x2a7e3c880e5102d 0x2a8e5488d490d41 0x2aae30385fb141d 0x2afe33c8b4f08fd)) (q (w 0x2b3e42386111165 0x16dc546cecd1519 0x4c00b801895d7 0x85e1dc82168033) (w 0x15da1dccad50c89 0x24543098a81176a 0x50451f4a818b86 0x209c4ca880295ab)))) (q (q (q (w 0x117c25b4af79c6a 0x17ec45989aa9603 0x240838b7c9627 0x179420f8ae49657) (w 0x18541388c9a965b 0x1ca411886c89673 0x341a394c6091c16 0x14c447e4b3d8366)) (q (w 0xf1e1e3843c91fb 0x2cfe16982c70ca9 0x2d3e36782071e2d 0x1c025b2c3f10879) (w 0x97460b859b162a 0x1e8a58ac20f1cbe 0xd947804b699eaa 0x16ec309863296eb))) (q (q (w 0x2e8e1328980972f 0x1e0a5c5c2cd1715 0x133c5564ba782e6 0x24545dac9df1763) (w 0x2ef673d866f1462 0x13da5e9c0390789 0x13243534bfd83c2 0x386c59c44c98d42)) (q (w 0x1bd45c78e969807 0x33c28c84809813 0x3cdc19f865b1582 0x23bc1bf4519853e) (w 0x97c116825c9837 0xa7c5db833c845b 0x2e9a614c089041e 0x24841bf87a305fa))))) (q (q (q (q (w 0x24c4ca4ba79012 0x1b5a61dc7611863 0xae436b4c438172 0x83c30c82aa8daf) (w 0x31564c0880898a3 0x317e1b18a270d89 0x2c0a636c20f1c15 0x2d344604b0383b2)) (q (w 0x174c222863b0e4a 0x1b1429385ef0ac6 0x1a5426d865d0d8e 0xad47248b030d32) (w 0x162c41887c710ae 0x32061bd8227068e 0x9842d283db17a5 0x18542dd81b7172e))) (q (q (w 0x169464087008b4b 0x20cc15581f10406 0x217430a885f1012 0x3154132808918da) (w 0x3a7a5e9c68911de 0xd1c0f885d30bde 0x216c2b4837b0556 0x315413288ef17a6)) (q (w 0x217c42c88330d12 0x224636885d0c2a 0x34644ae862c97a7 0x7c410185d30bde) (w 0x2e3c354495d8c2a 0x1af4640c78318ab 0x32cc31682fd0c0e 0x326411682cf0556)))) (q (q (q (w 0x2164404883312ba 0x3202155c0890c2a 0xbdc17e86070c52 0x397c1bf867b1a32) (w 0x216c2b482ab04ca 0x216440488330112 0x127c27b42ab90ba 0x1a8c548831907ba)) (q (w 0x168451887010cf6 0xaac2a685b71806 0x20cc6368bd310c2 0xaae30a808910be) (w 0x16dc30a88331cd9 0x2e4c588454d90c2 0x218430a88330d3e 0x16845c68ec68b43))) (q (q (w 0x185415588330a9a 0x306a2a6c8610b6e 0x185431985a184ca 0x257647786948d7b) (w 0x1af2518c6890b5a 0x28c430a88331c9a 0x391465046bd8d12 0x2bea588c6150c5a)) (q (w 0x23bc5084afb827a 0x1a244ae4bd38d12 0x28c65188ca092bb 0xaac2a68dad0d79) (w 0x83c1018a308a9b 0x328235ec6150112 0x8b4167818f18a2 0x185404488330d7a)))))) (q (q (q (q (q (w 0x20245d1868911de 0x1aa2518c54d0556 0x32bc513862901fa 0x216441985db0bce) (w 0x3f672f82650c2a 0x1cec354c2d713e5 0xdf417d8ac90c86 0x215c42e856906fe)) (q (w 0x3f25d1c85b0f8e 0x21841328ba3041e 0x17b42218b649747 0x97c6ac8633011a) (w 0x2d9630a822d059e 0x17cc1468b990311 0x174c321802d0346 0x1c042c882b50b26))) (q (q (w 0x35642b489a70b5a 0x83c101885d1942 0x215c5d18b6503e2 0x217c40488310f8e) (w 0xaac43186150112 0x28c4430854d10b6 0x1b741d88714805b 0x174c0d185f30be2)) (q (w 0x15a42d685910b26 0x83c101885d1942 0x215c0448b6503e2 0x185440488310f8e) (w 0x2184332866710b6 0x174a332c8630cbe 0x21742b4837d0d5e 0x28c642d81f1041e)))) (q (q (q (w 0x1abc2e880630ba5 0x15a41bf837d05f6 0x99451880fd10ba 0x197c33388610cca) (w 0x218c2a6885b005a 0xc8c40488570556 0xb6122885f0112 0x2f2c35b8de31ccd)) (q (w 0xd1c5ba82c70f46 0x218c6d685a11932 0x366443081911066 0x15d458a8caf144e) (w 0xb42bb820f0c2a 0x17ec62f40638112 0x15d458a820f00c6 0x22430a802d0aee))) (q (q (w 0x2e9476a8e70805b 0x15d462f8cb50e02 0x18e2bb85fb0112 0x26ac569827d13b1) (w 0xaae5b0863081fb 0x1c0433d88ef01fa 0x1b2425188591066 0x2a0207ec5fb0d8a)) (q (w 0x17ec3648dd7113a 0x15d42dd88d50322 0x3aec3b0454d8aee 0xd8c07e45a184f6) (w 0x39c207ec0890e02 0xb43f880fd0b42 0x82c0f8857519f2 0x18e2bb808900c6))))) (q (q (q (q (w 0x1ad22d0c3030d2d 0x148a332c8631b5a 0x13dc42a84990276 0x79418d893d0a5a) (w 0x149c32e8d991522 0x199443086b90d6a 0x177c2ff870106ea 0x15d42bb8cf90bde)) (q (w 0x3b1a2efc34710c6 0x2534332cd9916e6 0x218458e8e1b1cea 0x15d41a385df08ce) (w 0x1a5c0b68d388bbf 0x18c6d6880905fe 0x36b443187510f46 0x2e9404446af80c6))) (q (q (w 0x17844a68b1c8ea3 0x177c2bb87510416 0x19940448809005a 0x15d403186af10c2) (w 0x2c742f08ba48ea3 0x15dc2ba87511cea 0x202401680630bbe 0x177e35788610112)) (q (w 0xfec5c585e1151d 0x33e441985b7163a 0x18c04485770aea 0x177c0ca819104fa) (w 0x29bc4304751805a 0x1fc440487610ea2 0x1abc4304751805a 0x18c5d388628d5f)))) (q (q (q (w 0x2a2454847518ea2 0x18cc1fd844305a2 0x1abc2db875104ca 0x15d403185df032a) (w 0xdea031c83319f2 0x1e0c17e84c31592 0x14dc29d87a302e6 0x202441887c710ae)) (q (w 0x1b1c59886a48bbf 0x39e438f46af8cf2 0x39241bd81730f46 0x1abc43088ef1a82) (w 0x9a413385df10c6 0x1fc441887c710ae 0x149c42c883315a6 0x1abc43045df899e))) (q (q (w 0x177c5d3898110c6 0x21644198ad31012 0x159426785630a4e 0x822efc02d0886) (w 0x1b841358d9f156e 0x124420983cd0e2a 0x10f421f85630aca 0x215c2ef87610126)) (q (w 0xb43f888091062 0x79c07e40218886 0x382c1a888d50416 0xf3601680630112) (w 0x25721f7c3ef04a1 0x11402044919b5a 0xb8c17e80df0f06 0x2d414688df05ba))))))) (q (q (q (q (q (q (w 0x9a4133876118ba 0x23404a80970126 0x71c15a824f0b26 0x1c040d389390786) (w 0x170c48b85b70b82 0x20242d6849110c2 0x10601687f110be 0x994022cba707dd)) (q (w 0x84c10580410c66 0xf34431808903e2 0x2d6010802d0fe2 0x11601680450fe1) (w 0x36433e8551094d 0x1c041d58173171e 0x2cc2e185c100aa 0x10140358861090e))) (q (q (w 0x1244003800f12fe 0x18cc3b085ad0082 0x20cc022826504d6 0x1fc41e6886310b2) (w 0x17b46088021005a 0x10603180b50bb6 0x1ae431d837705b9 0x10f439284170d66)) (q (w 0x30ea06cc24917c2 0xec406c81c7974e 0xad42ca85930912 0x170438081a70756) (w 0x124443085c3122e 0x20cc3e388570b5a 0x217c42c88091062 0x366431802d0fe2)))) (q (q (q (w 0xd1c1d8c1911749 0x9945d3837d04fa 0x218c02080d90c66 0x3044010802d079a) (w 0x17bc2f683f10bb6 0x22403180b50bce 0x10ac3148c548083 0x2d65d0867b1a32)) (q (w 0x67442d89170b45 0x1d840498253132a 0xbf43c180b51cea 0x26041bf886105ee) (w 0x2d642c883304ca 0xfdc4ea86390ba1 0x3e1c36388550a4e 0xeac4ae83630cfe))) (q (q (w 0x2e5c2dc88610e02 0x1824791885b122e 0x18c42d685ef0c0e 0x20cc04480b50c66) (w 0x18c42f88591012 0x1fc4020885d0042 0x245c4304063805a 0x20242d684911e46)) (q (w 0x2d601687f110be 0x9f41a381f10761 0x9945d3837d008a 0x2b1431586330c16) (w 0x21740318863016a 0x8401680890082 0x217c791885c8043 0x254c30784028083))))) (q (q (q (q (w 0x65411f8ba4808b 0x7c41fb8855008a 0x2242f785d30ba2 0x216c42e85690d9e) (w 0x84308885f0c26 0x18d413281c6808b 0x1042d68863008a 0x20243f8861310b6)) (q (w 0x116010802d0c22 0x7c43b08c5f1ce9 0x18844ca824f0126 0x184c42d81a704ca) (w 0x21545258b0480c7 0x17441f883f70866 0x11403186350bde 0x34bc2b486cf0112))) (q (q (w 0x16b442f81a710ba 0x1fc4309885b0082 0x8401686111012 0x24c13582528083) (w 0x1042ef80458ec2 0x84309885b034e 0x8601687f11012 0xb632e8be71cb5)) (q (w 0xa7c36a8cb10ca9 0x1752020cbe70322 0x2940da406387ee 0x397c64c820d11be) (w 0x1b1c5f380410e02 0x10630a88591066 0x21540a2858d0a45 0x181c35d840b00c6)))) (q (q (q (w 0x217410681f10bde 0x19dc72f8c99041e 0x397c74f88330c2a 0x216441980410cee) (w 0x10630a80890042 0x2d64fe889d13bd 0x20cc2e18d31177a 0x22401082ad10b2)) (q (w 0x19bc15640d9868e 0xd1c1b1870101b2 0x10601080890082 0xaac5698a6f0ec1) (w 0x18ca06cc8591066 0xdfc3b0826515a6 0x6d61d585c514de 0x218447780d90c0e))) (q (q (w 0x2024419866f0cea 0x1043f8802110b2 0x216441981b48557 0x1fc436286c70856) (w 0xb745cb89f0836b 0x158c4c0844304ca 0x6d424d865504fe 0x6d63f886c70a4e)) (q (w 0x20cc43080b50da1 0xbfc0da40b590b2 0x8455786c7016a 0x3c5447740b59012) (w 0xaac05a81b585ee 0x2d602080210e02 0xd8c07e8c151be1 0x8405a8191053e)))))) (q (q (q (q (q (w 0x8205ac0410112 0x273c53640fd836a 0x3f455780891012 0x216c61b81a70e02) (w 0x2d4309861119f2 0x8440480410fe2 0x2ec6ec40418112 0x18d205ac33f0cb6)) (q (w 0x273c05a40fd95a6 0x184c67c885b034e 0x1fc443088ef01b2 0x2ce467d86c90cea) (w 0x1041b386090b9a 0x22401088091066 0x144c06784808083 0x170c15640b58936))) (q (q (w 0x1e8c508886281b3 0x25643c141b596ea 0x202406c81b505fa 0x9141a380890082) (w 0x20242e188ec836b 0x8b41998d8a8557 0xbdc47782651b32 0x172c06c837b06fa)) (q (w 0x6d400e83470042 0x133c52b40d98112 0x218c47786a5055b 0x30a401043b18082) (w 0x83c11682651cbe 0x6d400e80d910ba 0x3cdc1ba43c38112 0xf0c6678571169e)))) (q (q (q (w 0x74020802116ea 0x36442e8089036a 0x9d40f18c9e8787 0x36442e820f0786) (w 0x36604481b5003a 0xaac5ba83b10f45 0x69c13f82dd05ee 0x33e442d87f10ca6)) (q (w 0x202406c86130c2a 0x1d8206cc0890042 0x173c49c80931d02 0x69c35a86b70b26) (w 0x184c308885b10ba 0x2dd45e987a28557 0x216c48b85bb10c2 0xf0e02088630112))) (q (q (w 0x218c40482ab0369 0x19741a385ad0082 0x170c6b041b581b2 0x83c19987010eae) (w 0x185472f82cf0406 0x10401081b5003a 0x162c06c82d30112 0x284473f40d98786)) (q (w 0x10443189470ec2 0x5a413041b591de 0x35b466785190b36 0x326436a820f0e02) (w 0x6d400e86151672 0x10401088591066 0x1af20dac0d90112 0x32641068d55005a))))) (q (q (q (q (w 0x10401088330c2a 0x6d443080d90112 0x16b434e8020805b 0xb43f88809034e) (w 0x6d42dd885b10c2 0x28942148242805b 0x1c041d5820b0bfe 0x216441986730ce2)) (q (w 0x159c2c941b58c22 0x840da84b90487 0x170c06c85ad0112 0x245c40481a70b82) (w 0x45c0ad41b5805a 0x1e0c09d8541010a 0x300417e87a30756 0xbdc35283b10932))) (q (q (w 0x194413f82a905ba 0x216440488330ca6 0x304c38085c101b2 0x2162e180210112) (w 0x9ac3b082ab170d 0x22ea08bc83306ee 0x1e0c08b837d06ba 0x1c0440485ad05fa)) (q (w 0x45e02088630b86 0x284413f8ac70f45 0x1974338811705ba 0x6d43ab8c13010a) (w 0x218c0108809034e 0x16dc06c80890082 0x304a042c02d122e 0x2ce472087010eae)))) (q (q (q (w 0x16dc042801d0c2a 0x84419802d0b86 0x1d5a016c0d90112 0xa7c609833d041e) (w 0x90c60940859cbe 0xdf41ae8b68822f 0x1fc40d381171e3e 0x20242db8917010a)) (q (w 0x104431802110b2 0x99406c85ad0112 0x99460d802d03ce 0x1134721402d805a) (w 0x62426785610aca 0xbec17c835b0d4e 0xdf43b0886105ee 0x215c5d3898106fe))) (q (q (w 0xb440488310f8e 0x216020886304ca 0x202402081c710c5 0x5cc52b87a281b3) (w 0xbf43538783099e 0x230416e886105ee 0x69c016804110c6 0x36413587611012)) (q (w 0xd1c56340d984fe 0x5cc3c182fd06f6 0x69c02288090112 0x14f447740459012) (w 0x1e8c29d8a1105ee 0xb40208863008a 0x3cd4536404581b2 0xa7c0ca861119f2)))))))) (q (q (q (q (q (q (q (w 0xd040a28e3e81b3 0x382442e85670ba2 0x63c11a85ff047e 0x18b42f782450112) (w 0xb4022885b0c26 0x15c47264117810a 0x18cc41981171942 0x214022885b0c26)) (q (w 0x1160108041005a 0x45e30a89831621 0x2bec5e589331179 0x327c30a825f006e) (w 0x1040168117041e 0x1fc404288330042 0x20fa010c089008a 0x202c409802d88be))) (q (q (w 0x134426987148083 0x98c4cf81ca808b 0x226605880a810b 0x12c208bc34f0d71) (w 0x133c4da41b5943e 0x71e1d9856914a2 0x90e44985310f55 0x22d2155c2ff1059)) (q (w 0x24d2169c90d0426 0xcc21adc18f0c12 0x9d460b43b18516 0xe242e888448787) (w 0x311c44743cd870a 0x2af465c43ef9056 0x23520a3c00f028e 0x3d52202c35103ce)))) (q (q (q (w 0xda4563442986d2 0x84e1098c968867 0x1136189830f1e85 0x1492243c1e10995) (w 0x106a244c52112da 0x9c43f1441b913a 0xa5c74e8c9f0923 0x14c630c8d00894f)) (q (w 0x29e439781c70e9d 0x61417380df1536 0xa94151873118d6 0x117c26b84b2838f) (w 0x1cc42ac87cd0a7b 0xa8c15280df038e 0x1a920e3cc6b1bee 0x120e24e84830932))) (q (q (w 0x12ca24ec4d70ea5 0x2c022a0c5611aca 0x8cc10c45518766 0x107c497458d8166) (w 0x71e08381c68b8b 0x144303844f0c69 0x7bc1f58115138a 0x45610684a680a3)) (q (w 0x21aa0f7c61318e9 0x1eaa1f5c86d18f6 0x1294342444f98f6 0x101c03c44a59d26) (w 0x127c0b1851f02c2 0xa8c2418141074a 0x71c1048c110216 0x24dc6f485c30fc6))))) (q (q (q (q (w 0xb9c14b86650aea 0x2cbc3f94161854a 0x1d82203c7fd0fe2 0xd02241c76914a2) (w 0x3dc27b8161047a 0x82408585c10282 0x37a42e187e3038e 0xa941738297126e)) (q (w 0xd9403f84a482c3 0x2cc3118d7280ff 0x154756809b00fa 0xa5c3f1800701ee) (w 0x584352807f1f6e 0xa946f485c30fc6 0x5041738937052e 0x15644ba407d838e))) (q (q (w 0x5865db834080ff 0x120a15dc5590575 0xaec20382510126 0x7c4199854d1482) (w 0x144132827b02c2 0x170c4db86a3099e 0x42c0a0807d15aa 0x37c1528937022a)) (q (w 0x4c00382e905ce 0x117c1f54051838e 0x19940e4407d8c8a 0xd743aa411585e6) (w 0xc542e18de882c3 0xdec17b8114838f 0x30940a58347031e 0xa5c10481370682)))) (q (q (q (w 0x504009800700a2 0x71c3f14115854a 0x357209bc297054a 0x4da0a5c937062e) (w 0x4562ad814b022a 0x1b3c09bcb590c61 0x30942ac8cf31b06 0x65c0c78dd10682)) (q (w 0x215453e87848297 0x2f3c7b48560838f 0x156412281e1038e 0xaec2d8801c8577) (w 0x4541528575181a 0x4bc6798169023e 0x158215dc5590296 0x20a173cc951a9a))) (q (q (w 0x20e43187a306ba 0x78404182e7038d 0x5a467982bb1232 0x15640a5811f025e) (w 0x3b0c6a5414b854a 0x216a15dc5611a9a 0x217c041885d00ea 0x156467981c70576)) (q (w 0x2f443b0408383c2 0x18c20e3c1c70576 0x149c0ad80db0152 0xa942ac86cf038e) (w 0x20c151829702de 0x8cc117820b03c2 0xccc19c8203046a 0x20e152814b03e2)))))) (q (q (q (q (q (w 0x4320a5c20f1f3d 0x1f7a0e3c6cf16e2 0x8ce4fc86510a1e 0x380215dc29b13a5) (w 0x3712173c1df12aa 0x37bc0dd859b1e36 0xcce1888f1085d3 0xa6c339818b0fd5)) (q (w 0x319c65e418b8622 0x6fc30d8cab000e 0x128449e84f687d7 0x101e3098d991d8e) (w 0x129664981b31a25 0xbca253c5c307f5 0xf44f2450f80a2 0x371447c403d807e))) (q (q (w 0xa944f4823105ce 0x280a173c2cd03be 0x166e0c18187071e 0x2f0a2e7ca2d1b56) (w 0xa9417782f505ce 0x169613a85a485cf 0x1dc0d68511055d 0x5145828abd125a)) (q (w 0x65465a41ad80fe 0x182e30a86328bbf 0x30e1d086790185 0xbb2307c2770c65) (w 0x3f43b5450f8a1e 0x182a07ec84704d6 0xc54287460b8b86 0x161c7c046218372)))) (q (q (q (w 0x17de1b485f68c73 0x1942332c6151191 0x1564582467d8cde 0x1a1630b8cac8cff) (w 0x178a06cc61501b1 0x71c11945e38aae 0x8ce2a18b1e838f 0x2402185c55b0615)) (q (w 0x15645f146af840a 0x173e03985ce8d77 0x301a061c3a90185 0xff45dd46bd8c36) (w 0x100e21584028dc3 0x278a30fc0070c3d 0x3c19d47318326 0x1d4654d8c028677))) (q (q (w 0x297a20dcd7d0835 0x3b345c6480987fa 0xff61fe8d48907f 0x3ae242cc8f71355) (w 0xe8403648b5880a 0xb3e30a82ce80db 0x28ca45dcecd1c99 0xe3c2a548c98336)) (q (w 0x23b62be8b028a97 0x4e2211c5570845 0x184452241398282 0x23e60a0899291df) (w 0x1532169c00f05a5 0x99407e454d8b06 0x240634d8abe81fb 0x18542ff88cd0b61))))) (q (q (q (q (w 0x186412f48cd840e 0xe74061492f841e 0x12e344804a8187 0x2202036c39d00d9) (w 0x65409a48818c22 0x24ce0a48f7a826b 0x200209cc5590271 0x2a6c3e148018c26)) (q (w 0xef62ab83bc8f87 0x23e2082c1050c9d 0x21e407e464f8146 0x23e6337890081fb) (w 0x1d5a07ac0f519c1 0xd8c6e249018b7e 0x52410d493d86ce 0x1b1c2158cfa8437))) (q (q (w 0x16fc2de893d0756 0x99c476442b8cde 0x257649e86c692b3 0x24d24b6c57d0b25) (w 0x3d841974975846a 0xf1e1e383ec9307 0x143a1f6c6cf1aed 0x2c6c7b64993833a)) (q (w 0x211a4cfc5651ea2 0x9fc4d5c81d1706 0x1d4a4dac01d14e6 0x38c1be826b177e) (w 0x7844da8ad30ab6 0x345c33886d11822 0x110c1188347032e 0x7411f82370c62)))) (q (q (q (w 0x63c53981951af6 0x2fe43b549b59c36 0x20824e2cb831126 0x27164e2882f14b6) (w 0x8fc11b8bb10c61 0x20a4dac9b50d4a 0x29cc4da86d10ab6 0x5aa041ce1b031e)) (q (w 0x14419a81c91b0a 0xffa4dacd7b0a1e 0x11043888f13088a 0x9340d487330bba) (w 0xecc2c885950ade 0x17c42288870fb2 0x6a61968b830656 0x37c25a80f71ed5))) (q (q (w 0xecc2ca819d05e6 0x18dc07181a9104e 0x5cc00380548353 0x1d7420680710166) (w 0xeac2968bd10862 0x38a4417881d1042 0x9361b8815302b2 0x1dac059817300a9)) (q (w 0x10340388bd1000e 0x56471484311e16 0x65c42383ab02a6 0xdc411f823d046e) (w 0x9320a9c18f0976 0x6a453f81531706 0xd1c0cb84bb003a 0x9fc11f823d046e))))))) (q (q (q (q (q (q (w 0x16b470d818f14e6 0x188c67c86110b82 0x20c36789b50106 0x386c0c78a73032a) (w 0x2b4c28e89c48107 0x22a42678347113a 0x9fc1a389ab032e 0x1b3c35384a10c6a)) (q (w 0x8fc11b862d0c22 0x29cc351864d003a 0x6540418de90976 0x1f7a041c18f1c36) (w 0x106c4798cf9021a 0x27bc0ae89ed0b82 0x35ec33786f51c0a 0x63c0ca808306ce))) (q (q (w 0x8fc70d8237032e 0x54e2ad8cc68107 0x8c42d881651a61 0x1f448e40838106) (w 0x14b43c2407d8c8a 0x15942b184d71ea2 0x25fc49841738952 0x8f628887e28353)) (q (w 0x1af20d4c1a919d1 0x93668683ed0b76 0x35bc2f443718ae2 0x81c46682710c62) (w 0x3c8431543ff8bfe 0x176c2fe8b2d0c62 0x1df4186882c881b 0x16ec22585a28837)))) (q (q (q (w 0xfb4103822c8863 0xaa432d444b8d9e 0x2e24532447b88f6 0x12ee0ee8a7a8943) (w 0x21c22edc6cf149d 0x122c23445fd9a86 0xc8476540bf817e 0x27bc11f87e288d3)) (q (w 0x200a311c90f0482 0x103444042ab8556 0x90411f89ee881b 0x1c4617f8b9a8d7b) (w 0x6cc7cb81e51611 0x18c40f3862a913b 0x19dc44c48a98d9e 0xd74417491d8ce6))) (q (q (w 0x348a48fc91f0f3a 0x288c3c949318cee 0x26d653388ec9357 0xdfa248c2750921) (w 0x31cc29249c58612 0x18e42f645218a42 0x3943c545ed8bca 0x273e53a84b31022)) (q (w 0x1d724f1c08d0881 0x9d430549ed82de 0x19cc54384b88c17 0x33c06688d893df) (w 0x57404e8654819b 0x239204ec6770a22 0x371400a819b1582 0x27400887e30016))))) (q (q (q (q (w 0x15942238e46813b 0xbdc7d3419b8ac2 0x27c62ad804a91cb 0x28b215fc3d1057d) (w 0x2cf2518c0730432 0x26044484a3384ea 0x10242f44a459026 0x17a633789fc8813)) (q (w 0x1e12511c4d91445 0x353c3c24a4f85fa 0x191252fc85510de 0x29ee22f8c951642) (w 0xcba500c2d11401 0x2afe0918a7f869a 0x21840ce8eb51129 0xbdc47282eb15ba))) (q (q (w 0x156c66e42eb8202 0x363c2b248e58012 0x37fc7584ac18ac2 0x2b1e7ef87ae958b) (w 0x2e4a57dc30d0ee5 0x67c36d4b018c6e 0x67e17c82fb17b2 0x2c0e0fc80951271)) (q (w 0x1742582c0e71c59 0x19a2588c4110832 0x1bd42f48e31059a 0x152415946698482) (w 0x93c16b88c28567 0x15261a781fb1706 0xdba58acf0d0d49 0x347c35e824118fa)))) (q (q (q (w 0x20a42b488268483 0x2cb667e88129643 0x9f259ec1fb1159 0x10fa202c351080a) (w 0x1af4334443f8892 0x17ec59288808cd3 0xedc3854b258c22 0x119422d8c0b00be)) (q (w 0x2f3c2208b110796 0xfdc66d89d50ad2 0x2c740ee8e0c876f 0x19bc604445b83de) (w 0x2fec69483aa88cb 0x184458988d48e17 0x16367c4858c969f 0x2d96446835d0f51))) (q (q (w 0x215a5b4c8eb0479 0x15ec432887b1b7e 0x13542584b738b02 0xdec1328edc96eb) (w 0x32c1734b8d86fe 0xa945018e63019e 0x33e7b384868197 0x6f41018271193d)) (q (w 0x17ae2ff85ea890f 0xd02501cbef14d1 0x147c61687050f8a 0x1d325c9c4770ab6) (w 0x7ba5ccc12d0256 0x2cda5d1cdc91b8a 0x2b2c3534b3789de 0x11bc4044acb8b86)))))) (q (q (q (q (q (w 0x11be2ad83a109ce 0x26825d3ce770f55 0x279c2ca49a18c36 0x2d4e2218b5293cf) (w 0x2ec60b88bd10eb9 0x3940b5855b0041 0x302c3ec4bb781be 0xb3a5ddc17b02fe)) (q (w 0x97a4bac61512ea 0x38a5dec0a10c2a 0x22540a98d2f0766 0xbdc1758add01a2) (w 0x222c3a6810106f6 0x6740df81bd0146 0x2ef430a8c9f04be 0x99441683271122))) (q (q (w 0x10fa0a9c97103e2 0xbe40c486d90056 0x205c43f884d0fc2 0xb7417181d7016e) (w 0x99412e8155033a 0x7c45de4155902e 0x20b4193876f15c6 0x54c0aa42eb92e2)) (q (w 0x7c4175837d0c2a 0x22440fb897103fe 0x54e41683270652 0x9420aac3b31469) (w 0x2b245ee41f79d7e 0x21ec3ee81ff8dba 0xf4c22289b485d7 0x15941618227092e)))) (q (q (q (w 0x385c1bf86970d32 0xc3442487dd06f6 0x3732193c78f09c6 0x271436e49b58a8e) (w 0x285c5eb85f317c2 0x1ff443d88490fba 0x1b742e185988be7 0xc2418286a71682)) (q (w 0xc2643d87dd05ee 0x36c205807b02b5 0x3aac2f18dcd073e 0xd543d6813b0a8e) (w 0xd1c5f080c3056a 0x225c184837b06fe 0x130c392888f0be6 0x1374270844514f2))) (q (q (w 0x1f742b08563099e 0x212c43e887b1092 0xc9c44a878f0ffa 0x1ec53e885e80f7) (w 0xc2444b407b8f1e 0x1c945f085f306fe 0x21ec42487dd0986 0x137426788950ffa)) (q (w 0x10642ea40c389c2 0x223c0fd80c30822 0x15842b18bdf14f2 0x1ff42ac807b1056) (w 0x20aa03dc3270f1e 0x17540f881fb0852 0x14dc20e87ad112e 0x19fa061c4130a72))))) (q (q (q (q (w 0x25da06dc43d07e2 0x5ac40a80df05fa 0x36c0468145117e 0x1ff42ac8ac31112) (w 0x3124538872a81b7 0x36c4158bdf17c2 0x157442f80c30e4a 0x1f7426e8d4d09c2)) (q (w 0x13fc3c7887b1092 0x1ff4447807b0a4e 0xbdc0ce84ec8187 0x2adc1bf83ef102a) (w 0xddc3fd40db8ffa 0x3d246de8c8c82b7 0xdec5cd8925112e 0x21ec40a89b702b6))) (q (q (w 0x1742ea43098646 0xa24011866b18ba 0x24e41708b9b13e6 0xc2417e81a705ba) (w 0x1c2437688890e6e 0x36c132826704d2 0xc8c44a887b0fba 0x1ff45ef888f03f6)) (q (w 0xd1c754889681b7 0x56a184c37b1736 0x99c134830905fa 0x1ff444781fb10f6) (w 0x2494755889682b7 0x56c1be8a71068e 0x21f42738b8909d6 0x1b1a184c3231096)))) (q (q (q (w 0xbdc0ce88970602 0xfbc5388815068e 0x1ff455b837d06fe 0x258458343018646) (w 0x270c5cd43ef8ffa 0x56c1f78897069e 0xc24180826704d2 0x225443d81fb01b6)) (q (w 0x36e3fe888f0ab2 0x21ec42482eb0335 0x56e3fe826904ce 0x29d442f84a10359) (w 0x18d4555860708aa 0x2e8473d8c8d0b86 0x1c24444815b112e 0x1564425887d04ca))) (q (q (w 0x105c06d882b112a 0x56e29385650886 0x67412781f1190d 0x20541a382f70a1e) (w 0x56c55b837d06fe 0x110c20b80db1056 0x1ec29380c30aca 0x1ff419388950f1e)) (q (w 0x18a03dc55914f2 0x80415c82dd048e 0x2adc1bd826704d2 0x1b242f785fb111e) (w 0x21ec3ee832306d2 0x225c29787ad0a4e 0x30e3fe82fd0a5a 0x1b7439284c31485))))))))) (q (q (q (q (q (q (q (q (w 0x99c134834917c2 0x20ac17e8ab706f6 0x1f74294852b0186 0x30e3fe887b1092) (w 0x1b740d382b905b9 0x9a438487151112 0x110c222826504ce 0xdec44a84dd09c2)) (q (w 0xc9c2b08563156e 0xbf443d88490fba 0x1e3c061878f0ffa 0x130a061c07b10da) (w 0x18d206dca5b1592 0x189a0adc6091c1e 0x159433c8527099e 0x56c2218ad30ac6))) (q (q (w 0x9a41a380db112e 0xdfc1bd8c8d04ca 0x1f7417b8311062a 0x212c43e887b1092) (w 0x138472740db8ffa 0x27545e784dd1a9a 0x3224293888f0ac2 0x18242ba8d7b0d92)) (q (w 0x36c43d8c8d026a 0x20542ce8327112a 0x1e3c03d886d0186 0x16d41238d3c826b) (w 0x128439b806310be 0x18d475486f10bde 0x149c29484471112 0x15842b28a4115a6)))) (q (q (q (w 0x133c2bb888f0cf2 0x170c4db8cd50d46 0x212c43e887b1092 0x9a413288950b3a) (w 0x68410041ad8ffa 0x34742b0888f0a5e 0x3d2433d866b099e 0xd1c0d68135056a)) (q (w 0x225406d887b0fba 0x30c40a859d064e 0x225c3c7807b10da 0x1ff4134826704ca) (w 0x15942948ab8826b 0x2f8436e84c30ac2 0x9a409a837b060a 0x21ec42487dd04ce))) (q (q (w 0x21b43c787fd0b3a 0x264c127413580f6 0x1ff41a582211056 0x14a42238714835b) (w 0x167426185610aca 0x99c0d6837c8443 0x2b2409a41ad8ffa 0x1b74182837f06f6)) (q (w 0x212443d82210fba 0x21b42ce80db035a 0x30c40a8327112a 0x271203dc78f00f6) (w 0x1ff403d80c384d2 0x44c055407b8f1e 0x11241358ce7128e 0x1db43fe80ab8126))))) (q (q (q (q (w 0x12d203dc78f00f6 0x101206dc3b309aa 0x44e2fd8351168a 0x4d620287131b69) (w 0x14bc0d6c16d0f59 0xad6221807b0ac6 0x7da175c17100f5 0x2e04415837d1bea)) (q (w 0x21b4175876d04d6 0x5b43d687fd056a 0xd740d641f780f6 0x26bc3b641ad80f6) (w 0x6b415ac7fd05d6 0x2c6c15f837a835b 0x4d2180c53b14ae 0x184446a88f30b82))) (q (q (w 0x7dc425887d0226 0x44e17581ad112e 0x76c1ea869115fd 0x181c2a58a0e826b) (w 0x298459941f78d92 0x205442f8ac313e2 0x7dc44a898109aa 0x149c26786c90c0e)) (q (w 0x212c43e85630aca 0x9ac1a3807b03c2 0x44c15a894705ee 0x225c3fe82eb0eda) (w 0x44e1758f5f035a 0x21b47af8ebf19b5 0x223c08987fd05d6 0x1ee03d81e114f2)))) (q (q (q (w 0x3012089c7270d91 0xc0c17041ad8c2a 0x32bc51386a283ef 0x276458942b5841e) (w 0xf9442c863085d7 0x63c0f18d128613 0xf5618b82ee864f 0x2c2a1f7c23d05dd)) (q (w 0x16ec6dc44058a4e 0xf0e36785a50786 0x10463ed85b71175 0x223c20887d31111) (w 0x1b3c03d83ff0aee 0x156c42f855910da 0x106445c88948833 0x1066224855b10be))) (q (q (w 0x32344c58e55112d 0x353426a88951dbe 0x217c2ac886d099e 0x106620c84490ab6) (w 0x30fa1e1c2750785 0x10642b2441d81ee 0x18c44744198892 0x225c31883510bde)) (q (w 0x1b3c2b28a5b0886 0x217c6a6855910da 0x2fdc0f882770ab6 0x5c420c876d00f6) (w 0x185436884190eda 0xb0c471407b80f6 0x1a5411383d109b6 0xd4220cc37b0d32)))))) (q (q (q (q (q (w 0x110c38442eb85d6 0x13b611b87968943 0x2c2a167c629059d 0xcf226cc30d09b2) (w 0x6fc12e8ddf09da 0x185c2d444ed8c36 0xa1c22e86468b33 0x1cf439f86d30e1e)) (q (w 0x8ac0ec85f90cd6 0x93c1e7805d004e 0x175c20a8a4d04aa 0xc9c319405d8ad2) (w 0x117667c8a38850f 0x2e6a2d4c96f06f5 0x26a22eac34f1632 0x17bc0d045f386d2))) (q (q (w 0x133c2648d368343 0x14a429587c88bf3 0x14ac222855e8c4f 0x316c123832a8abf) (w 0x30cc03d46918516 0xe441c685308ddb 0x1cf60af89548e57 0x1db67bc85dd1115)) (q (w 0x474026803300a5 0x30bc0b5404d898a 0x162476c40538ab6 0x1e3e2ad84c6898b) (w 0x2223cbc8c500f5 0x3d0a044c813165a 0x196c03d47ad9816 0x1f7648e807a8cb7)))) (q (q (q (w 0x168a3fec6371bad 0x3be4010481596ee 0x212646c807a9057 0x1ea425c1651aa9) (w 0x194c03d485f9ac2 0x21b658a807a8ca7 0x21ee4488cdb10dd 0x190243ec5591971)) (q (w 0xfdc2e889d50d5a 0x22262ac8d308d5b 0x1ea447cae700f5 0x29c5d1489591ca) (w 0x18a457240a78fb6 0x30b43428481074a 0x1b3c0048d030382 0x96a240c5710ab6))) (q (q (w 0x8444bf8ae50c52 0xa843ef818d074a 0x15c436783710596 0x6de2ad8599036e) (w 0x326c23281e10639 0x2574362823b0c1a 0xe443678dc5127a 0x229211dc55b0b06)) (q (w 0x9c46d9425b8d9e 0xe9604985f48543 0x16822ccc57113dd 0x1ea2d0c4e3132e) (w 0xa6c03d447788ee 0xa7e14f807a8537 0x1ea306c67300f5 0x194403d46738cee))))) (q (q (q (q (w 0x195632a807a8ca3 0x1a0a2b8c57100f5 0x22f403d46778c6e 0x15de31b85768d07) (w 0x1ea157c637055d 0x19d403d466f8cde 0x11ce239807a8ceb 0x11fa23ac47500f5)) (q (w 0x193403d447f8c6e 0xa96152807a8c9b 0x1ea338c67100f5 0xa9c03d42a98552) (w 0x1a164dc807a854f 0x26422bac6370ae9 0x18dc4f048978c6e 0x22f64fd807a914b))) (q (q (w 0x1ea462c9e500f5 0x2dac03d48d99526 0x239656e807a91c7 0x2e4248ec9f900f5) (w 0x226c03d49258c6e 0x258631b8b069137 0x1ea4c5c63716fd 0x18dc4d9499195de)) (q (w 0x265e31b89f49327 0x1ea38ec71d00f5 0x1fac03d47df8fbe 0x26a631b8b1e8fd7) (w 0x1ea29fc53f00f5 0x18dc62749b39872 0x270e61a807a9373 0x1ea4e2c63716f9)))) (q (q (q (w 0x12e403d49d998fa 0x2786609807a8973 0x31924f2c6371879 0x334403d49f18c6e) (w 0x1a0631b868093e7 0x1ea487c90f00f5 0x228c03d49f59b76 0x27e66e5807a9147)) (q (w 0x1ea382c70500f5 0x18dc44249fb9b86 0x285e31b8db4910b 0x1ea513cdd300f5) (w 0x28b403d4a2f945e 0x290e584807a945b 0x35e253eccfb00f5 0x27fc03d4a938c6e))) (q (q (w 0x2aae71b807a93ff 0x1ea55cc6371939 0x2dec03d4add9c0a 0x2bbe616807a95cf) (w 0x1ea57fcdf300f5 0x28ec03d4ad795ae 0x2c1e713807a9477 0x1ea584ce2300f5)) (q (w 0x389403d4b139b82 0x1bd637a807a962b 0x1ea543ca8700f5 0x397403d4b199cc6) (w 0x2c7e767807a9637 0x1ea5a2c6371749 0x2d9c03d4b6b9e6e 0x2dde799807a96cf))))))) (q (q (q (q (q (q (w 0x36c25bdc6371af5 0x18dc7b14b7d8c6e 0x2e4631b8f5696ff 0x1b7a2e3c5c700f5) (w 0x18dc14046df8c6e 0x24ce31b89328503 0x100a50cc6371431 0x18dc11944038c6e)) (q (w 0x121631b84848467 0x1ea09cc6370271 0x2ec03d461f8c3e 0x436086807a8177) (w 0x1ea4ebc9d700f5 0x1b5403d407380e6 0xef61de807a8dab 0x1ea34ec69d00f5))) (q (q (w 0x23f403d46cd8d9a 0x11ae31b846a91fb 0x115a595c6371655 0x27a403d44578c6e) (w 0x85e31b821693d3 0x1ea574c63715d1 0x18dc5474ba59e62 0x2ef6751807a951f)) (q (w 0x1ea0f6c1ed00f5 0x57403d467d8cfa 0x245648a807a82bb 0x1ea5e9c637183d) (w 0x2f0c03d45198a32 0x36606c807a9787 0xb4a59fcb3f00f5 0x18dc2a642d38c6e)))) (q (q (q (w 0xcce199807a8a9b 0x1ea174c2e900f5 0x18dc6f441c7838e 0x10ae215807a97bb) (w 0x1ea2cdc59b00f5 0x173c03d42e785ce 0x171631b85c48b9f 0x2c32496c6371259)) (q (w 0x23ec03d4b0d8c6e 0x62e0c5807a91f7 0x177a01ec03d00f5 0x296403d45df8c6e) (w 0x148631b852094b3 0x1ea35ec6bd00f5 0x24c403d40cd819a 0x27be4f7807a9263))) (q (q (w 0x1ea311c62300f5 0x28c403d437186e2 0x17a62f4807a9463 0x1ea23dc47b00f5) (w 0x227403d409d813a 0xace159807a913b 0x1ea232c46500f5 0x18dc03e470b8e16)) (q (w 0x2dce31b8b7280fb 0x1ea334c66900f5 0x18dc2f545538aa6 0x18de501807a8bd7) (w 0x1ea120c24100f5 0x32c03d446f88de 0x280e5c9807a8197 0x1ea5c9cd8900f5))))) (q (q (q (q (w 0x3bdc03d40a7814e 0xaee15d807a97c7 0x1ea240c48100f5 0x8ec03d41b7836e) (w 0x1ee2cc807a8477 0x168a175c61105d5 0x1b3c3f18dc50b0a 0x81c0b282628b33)) (q (w 0x13125f3c1bf0d9e 0x156c2654bef840e 0x90e1fb824297f7 0x32e2601c55b19c9) (w 0x37ec3b84c0788ee 0x296c3c94c098bfa 0x304e60187b89823 0x21221fc3ad087d))) (q (q (w 0x186400380a30422 0x242c4848180810b 0x32aa484c55b19c6 0x24640df82110aee) (w 0x30560518615000e 0x1b2436386071abd 0x15a42e94c1b8332 0x307e26a886e8ba7)) (q (w 0x62a612c0631025 0x1ea20c5c3330eae 0x209a199c7ab1a5e 0x1eba614c8291a5e) (w 0x3c8c4014c2d9cee 0x1582619c829104e 0x1d1c2474c3599a6 0x30e61458faa986f)))) (q (q (q (w 0x206261dc1231929 0xab43cd4c3d94ae 0x30fe10185de855b 0x2e842f182af15b1) (w 0x203c4038b89132e 0x1a6c5b649978aae 0x265c1a386070d86 0x203c4038b89099e)) (q (w 0x265c51e880a932f 0x1e6c35f87d1099e 0x265e3cd84cf187a 0x203c274896f1615) (w 0x26a440b84cf100e 0x1f444cb82ad1032 0x2b66119880a932f 0x19aa5b6c803157e))) (q (q (w 0x30c2e9830504ce 0x116c408837b1892 0x200c1a687b70c0e 0x2db42bb8813081e) (w 0x1dec40c801d1c22 0x20643cd8b6d09de 0x2db600e89971c22 0x133c2b085271351)) (q (w 0x1a6c2e288d4987b 0x1b24361836f0462 0x292461e86011336 0x20644cb84cf16da) (w 0x15842978ad88b8b 0x2d7256cc79b099e 0x133c2b284430c2a 0x133c2b08ad90a4e)))))) (q (q (q (q (q (w 0x16a22e2c8190b8a 0x201c4078b8909d2 0x265c401879b069a 0x16a415685c48b53) (w 0x17161cf8f4e8b53 0x25824cbc52f1ddd 0x265c4b0ca0f0932 0x149c2d484f50fea)) (q (w 0x13d63cd852f1016 0x22c44088b2d0445 0x8440689610806 0x2d72111c6890b52) (w 0x88a201c93f0c22 0x203422387250e72 0x100c29a8539100a 0x133c2b2844309ea))) (q (q (w 0x149c3cd852f1016 0x202c2ac880f100e 0x88e578879b0a5e 0x100e28e84991325) (w 0x88e11182ad1031 0xab604d809f0f71 0xcaa218c6130861 0xdec17f849982a6)) (q (w 0x110c7058a83065a 0x39ec1a387130462 0x13d633786c91b7a 0x1141be8d9f1cf1) (w 0x21fc3f087af0ede 0x14762b084d5109a 0x124421081570da9 0xe6c3668c450a9e)))) (q (q (q (w 0x1f8c309800d0716 0x2cec207851c82af 0x9c470485b90756 0xc24010826504f2) (w 0x87c33a8157021a 0x1f8c27a87c50a4e 0x9fc2c486730862 0x55e32d866f0c26)) (q (w 0x108658a8b070c55 0x3c9c2b284491d79 0x11243b6443189aa 0x2d641eb84310ede) (w 0x1b1432e84210042 0x9e41388237003a 0x182416a8cf907ca 0x10860cb88f30a4e))) (q (q (w 0x1ebc6248c871059 0x99478f82371d06 0x149c0cb818f032a 0x3de477044318a8e) (w 0x16b477c44f58ede 0x222c27a84510c6a 0x185416a80210ffe 0x3a0c30483e50c26)) (q (w 0x149c16a80210862 0x321a218c19711e6 0x18d43e28aef1e3e 0x2c1c38286ed0192) (w 0x156c23b89bd162a 0xb5447984210862 0x18240cb818f032a 0x1aec36644218a86))))) (q (q (q (q (w 0xb54210838f071a 0x2bbc05d851e8843 0x135417f86968863 0x67a27ac2d50042) (w 0x2c0c582837b1426 0x222c70f882d12ca 0x213443f87e11122 0x7401084f505aa)) (q (w 0x10c423b82d5197e 0xd6c367861119f2 0x39ec5dc865d068e 0x1084364823705aa) (w 0x10862ac8ac30c12 0x10c62e08b490c69 0x150c0ae82370fae 0x108435e866f14fa))) (q (q (w 0x23ca210c609032e 0x8dc30481970862 0x47c43e44318b9a 0xe3c009881d1346) (w 0xd9c2ba8e0b0862 0x234c2e683471c36 0x346c5af44318842 0xe5c37887230e6e)) (q (w 0xf443208b110916 0x210c2b185690ac2 0xe0441e8a9b159e 0xbdc5c6448b8d12) (w 0x18d478f82390d4e 0x63c0ca85630886 0x7211cc5c1032e 0x13d613282711862)))) (q (q (q (w 0x1974245823911e5 0x65c27f85270862 0x149c57884210c12 0x11462288baa8863) (w 0x2074291811f1345 0x190a245c38f071a 0x2c84526837b05ae 0x3c72291c8271052)) (q (w 0xa2c4d18645023e 0x1974389841f0a46 0x122c2e087d70b5a 0x386c11885751c16) (w 0x39ec30486c9068e 0x10c45dc81970842 0x47c22a8c1c883f 0x30cc14589a30c8a))) (q (q (w 0x107c3678615003a 0x65c16a85ad0b82 0x15d4705848b0cba 0xd1c5dc8e1b0462) (w 0x10c473d86090d92 0x2e0c07e441f8842 0x1d72291c28b06fa 0x185400e8523135e)) (q (w 0x107c31a862d15a6 0x19e42ba8e0b0916 0xd1c70d82370462 0x10c43648e7b1772) (w 0x107e2108609032e 0x221a218c2ab06f5 0xcac5c18971010e 0x286400e84310516)))))))) (q (q (q (q (q (q (q (w 0xd1c16a8575197e 0x108420f8a1706ce 0xdb450b408786b2 0x6541b387fc883f) (w 0x122e5c18a948843 0x36f2291c5c108a1 0x18240cb85231676 0x15a414586428a6b)) (q (w 0x2a6c5678843103a 0x9c470645398c12 0x8e22d4c18f163a 0xa542eb42398c12) (w 0xfdc5e78569023e 0x2b3c4218539055e 0x8e459d8017106e 0xb543ed86c50cba))) (q (q (w 0x182453e8197032a 0x36f4293808706da 0xa562218a4a8473 0x149c5788dbd0472) (w 0x117c32242399b7a 0x20b459e888a8a73 0x107e11c841e8ceb 0x149c741810d0041)) (q (w 0xdb4304841f0d92 0x20aa36ac2d5010e 0xb54228810d0b5a 0xbe459e820088a3) (w 0x1dbc4a3826b1b3e 0x222c75584511d92 0x21fc3f0884f1122 0x1aac65f801d0daa)))) (q (q (q (w 0x21c10f819705aa 0x1b241598239029a 0x11461b68609083e 0x55a36acb5907ad) (w 0x21c16a8391071e 0x18241b6841f0d8a 0x55c36a8eaa82af 0x149c159819708a2)) (q (w 0x18241b6841f0d92 0x26045e8876e82af 0x55c175826504f2 0x1b242938239032e) (w 0x21ba0abc60906da 0x3ebc3d74239985a 0x107e2b188b906db 0x11463d589571051))) (q (q (w 0x123a36ac34d1345 0x1b743a3873b0d52 0x1aa617c82fb0dde 0x746058249076d) (w 0x1b2418485270c2a 0x2d841bf837b068e 0x1eec41488210d52 0x1aac40e88231036)) (q (w 0x1bc60438609043e 0x69c391c2691221 0x1854101822c8e6f 0x25b439b476d831e) (w 0x2d843b6801d034e 0x1cde10f82d506fe 0x1cdc35482d712d9 0x1974321817d0506))))) (q (q (q (q (w 0x1aac37883670d8a 0x2202378c609043e 0x13d43b547298e52 0x211c3048309170e) (w 0x1a6c47c83fc89eb 0x93c07e85c10e6f 0x177c53d81f10042 0x740d384f50d9e)) (q (w 0x2ce4293865d0cf2 0x21ac1b386c90d8a 0x1bc42b48b21108e 0x1ca4344860905aa) (w 0x2aba07ec0870aea 0x182450b84210556 0x18d439b802089eb 0x1b3c2918ad314f6))) (q (q (w 0x2d844a383090ed2 0x149c4348843032e 0x1b1433c865d0d92 0x82291c3670c12) (w 0x275422a891b166e 0x148c17e878b10d2 0x1b2459c8527003a 0x209c443884306ce)) (q (w 0xb5427a872901fa 0x3f62ba80870c12 0x13d67ca86d50f51 0x21947058c790d51) (w 0xbfc091817b03e2 0xd344ab89a30656 0xa2c2ba821f0d56 0x21c0ab80fd09ea)))) (q (q (q (w 0x177e2b487aa8a47 0x1b1432e8729089d 0x177c354444f8c12 0x8c41bd8e0b05fe) (w 0x1e543d3844f068e 0x3f414584f50a46 0x55c10f86ab0aea 0x39a42d340fd810e)) (q (w 0x16a2227c37b06fa 0x1b1450b865d16aa 0x292c36144f58c12 0x110c2b386430cba) (w 0x169e17f86948a47 0x54c5258bb90cba 0x110c2d685231c16 0x1c4c4d1832b0c5a))) (q (q (w 0xd1c70d82370462 0xb54191828b09ea 0x54e07e86130c12 0x15dc5a787f90d91) (w 0x65c2d485b71c36 0x48c43744f58c12 0xd1c0a984308a47 0x55c27a8421142e)) (q (w 0xb5430480fd010e 0x54e29187ae81fb 0x33e42b084cf10d9 0x149c33781370843) (w 0x54a09bc6090d7a 0x21c16a813708ce 0x54e19180fd02ae 0x18444a1896906f5)))))) (q (q (q (q (q (w 0xd6e65f835b003a 0x158c2d38faf089d 0x16b40ab808705aa 0x184c31884430c5a) (w 0x54e304815306b6 0x29f419184210e25 0x1af4293866f0c12 0xb540a986bd052a)) (q (w 0x3df20a9cae301fa 0x24742e4854f15c6 0x39ec21842958ff2 0xb543098cf9052a) (w 0x3f40ab8087031e 0x29742d3429582a6 0x39ec364882d046e 0x2d8452e435b8c12))) (q (q (w 0xb5441682ab0b4e 0x153c57189848557 0xaac1b386c50946 0xd6c0ab80870c12) (w 0x820a9c153052a 0x4da14ac10d0a3a 0x54c53e8367046e 0x54e07e860905aa)) (q (w 0x84155c443083d 0x1fe40c78d09021a 0x1b0c2e6823702ae 0x54c32e80870c12) (w 0x8dc09b82d501fa 0x54c32e85cd06ce 0xa5209bc0fd05aa 0x9942078527043e)))) (q (q (q (w 0x1094684827905aa 0x63c36284a30a9e 0x55c36480870ff2 0x182409b834714fa) (w 0x9a41bc408781fa 0xcf44ad834705f6 0x7c413f8283051a 0x54e2de8914826f)) (q (w 0x2c220abc3dd1895 0x26cc37680bb0192 0x205c4b786968177 0x201c26784e91712) (w 0x1d5c40787050cba 0x3262ad84771382 0x11243ad8ead0165 0x1c40358563101e))) (q (q (w 0x27e444d87b907c2 0xeac2938b070192 0x22f428f86851382 0x270c23b855b100e) (w 0x1d5c05d86ed0552 0x11dc03f406b901e 0x1aa064c80f0176 0x27e41de87b91552)) (q (w 0x156c40389c11712 0x2ec37682a908ee 0x51405d406b901e 0x1f444fc4295901e) (w 0x1ee457f8a0286b7 0x1bb4154806b06b6 0xa5448e880f0176 0x1c6a035c45d0192))))) (q (q (q (q (w 0xe8445140c987b2 0xaa630987c2852b 0x191419682c30cd9 0x2fa21adc28f024a) (w 0x88e11184cf02de 0x2a321dec69f112d 0x1e6a1f0c3a30b0a 0x10867778a1b1cee)) (q (w 0x10c67a18ec31bf9 0x281a227cbd10ec5 0x2cbc438886f0606 0xb64322445d81ca) (w 0x117c597865f140e 0x1dec3c287930f22 0x117476d8eee85b3 0x128e0108d4105b2))) (q (q (w 0x13a67778f5b1031 0x1e143be852f1875 0x3f464744f58ee6 0x3474414451d9006) (w 0x2804168852713aa 0xa842bb4523859a 0x147464781bf07d6 0x208422f814f0a46)) (q (w 0x7842ad80e30ab2 0x20b440f8a06829f 0xf0c18c8c8e87d7 0x275441483ff07d6) (w 0x7840a7882f0a5a 0x1b3c410877d08be 0x156c07182f70ab2 0x39c0748a0a829f)))) (q (q (q (w 0x16645f3857687d7 0x3dc0df88f11956 0x156c367898b0626 0x2bf4283451d83c2) (w 0x4940748661166a 0x117c64a82df0c8a 0x226426a85238516 0xffc1e187e70632)) (q (w 0x220c3f282f70d9e 0x153e22f89d51126 0x206228ec30f0a39 0x153a28ec51d1992) (w 0x15642ad81e11982 0x156c071851d1992 0x14745cd88708a3b 0x1e4a28ec2f70ab2))) (q (q (w 0x53c17b851d1736 0x1c242bb88ba8a3b 0x9942a7c5b705d6 0x1e241bd837f068e) (w 0x15da2d3c2f70d9e 0x98412e8e53040e 0x316c210425d8d9e 0x324c0b6825d033a)) (q (w 0x23dc0f0855b0d9e 0xbdc18b8b61068e 0xbdc1bd831b0632 0x153c70d8ba284c3) (w 0x9842d344219afa 0x53e28e814f0ab6 0x9860df825d1925 0x1ff22a7c6cf0626))))))) (w 0x7ac60b8d150bc2 0x1b3c47b854f063e 0x252c0b6836e8a9f 0xb4f))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,107212048482320),(14,1425454),(15,136127736052550021139351646821938815442958),(16,14362787926),(22,517972787127312410),(24,109962371203209),(26,67103352950421348783612042),(29,1103488573884522677),(30,896319142465953906),(32,70730204047590304023756826),(33,139103993299125),(34,15052993573043837698114),(36,13318999609771288756258),(37,1035949972367917177),(38,36890458415883496521294012752573137040),(39,9150621010532305682566),(40,1121499123834839191),(41,1035946125889323158),(42,128103306305670),(45,136123914136696357036982884273683326713862),(46,1382802750310584181911351040286974821047517218),(49,59380809293866),(51,774704908217745549),(53,986406528108871734),(54,1035949974918717653),(57,846779546564911218),(58,517972787932651562),(61,1121525515335147634),(62,70730646931578211273465906),(63,120960977617083),(64,9334975841487306236045),(65,1121500223413608621),(66,1058472368484507787),(67,16979959863),(68,70730646931614495156912170),(78,5132014196880713635240889820708978),(83,75264155693712196194599026),(84,14295900304),(85,3154321425),(90,121510397894811),(93,68917110632761708053446770),(95,282280555386464868729455443995),(96,116010826260627),(97,3154452505),(98,954879131560116373),(99,9335151500564874297500),(100,2150183034105780239313138489016386),(101,8338910223695779127410),(102,1139547605325471858),(103,569517707998417786829486104726),(107,527418073891008798754985894024),(108,131404190359666),(109,66527366406166),(113,14362820694),(122,999895334879699079),(125,824256600088977543),(126,139099831689271),(130,8486502191233452327059),(134,121510666362994),(137,1139531665628430507),(138,76171514118675878886400139),(139,68726725247035),(140,1117010365533347869),(153,7896048723000072126550),(154,31737992514565309171515449),(155,31073037143526222459004932275598352390),(156,66195625441946407068024947),(163,8634076146022420430995),(165,1062978719843836079),(167,75264155671177703839391768),(168,103916131229862),(169,9335174024612338540658),(170,56630687752217),(171,1071983719471456422),(173,76473745506026091659526317),(174,16376160370),(176,702640715096104976),(185,1135026963066052688),(187,80273610948643),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,9187532510879211233394),(198,873797843311214726),(205,1837537374155505730),(207,960671695807917995167299452962),(208,1067411941666283567),(212,71939757254718454488228009),(214,96218408689806),(215,10847144907794660253702),(216,16949685328359529442341665865445228578),(218,16617195864489124568339110882378334214),(219,319904143356848196925042927352352385056882),(226,819750800968704134),(227,1099002568859426930),(228,1035923583082487942),(229,1035927981128999046),(230,626468995025182371654363488401),(233,102158438020457321854566470),(234,108807751447820059793752134),(240,14966702233),(245,1040455773703315625),(246,5050884560279532621497785340199026),(247,136904701657254),(249,950361788171845811),(251,544965794031935510),(255,123617277191998415179104281),(256,2515266397298923014271456770277404),(265,129205234262155),(266,837765199746654346),(267,579423041849184350846082965619),(268,1053937981860438154),(269,986391134678147211),(270,1053944579064422538),(272,1837523629655998489),(273,119309226369078),(274,110016824859400576166346795),(276,6107562013),(278,71939572589096243238879400),(281,1139547059865100403),(284,9150566931048665071675),(285,42041886290872627686137295575790714994),(286,9335079442970366541992),(288,76473745587108477003858034),(289,9298212941230567546955),(293,130845172359183),(294,71032915316057643790270639),(301,8523400165387843002538),(302,571995703660288395880869183603),(304,323987199392053282237348528424827472904307),(313,8781474434036165386382),(320,6863017558368448749683),(323,71939720280147920852213929),(328,9335110971466964222126),(329,78621994311760),(330,8671014676764995264626),(332,968375087236817043),(333,100617462112370),(335,102816485367922),(336,129204361732262),(338,102816619585650),(339,100617327632498),(340,1121523315976642774),(341,1117012568382341207),(342,819735406262214710),(343,819754100241612915),(344,8486484141646006648919),(345,1139527816330846322),(346,9187537022175688433839),(349,824258247879999602),(351,136128234695661932878741025752085136908314),(352,4462655056206179551408873255616652),(359,8744806156107557232810),(361,8670811987839701573747),(364,5111781304272878963901548773171224),(371,842273745968218226),(372,75264155689190452209442930),(373,1139539913643360432),(376,9150566931050275725393),(384,309515235402075895101768572954),(388,9335124487763740033200),(389,986406528176316550),(403,71939720392737911536476329),(409,70730646652354481600380956),(413,76473192009125538680750227),(424,139103993200816),(428,1892571),(429,7545363417960181921466131981754387),(438,1117012564825276509),(440,71032915302544093578911858),(441,76473561164692741804105885),(459,14794739153262386675778),(466,8486322008206566809615),(472,517946396431958042),(475,2332742054721878788405403396096014),(476,67103352950389460999487511),(477,12027736550504988753992),(478,1103501218133999731),(481,8671010168767321071785),(482,117661167575174),(483,8634112174271494750222),(484,8634076146574324023435),(486,15704358979),(490,1121496924475826326),(491,129757875929289),(492,6241755206),(495,94015425626203),(496,1071983720276967638),(498,130857723044016),(499,8781442904988805308550),(501,2028466291749552949036882686394391),(502,8670974137219241312424),(503,626466576767516608342412034198),(508,247615514129579596624601300998),(509,623997044213797790079557959852),(510,8597218688323234226386),(511,1071985918561607853),(513,67103500542411981167607923),(514,1139477232420061240),(515,9187518997881372934296),(516,71939794188740649901441162),(517,128656552321162),(518,76473339799275652972757172),(520,9187550532427432247469),(524,20106683054458123760519791090359140386),(525,1116994972370288697),(526,1040432681274695833),(527,1117012564825006160),(528,5132066195803046363337332163412083),(529,8486493186235368398982),(532,139100771664029),(533,42041886263639155932326145372989120626),(535,119311374590104),(536,579421831484329543980852936791),(537,139100771729565),(543,13354803214),(549,4766935776681871868239871544254632),(550,8043613682685285965914),(551,119856431857754),(552,1053944577855930424),(553,121510062260368),(555,1044962120431878259),(557,9187541525228177244334),(558,623996741243946144036853047321),(562,5132066192780362879432480383238258),(563,8120664119),(564,74961813355662319786721432),(565,9298280536464919519347),(567,1121522765482598514),(568,8191327264458348347539),(569,120410819158130),(570,117112149532786),(571,120410953375858),(573,1017931725836279922),(574,9150458859502760444038),(575,981902380739747955),(576,4766938252561950457015919296176242),(577,8486466123397393989648),(578,569519521498012310903213572211),(579,842273747377692807),(580,76170517976490847184847002),(581,579421830598381365356782805019),(583,112434676557185976996626482),(584,1026919683100909743),(586,120960977617050),(588,614088988508725332521232252955),(590,684626314170916880),(592,136904701247569),(593,623996741428877524811176411251),(594,4827792910523117849955081175556268),(595,623997044213626647795622838441),(604,9187577556224219463794),(605,100617193595030),(607,563013181447299101),(609,15052993573043099418649),(610,134702188298408),(612,9187523502580377649304),(620,1139531660124676121),(626,2434136767347830231678982132613144),(628,9298163415927914676249),(630,69823841746828046554751146),(634,65893320060437822446428184),(636,136354006220952),(637,2515318406800537372743199611224130),(641,128108541304966),(642,8191327264458348617875),(647,1121499123901980838),(648,139102986346675),(652,8338932741693915963506),(654,76170850035888675720421400),(656,67103463626397585247453299),(657,164715775270642393320651269624167450206242),(664,1058470170803527855),(666,9335174004268487385233),(668,522480784801194034),(670,517963990765346838),(671,76472897018866140112707698),(672,8191340741713736687638),(676,4612167936026800947247),(677,9187505488183814619320),(678,9335074925077691965555),(679,23112760247157483797596138474612856374200015986803),(680,517970588104056854),(681,8191340775807120490610),(687,6107627597),(693,194620672491619),(694,194621209362531),(695,194621209395299),(696,129208120270962),(697,71939757254709658328088714),(698,15436898419),(699,15705333875),(710,579418808948415062281202778248),(716,69823694141348060060778662),(717,56524034345510701504708722),(718,745549),(720,1139514067938369561),(722,1040455773099253929),(723,74960374523138118774063257),(728,96218878656654),(729,1621353597059530792),(730,1621361843598065704),(738,136354006147224),(739,626472923849565622568469332082),(743,6936818045460558168178),(745,517973337956999210),(746,1121515062860415035),(748,7158178969948368552070),(749,1044957720841920654),(750,56630687957006),(753,990912328974688403),(756,1139547609419292786),(757,1058456974717698163),(758,8781708649256550039720),(761,1139531664554434669),(762,8486322008206566809616),(763,1139531114798792861),(764,8560108997702591389783),(766,1135035763588563019),(770,8781708637711677890730),(773,136903157735593),(774,136905640812658),(775,1071984268623077521),(782,1135011022027235484),(783,968376736503914610),(784,1121499123834757255),(785,626472923923406661850783613042),(787,14315123812294747291714),(791,5132029044302060292531397067882630),(795,623996741539576004203577925746),(796,130304208887976),(799,4243233067748024541226),(804,68916852234211894783967389),(805,1135026962529230864),(806,134704335839346),(807,8781677102617205268619),(808,134155586912370),(809,134155586650226),(810,134154512908402),(811,1121523313090666662),(812,1135026965079326774),(813,124258908258418),(818,100617059377291),(820,1139547609688113266),(821,37480722140563735033741346),(823,139104933027954),(824,136905641074802),(825,139104664068210),(826,614087779582905743730312347695),(827,1117027411990839411),(830,1139547610090717298),(831,120960977551547),(832,9150688572223633391731),(833,7158178972145177116786),(834,986406529451376754),(835,1135043461982617780),(838,1515697),(840,34758831188952601950822447),(841,544998780521848870),(846,4464625533376749035558),(852,20605468108575976795742621877712289826),(854,4612203991214985011282),(855,11745468555),(861,120410617757883),(862,1139547609687761010),(863,1761455),(869,76473708738656327737770163),(870,107214867447922),(873,14351864145614343323654),(875,2312442301262406305528384630046738),(876,14942159955973048975366),(877,14315123789751604543522),(878,15089887040847405711394),(879,8523233532751855820915),(880,8191327264457341853834),(881,3186959),(882,3186967),(883,563016481593065501),(884,3350807),(885,3318043),(887,14794739135668052885538),(889,3187043),(890,1139547609419415666),(891,3186983),(892,8389599285),(893,1121524411998199942),(894,140212951860149181358312424294993061101578),(895,66526628208720),(896,963869287847886934),(897,14352080331592878678034),(898,1099002568590942322),(899,3350845),(900,136904701509808),(901,71032915325061543570718834),(902,3187015),(903,14647165200672710262850),(904,68727597391927),(906,15052993570294320398402),(907,3318099),(908,1139547610426310869),(909,2150183033198864495656684560629826),(910,76473745596115128382193778),(911,15052993575241854238749),(912,3187027),(913,19940509272580542673949471754703650850),(914,14942313105852063088706),(915,15906463915),(917,129205704024239),(918,80273610948709),(919,1035908187906162790),(920,1121508470421790873),(926,122608097370293),(930,702641815480746012),(934,1116972981198831736),(935,1053922586415644778),(936,1121523313359052973),(939,15705358563),(940,7545932871587363591546438876299346),(947,9335079425928473149594),(955,684627416971264024),(956,1058468521938624657),(967,118761685926038),(971,9298276030114432434290),(972,97318255058982),(982,65893098771575327525978154),(985,47834259185689),(986,616566079210716153310124294297),(988,819735405792378934),(990,837749804301860922),(993,9187550532427432272086),(994,136355885326525),(996,14315123807345938333762),(998,981864992377716826),(1000,1810649),(1001,481941791085092944),(1005,136904701509805),(1006,1103481422830567538),(1007,9003029041347177382002),(1011,1135006073687965820),(1012,1121523865061097589),(1013,1121515066753458290),(1015,68916963058801972490772634),(1019,563016481593065532),(1020,121510666248348),(1021,2312442300960211771139970346336296),(1022,9335169523759611019379),(1024,76171514168239666928992430),(1028,8486502191785355919560),(1034,71939646596776408078753966),(1039,1117010367815032890),(1055,8781695141208057913558),(1060,1139547609016713330),(1061,1071984819385524393),(1068,9335115465721481019580),(1071,9298276030114096889970),(1078,75264635300050911911919730),(1085,9150639022727563444238),(1086,1053962723422060682),(1088,1139539913509388492),(1090,1135043460908097651),(1092,1794223),(1095,842266599142613106),(1098,1035946121862733938),(1102,8670811988390866919538),(1103,1117019161626460249),(1104,1117012018828288152),(1106,9298280537014675341427),(1107,9298212934635577892911),(1108,129757339058345),(1109,1058448728514674830),(1110,463901001410535466),(1111,828762948495417479),(1112,136905037242576),(1113,130857723322563),(1114,76473229087283263336513681),(1115,9298212975317508390938),(1116,8120885328),(1117,8781695141208057888977),(1119,118209782169742),(1120,66524144877606),(1121,68723436617776),(1122,842273746773524594),(1123,999917328803635350),(1124,71939498793112199188775054),(1125,127555094290541),(1126,129204361732235),(1127,136354274656408),(1128,8389353489),(1129,139104596893867),(1130,139103993397456),(1131,1121523864993988761),(1132,1121511768218574962),(1133,1139541563380875466),(1134,1139513522008596634),(1135,963850593868234838),(1136,1134987379708313724),(1137,1139534964968824946),(1138,101167351881842),(1139,1026942225639629000),(1140,9298140883638609731611),(1141,16980418780),(1142,31738066224962816346259490),(1143,71032804491454371071328398),(1144,1040432131183337622),(1145,9335079443522806939842),(1146,1117010367546597430),(1147,16980418748),(1149,15369388146),(1150,563012631691485213),(1151,999919526350078094),(1152,1121524965713928361),(1153,1134986279256670255),(1154,102814740168794),(1155,8781708627814328426662),(1156,7932888173449453944978),(1157,122060220686486),(1158,129205167079563),(1159,1139547610090455154),(1160,2434144198313054525625848377425954),(1161,1135044010932404326),(1162,1139547610493419634),(1163,1121524414682021974),(1164,1040432130981970062),(1166,124259646742642),(1167,138550948626493),(1168,8389001245),(1169,1035930179346415677),(1170,76171514154727218444173427),(1171,14563647579),(1172,1135035759427665981),(1173,130857387450534),(1174,6899902032168378056819),(1175,1058448728581857422),(1176,1139531664151781490),(1177,67103463626389338171990131),(1178,9150657047029060337832),(1179,16711983288),(1180,463901001343385614),(1181,842274297670213779),(1182,1139535512979595432),(1184,18943527329466054829178639826301567016),(1185,481918149437284378),(1186,623996741834705879037878665263),(1187,3758481425),(1188,1135043460169924701),(1190,833263249520951440),(1191,8486484158686758821927),(1192,753741),(1193,1135037413930401964),(1194,102816753819802),(1195,3959881757),(1196,31738066224962816346284066),(1197,2170465435547780508135207559380998),(1198,9335151504415446753448),(1199,981883686692724826),(1201,8781713157803979694253),(1202,481917598876090382),(1203,6789226060327208894534),(1205,71939720181062681064751242),(1207,136351656902713),(1208,9150639005139001606187),(1209,8191327264457341984921),(1210,614088687900863194306736136360),(1211,463901551636111382),(1212,122056126611479),(1213,463924642386993199),(1214,1071985919098314891),(1215,1071985919098216587),(1216,8120623152),(1217,623992508823026389118934704154),(1219,9187519002281500024982),(1220,139104597401820),(1221,1040433780785995891),(1222,517967838720778295),(1223,626466576841461225469628711106),(1224,626472923923375135006473601138),(1226,463901001410535438),(1228,1121496924475957398),(1229,139104060407989),(1230,8781492448434943377550),(1231,1135024764311765072),(1232,1040455772025577647),(1233,517946946456313882),(1234,76171514118679727244124305),(1235,517972787932512298),(1236,1139547059932209267),(1237,76171108222733017452322904),(1238,1071983718196101225),(1240,122060489121946),(1242,9335052420824390131869),(1243,136903694672041),(1244,569508639874179046496250413171),(1245,999917328870465671),(1246,68916963067816319242567830),(1247,999917328870744214),(1248,999919527894032538),(1249,1017933926738862194),(1250,6863013045421294633075),(1251,851282596235452572),(1252,5387097863744825712655),(1253,136351858401432),(1254,4612231017210057261081),(1255,8486322012607365177426),(1256,7932942225992777425031),(1257,824258249557745814),(1258,58830046847058),(1259,559616001109942325397215953010),(1260,9335174021861613166706),(1261,8486326530506415587462),(1262,2028404386284037923462673126735878),(1263,1121530462600822953),(1264,1121520564580032626),(1265,9597173830),(1266,6899902034917157068915),(1267,9187577528178417647654),(1268,842273747041992818),(1269,129757941997617),(1270,102265117949968),(1271,1121525514999603314),(1272,569508639874179046496250486899),(1273,616562452064250361556197621874),(1274,76171477238698530483658866),(1275,517963990765748250),(1277,69520134538887693547716722),(1278,136905573990569),(1279,1139534962686836850),(1280,139102986379445),(1282,8412544060559849750675),(1284,68725584314442),(1285,247615514018863101733507317766),(1286,1071983718934585510),(1287,8634076146574324023500),(1288,8389066781),(1290,120409141239986),(1291,1139547057784463475),(1292,76473708734156024967446643),(1294,1139547609688113333),(1295,2028466291749516060052333485178886),(1296,130853695725649),(1297,1071971068644352025),(1298,75264413876067235104424109),(1299,842274297670066290),(1300,68916704768357243251392650),(1301,68725584248858),(1302,846779546565165170),(1303,1099002566443196530),(1304,70729097265501268822294642),(1305,8228121656369522008233),(1306,47833453879321),(1307,544983388365709337),(1308,1949915),(1309,8670816494190054449266),(1310,6107627549),(1311,76472970648196653763477643),(1312,127008761110697),(1313,842274297670320242),(1314,1117021362663014448),(1315,100616656593031),(1316,1810520),(1317,1810512),(1318,517972787999858726),(1319,981868287690743863),(1320,56630755123222),(1321,463919145969704985),(1322,68727262249051),(1323,8389328925),(1324,1121520566325100658),(1325,8389353560),(1327,9150566962936650039386),(1328,109413756493959),(1329,14026358854),(1330,1121523865061089449),(1331,2454431560583041301546289728946210),(1332,999917878962176135),(1333,1121530462130856089),(1334,8633923006042299809964),(1335,66524144853009),(1336,8389091376),(1337,8486331036855090659496),(1338,56630755123282),(1339,9187505471138766872729),(1340,1925342),(1342,1139547610761625714),(1343,32438411829274),(1344,1139547610426310825),(1346,138553096110168),(1347,1121520564311597170),(1348,1777744),(1349,15772475614),(1350,8781695141208057888968),(1351,6936818046562150465651),(1352,136905574113496),(1353,606657721495842504986537869427),(1355,614085362801592058547415859383),(1356,1035943925054292115),(1357,16711999683),(1358,57181517660247),(1359,9150404799263056519191),(1360,1925339),(1361,75264635282036515348824258),(1362,136901546647641),(1363,1121530461929537689),(1365,138555109695602),(1366,1712216),(1367,1548344),(1368,67101803149186385772101766),(1369,117570471157442691406618630),(1370,123615616849935886723506194),(1371,3691380761),(1372,76473708626048742719709299),(1373,8633918497494601515146),(1374,1053958323832209555),(1375,50031738830877),(1376,119857237590104),(1377,1892574),(1378,68915671624572380950765718),(1379,136347495137296),(1380,15089999657227509891106),(1381,1121527163596177577),(1382,124806851911818),(1384,1053937981860438159),(1385,1026937277300359313),(1386,9335079424828693086347),(1387,53801811172330366824841242),(1389,981886983818403975),(1390,1139547610493157490),(1391,75264635322574957228515506),(1392,100615380738099),(1393,1450044),(1394,8781713157805590659276),(1395,1121511768487010418),(1396,579423041849184339849221587059),(1397,9187550532427432247496),(1398,56630217678855),(1399,8338874179505261527154),(1400,1777756),(1401,4243233078744281964594),(1402,1071985919098699885),(1403,70730646787499302584705038),(1404,9150404814659709632569),(1405,702645112874147868),(1407,986406527370879090),(1408,1135044009792184435),(1409,463903200903553035),(1410,391845606865551379),(1411,986406529921523826),(1412,8412701704137785655410),(1413,1139531660124684344),(1414,981904029939548275),(1415,136905572950073),(1416,58830449418317),(1417,9003065053099081228402),(1419,136903694680181),(1420,8338910223695174844530),(1421,9187537021625127215218),(1422,136905037242544),(1423,539806541559686229030786383986),(1424,8634112156672665083962),(1425,517970588104065111),(1426,1139539913509413082),(1427,134697892593714),(1428,1121523315305160857),(1429,837770147146031219),(1430,8634112154473641828406),(1431,517963990832963606),(1432,1548473),(1433,8412683683694915371161),(1434,517963990832963654),(1436,873801694353678509),(1437,9335079443521531822237),(1438,3948067134974747607087),(1439,115461405974642),(1440,1139547609419415733),(1441,1139547609687883957),(1442,6936818044912748806259),(1443,127007083331729),(1444,626472924513747514806054297794),(1445,68727262109756),(1446,122105197364106410166902818),(1447,9335110974768116465852),(1448,127008761372873),(1449,130849199431761),(1451,69521425950599285541626006),(1452,1712220),(1453,120960977551514),(1455,102158511920029105136517204),(1456,1450040),(1457,48384350699527),(1458,1135033560404377661),(1459,1058472919582482546),(1460,1139531664017686696),(1461,124257498996850),(1463,129207784661197),(1464,15973703895),(1465,119861129666661),(1466,66526292623430),(1467,8412719699296049758322),(1468,139104597278925),(1469,569508639911113083534869594227),(1470,74962440720620453369135219),(1471,569516196250901509626647462003),(1472,32438747373585),(1473,481918149437308975),(1474,1515568),(1475,9187550521979923964049),(1476,9187505488733838868674),(1477,136904768463029),(1479,9187505488733100589209),(1480,6973707030560253460595),(1481,100616455217266),(1482,15772475607),(1483,127007553093801),(1484,1116979029653635192),(1485,8389091384),(1486,1139547610493149365),(1487,1139539913106481325),(1488,1139547609687875765),(1489,9187519005577685860520),(1490,68916815462319288170643570),(1491,8633778846318163804219),(1492,968376736504135827),(1494,102816619602077),(1495,127557107556497),(1496,102264849793082),(1497,1121523315305275561),(1498,1121530462600896681),(1499,6715308475241908609047),(1500,139104597278893),(1501,15704219683),(1502,76473745587107379573063794),(1503,5839126553),(1504,819741454247182390),(1505,846779546565034098),(1506,119856431841361),(1507,648596970684858415),(1508,1116992773280178230),(1509,1058448728716075162),(1510,1135043455740772441),(1511,58830046847002),(1512,753681),(1513,1103481976277581939),(1514,8120664089),(1515,8389361717),(1516,14315123789751940145186),(1517,1639378441399312428),(1518,9298280537012527595635),(1519,3959857177),(1520,14905419600110645796898),(1521,1121515066619011186),(1522,102816485294234),(1525,1139531114798727325),(1526,50033282228250),(1527,9039963040448148496552),(1528,6899884008966661201934),(1529,941364485729689775),(1530,1071984270166769763),(1531,11745443985),(1532,68723436544017),(1533,118761685827734),(1534,8228225255655572308142),(1535,120406792102030),(1536,981904030141407378),(1537,968374534997622918),(1538,1071952929722867854),(1539,70730351788231059991249010),(1540,9298212975318850830350),(1541,58830449500202),(1542,8670987650769452613770),(1543,1049465169229701254),(1544,1134990675088703512),(1545,968354193495605302),(1546,8523359632991129264243),(1547,1040428282691272873),(1548,103366643761299),(1549,9335043403179238064309),(1550,626466576841461225469494444186),(1551,1117012560395837527),(1552,1117022465396433069),(1553,66497856833793073716871316),(1554,8633895941007986835498),(1555,6899906535768877908119),(1556,70730646787462470421659686),(1557,873796744135131270),(1559,8486502191235264069775),(1561,579425458483194323611368767535),(1562,981886983817855034),(1563,120897157294488381219569714),(1564,4243233054552609906714),(1567,9334894774494654996595),(1568,71938244391981243870298246),(1569,2312442300355490579888528234397719),(1570,71939609680754869359984774),(1572,3959816221),(1574,118207634554904),(1577,9335151499467107565724),(1579,4280162589091381600311),(1580,15369437304),(1581,517946396499173414),(1584,1049460773398061206),(1585,8670987639222433071242),(1587,1071983720074961031),(1588,139102919409821),(1589,100615448510550),(1591,963870386017198219),(1592,873799495061913738),(1595,139101979648157),(1599,1121527164938354889),(1602,56630687907854),(1603,120409141239978),(1604,129207784399021),(1605,68723436568618),(1608,120409074057386),(1609,71939498793112749145948328),(1610,517964540790104090),(1613,71938244450550581296488621),(1615,96768768688294),(1617,999901931882307726),(1618,873794546588500114),(1619,118211594363033),(1620,102816283992218),(1621,8781690634858845749382),(1627,995415378779332754),(1628,8634076146023963771018),(1631,1139547060603052205),(1633,68727597654103),(1637,1116978479696125980),(1643,71939572602610340723024042),(1644,58829979648070),(1645,58829979648014),(1647,96217066496016),(1651,720913),(1652,8670987648018593210506),(1653,968374534997680271),(1654,129207784521898),(1655,118210855911559),(1656,13087727702),(1657,138553096110173),(1660,1958115),(1663,1139513522210095274),(1666,1040432681274704047),(1670,129207784300717),(1671,8670969634721742692491),(1672,1067475718978773158),(1678,139104597401788),(1680,1135043460170186896),(1682,75264044968212307621019794),(1683,486447590205251631),(1687,517972787932479526),(1688,1818799),(1690,125906430140503),(1693,9298001285247925452954),(1694,57181517570086),(1696,136353804386393),(1706,1071984816164249742),(1707,56630687686673),(1708,9298280540314417889449),(1709,1044952773643403353),(1715,138548129792081),(1716,85771571306524),(1719,119860794843274),(1722,103916131229846),(1726,15973785776),(1727,1135033558256771143),(1728,168797834445712715574075383027014320848930),(1730,101167351849095),(1734,873798944500670602),(1737,9335110971466762797228),(1738,14361845782),(1739,8120508433),(1740,136905574113464),(1742,7158165463547801387146),(1743,3691323409),(1744,1121523862846480534),(1747,1116991675178483832),(1748,14430003350),(1758,139102986281117),(1762,124806650757288),(1763,8412557571359201657000),(1764,1026919682631073959),(1770,68915671629080378624761991),(1776,139103590629532),(1778,56631426211878),(1781,517946396499173398),(1782,9335174016363987919017),(1783,1121521114201645228),(1784,1139513522210095258),(1788,810742502202212376),(1789,4966195214),(1791,824254950418882710),(1792,1026919682631098536),(1795,69521278372129897467019322),(1796,8560329705972183711912),(1797,139103993348266),(1798,9187519004478308466856),(1800,8633913996085943459883),(1801,9187582061473785389232),(1804,8043483057952845250653),(1805,136904701354157),(1806,1035926881885814886),(1807,9150620988537844391975),(1815,13429788190844796633130),(1822,824241198402494478),(1825,14942425704639981224002),(1827,15053106169082238533698),(1828,991305),(1829,6863017558368784269427),(1834,8389353552),(1842,7718191139),(1845,4026982425),(1847,5839069206),(1848,1139539913844588713),(1850,963869288183242838),(1851,50033282474013),(1853,139102986395821),(1854,1135043456009371735),(1857,8120926295),(1858,282280554316432099319631700010),(1859,309519467896823148815030018090),(1860,309519468155257710382149976111),(1861,1121524412534538294),(1863,126453501706321),(1864,136897587011643),(1866,130850004598809),(1867,9187577548526832779416),(1868,1121527163058987153),(1870,100617059385513),(1872,1139547609419391129),(1875,123617277286604795088936994),(1877,76472970760795992041685149),(1878,1026919683100909713),(1879,1139541007517171728),(1881,15369650290),(1883,4243233078744013266991),(1885,3154460689),(1886,1116992772810154000),(1888,8121000024),(1889,517972787194454103),(1890,68727262109755),(1891,136904701575352),(1892,1116992772810178607),(1893,8412544060560386654376),(1894,130857454854339),(1896,8670987650767372263578),(1899,309515236398254127625273671714),(1901,1135007167763120182),(1904,56630687440910),(1905,1121514517064655001),(1906,136903627448473),(1909,1071983717994905774),(1910,76472970760795992041562269),(1914,8634098644228005576842),(1916,468430991934283823),(1918,66527433515063),(1919,8670996657966157234344),(1921,123616354661145993307029538),(1923,539769061058762446553242501160),(1924,9298230998519359447216),(1925,1135035763588415581),(1929,122407096840672632358789126),(1935,1026919682966642856),(1937,4243233079294842822703),(1942,9150639005135377129515),(1943,8633724777281158995984),(1949,138548935262296),(1950,101167352037529),(1951,76473745668169972097417368),(1952,76473745533047689356681368),(1953,981883686357368922),(1954,1116994972370542650),(1955,136349643571292),(1956,1139547609419407541),(1957,1135043456009175133),(1960,1135024764043100249),(1961,1035911484024758359),(1968,9298212957725321977899),(1970,74961592138866218084008086),(1972,1053959970750283865),(1973,963872585039945786),(1974,963856092365529116),(1975,981868287691006039),(1976,8523269561548874596490),(1977,70730203930492863542321180),(1979,76170960756897610527539372),(1980,1116971880478531599),(1992,8486484121852985401366),(1993,589329282578656984473988858024),(1996,7158178974346951868550),(1997,76170960747844225811013670),(2001,1071952929991278652),(2005,481917599077490714),(2006,9150548929847785488473),(2007,1117012562409136157),(2008,752164366870970471),(2009,968376736571383955),(2012,5608467799828595679289),(2019,102814740168732),(2021,8191300226913437425753),(2024,66523607801873),(2028,9335052420824926757018),(2031,136349978918928),(2039,138549002207256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576964 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc478825d0b31 0x153c2d3831301ee 0x114212ec1e10ab6 0x5c40b6844f1d86) (w 0x149c2ad80e30ab2 0x6641668a0105d6 0x97617b868d04ba 0x1e44228ca491615)) (q (w 0xbdc0a7825d1a82 0x15da0a7c51d0ab6 0x7940f58c17041e 0x23c419c891884bb) (w 0x80c10784308a3b 0x97c30e8a8e8863 0x2322218ccf30862 0x842188de1187e))) (q (q (w 0x4bc0b381690a3a 0x9742ad85590d9e 0x1d9a218c73d03c2 0x1d441ba451d9bc2) (w 0xc7c1a085590a3a 0x10c40f0873d04ba 0x37141f08014863f 0x1b3c157831f06ca)) (q (w 0x1cf40f0825d0ab6 0x562188341068a 0x6fc12d82370b31 0x9741a28341002a) (w 0x56218873d03c2 0x80c6e283e11c01 0x78412e873d002a 0x5ca00ac55b0d9e)))) (q (q (q (w 0x39c45cb831f8886 0x7ae0f281eb0aee 0x84c1058d6f0bd5 0x1f6c2088e1b0aee) (w 0x10c62ad85590d9e 0x1cf40f58df90642 0x156c0a780150f06 0xd9454240158ab2)) (q (w 0x285c608414f86ce 0x1e142188d41029e 0x35020a7c55b0ab2 0x1e4c52d84cf1d8e) (w 0x16fc6fc41eb8f0a 0x133c6ad851d9682 0x147628e86a68a9f 0x1a6c6fc854d107d))) (q (q (w 0x1b3c28e8f3f0cf6 0x30647b8451d8f02 0x15dc2f08213168a 0x1ff433b83a1151a) (w 0x1dca109c55b0d9e 0xcfc219811f17da 0x16ec1658212867f 0x158429386c7047a)) (q (w 0x1e2428e8d41067e 0x1e0c3c2845f0f02 0x156c00a81eb029e 0x35042b042138ab2) (w 0x4642a78560867f 0x84c1b487730a5e 0x156c3c2814f03d6 0x183a08cc0150ab2))))) (q (q (q (q (w 0x53e2218d671226 0x15dc15a83c307d9 0x10c476385b70f86 0x7842ad85590d9e) (w 0xf0c2bb85a483d7 0x13140af8df08427 0x3b0c44842b5832a 0x15642b084d510de)) (q (w 0x10740f5855b0042 0xad4363852703c2 0x156c0f0821306c6 0x1d3466188e0856b) (w 0x5044f243638f9a 0x1eac37388908743 0x113c22f89d51126 0x704602816d19e6))) (q (q (w 0x156c01086cf014a 0xf0e0f0841d0ab2 0x11fc0b883e701ad 0xa745f280d304ae) (w 0xd8c09e80ef01aa 0x156436783c31956 0x10740f583a10042 0x15dc2ad81e10426)) (q (w 0x70465240d3856a 0x356004800d0016 0x80c06bc1650b61 0x34c06a8cab1b92) (w 0x84c367857707c2 0x22aa069c55b03c2 0x5a409e8c410382 0x1cac10783ed17ca)))) (q (q (q (w 0x1b3c10980d307fe 0x10741d0855b0ab2 0x34e00a811903c2 0x159443784cf1d8d) (w 0x5c43b184491172 0x34c07180150ab2 0x2ec206ac55b0222 0x315a077c52f1cee)) (q (w 0x1e6c3d78165962e 0x133c26a80ef0f3a 0x78420e85591582 0x38c06a845f002a) (w 0x5b42ad811101a6 0x3be2c183e081ab 0x229206ac17101a9 0x1c242fc80a91502))) (q (q (w 0x7060108d410b6e 0x22920f5c0d502e9 0x1c2418880a90842 0x84e5d98ec70b6e) (w 0x98212bc6cf1a82 0x341412e86cf01de 0x21840288e3c84bb 0x24c1358fd117e2)) (q (w 0x4bc5d6825d0fe2 0x156c3c180e30ec2 0x11a212ec1eb01aa 0x149c6908b971b7a) (w 0x9862b285610886 0x306c06f8b2f106d 0xdac50085b905de 0x149c6908633047a)))))) (q (q (q (q (q (w 0x6542b285610886 0x3bc10982610322 0x156c12e82570d9e 0x7ae0f580d50ab2) (w 0x2cba109cce70ea5 0x339c3b1875b01ca 0x15640e080210426 0x7060f5855b01aa)) (q (w 0x35427c84a11511 0x38f20e0c55b0382 0x2cbc06f8b35086e 0x2ac3b141eb8aca) (w 0x1e120f5c1eb0f0a 0x1d6a109c80b156e 0x117c67387530f66 0x1d820f5c1eb0426))) (q (q (w 0x3542ad87830156 0x3b1c17b8946847b 0x7ac2678d41093a 0x3542ac855b047a) (w 0x2e8a0f5c1c104ca 0x9c47638a9105a2 0x133c6a0823d84ea 0x354367855b01de)) (q (w 0x95e0f5801d0382 0x2e8c33d82fd1821 0x3b1c6cc8223149e 0x3bc1bf82f712de) (w 0x156c60a8c7084bb 0x2e1436781bf1256 0x15642ad86cf04ba 0x9d412b826501aa)))) (q (q (q (w 0x7040f5801d04e2 0x99425085648383 0x7ae010821309ae 0x3940f5853d0041) (w 0xa2c59341eb8042 0x1e143be8d9908be 0x15640f5801501a6 0x7ae2ad802101aa)) (q (w 0x88c2748a810991 0x3542db81eb0ef6 0x13620f5c55b0042 0x1eca109c8171492) (w 0x2cbc16f8a5f0c7a 0x84e10980e51a82 0x1df43c884050a45 0x1e143ba87870ef6))) (q (q (w 0x25bc6a0802101a6 0x156c06a81eb0946 0x25bc25182130ab2 0x156c01081eb1a82) (w 0x369a0f5c0d50ab2 0xbac60d85771482 0x9944278a17168e 0xdec1bf84d9068e)) (q (w 0x2f8471e42139492 0x37c1d784370e4a 0x15842b2855f0a52 0x1f844268b2f166a) (w 0x84c186830510de 0x84e6a080ef16e6 0xc344e68aad1355 0x9764a4856084af))))) (q (q (q (q (w 0x84e6a0821304ae 0x35041098e9510c1 0x2e8473a86328427 0x149c48b844310c6) (w 0x38c2b0856514b6 0x3b1c1888ba284af 0x98626784430fb6 0xeec28083f70eb1)) (q (w 0x1c3413085631caa 0xe5c3e487470de6 0x133c27084dd1766 0x3bc2c5859d04ae) (w 0x95e42b88310d12 0x82c3018409173d 0x38c7a48ad50e02 0x84c12b8854853b))) (q (q (w 0x156c06a81c103d6 0x1f6a12bc6cf0ab2 0x135c15ac5650886 0x156c06a81c10426) (w 0x95c2ac81eb0d9e 0x2e8c0b18da084af 0x84c07785b704f6 0x156c06a81c103d6)) (q (w 0x58e12b86cf0ab2 0x101c5a38def15d5 0xc446f78f9286c7 0xd8a1d0c0ef062a) (w 0x1b3c109825702c6 0x70406a85590ab6 0x284602416383d6 0x7ac0e086cf037e)))) (q (q (q (w 0x37c6de83ee8143 0x296c59785270f26 0x3bb42a741c18ac2 0x1a940b985bd0cf2) (w 0x133c6a082611ab6 0x1e0c36f84f50382 0x5406987850f02 0x3bc2ac801d02c6)) (q (w 0x7ac06a86cf0ab6 0x186c36880158142 0xb6016886e8143 0x34e57587c31601) (w 0x3be09f81430f79 0x1f9c70e85690d59 0x65c380886708be 0x162451781930332))) (q (q (w 0x184c43a41638b06 0x7ae17b83788383 0x34d2109c55911fd 0x69c53a82dd05ee) (w 0x1854309801d1c3a 0x115440787011472 0x3acc517870504fe 0x64c2c1819911f6)) (q (w 0x24e212bc1970b12 0x7c41b1c5d70872 0x29b41ba813b125a 0xb540d382af1a5e) (w 0x15a400e81970332 0x2cc4539437590f2 0xde60cb819314da 0x221450787d11149))))))) (q (q (q (q (q (q (w 0x9fc323864308aa 0x15a41ba880f06f2 0x184c43c8e1d028e 0xe9c36786110c2a) (w 0x64c12b85850752 0x9f212bc199032e 0x65c0c980b18162 0x95c3158d7d17e6)) (q (w 0x161c2c283a70746 0x16145ac862a84af 0x110c72a43758b0e 0x161430a83798c56) (w 0x65c0c987e70b0e 0xeee12b88670332 0x2f3c046811f117d 0x1f3c2bc8163076e))) (q (q (w 0x95c433852d1076 0x6640cb81930fce 0x184457241638b16 0xe9c2c1816310f2) (w 0x35f20b1c2570b0e 0x160c30885e70f32 0x4dc3d643c38b0e 0x21e42b48d2f0056)) (q (w 0x69c16e82e10786 0x20ec2bc8163101e 0x95c0cc81970326 0xde209bc3bb003a) (w 0x161409b88750c26 0x65c0c987e70b0e 0x4de12b88670332 0x2be41ba81630381)))) (q (q (q (w 0x14b409b82f7126e 0x64c3f3825710ce 0x316209bc199032e 0x69c16e88c105ee) (w 0x34c400e8e091c3a 0x6640c985850b06 0x9fc2ad880f032e 0x4dc47d8a2f0fbe)) (q (w 0xea42c4858304ae 0x18ac5f98d7c826f 0x16141d383a30c2a 0x2c46be41638b0e) (w 0x64c2c385850c56 0x2dea058c163032e 0x7060cc819303d6 0x7ae47d827f1915))) (q (q (w 0xd3c2a4880f0382 0x70600e882503f6 0x7ae41281fb03d5 0x1224375814d0251) (w 0x1841fb87ad17c2 0x2f4142811f07e2 0x15a45c189430bae 0x38740fd81c103d6)) (q (w 0x1b3c308861310f2 0xd3c0b1801d0162 0xe9c3f38137104a 0x6640c987cf0af2) (w 0x27ac2b14061832e 0xd1c2c3858506fa 0x18447b88eb0a4e 0x2c618b88d680c3))))) (q (q (q (q (w 0x189c15b83290e05 0x141c17082e3017a 0x20b205ec5d70a1a 0x69c69741298472) (w 0x4de3dc872f0e9e 0x58e12783a504a1 0x64e16c845d0cb1 0x23ca0cbc0610755)) (q (w 0x184514419980c2 0x4603080108383 0x2492005c0610015 0x1845c441eb80c2) (w 0x95e03089908473 0x2d2215bc0610e39 0x1845c742d980c2 0xdd60308b328653))) (q (q (w 0x263a1bcc0611675 0x18460e43a380c2 0xe9e0308d24874b 0x324a1d4c06111cd) (w 0x1846e343ab80c2 0xf0e0308a048777 0x26f21f0c0611ba9 0x18458443e780c2)) (q (w 0x73603081cc87df 0x22d2204c0610ecd 0x184700442180c2 0x10de0308efe8863) (w 0x2dda21cc0611d95 0x1843f7444f80c2 0x11a60308a3e88bb 0x23ba23fc0611d59)))) (q (q (q (w 0x18453b44a180c2 0x13a60308ad28947 0x7b227ac0611749 0x18432741ed80c2) (w 0x1476030864889f3 0x152a291c06115a9 0x18478f453d80c2 0x129603084a48a93)) (q (w 0x10aa2a5c0611b91 0x184562442b80c2 0x153e03086228a9b 0x12422afc0611d55) (w 0x18404e449180c2 0x1036030840c813b 0x1c2a232c06108c9 0x1845a7457980c2))) (q (q (w 0x16160308ba28b07 0x29a175c06105d5 0x18405d40a780c2 0x8f6030823c8177) (w 0xa72130c06104c1 0x3940fb406180c2 0xa760f8832e83ef 0x143a215c42b0ead)) (q (w 0xf860ca831107c2 0xe1400e81fb0bad 0x97a2c3c81b0712 0xe0c2eb81f113c6) (w 0x16263098389070a 0x17bc4c088b11099 0x10ec1e685998886 0x9942e583850706)))))) (q (q (q (q (q (w 0x9242cc45898b12 0x175c220843b079a 0x172c1c483850706 0xbaa1e6c589003a) (w 0xdfc2338265068e 0xe244c6458985fe 0x2e544224599870e 0x2a2c42245a5879a)) (q (w 0x2dd442645a7879a 0x16a61c3838313de 0x16a42068a0910a1 0x20c42d38559106a) (w 0xe1c1c285710b4a 0x16961e688450c26 0x16942d3c0151515 0x28221e6c3cd108a))) (q (q (w 0x12822d2c387070a 0x13544268be30c16 0xe144f184cf0702 0x298c1c183870962) (w 0x20c46ca80e50efe 0x128635f83850706 0x2d8431945998b32 0x206c107814b059e)) (q (w 0x15d430882d50b32 0x10ea0a5c3cd0942 0x52c22183850706 0xb3e4bd87ec8297) (w 0x21041c483830296 0x235c6ca414b879a 0x165c2c882db0b5a 0xbfc17e884d0efe)))) (q (q (q (w 0xf3442083890706 0x17420a5c14b05ee 0xe0c2c8843b16a6 0xf344208389070a) (w 0xb3c30a814b108a 0xe241c183cd1082 0xe1c1c18b748297 0xe1c1c184b0859f)) (q (w 0x213406f83d485b7 0x135c26a84b70efe 0xa941c3838305b6 0x283a1e6c14b100a) (w 0x2cc53c81990102 0x159423f88510886 0xb1408d817514ae 0xe4530879f05ea))) (q (q (w 0x133c1ee803f0066 0x133418581450262 0x11dc08583ef0aa6 0x52c40283810ab6) (w 0xb160a282e68103 0x34c442283cd0b0d 0x204418855914f2 0xc2e2ff89628103)) (q (w 0x1dfa1c0c5a510a1 0x201426784d714d6 0x213433781b50296 0x20e41ca8383059e) (w 0xe4c00180010f7e 0x64188081106a 0x214404085a51069 0x29e442240018002))))) (q (q (q (q (w 0x42ad8d310b0e 0x415288dc8003 0x1434297811f0f3e 0x20d41c383850a0e) (w 0x60a588050102 0x19bc3348b790471 0x41c04003821a 0x191a000c081106a)) (q (w 0x9fc00083870712 0x1dfc07b83d50003 0xb6c26a84d7109a 0x165a040c14b100a) (w 0x2102167c3890706 0xbd40ce82cf1586 0x20c42ad810b0002 0x60a588050102))) (q (q (w 0x147a040c4c507a9 0x31120a5c4010382 0x155450741c18c2e 0xb6e32e8b0e859f) (w 0xe0632282df165e 0x23b21c1c6210015 0xe1634c86970cc6 0xaba1c3c09f02d5)) (q (w 0x145436443898a22 0x131c24f8f648727 0x300423a8196872b 0x2e2c59f86a50b82) (w 0x241a166c60d059a 0x39417043cd8d9e 0x1e14405894f149e 0x27ec538882087bb)))) (q (q (q (w 0x2b7443883fb04ca 0x21540c783dd062a 0x20dc36785c30ab6 0x2ff21eec1e10fe6) (w 0x277c0ee81570ce2 0x1b3c2ad86331596 0x3dbc2b241578b86 0x55c22181e103bb)) (q (w 0x55e2ad885507ba 0x110c213873103b9 0x55c13a860b0c5a 0x215441b86cf0b86) (w 0x9d40f041578ab6 0x5a4447818083bb 0x24bc1e6820f014a 0x1b3425341698e56))) (q (q (w 0x63c367808502d2 0x7840ee8b1b0636 0x6ce0d98f3c82d3 0x1b3c0b4884b15b9) (w 0x5a618d81e10366 0x1f7c0f3842b064d 0x19bc56e84f102ba 0xc6c2ad86cf0bd2)) (q (w 0x6cc3678d588367 0x78413a81e102d2 0x171c4808adc82d3 0x77655689de8367) (w 0x79e3378bb50bd1 0x776267869f03b9 0x55a193c4cf1db5 0xf8c63f43cd924e)))))))) (q (q (q (q (q (q (q (w 0x1a8c4a9867109ee 0x63c36785bf0af2 0xf34429855b085e 0x7760b481e703ba) (w 0x3940ee8a511119 0x8419383cd0f26 0x79c0b481570ab6 0x2ac00e41dd899e)) (q (w 0xc544d28a330ee2 0x5a43c9885303ba 0x24343ab40ab83ce 0x156c06582a5163e) (w 0x249c05541dd91ca 0x3d4452840ab82ae 0xf3605589b6864f 0x84367831f1595))) (q (q (w 0x79c05583cd0ab6 0x9a433540ab82d2 0x5bc55841698456 0x404095800f0012) (w 0x99c15c86dc8257 0x88416f837b0186 0x79e00082fd156e 0x1b3c64481a909e9)) (q (w 0x1b4a0d4c55b0a32 0x8ae0008097012a 0x411080c30db9 0xfa41d48604863f) (w 0x1bd446984650eae 0x19bc35e81c715ba 0x2c9402143a98d9e 0xf3618b8f3c8087)))) (q (q (q (w 0xd021c1c3e10705 0x2acc31343dd86ce 0x222c2868cdb0702 0x12bc40888730faa) (w 0x157466c87d3076a 0x134c26a89d507ee 0x5921c0c00108be 0x33a410388270946)) (q (w 0x221c4458085181a 0x156400a85750f16 0x10ea0b2c55b0042 0x282a1f0c5070aba) (w 0x3a45b983e11cca 0x5941d984b701ce 0x135c26984d5099e 0x15641c0845f09a2))) (q (q (w 0x39e2ad8021002a 0x112457680b901d5 0x19743ad86e90a72 0x167435281710e2a) (w 0x303425b82070946 0x204440983b3010a 0x39c40688f50ef6 0x117c00a85750702)) (q (w 0x135c2698559099e 0x42ad802109a2 0x1ce42b781d481cf 0xfdc1d987250e66) (w 0x1642075c00107e6 0xf84075857d0af6 0xecc26884d309aa 0x596073855b0042))))) (q (q (q (q (w 0xb446e282710895 0x16442d686a10d4e 0xecc2c585590ace 0x30321c0c55b0042) (w 0xe0425c865b17de 0x1564055858b010a 0x17742218a248703 0x240e5896b011a)) (q (w 0x8142a486cd15de 0xb2c52c86cf0406 0x1d5c328865b098a 0x124411641cb8b16) (w 0x196c32882cb0396 0x1b3c05583810eae 0x156c010858b0ab2 0x35544ba83aa8397))) (q (q (w 0xb2c04684910c66 0x196c32884410886 0x22443ab83f70fa6 0x841d9858b0d9e) (w 0x74437e43818ab6 0xb8c15e834b024e 0x7c4195833105be 0x196c606881f04fe)) (q (w 0x42ad85590352 0x4d4125837e83a3 0x6ac50584410b3a 0x7442b385910b2e) (w 0x21fc3f08381010a 0x118425681cb102e 0x162c1d9816508aa 0x134c26a86cf099e)))) (q (q (q (w 0x39c2ad802109a2 0x5b473e41658002 0x197476287dc8397 0x1f7c0db829483a3) (w 0x12041b881d10ca6 0x15642b881a9103e 0x156c01084d5109e 0x2f46cf81ae8353)) (q (w 0x1bdc02c856d0132 0x12bc43d86f30dc6 0x14342ae8627076a 0x21fc26989d507c2) (w 0x426a889107ee 0x2fdc2b683de8133 0x1124392876f0e66 0x2642558cd9088a))) (q (q (w 0x222c43f81a91122 0x13541228559102e 0x156c01084d109a6 0x266000816501ce) (w 0x10ec053c443014d 0x12ac2ac80ab099e 0x158a05ec55b0042 0x133c05e8501014e)) (q (w 0x20ba05ec5590156 0x113c4ce86d3024a 0x2f8c04680590c4e 0x19a40b98cdb1106) (w 0x149c2ae83b5023e 0x275450483e10a1a 0x134c36784cf07ee 0x5ce00085590156)))))) (q (q (q (q (q (w 0x158c29386691e15 0x2f45dd8173014e 0x2ac2ad8021099e 0x29e07380990ab2) (w 0x336422182711449 0x5cc22a84ab14b2 0x221c3ab8be3089e 0x29c421878b0faa)) (q (w 0x8426b86cf099e 0x26405581650ab6 0x932053c55901ce 0x2f62ac857100f6) (w 0x1e2c5f183ff089d 0x26405580a7017a 0x133c26b80e702ca 0x156c01085590d9e))) (q (q (w 0x16dc77c8f528133 0x135c3bd8d410b5a 0x1c92053c55b0042 0xa0c1bf8be10b3a) (w 0x197417b80ab0a72 0x29c35086a70992 0x13443bd87870eea 0x7846a084d309ae)) (q (w 0x15642678099003a 0x266000855b0042 0x11242b480c90ac5 0x5c42d687630b22) (w 0x841d988650d4e 0x15642ad801510d2 0x3f47a140a78002 0x1ad205ec31b1d42)))) (q (q (q (w 0x232c32e86b31dae 0x16440d185ad0d42 0x21943e585691a5e 0xffc43540c98002) (w 0xc647a188710192 0xecc053831b017a 0x84367801510d2 0x7842ac880b0ab6)) (q (w 0x2f636783fe814f 0xd1c64d40c98ab2 0x2e6c1bd82651042 0x39e41b86cf06fe) (w 0x19742f885370d65 0xbec17c86a51e0e 0x87c43880e705ee 0x202c064808710d6))) (q (q (w 0x2f8c2ac81571e86 0x21bc3c281e1014e 0x135426984d709a2 0x15642ad80210132) (w 0x37943ea4099899e 0x982053c17902fe 0x15846a084ff0156 0x32629685630ab6)) (q (w 0x1d5c06585d51ed5 0x39e2ad8d41099e 0x32a41a3811f15ad 0x3dac07ec2a51476) (w 0x2ac27a852d0baa 0x350426787eb09fe 0x3d4c42d41578ab6 0x13fc0ab80e682cb))))) (q (q (q (q (w 0x19c432a40e78a5a 0xf942ba82a7032e 0x6fc0de8181126a 0x9c405e84010a2e) (w 0x23341858d0d0542 0x1b3c2ff88b3031e 0x33a44be89e4817b 0x17cc03141578d9e)) (q (w 0x1b4c093805f1c0e 0x14bc313888d0f52 0x149c43987d51412 0x2d8c4fb845f13aa) (w 0x21a459a83af07ee 0x49e000885b110e 0x2dc09384af07c1 0x216c1fb89f708be))) (q (q (w 0x592093c88710d2 0x1ea40938f9102da 0x216c22f89d50a5e 0x143a093c88710d2) (w 0x5ce18a8a6503c6 0x209a021c0430819 0x17940ab85ef022e 0x28243c583f103c2)) (q (w 0x156c42d845f0f66 0x10c44688690a5a 0x5fe40885750d9e 0x63e00583bb19fd) (w 0x1fea0d1c24513b5 0x6a61be837b03ae 0x16ca0d7c557180d 0x6fc5c941b78e76)))) (q (q (q (w 0x243c4ff832083a3 0x9360d381f68497 0x8961fb82251815 0x1b62130c00112b5) (w 0x400242958002 0xa86000870e800b 0x1c92185c001072d 0x43e4431b8002)) (q (w 0xe06000871486e3 0x2ad21cbc0010da5 0x438d43ab8002 0xf7e00084fa876b) (w 0x390a1f1c00114cd 0x402d43e58002 0xfa60008e4680b7 0x1c7a1fdc00113b9))) (q (q (w 0x478944018002 0x109e00084c2881b 0x112215c00109c9 0x415f40458002) (w 0x66e000819a857f 0x8821dbc001076d 0x409a42218002 0xc060008300826b)) (q (w 0x17220cc0010831 0x476b405d8002 0xef616883bc8003 0x1462099c13301c5) (w 0x155c2a944418ab6 0x4d62be81348897 0x1ca230c2d5176d 0x156c4f940738272))))))) (q (q (q (q (q (q (w 0x11d62ad89d68273 0xffa208c6130821 0x1c4444843ff8c2a 0x11fe44988131052) (w 0x86a240c5ad1f61 0x143c49d8181022a 0x86e0f08317115e 0xdc2248c4770a3d)) (q (w 0x11ec05d44a1872e 0xc440608c0088f7 0x1f9c251c7eb11b2 0x156c2ac80bd0156) (w 0x195a253c6190da2 0x18a435344ab837e 0x25fc2f384cf04be 0x21c430c82111646))) (q (q (w 0x12ac2ba888d0ab2 0x214c51980bd0872 0x218c1e18d9d094e 0x156c4298a33017a) (w 0xc4418a87e68423 0x28ea05ec0bd0422 0xf0e17b8211955e 0x1f9c1878bcd0ac1)) (q (w 0xb140978cf30786 0x20bc17388c503be 0xbdc5578a308787 0x8346c688f0894f) (w 0x4f477a44ab89da 0x3dc46282e70282 0x214c25584a71396 0x20bc4fa8757054a)))) (q (q (q (w 0x243456683c2894f 0x20bc15289f5094e 0x289c2e782ee8787 0x2f5444c44a7854a) (w 0xd1c654879305d2 0x129c0ee816701ee 0x32c1528a4305de 0x23120eec5590ab6)) (q (w 0x50409e81671dea 0xf0c6f78ca90422 0x156406581dd05ee 0x77615283230ab6) (w 0x28bc065869f0995 0x4f44708ef5007a 0x77446282e70282 0xc5418887e70422))) (q (q (w 0x84617b83230786 0x23841b281411a75 0xa9408081070b9e 0xba4162821085d3) (w 0xf0c18883150fce 0x36436842118646 0x3aec3b8816f1a76 0xd140f8820d003a)) (q (w 0x239451388e10282 0x77615281dd0422 0x394106c32710c5 0x1592108c8630f26) (w 0x24c2ee42c58132 0x1ec4114887085d3 0x1e2193c44902da 0x122421688e10bb2))))) (q (q (q (q (w 0x214c0a2867f01ea 0x3c0c022407997fe 0xdec2b2826d04de 0x220c4498c4907ea) (w 0x3d641784490fca 0xed4136c4130ac5 0x10ec44184d309a2 0x172c2b288630766)) (q (w 0x13fc03c891f01ea 0xb1421d83f1064e 0x5b43d883b305aa 0x112410882e9003a) (w 0x218c224829310c6 0x84c29885fc80f3 0x10ec00e808d07e2 0x7742ba8d570bba))) (q (q (w 0x218c1d9858b0892 0x367207ac0791032 0x5ac18b8bff0286 0x15942ac88991ea2) (w 0x218c42985fd1172 0x6f414e82628423 0x50c09888e1123e 0x15640b5811f027e)) (q (w 0x1d1c1ad413f905e 0x12b41d5830b01d6 0x159402284d309a2 0x4fc43883f31172) (w 0x7404682110c32 0x20bc6ab85dd0876 0x1f9444180df01ea 0x206443183b30892)))) (q (q (q (w 0x172c10840eb80f2 0xfe400e808d076a 0x1774576843b07b2 0x13442b184b71aae) (w 0x8347378a5101ee 0xecc03c881901d6 0x112443187e51106 0x1a5c31e82de80f3)) (q (w 0x2e6c3b840eb85fe 0xcac02f832c81eb 0x4fe366818280bf 0x3943c080d502d5) (w 0x242407140d581be 0x47c17180df01aa 0x1ef414581f10762 0xe2c2d58259033a))) (q (q (w 0x3560c3861b0306 0xb5406a81c10439 0x3560c1838b030e 0x268410e86170ae5) (w 0xe2c0c380d5100e 0x85206ac183071a 0x4fc4d0821d16ce 0xe341c5818701aa)) (q (w 0x135c67340d58306 0x5b40b787770ebe 0x4fc70c89d4827f 0xe3c35d87cd08be) (w 0x82c3a78cf1071a 0x4fe0c180d50b36 0x166a0e0c6bb106d 0x268410c80d50b4e)))))) (q (q (q (q (q (w 0x4fc0c181870716 0x80c0f1854a827f 0xe2c6228ecd0b56 0x78c14f865a83c7) (w 0x28462241e3871e 0x60c1c5818703c6 0x286309813f01aa 0x69c046897905c5)) (q (w 0x7206ac6cf1272 0x9fc19c80d50c2a 0x7c42cd865b0f72 0x1cbc0c1838f030e) (w 0x1742e940d58142 0x175c1fb81c080bb 0xe3c308874f0ad2 0x28406a872f071a))) (q (q (w 0x87206ac1f10306 0x61c06a861518c6 0x87206ac183071a 0x15a41b1413f8ae6) (w 0x1ee40f8874f026e 0x4de00e80a10e5e 0x7063bb84d71645 0x1ae43338227063d)) (q (w 0x1cb40bb852d0d66 0x1aec3e681710eee 0x238449c824f1392 0x740d3838f11b6) (w 0xe340c385e50bde 0x1cbc0f887b9026e 0xe3406a813f0142 0x1f3209bc1870306)))) (q (q (q (w 0x1aec0f08cf10382 0x4fc09b838d071e 0x2843978187071a 0x354368818301aa) (w 0x237c0aa8776826f 0x1ee4368855b03c2 0xe3406a813f0b36 0x1cbc09b81870306)) (q (w 0x300c57741378142 0x6d209fc38f030e 0x36c26a8e490046 0xd3c429867d109e) (w 0x9fc198832b00b2 0x237c1d9859d0cb6 0x5dc0f887bd027e 0x1cbc1c781870e5a))) (q (q (w 0x36e0c187cd0142 0x9dc0d68c0f0c69 0x17bc22184490ebe 0x1d3c46f80630fa6) (w 0x36c2cd872b0d7e 0x234050872f03e2 0x36e09b81830f9a 0x282c3a48e5506b5)) (q (w 0x13441f0831b086a 0x8c2ce84d509a6 0xecc591845f0aa2 0x1cb40bb8c0311be) (w 0x11840b687808047 0x141108776827f 0x4fc17181ab02da 0x16409281230e8a))))) (q (q (q (q (w 0x1ee41d8828b023e 0x211c10787bd0046 0x5dc0f880db00ea 0x234050872f0e5a) (w 0x8e0c181370f9a 0x1661ae830106f9 0x47c0988a7f0e89 0x1ef42ac81f11362)) (q (w 0x36e1c6838f0d76 0x60a011c1830046 0x1afc46f40db81b6 0x28439783f7190a) (w 0x60c395874f0046 0x4fe06d87cd026e 0x220413981ed1555 0x211c3af8cdf040e))) (q (q (w 0x32142ee83f70892 0x61c16a8cf11826 0x8c06a839b073a 0x60c09b80db0f9a) (w 0x61c57780a10e5e 0x8e0c1813f071e 0x4de1c6818711b5 0x23842968af5022d)) (q (w 0x8c03a8847026e 0x61c0f8813f0f7a 0x28439780d5071a 0x8e0c180db0f9a) (w 0xf4421540a1802e 0x8bc11b834081ab 0xdac1bc8c1a81b7 0x96c1b389c6822f)))) (q (q (q (w 0x344446983730d8a 0x9b421e4137837e 0x1b3c74c413f888a 0x6ae13d8b9682ab) (w 0x2c7440c85ef14a9 0x132432e81e51502 0x6b67458a911d8e 0x3a820e0c1731bd9)) (q (w 0x61442f41e389de 0x2c3426641ed830e 0x65a103c55b17f6 0x82e2ad890b137e) (w 0x65a106c2650c61 0x2fdc00e420f8936 0x156c08184708423 0x8762ad8972842b))) (q (q (w 0x7b2079c0f31129 0xbf4170418d831a 0x132211bc0df189a 0x15602a86a703d2) (w 0x11425a83cb0ac9 0x1a620f4c53707d2 0x2d32127c5651442 0x1b1c44942598636)) (q (w 0x96e293865d0cbe 0x2d7c62d858f0ad5 0x1cd4200852b0402 0x62436e87170636) (w 0xa0c1dc82de84c7 0x1a540ec800104c6 0x133c43b87d904b6 0x21742ad84db09be))))))))) (q (q (q (q (q (q (q (q (w 0x6113834709aa 0x221c0d3869307c5 0x18543098445003a 0x1f6434a85ad0c66) (w 0xf9a12dc44304ca 0x1b1c3038b51041e 0x37c2c986c5110e 0x211c46082e10c76)) (q (w 0x135442e855b0aee 0x197c449868b0cba 0x73c2228418841f 0x158c12d868b041e) (w 0xdec1a382270002 0x21dc3ec84db148a 0x34ba000c68905aa 0x13d2012c025004e))) (q (q (w 0x9e2ad827904f6 0x20cc188803b0d49 0xee2ad802101c6 0x2e1c24e84491495) (w 0x1e0c36787810cf2 0x20a107c55b1a82 0x36f473d89c71c26 0x18243bd820f0d92)) (q (w 0x350433d86cf010e 0x262041c55b1ea2 0x133c2ad8d410382 0x350433d80831bf2) (w 0x1542041c55b1ea2 0x282c1d985950052 0x1e1c092801502ca 0x325426984d10eea)))) (q (q (q (w 0xd02092c55b0f06 0x10244aa86c50c72 0x47c28381251ed6 0x27f43528f51192a) (w 0x350404186a10b5a 0x1e0c3c2845f099e 0x2ee46fc41258ab6 0x6620e0c9fd143a)) (q (w 0x1a843c081250b82 0x3d4404181c10a4e 0x496267855b1a82 0x156c6a080831521) (w 0x2a740b2420f899e 0x1a842d68783041e 0x70409281c70ace 0x35042678f510106))) (q (q (w 0x18e451640838ab6 0x2d457341258622 0x1b14092823b12aa 0x2d60e3855b127a) (w 0x14c41dd831114e5 0x2b2c7b48ed10bda 0x3dac08c857513aa 0x1b3c72a85d50886)) (q (w 0x28241f88d41099e 0x14b464a811f08be 0x156c3c180830f0a 0x5941f585508233) (w 0x13443ba8787002a 0x1dec2ad878309a6 0x117c0418a090232 0x4663c2855b0f06))))) (q (q (q (q (w 0x39a08ac1151f31 0x46404187850192 0x3db2041c5590132 0x47c09d80e780b2) (w 0x466152855b1952 0xa842b4873f0449 0x1842ce81651ed2 0x133c3678f51002a)) (q (w 0x8426e84e11a82 0x135c2ad885510ae 0x4cc07340618106 0x38c08a8ca9023e) (w 0x8442b87c71066 0x72073c6ab0ab6 0x2f5c073831f090e 0x1c0410f80610a5a))) (q (q (w 0x8442b87c701c6 0x21542678d410076 0xee04184d70ab6 0xea030c14908d1) (w 0x8407181730ab2 0x156c6a084cf09ae 0x19bc05a403b8106 0x1c0435e80b58dea)) (q (w 0x8407181730fd6 0x3f477a40e78ab6 0x4f40b38141118a 0x32a442a80cb0a5a) (w 0xa940b987eb0e02 0x39c7a880e30042 0x133c6a0808309ae 0x39c7a881190ab6)))) (q (q (q (w 0x215c3f581730e02 0x135c01080e30f8e 0x20c2ad8d41099e 0x2d4334403b8076) (w 0xdec11383848107 0xebc445830d06fe 0x21ba05acb351646 0x101443140e7965e)) (q (w 0x215452d8561061a 0x2d207ec55b10c2 0xec07e8015014e 0x233c26c8870816b) (w 0x2d452f886f0cbe 0x2d62ad803b01fa 0x3f64058b231021 0x288a05ac5590169))) (q (q (w 0x25c403141158886 0x22a425288910bde 0x36f46d380270842 0x110c3b787af1262) (w 0x339c44c85270a5e 0x21bc52d85610aca 0xec3678e950d9e 0x28f43d74063816a)) (q (w 0x21bc52d81dd0866 0x114208cc2a50076 0x2f0a092c1190076 0x295c3d2812f155e) (w 0xc3409281dd14b6 0x2d401d80630232 0x1b3c08a88b880c7 0x1a5c358837a816b)))))) (q (q (q (q (q (w 0x18a08ac30d0ac2 0x9c31940638ab2 0x2f7c1e58258804f 0x14a40728a3505c2) (w 0x21fc3f08817105a 0xdec05a822710de 0x159420b896f06fe 0x18c010803b0ac2)) (q (w 0x1c1c1af41198ab6 0x88411382b91f5e 0x39ac55b82df0ac2 0x21fc40b8a5b01ca) (w 0x8401d80b510de 0x25bc08c83230ab6 0x12ca031c55900c6 0x543c540b581d6))) (q (q (w 0x156c3c1803b1646 0x18c075c5590f0a 0x24c42d680268233 0x14a43a9877307be) (w 0x112422385270a5e 0x15942b08443088a 0xec36785590f0a 0x18c35581190f22)) (q (w 0x296c2ac8784804f 0x18c01387930076 0x10bc06083a6804f 0x156c3f588d90622) (w 0x3346004063804e 0x20e2ad80831092 0x1834543829b15bd 0x156c36783a10872)))) (q (q (q (w 0x3362ad84a28183 0x2eb42b0852f0f45 0x4662ad80e310aa 0x192c092c16f19e5) (w 0xb1c79f8ce70ac2 0x3e4406f82ef098a 0x9c18881950322 0x5401d855b0232)) (q (w 0x3f40728f908233 0xec08c80210267 0x4662ac855b002a 0x110c0aa8e7b0e01) (w 0x159443187610a4e 0x215452d8ce70ac2 0x9c01d855b01c6 0x110c2108d7e8293))) (q (q (w 0x339c2b28a5b0ed2 0x156c59a8b23024e 0x7542b48f0a82cb 0x3d0c39c86090ef2) (w 0x257c0aa831b0c62 0xf64221844708b2 0x15941d98a750ec6 0x5944348ce70ac2)) (q (w 0x9c344803b0d9e 0x542ad814916e6 0x218a08cc5590232 0xa9465480c90106) (w 0x8407188550182 0x20e01380ab0ab6 0x272060ca491401 0x1bd474b85bd085e))))) (q (q (q (q (w 0xec2ad80c115ba 0x464013860d032a 0x7407281e6813b 0x296c441814f1032) (w 0x9c01d86cf0aca 0x2ac2c58bbb013a 0x20c013806300f6 0x994384407b8232)) (q (w 0x159455b80838886 0xec031807b1016 0x1af2031c119004e 0x1ee013803b1492) (w 0x113c01d82b5004d 0x46403180270156 0x5bc6b340638ab2 0x296c2b0856519e6))) (q (q (w 0x1c841b8409d8076 0xf64299844703a6 0xecc060c5610aca 0x219443488710193) (w 0xec2ad809d10aa 0x27627a806300f6 0x9c055855b019a 0xb320a4c5590232)) (q (w 0x18340ae855b16f2 0xec2b085271686 0x294c40c414f804e 0x5562ad8021111a) (w 0x296c43280c910d1 0x8401d814f02aa 0x46403181490ab6 0x9c055855b013a)))) (q (q (q (w 0x3ac031c5590232 0x1ec0a78df8813b 0x1e140558a5b0f26 0x27403180270076) (w 0x18044cd40278ab2 0x18e05a80e68077 0x38c01381710395 0x15d436780430ab6)) (q (w 0x21c203dc559002a 0xa2c0bf8c8b1646 0x296c69e8868813b 0x368453585ad099e) (w 0xbcc1f682cb033a 0x3dc05e828105de 0x9c0f08d0d062e 0x1b3c021855b01c6))) (q (q (w 0x27441040b58aea 0x156c071817f1646 0x3f42ba86cf0086 0x30340f8855b01c6) (w 0x15d405a8099010a 0x1ec01381e1002a 0x3dc2a6407b8ab2 0x9c0f08157010b)) (q (w 0x784686807b0ab2 0x1ee00a8575004e 0x27601383130501 0x22444e9827f15e5) (w 0x156c07184d51f5a 0x2d601381e1013a 0x133c05a808114d5 0x78404e80e31646))))))) (q (q (q (q (q (q (w 0x206013855b01ee 0x11341d9856912cd 0x3dc071808110d6 0x35a040c0270ab6) (w 0x9c0f08c21046a 0xecc32e89e6813b 0x392c13f819d00fa 0x65404e831707aa)) (q (w 0x38c09380f70102 0x1ec2ac855b004e 0x28842ca407d802a 0x20636783b30bba) (w 0x165404685ad0bb5 0x27613883b30102 0x216013808503c1 0x327c1b384811e11))) (q (q (w 0x2141388b390406 0x1b3c419885b10ba 0x2d62ad802703c2 0x2342ad8081024d) (w 0x327c0ce86cf04be 0x2d4042820304e2 0x3082040c02703c2 0x2ce41b3823f0436)) (q (w 0x27442140bd804e 0x327c0ce8081017a 0x2d404282710406 0x5403e802703c2) (w 0x2c8c5e2407d80f6 0x2640b885650103 0x1ec00a8027024e 0x562ad807d0042)))) (q (q (q (w 0x1ee3678275050d 0x95200ac5590029 0xbb203ec17b02f2 0x9c0df830f0536) (w 0x18346cc4085802a 0x27600a80270632 0x199474e80f10045 0x2d60138dff148e)) (q (w 0x31dc1bc832902a5 0x2f600a80270d7a 0x7444958ca509e9 0x1b3c0df8085016a) (w 0x2b02042c0150ab6 0x32604c802702e2 0x21601381e1010a 0x21206bc16d004d))) (q (q (w 0x1b1a042c02702da 0x545b58673038e 0x9c07b82ba81cf 0x3ae06b80c9002a) (w 0x26417581711e75 0x10dc1b780b504ea 0x3ac01381e107fe 0xa9c0de818481e3)) (q (w 0x3084555885f1a22 0x2d422786af197e 0xaac03d40b5802a 0x156c0718cbf09ea) (w 0x214078802703c2 0x26454280eb002a 0x7840788757016a 0x5b40758085004e))))) (q (q (q (q (w 0x27604e807b804e 0x4dc05ac0990ac1 0x57429380bd0ff2 0x9c0f0866f0d7a) (w 0x1ec055809d089e 0xc5c20e409d802a 0x2f404c8a84817b 0x27403d802703c2)) (q (w 0x292401d409d81ae 0x39c04c83290eae 0x27401380cd17c6 0x5403d866f02ba) (w 0xc5c1388cd68077 0xec22788d30752 0x784367866f02ba 0x1ec055855b004e))) (q (q (w 0x2a1401dc09d002a 0x5403d80cd0132 0x23f4470409981ae 0x23943a287bd0f9a) (w 0x540138317115e 0x28c1028fa2813b 0x9c0f086cf013a 0x1ec0558099089e)) (q (w 0x2d401d891f002a 0x9c0b6803b19e6 0x32c44e87568077 0x2f2a03dc0150ab6) (w 0x110414f875702be 0x4f40c34099802a 0x32c15280fb13d2 0x27600a80270ab6)))) (q (q (q (w 0x274116815f01b5 0x542ad84f50406 0x56367809909f2 0x21400a807b0191) (w 0x5b401381e10076 0x151c4984015804e 0x562ac8014804f 0x3a2201dc1fb1d09)) (q (w 0x3b0443f407b869e 0x158c21a850a810b 0x27618689568133 0x9f2051c0151585) (w 0x34740e686810322 0x2ae2fd8a1705d6 0x2df205ac01514f1 0x541bc86c7022e))) (q (q (w 0x32640f8a5a817b 0x3bf445c83d30709 0x21bc17f87cb183e 0x35e0fd81b0819b) (w 0x158a06dc6dd0089 0x66a073c4450a6e 0xc1436e80eb884e 0x14ec3fb40f181ce)) (q (w 0x3ee417879d123e 0x54687814b08b9 0x45e00a86d081fb 0x66a08cc9a10039) (w 0x136c0cd4127808a 0x4de0738e490702 0x47c1f8863f1f55 0x11540fd83a50746)))))) (q (q (q (q (q (w 0x546984149802a 0x53e2b386528297 0x21aa021c6110085 0x47c0164153974e) (w 0xb600a804f0096 0x1b7418d840112a1 0x35a0aac3550312 0x35e44388730faa)) (q (w 0x38ba03cc0790ee1 0x1d0c3a5848f064a 0x55e1a4834b0dba 0x55c0ec81cf1499) (w 0x5762b4837b06fe 0x1e9c2b481fb1b01 0x57e3d587a90f2a 0x2f6c26d831b0e81))) (q (q (w 0x158c2b08b1107a2 0x59e444801c82cb 0x1ac05d85890ead 0x266297809882e7) (w 0x12c09b801b0009 0x15fc35a401b802a 0x545ab417f8b02 0x6c61fb8c84830b)) (q (w 0x235416c867909d1 0x8f44a641bd8bf6 0x104415487091d8e 0x6fe2db86131176) (w 0x161413b8b9d1c19 0x16dc3ed87090356 0x22ec27387188383 0x16dc30981c109d2)))) (q (q (q (w 0x19e40cb41c19536 0x7361888298838f 0x382c6c9822f05d5 0x139c40441cf8522) (w 0x2c020e8c01508da 0x175444141d389d6 0x7562b084cf008a 0x11dc33782571545)) (q (w 0x15dc0e041dd802a 0x6f654d85b7037a 0x54353853d07f9 0x786645888c8383) (w 0x1a62101c671154d 0x164a102c19d135a 0x20ba107c57d0af6 0x30d2064c8210192))) (q (q (w 0x2c1c1eb421b9e8a 0x175c2f783f10746 0x11dc2b387571a4e 0x87e00a81fb0176) (w 0xecc060ca5b0181 0x32e409882ce844b 0x2a9435b422d802a 0x8d629d835314ae)) (q (w 0x7ce48781f30cf9 0x20bc3ce8f4514ad 0x1d747a28ce68477 0x1d546658ce6847b) (w 0x95600a88c6847f 0x5aa12bc0150a49 0x544dd416b802a 0x96e00a89c084b3))))) (q (q (q (q (w 0x29a212fc015141d 0x5454b4263802a 0x9be00a853e84db 0xe92138c015185d) (w 0x543704273802a 0x9de00a8c6084eb 0x2df213ec0151945 0x547b24281802a)) (q (w 0xa4600a8932850f 0x3f2a025c0150095 0x542424293802a 0x13e00a804e8533) (w 0xf2214dc0151fb1 0x54036429d802a 0x85e00a821680db 0x412150c01515d1))) (q (q (w 0x542824105802a 0x51e00a8146854f 0x1482154c0150a81 0x5431b42ab802a) (w 0xb1600a8a92856b 0x13201ac0150069 0x54201404d802a 0xb6600a8986859b)) (q (w 0x26d2167c015059d 0x541ca42e9802a 0x4ae00a812a85d7 0x1242180c015070d) (w 0x14ec7a34015802a 0x8fe79d823f179a 0x20b444c84bf10dd 0x71612281c48617)))) (q (q (q (w 0x862052c0a50039 0x9140e44219848a 0xc361228abc8393 0x1ed2187c2451531) (w 0x9146314319848a 0xc9e12289b8863f 0x27c2198c2451889 0x91437d4339848a)) (q (w 0xd6e1228a7286a7 0x2c4a1afc2451c19 0x9146c94363848a 0xdbe1228b7a86d7) (w 0x2b421b8c24516fd 0x91450c4373848a 0xe06122862e86f3 0x20020e7c245039d))) (q (q (w 0x52c00e4385848a 0xe1e1228aba8297 0x41210bc245042d 0x91419d4105848a) (w 0xe561228a6c8677 0x116a0a3c245028d 0x91406743a1848a 0xe8e122858c819f)) (q (w 0xd21d2c2451029 0x1afc00e4035848a 0x4ae122812a803b 0x2aa1d3c2451dd5) (w 0x4c05040ab848a 0x17040cb40a1801a 0x16f40e386a4848b 0xea62978bce838f)))))))) (q (q (q (q (q (q (w 0xeae22a85270929 0x1bfa102c3ad0409 0x262446a85270886 0x1a5c34c865d0b5a) (w 0x5bc3b443af89aa 0x5ec074805a876b 0x69c45682e3160a 0x15ec321405b864a)) (q (w 0x16b43f443258b02 0xeb422a85950c8a 0xb8c06f8bfb0f1e 0xbec02d43ad89de) (w 0xdf41bf88ad057a 0x80c12286a680b7 0x7440cb42458652 0x49a0e8c2391602))) (q (q (w 0x39c58280e9000a 0x3d64a380f4824f 0x230a1dcc0e50f21 0x1a9a1ddc34f0d22) (w 0x1e3a0e3c329038e 0xca627780f908d6 0x2d423384991345 0xa3461b43c38516)) (q (w 0x316a1e4c2610dde 0x2e0c0d38b3d06ee 0x7ec0f083cb8516 0xa2411541e18516) (w 0x81451b43d1833e 0x1b9426a80ec840b 0xd2c13286db049e 0x230401483c31302)))) (q (q (q (w 0x1a4a014c28b05be 0x208c4138201034e 0x5bc2fa40ed8f76 0x1aac16a80ed18b6) (w 0x99c17f837b128e 0x5340a5898104d2 0x2d446d480bc81db 0x8cc2058c68817b)) (q (w 0x15c05e8021019a 0xec405b840d072e 0x6941238bd90312 0x316c19280df02f2) (w 0x27b41a4828b1bd6 0x251c16a80ed0b16 0x52c4c0826904ce 0x15dc17f837b068e))) (q (q (w 0x5942e94057816a 0x16bc015840104c2 0x30a405c82830dba 0x20a4590879d1866) (w 0xb8446087bb1046 0xb5449181a718b6 0x99c17f837b016a 0x1e7205ec98104d2)) (q (w 0x3363dd882302aa 0x1e9c3ca80b70051 0xd341a48deb1872 0x138c26d84df019a) (w 0x2f4309824f0002 0xdec35580b500ae 0x9a4133826505fe 0x1b22000c14b1302))))) (q (q (q (q (w 0x4343b587630342 0x2d416a816f0176 0x135422840298296 0x1d5c014802100af) (w 0x27b41a380b505aa 0xdec0a589470002 0x2fd4693402985fe 0x2d1c319876b07b6)) (q (w 0xc242af85ef0b72 0x27b401486130d9a 0x251c05a82d50566 0xd1c4c082650296) (w 0xa600082ff06f6 0x2f6405bc22b12c9 0x54c05c817d0572 0xb84460857d019a))) (q (q (w 0x11d40d3869d08aa 0x2d43ab892302e6 0x2604134826706f6 0x137c26d84cf0296) (w 0xa402b802108a2 0x2e600082d505fe 0xd343d5821f1ee5 0x184c18485ef019a)) (q (w 0x137c01086cd0172 0xa4228805709b6 0x99c13483470002 0xb544c0837b04ca) (w 0x617f814b016a 0x2e0a014c26b1fbd 0x1ebc1a6895707a2 0x19d470f89650052)))) (q (q (q (w 0x224443f882d05aa 0x2d4000814b0fc2 0xa2416b80b68003 0xbe41be8b8317b2) (w 0x605180008053 0x2e0c693827f029d 0x1b1c36183470bde 0x9e01381f2816f)) (q (w 0x16d205cc2830401 0x9a405c40498092 0xdec1bf82dd044e 0x7d413388ac8173) (w 0x2e41aa8722817b 0x2c84354837b06fe 0x208c3dd86890d56 0x209c00080bd034e))) (q (q (w 0x144205cc0b51052 0x243c0f9886d0fa2 0x1d5c05c80cd8cde 0x2e600080b505aa) (w 0x77c0e38239080d 0xd7c1d286071502 0x16dc30985a30742 0x1594041837e81db)) (q (w 0xe0ee80028107 0x2b7426782f70105 0x16dc0768577122a 0x20740a580b90107) (w 0x2e600080b505aa 0x69c3b4816f0f51 0x52c62d894712ae 0xddc02f414f8172)))))) (q (q (q (q (w 0x3a4582805b072e 0x1e340cf83ad0042 0x69c1e582e30fb2 0xbdc145832505aa) (w 0x5b4491405b85fa 0x16c443878b1706 0x2d4145814f05fa 0x3340a580010172)) (q (w 0x405a82d50eae 0x17c54d808280bf 0x405a82d50296 0xdfc1ab87228003) (w 0xbec488405f86f6 0x69c05e805f05f2 0x20a45908827105e 0x2d400087bb1046))) (q (q (w 0x221c02d83ba80bf 0x20e0b7891e80b7 0x2e653784670eba 0x17e0a5800100be) (w 0x784449805b08fd 0x2d400082d500be 0x2e4416405b8296 0x9a4621405f8002)) (q (w 0xdfc16e82e106ae 0x2d2c41040b986f6 0x1a94010865d0176 0xb540cd84cf008a) (w 0xbe417d86dd0eae 0xbf43be8245081e 0x2f405c82f7103a 0x20bc41381a71052)))) (q (w 0x17c02d87bb1046 0x11605a80010296 0xddc57b809313d9 0x2e416a8045123e) (w 0x16c411882f034e 0x209c000814b017a 0x1163dd80b51052 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980066359),(1,1139547609352388722),(2,1841990940500246534),(5,98967590600839),(8,98967590600843),(10,990912328974418034),(12,107212048482320),(13,569507731039753304698502922250),(14,1761326),(15,136127736052550021139351646821938815442958),(16,14362787926),(17,94018043199622),(18,517972787932028935),(19,626472923849588141666990268530),(20,264949393766436777120714055714),(22,614087780763781106071681982551),(24,109962371203209),(26,7969961792936845852719),(29,282282671412360457166193565743),(30,896319142465953906),(32,70730204047590304023756826),(33,139103993348314),(34,126456319918135),(36,297137347420929252496962289698),(37,126456119214201),(38,4381532852081048213366829793575056),(39,1117019163707261062),(40,1121499123834839191),(41,1035946125889323158),(42,9187451426292628529286),(43,139096341798968),(44,563004931284639770),(45,126456320385079),(46,20605366676720917908702815054700265506),(48,9335038892432046751883),(49,74961444114485487694438422),(51,774704908217745549),(53,986406528108871734),(54,126458670014677),(57,8080520683831348519046),(58,517972787932651562),(60,1135024763506229351),(61,37783138202546107157233711),(62,3154403342),(63,120960977617083),(64,65891770349261106275082321),(65,138550948536381),(66,16643825752),(67,16979959863),(68,70730646931614495156912170),(76,50029725433871),(78,66524413141017),(80,1597611),(81,231),(82,9597673518),(83,15435751459),(84,14295900304),(85,5132063719016273337798214707732527),(88,1121523864993980569),(90,235),(91,76473561092587862926778415),(92,20771499876439666152293842482836586530),(93,8338914727845095194738),(94,481941788668846125),(95,282280555386464868729455443995),(96,4612199483766395822150),(97,3154452505),(98,954879131560116373),(99,9335151500564874297500),(100,9298276025718332145722),(101,8338910223695779127410),(103,569517707998390764681026519087),(105,76171514186254065438736499),(106,297135835857889432578336325656),(107,38884584083475230939862803614034944044),(108,131404190359666),(109,247614909666638251466359636002),(113,14362820694),(115,1024077),(117,1837537374155407385),(118,76473745609629774414004271),(119,986390583378493498),(120,37782621468501274320453657),(121,1035946122064060530),(122,1134986274894446639),(125,9297996768450333007930),(126,71032509456158425533882522),(130,1035946124077326383),(134,121510666362994),(137,1139531665628430507),(138,68727597629465),(139,238),(140,1040455772025577518),(146,138553096020061),(147,2535548814760629419186141020741642),(148,9150566947543755718738),(149,100615851237423),(153,69521278227975674916429849),(154,472926894779105337),(155,224308761665636),(156,75263971167721363864731762),(159,630798),(163,1053962721878499375),(164,5131991907914528449223905023320111),(165,46),(168,103916131229862),(171,20605468108577185721562238706178654242),(173,76473745506026091659526317),(174,2515315931222801004913538726559778),(175,318542513907240160191262241387372888784924),(176,702640715096104976),(177,8486322008206633984042),(179,1794094),(180,37480722140563735369343010),(181,10335993998),(187,80273610948643),(191,8389435452),(192,873790146729820294),(193,873792345753075846),(194,8486470663287348846742),(195,124804368777350),(197,9187532510879211233394),(198,76171477094560799264915570),(199,76471457997162163891142791),(201,623996741244247920398138277975),(203,116561924391106),(204,1139532216458084546),(207,960671695807917995167299452962),(209,8486326530504804843567),(212,34458075478080090248937514),(213,127007553036433),(214,616563963000015300279040434230),(215,8634062633022300176498),(216,481941791085092878),(217,626472924144713527747822157938),(218,16617195864489124568339110882378334214),(219,1837526379173314600),(222,1139547610425729139),(223,1121523315976618128),(224,9187514495383337795768),(226,819747502366441519),(228,1035920284480225327),(229,1135043455808045143),(230,1121514516997644435),(231,1139539913509126191),(232,623997043918591349651263733875),(233,1135044009725075571),(234,123319731881152216023269435),(241,1139547609352282265),(243,30226503045510964816584726),(244,15053106169082238656534),(245,9298280536465255104627),(246,623996740358795194363834056818),(247,136904701657254),(249,76473745587089785239273586),(251,544983387358937113),(255,123617277191998415179104281),(257,1121513417552896114),(258,4827785450540500468729912215527449),(259,8043748798918967836787),(261,968390482211733654),(262,130857723101233),(263,6913040422),(264,11409694766),(265,120409073827982),(266,118761685950611),(267,70730241085224981237751855),(268,1053936882281431087),(269,9150566947543755980858),(270,972895730301067417),(272,224307083698201),(273,119309226369078),(274,4612199485416468578391),(276,6107562013),(277,1751926095852224527),(278,76170960698353014797861002),(281,1139547059865100403),(282,1121497470674100253),(283,968356942274027558),(284,1121515618656944322),(285,9298276008122253508666),(286,1116994972370993210),(287,1135043456009437328),(288,76473745587108477003858034),(289,9298212941230567546955),(290,9187397389696317464690),(293,76472896852210410891444338),(294,4464575984431777832985),(298,118211527385238),(299,120410617757850),(300,118211594215559),(301,120410617782426),(302,1135043460169924696),(303,1053963273782313164),(305,118761685926023),(310,74961333870937287085834423),(311,9335070435223637811314),(312,1035946125889290383),(313,9335038905077571535002),(314,972895730300936330),(315,128107534688406),(318,102814606057614),(320,9150688560678224183411),(323,9150553451042148909206),(328,8080637777418975797363),(329,945858186396508249),(330,1823976541990764550),(332,69521278376613707965841523),(333,1139531116342124698),(334,1053963273782313099),(335,102816485367922),(336,70730241085215083955568755),(338,102816619585650),(339,972895731307700371),(340,986372986695770134),(341,8080637785666051260531),(342,819735406262214710),(343,819754100241612915),(344,8486484141646006648919),(346,76171477238713925323776114),(347,9335174018014933221490),(349,824258247879999602),(351,16617216149372794319487497537677664282),(352,4462655056206179551408873255616652),(354,74053569468954403721560179),(358,8117553800061971415155),(359,76170960698353014797861020),(361,8670811987839701573747),(364,1121523315238314134),(365,136897050124345),(371,842273745968218226),(372,1139531115805499549),(373,9150580474289180573846),(376,9150566931050275725393),(384,84672462856327),(389,76171477202669179346247709),(390,1053958323831988271),(391,1035943925054070831),(396,616566079210716153310124122159),(397,1824012830304206920),(399,8670987639222432776239),(402,7718346802),(403,569508639874070957905364803631),(404,9298280536464851935347),(408,71939609680754869359657007),(409,70730646652354481600380956),(412,569508639874070957905968783407),(413,76473192009125537338515503),(415,136353804386396),(424,139103993200816),(425,1121524411528167471),(428,1892571),(429,8486331036855090610223),(433,9003065053097269018671),(437,9335110971466762780719),(438,1117012564825276509),(439,569508639911113083534466506799),(440,569516196250901509625036562479),(441,1053936882281472047),(442,968386083359834265),(444,76473708734156024966963247),(448,5132029044302060202455005937057839),(449,1121499123834781831),(450,76171514168239666928992303),(451,8633918497493259206703),(452,9335043393282626437235),(457,9335115471219240435867),(458,8633923006042299793455),(465,579418808837617502599097942063),(467,1071983717994905647),(468,58829979230234),(469,120406858768467),(471,1139539906461884472),(474,126454374121488),(475,284758551601791844287768707086),(476,9150269673679834505239),(478,134704738541683),(482,117661167575174),(483,8634112174271494750222),(484,92798778495582852628692822238131239721905304962875398),(486,136901479940249),(490,1121496924475826326),(494,1139513521673158810),(497,299613227610234533879222730786),(498,1824026575273435208),(503,986406526230118514),(509,247605841542286926641138581510),(512,1837523629790265373),(517,128656552321162),(525,1116994972370288697),(527,1117012564825006160),(529,8486493186235368398982),(532,139100771664029),(536,98967590625448),(543,13354803214),(549,986407080079573106),(552,139096341807160),(553,121510062260368),(555,1044962120431878259),(562,626472923665098192828168077426),(563,8120664119),(567,1121522765482598514),(569,120410819158130),(571,120410953375858),(573,8338914727844826472562),(574,9150458859502760444038),(575,9298276034512546087018),(577,8486466123397393989648),(581,579421830598381365356782805019),(590,684626314170916880),(592,247613398103517339262421909510),(605,100617193595030),(610,134702188298408),(612,9187523502580377649304),(628,116562259886225),(641,128108541304966),(647,1121499123901980838),(654,8080516178031825715357),(657,1139513522344231051),(666,9335174004268487385233),(677,98967590600871),(679,76473745587108476802629746),(680,517970588104056854),(698,15436898419),(699,15705333875),(705,1139539913911894204),(706,1121523312889266344),(718,745549),(720,1139514067938369561),(738,136354006147224),(739,626472923849565622568469332082),(745,517973337956999210),(753,990912328974688403),(756,1139547609419292786),(763,1139531114798792861),(783,968376736503914610),(784,1121499123834757255),(806,134704335839346),(820,1139547609688113266),(823,139104933027954),(830,1139547610090717298),(831,120960977551547),(833,7158178972145177116786),(834,986406529451376754),(835,1135043461982617780),(861,120410617757883),(869,76473708738656327737770163),(875,2312442301262406305528384630046738),(878,15089887040847405711394),(892,8389599285),(898,1099002568590942322),(900,136904701509808),(904,68727597391927),(915,15906463915),(918,80273610948709),(919,1035908187906162790),(935,1053922586415644778),(939,15705358563),(955,684627416971264024),(967,118761685926038),(971,9298276030114432434290),(994,136355885326525),(998,981864992377716826),(1001,481941791085092944),(1005,136904701509805),(1007,9003029041347177382002),(1019,563016481593065532),(1068,9335115465721481019580),(1086,1053962723422060682),(1103,1117019161626460249),(1104,1117012018828288152),(1107,9298212934635577892911),(1115,9298212975317508390938),(1116,8120885328),(1119,118209782169742),(1120,66524144877606),(1122,842273746773524594),(1128,8389353489),(1133,1139541563380875466),(1135,963850593868234838),(1136,1134987379708313724),(1137,1139534964968824946),(1140,9298140883638609731611),(1146,1117010367546597430),(1153,1134986279256670255),(1154,102814740168794),(1159,1139547610090455154),(1162,1139547610493419634),(1166,124259646742642),(1167,138550948626493),(1168,8389001245),(1169,1035930179346415677),(1172,1135035759427665981),(1174,6899902032168378056819),(1176,1139531664151781490),(1180,463901001343385614),(1184,18943527329466054829178639826301567016),(1185,481918149437284378),(1186,623996741834705879037878665263),(1187,3758481425),(1195,3959881757),(1196,31738066224962816346284066),(1198,9335151504415446753448),(1207,136351656902713),(1211,463901551636111382),(1216,8120623152),(1217,623992508823026389118934704154),(1221,1040433780785995891),(1226,463901001410535438),(1228,1121496924475957398),(1231,1135024764311765072),(1235,517972787932512298),(1236,1139547059932209267),(1243,136903694672041),(1249,1017933926738862194),(1250,6863013045421294633075),(1252,5387097863744825712655),(1253,136351858401432),(1255,8486322012607365177426),(1256,7932942225992777425031),(1258,58830046847058),(1260,9335174021861613166706),(1264,1121520564580032626),(1275,517963990765748250),(1284,68725584314442),(1286,1071983718934585510),(1288,8389066781),(1290,120409141239986),(1295,2028466291749516060052333485178886),(1301,68725584248858),(1303,1099002566443196530),(1308,1949915),(1309,8670816494190054449266),(1312,127008761110697),(1315,100616656593031),(1319,981868287690743863),(1320,56630755123222),(1323,8389328925),(1325,8389353560),(1333,1121530462130856089),(1335,66524144853009),(1336,8389091376),(1338,56630755123282),(1342,1139547610761625714),(1344,1139547610426310825),(1347,1121520564311597170),(1350,8781695141208057888968),(1351,6936818046562150465651),(1352,136905574113496),(1357,16711999683),(1359,9150404799263056519191),(1360,1925339),(1367,1548344),(1371,3691380761),(1372,76473708626048742719709299),(1375,50031738830877),(1376,119857237590104),(1379,136347495137296),(1380,15089999657227509891106),(1389,981886983818403975),(1392,100615380738099),(1393,1450044),(1400,1777756),(1401,4243233078744281964594),(1405,702645112874147868),(1407,986406527370879090),(1408,1135044009792184435),(1409,463903200903553035),(1410,391845606865551379),(1413,1139531660124684344),(1420,8338910223695174844530),(1424,8634112156672665083962),(1425,517970588104065111),(1428,1121523315305160857),(1429,837770147146031219),(1430,8634112154473641828406),(1438,3948067134974747607087),(1442,6936818044912748806259),(1445,68727262109756),(1453,120960977551514),(1457,48384350699527),(1458,1135033560404377661),(1460,1139531664017686696),(1463,129207784661197),(1464,15973703895),(1465,119861129666661),(1468,139104597278925),(1472,32438747373585),(1473,481918149437308975),(1480,6973707030560253460595),(1484,1116979029653635192),(1485,8389091384),(1486,1139547610493149365),(1492,968376736504135827),(1495,127557107556497),(1502,76473745587107379573063794),(1503,5839126553),(1504,819741454247182390),(1507,648596970684858415),(1508,1116992773280178230),(1510,1135043455740772441),(1511,58830046847002),(1512,753681),(1513,1103481976277581939),(1514,8120664089),(1515,8389361717),(1518,9298280537012527595635),(1519,3959857177),(1520,14905419600110645796898),(1525,1139531114798727325),(1532,68723436544017),(1533,118761685827734),(1536,981904030141407378),(1537,968374534997622918),(1540,9298212975318850830350),(1545,968354193495605302),(1553,66497856833793073716871316),(1554,8633895941007986835498),(1555,6899906535768877908119),(1556,70730646787462470421659686),(1557,873796744135131270),(1562,981886983817855034),(1572,3959816221),(1577,9335151499467107565724),(1587,1071983720074961031),(1588,139102919409821),(1589,100615448510550),(1591,963870386017198219),(1592,873799495061913738),(1602,56630687907854),(1603,120409141239978),(1605,68723436568618),(1608,120409074057386),(1610,517964540790104090),(1619,118211594363033),(1627,995415378779332754),(1637,1116978479696125980),(1645,58829979648014),(1651,720913),(1653,968374534997680271),(1654,129207784521898),(1655,118210855911559),(1657,138553096110173),(1660,1958115),(1680,1135043460170186896),(1683,486447590205251631),(1687,517972787932479526),(1693,9298001285247925452954),(1696,136353804386393),(1707,56630687686673),(1708,9298280540314417889449),(1716,85771571306524),(1722,103916131229846),(1730,101167351849095),(1734,873798944500670602),(1739,8120508433),(1744,1121523862846480534),(1758,139102986281117),(1789,4966195214),(1797,139103993348266),(1800,8633913996085943459883),(1804,8043483057952845250653),(1805,136904701354157),(1807,9150620988537844391975),(1822,824241198402494478),(1828,991305),(1829,6863017558368784269427),(1834,8389353552),(1842,7718191139),(1845,4026982425),(1853,139102986395821),(1854,1135043456009371735),(1857,8120926295),(1858,282280554316432099319631700010),(1859,309519467896823148815030018090),(1863,126453501706321),(1864,136897587011643),(1867,9187577548526832779416),(1875,123617277286604795088936994),(1879,1139541007517171728),(1883,4243233078744013266991),(1885,3154460689),(1886,1116992772810154000),(1891,136904701575352),(1892,1116992772810178607),(1904,56630687440910),(1905,1121514517064655001),(1906,136903627448473),(1914,8634098644228005576842),(1916,468430991934283823),(1937,4243233079294842822703),(1942,9150639005135377129515),(1943,8633724777281158995984),(1949,138548935262296),(1952,76473745533047689356681368),(1954,1116994972370542650),(1955,136349643571292),(1957,1135043456009175133),(1968,9298212957725321977899),(1973,963872585039945786),(1974,963856092365529116),(1979,76170960756897610527539372),(1980,1116971880478531599),(1992,8486484121852985401366),(1996,7158178974346951868550),(1997,76170960747844225811013670),(2005,481917599077490714),(2009,968376736571383955),(2012,5608467799828595679289),(2019,102814740168732),(2024,66523607801873),(2039,138549002207256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576964 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x17e5c1817d0051 0x119c1268fef123d 0x52c000888d1132 0x2d43ab80bb0042) (w 0xa2066c2d500b6 0x5fc3888b9b0fc2 0x423f80cd069e 0x52c02282d5016a)) (q (w 0x119c04187708053 0x52c000889914de 0x3b240b789448107 0xa4041834f0e22) (w 0x11405a800105aa 0x67c16e40298296 0x2c0c04b822b07f6 0xb5405d8021160a))) (q (q (w 0x220c3f2805b0eae 0x2cf413480bd034e 0x223449c80451126 0x52c05a80011ec2) (w 0x2afc0b787b08107 0x9ac3b8808310e2 0x224c7b0888d167a 0x52c02280b50002)) (q (w 0x49c0f481d48107 0x1b740d380e71606 0xd3c0bf87d9110e 0xbe4538826904ce) (w 0x2ec010805f1736 0x16c014875705aa 0x2e6c0a5834f02fe 0x11405a80010106)))) (q (q (q (w 0x16e748886a8003 0x5fc5cd800100be 0x2d40148083069e 0x7da000c14b008a) (w 0x6da014c303040a 0x28c00040459592 0x61c0c081ee8003 0x8e4153819680bf)) (q (w 0x5bc56d408383a6 0x38f205dc1070602 0xafc2b040cd81ee 0x255c29781230452) (w 0x1ebc074c34d1892 0x21fc3f0886f1732 0x942091c04b009e 0x49e796876f04d6))) (q (q (w 0x53e6008cb70cd1 0x3a1a02dc05b1125 0x9ac71e4153869e 0x17e54d805e82ab) (w 0x2d6c23c80711825 0x5aa0b2c19904e6 0x1f320a1c1430136 0xfc4e241738aa2)) (q (w 0x42c08282070532 0x6261f28be082f3 0x29c437c834f0fee 0x66636e8400832f) (w 0x13bc77180cf05e5 0x99c07840cf862e 0x3aa0cdca711736 0x112456340eb81ce))))) (q (q (q (q (w 0x37c0b580a50096 0x4c40a685650552 0x53622488b8814b 0x5a20cfc8910ed6) (w 0x1e6c4ab8c49060e 0x10541f8880b18d2 0x384469385d700ea 0x20641bc8b2d1026)) (q (w 0x204440b8e49032e 0x440187b7101a 0x2f543c941978aea 0x5ec0fc828f0036) (w 0xa4c197832d010a 0x247c11d851b023e 0x41c0b7831f0602 0x15d40e7804b000e))) (q (q (w 0x30c0cd401b82e2 0x21fc3f087911132 0x5c400d817b905a 0x1e3a00dc575039e) (w 0x38c267837506e2 0x3dc0b68e7d1e76 0x15d40e7801b16de 0x5aa0d0c14b032e)) (q (w 0x12c08381a58672 0x6dc5fc876e836f 0x149c5ad83f11206 0x8fc7a381310256) (w 0x73c00d81a1047a 0x6e0a581970aea 0x20a43d5809d0f19 0x106c7a28450813b)))) (q (q (q (w 0x1dcc061815e8343 0x250c142834b069a 0x47c04e81a11f56 0x12c083816f0602) (w 0x5a41be415f8d56 0x55e2eb815707ea 0x15a42e980c317be 0x222c3c888911e5a)) (q (w 0x57c416887f0fc2 0x2720afc1710d56 0x247c11d811f1286 0x12c083816f0602) (w 0x2760b8815f02f6 0x94c2b28307003d 0x11244a38d971d76 0x208c3ae809304d6))) (q (q (w 0x1dac5c087aa82bf 0x255c570832a82d3 0x7ec75d8755069a 0x4440af416982d2) (w 0x102c6348169047a 0x2740258007020e 0x49a0afc233032e 0x5b411e41279ef2)) (q (w 0x4c40d240fb81f6 0x2408380fb02d2 0x274093804b02be 0x6e0a581970036) (w 0x1eba04ec1251d05 0x38c04e830b02de 0x12c0168890813b 0x38c2ba809d06f2)))))) (q (q (q (q (q (w 0xb60cb80bb02f2 0x73c04ec1cb1a41 0x65c0bc80e30aea 0x20474740fb805a) (w 0x3ec09384d51172 0x6c0bc80e3005a 0x6e051814b032e 0x86a016c31b17c1)) (q (w 0x106c4a3408182e2 0x24c0d840fb8eba 0x1d7441088271052 0x24c13580cc824b) (w 0x1d52066c75d01f6 0x3ee75d8763157e 0x57e3a98ee10f15 0x1d6c5fd8093087d))) (q (q (w 0x38c0b780f902d3 0x55c693417b8002 0x73c59688131c22 0x30c5ef819b1032) (w 0x1a242ba816d0ef6 0x6c40687b71006 0xf120abc14b0002 0x115c50685830652)) (q (w 0x7142bb87db1c36 0x16dc59483190b0a 0x3b1c54882d10c26 0xf120cbc0010446) (w 0x7ac6ac845701fa 0x2a040f281df1602 0x65c0d684c91016 0x162c2db86131d8e)))) (q (q (q (w 0x6c0a58bc102ae 0x5ea07ec0010446 0x1b220abc0010446 0x355c76380d70bf6) (w 0xd1c1a588190a4e 0x29c42b182f7057a 0x11240ab894706fa 0x200c0b8875b04d6)) (q (w 0x52c00082230036 0x5bc084816881af 0x55e000822301c6 0x4cc1b581310541) (w 0x20640de85350aea 0x30c673819b0eb6 0x1dec0ab84a909ae 0x3f4003800901ae))) (q (q (w 0x440187b7101a 0xb0206bc14b0036 0x1f6c70d80a908a6 0x5ac6d080650b0a) (w 0x4b42db82d90376 0x42c6018327138a 0x2942032c12b02de 0x2a63bb872f09ae)) (q (w 0x57a07ec49d0905 0x3f40498449177e 0xc9c06f80e302de 0x5b405180650256) (w 0x1960a580d70036 0x1da424e8b230ec5 0x3f4049815481fb 0x4c40bc80e3025b))))) (q (q (q (q (w 0x5bc19c816b02da 0x4ac032898b020e 0x1eaa032c14b01ae 0x52432040d782ba) (w 0x20640e78b2d1026 0x1a9c11a865d0b82 0x15d4074880b0d4a 0xbdc111880d0f6e)) (q (w 0x1943cd834d06f6 0x40a5801b1006 0xd6c165836e8293 0x2bc40aac9b70d4a) (w 0x33cc48f837b05ee 0x55e2ba81cf1542 0x57612b830f0555 0x191a0afc3bd0589))) (q (q (w 0xbbc13f832d1642 0x2de448f837b05ee 0x1154289823902be 0xfc12c811f17f6) (w 0xce419389c5117e 0x524032810b020a 0x269a0afc14b0036 0xbdc1f8837f048e)) (q (w 0x2e740778e4b02ba 0x16440ce85ad1656 0x2c8441483b31852 0x3d02077c0e3104e) (w 0xbcc7258b9101ee 0x1e9c06b87a882bb 0x21dc25040d792ae 0x34bc231848d012a)))) (q (q (q (w 0x5a61d98a75190a 0x9a413382850db9 0x221c200837d1706 0x5a443989230f52) (w 0x111c16683f116c6 0x15842b28527082e 0x67426780e3014e 0x35c17b815502ba)) (q (w 0x1a2435580a701de 0x2232077c0e302ae 0x29443c5832501e2 0xbb406f80f704fe) (w 0xcca078c2f705e6 0x295c0aec7a90766 0x29c078819d1f36 0x99c17b8155099e))) (q (q (w 0x247c1be837b04d2 0x55c0af80e301de 0x6c032814b0292 0xbcc26782b081df) (w 0x3dac61a40f182aa 0x1a2417b831701ae 0xcb206bc0e3014e 0xd34177827f0916)) (q (w 0x30d47c8815d01be 0x55407884cf033a 0xdec355891e81e3 0x38c07882f701ae) (w 0x1940ab80ef02f2 0x28c0a4801b0296 0x3f4400f85648037 0x112475d834904a6))))))) (q (q (q (q (q (q (w 0x3b24049826b1b2e 0x5bc40b880d0eb6 0x7e0a580011006 0x9a413383070331) (w 0xd34624837b0ac2 0x23d42b2844700cb 0x52c40687b700d6 0x200c00f879b102e)) (q (w 0x202a035c01b0002 0x20343db880301d2 0x1e6c03580938002 0x1da200fc001003e) (w 0x5bc0468a751bf6 0x38c25980df02d6 0xfc400a84551a82 0x6c63485470536))) (q (q (w 0xfba035c13102da 0xbdc6c240d78216 0x1c411e80f5031a 0x37c5ad816b02de) (w 0x5b42b082a90a4e 0x6c09880d701c6 0x350407180a50256 0x4c40b6801b01ae)) (q (w 0x97a035c06b003e 0x329c17585c5016a 0x42c2258477030a 0x49a052c01b003e) (w 0x38c26a8d4102e2 0xd3401d8c4881af 0x46b480cd033e 0x19457d403b8036)))) (q (q (q (w 0x2140d0845100cb 0x31241a6894081d3 0x3cb43d789570186 0x111c074882d0f22) (w 0x159401d8171014e 0x38c00080d7010a 0x1ac0528167016a 0x3d2a01dc01b003e)) (q (w 0x158422380a700ca 0x350420d899f010a 0xdec0718e7d02e2 0x1ac01d8167123e) (w 0x251c757403b814a 0x193417b86c3016e 0x6e414382f305ea 0x238c025800b148e))) (q (q (w 0x36f467c8127019a 0x45c05a89310296 0x42c00d803b021a 0x3482032c16f003e) (w 0x1940b7806b82da 0x48c04040658076 0x2b6c67740818176 0x2fec22a81290096)) (q (w 0x20456084cf0f1e 0x7c01d80650216 0x2dc0dc84c480cb 0x67c0928dbd18e2) (w 0x1c05d852705ee 0x38c0258e8300ae 0x45c67c8b19016a 0x7c01d814b0256))))) (q (q (q (q (w 0x48a052c0650036 0x29441681270176 0x7c01d80b50296 0x48c05d806a814b) (w 0x7c01d80a50192 0x49c0a5406b80ca 0x20456080b509aa 0x38c00f803b00d6)) (q (w 0x1d7200fc0a300ca 0xee410882f11a2 0x19648f88e91305 0x33e40a980271031) (w 0x200c05a8a391c22 0x7c0b38001101a 0xb1c0f940278036 0x17bc2b3890f14fa))) (q (q (w 0x3a4461285d71032 0xfdc401801b003e 0x2d470880011026 0x4013880b0296) (w 0xd347428c48804f 0x6c05a81671c22 0x9c3cd880d1006 0x9c3cd80930002)) (q (w 0x4e40c240278002 0x29d2035c10b08ee 0x3dac41385610756 0xc542e3408181c6) (w 0x24e54385470a9e 0x54a03cc0791119 0xd3c5fc817f1e5e 0x2d4000816f00f2)))) (q (q (q (w 0x5b404980810296 0x33e4051806b0262 0x6c00f80271472 0x119418b80808127) (w 0x90433e85430a26 0x28c51c8cf900d6 0x24c00d801f004e 0x99c5eb80da8103)) (q (w 0x14ec52b80e703ae 0x247c417837b06fa 0x1eec411879d0102 0x33e403580e30296) (w 0x6c0138a390146 0x1582040c093003e 0xbdc18b89571eda 0x904293854308ca))) (q (q (w 0x28e40518cf900d6 0x24c00f801b004e 0x3d840d4406b8102 0x6c05a80011106) (w 0x7ec11a87aa814b 0x99c052817f02a6 0x247c1bd837d05ee 0x4049808100d6)) (q (w 0x7c00d814b016a 0xc0b7803a80d7 0xee00d801f00d6 0xec071816f0249) (w 0x1dc201dc06b016a 0x7ec75d87631d22 0x2d4001816f00b6 0x7c00d814b00d6)))))) (q (q (q (q (q (w 0x24e0a7867c8103 0x29605a816f114d 0x2941a7817f02a5 0x204049805b03f6) (w 0x2d400087570076 0x4ac00d801f00d6 0xee05180270296 0x20bc1bd82db1695)) (q (w 0x1ac00f8821186a 0x3daa040c03b123e 0x133c001866f14d6 0xec0358c350102) (w 0x20600d801f004e 0x31c67c891d1779 0x62c001866f022e 0x9c00f801b016a))) (q (q (w 0x16c0bf807a804f 0x204013891f00ca 0x2d4000803b0296 0x6e035801f0036) (w 0x38c06f80f70151 0x3400980171806 0x7e00d8001100e 0x7c193867d0459)) (q (w 0xe44025884f1542 0x4c1ce838f001a 0x201c0b3839b002e 0x9e1ac80010036) (w 0x211c42981fb1915 0x68c676867d04fe 0x7c427814b064e 0xe341c783910096)))) (q (q (q (w 0x5c006881d0142 0x7e000801b100e 0x7ec0b6817101f5 0x1a647dc80b5108e) (w 0x2a3442785ad09aa 0x7c3098a9b0232 0xe440138c0301c6 0x4c1c58399001a)) (q (w 0x20740008807002e 0x6e19180018036 0x151c14d87270d95 0x4ec1b482e90bee) (w 0xa5c000401f8002 0xee14f8000804f 0x202dc3610001 0x51400040658d06))) (q (q (w 0x1ee0a0800080d7 0x2040c3350001 0x4f400040a1825e 0x2a619e8000814b) (w 0x205bc3410001 0xda400040bb8686 0x3261a28000818f 0x2066c2a50001)) (q (w 0x82400040d78546 0x38e1b3800081b7 0x2074c3650001 0x241400040ef866e) (w 0x3d6462800081e3 0x207dc30d0001 0x2764000411984de 0x4964f080008247))))) (q (q (q (q (w 0x2093cc870001 0x2fac000412984fa 0x4be51780008257 0x2098ca3b0001) (w 0xa44000413986c6 0x4f67d980008277 0x20a0c3810001 0x34ec00041459f8e)) (q (w 0x53e1c380008293 0x20a9cba90001 0x2d140004155951e 0x1fe03f800082af) (w 0x20aec51d0001 0x2744000415f8cfe 0x5a619d800082cf 0x20bcc5230001))) (q (q (w 0xe54000417b8852 0x51e0a38000830b 0x206cc0d90001 0x178c000418b85a6) (w 0x65e35d8000831b 0x20ccc6210001 0x144000419b8a1e 0x686173800080a3)) (q (w 0x20d2c92d0001 0xf400041a9942a 0x6b64ae8000807b 0x20d8ce7b0001) (w 0x187c00040cb8196 0x6e66488000836f 0x2039c0730001 0xe0c00041bd9f32)))) (q (q (q (w 0x71e6138000838b 0x20e5c2130001 0x63c00041cf87ba 0x60308000831f) (w 0x2e2030c01b0dad 0x151c089401b8036 0x7b205cc0c718d2 0x11dc23d89c3056a)) (q (w 0x1a1c48e829c8227 0x270c38284770226 0x21bc17f80568227 0x16042bf86b283a7) (w 0x67e0cf885c83ab 0x5363b1814d10a9 0x217442a83a90f45 0x2e605c812a83af))) (q (q (w 0x1cba099c4d70265 0x386464a417382e6 0x1ec050811f01e2 0x5c43b141dd814a) (w 0x10c20f0c4490f0a 0x7960ae805b01d2 0x27da0eec1dd11bd 0x28420f4cc950486)) (q (w 0x7a443887a5149e 0x41c0b98c6a83d7 0x16c2a5417381be 0xbe416e405b81d2) (w 0x7d402440e98506 0x1264ca893903b2 0x17ec46d80ef0725 0x10e02186111c16)))))))) (q (q (q (q (q (q (q (w 0xf2202ec05d1a5d 0x9244c0837f03b6 0x1740fa8f23004a 0xa52012c1a701d2) (w 0x2304170828d0056 0x94c5f0804905fe 0x1740fe80e9004a 0x69c6978f23079e)) (q (w 0x7e00f812a804b 0xae18a81bb0335 0x2c407f859f17f5 0x9a40ff404989de) (w 0x622058c0eb04ce 0x1a541bb87f702fe 0x197c37c8e4912b2 0xdf4753837e81d3))) (q (q (w 0x322074c13701d2 0x3ae43e825700ee 0x2f72077c2e50175 0x66c1a981c90322) (w 0x2ae06380aa81ff 0x81a063c1830349 0x31bc0b5412b8782 0x50409bc1710136)) (q (w 0x30ac0b5417f8296 0x8620c1c14b178e 0x53c0d282af032a 0x52c0c1814e8313) (w 0x12602483cc8307 0x4a20cac1f10349 0x4a60078171178e 0x2cc13d86250991)))) (q (q (q (w 0x2e42a281d08377 0x6ea0e4cb710c26 0x1540e4817509d2 0x2dc425e846d01f2) (w 0xaac12b815f02d6 0x31c03b806900de 0x69c11b4055834a 0x17c609872f0532)) (q (w 0x52c076838480bf 0x21a40f3878a81db 0x1e320ddc8730faa 0xb8452782fd00ea) (w 0x1d604481bb034e 0x37c07c818b032a 0x62c2bb80ed0532 0x17e02a814b00be))) (q (q (w 0x248435c85ef0419 0x158c2218d6906ba 0x3adc3b541bb99e6 0x2240b1826b0ed2) (w 0x15dc0df81950113 0x84063818b026e 0x1560a5805500be 0x1c2402980b501f5)) (q (w 0x5ac5e380ad015e 0x51a029c00f0206 0x17e0a58055016a 0x1dec3c58eb70f19) (w 0x840dfc133032b 0x17c05a857701da 0x52c02a812900a6 0x156309833080a7))))) (q (q (q (q (w 0x15845e48977113d 0x3e44b7805501be 0x5ac2bb84c10a4e 0x62c155825702be) (w 0x694063807700de 0x62c06340558296 0x2f345088cca80bf 0x34840b78cf30ac2)) (q (w 0x3e403a418b92de 0x7c4037816b01be 0x17c0a581a5018e 0x17e051805300aa) (w 0x43c0b682f1083d 0x31c037813702d6 0x840298055034a 0x127c10a405580be))) (q (q (w 0x62c0c68b6f0aaa 0x3ec138405f86a2 0x28c2ba810300be 0x2f1c0b780af015a) (w 0x40c0b58129001e 0xd1c06881a880bf 0x1584293837b00fe 0x14c02f8d4112de)) (q (w 0x1d60a580550252 0x15841d780ab06d9 0x844b780750326 0x4a4029805f1a82) (w 0x2da203ac14b00aa 0x110c29381b10356 0x15840c9814f0306 0x3c03a81470aca)))) (q (q (q (w 0x14c02f8d410042 0x1d60a580550252 0x1d405a8147037d 0x4a4029805f0042) (w 0x622029c14b00aa 0x24003814b016a 0x33cc19f405380a6 0x18d202ac16f02e2)) (q (w 0x12ec360825504ee 0x42c45f842302ca 0x218202fc0a305aa 0x3504025c04b0552) (w 0x6e406f80f700a2 0x17c09d821702d6 0x504039800101c6 0x6051814b028e))) (q (q (w 0xd40ba811b1b09 0x41c18082a102d6 0x14c05c8001000e 0x60a580b5028e) (w 0x1604249868f01a9 0x19141bd8f3b0ac6 0x15540ba840f0222 0x11b4293815904fe)) (q (w 0x57c0dc834708aa 0x1c4037807304ae 0x42c45f8c130286 0x17e0a382d50952) (w 0x1446a080a30095 0x5ac0dc80df01ee 0xa84155813b00ee 0x572025c14700be)))))) (q (q (q (q (q (w 0x7140e481e51846 0x12ec7bb405f8332 0x13f419089cb04ee 0x31402f85c51142) (w 0x9c6c2811b02ea 0x53c0b5803508da 0x41c180887d0542 0x51c000804b000e)) (q (w 0x605a80530296 0x216a01ac10b0531 0x7c43e3885d00ba 0x2dcc06f81c71f22) (w 0x5ec560404b833a 0x12c0b5809b00de 0x26dc18a84cf0336 0x13c05181790d56))) (q (q (w 0x52c0b48141006a 0x8bc0ad40358146 0x7140cd80e3039e 0x1d8c57987608097) (w 0x12c0cf84490ed2 0xdc10383c70886 0x5ac13f808d0072 0x1c0838301029e)) (q (w 0x52c0b480a3006a 0x16c0778bdc800f 0x16dc03781751b42 0x33ac015804903de) (w 0x22fc16a82991826 0x2ebc2c2402b8216 0x20c5e389990b6e 0x3c06b8105039a)))) (q (q (q (w 0x22fc085814b0056 0x1d94074876e8057 0x38f4604807d04d6 0x42c14c8ceb0b16) (w 0x35d405d4035811a 0x272c52082190a96 0x4a40828153027a 0xac01a800f01ae)) (q (w 0x15dc0a5810b117e 0x14c05a8001000e 0xae30980d2801f 0x5cc00880db0191) (w 0x1d82008c10100a2 0x6f404d812d128e 0x440d1831702d6 0x3fc17b8311062a))) (q (q (w 0x1c2bb814b0056 0x3c02980b50002 0x3dc02a8d208023 0x34840b681ba806b) (w 0x1540278c090c26 0x4401a816b011a 0x2d40008007001e 0x3f43b0400f80a6)) (q (w 0xf3417b837f04d6 0x462bb802b0336 0xeda015c61318cd 0x5b442a885b19e6) (w 0x1f4690809d033e 0x81c008802b16e6 0x5ac0468039006e 0x3c00481070602))))) (q (q (q (q (w 0x2d42bb8001000e 0x1d3a000c14b00a6 0x1644708043179e 0x61c70c872d02ee) (w 0x1ec08f80f1028a 0x1e03580a50142 0x26052806b0255 0x22007c0590f49)) (q (w 0x15c1dc40098212 0x846a0896f00c6 0x32540a6886e8023 0xd1c0c283890a4e) (w 0x21c00881711d92 0x39f2008c0210082 0x10400881eb02e2 0x52c07680090042))) (q (q (w 0x1ac05280a1023e 0x2d42bb8001000e 0x1dd42b480248013 0x963c3878d0f16) (w 0x2f4c1c4806d18a5 0x947358347030a 0x204a015c6ab010e 0xd63cd880b0752)) (q (w 0xac77281e30015 0x387c16e402b810e 0xd1c0c285a104fe 0x1aac4b7802506f6) (w 0x644164804c804b 0x6140ab81551572 0x3b245608347099e 0x1ac050802502e2)))) (q (q (q (w 0x21c03d82190212 0xd400380a50056 0x9608f806b0142 0x7547328509001d) (w 0xac22a82628057 0x33cc45b8561099e 0x1ac0508007004a 0x4fc18d4007823e)) (q (w 0xdf417c8be10492 0x3254434402586f6 0xe242d685271df2 0xd1c0c281550d4e) (w 0x133c26984d1004a 0x6540b880891582 0x440438133014e 0x2240f88b73006a))) (q (q (w 0x84099819502e2 0x22dc0f4800e8023 0x2dcc053801119e6 0x2d400480070042) (w 0x294050811f0296 0x56a003c00100d6 0x260e2860910b2 0x2ae43638ca705d5)) (q (w 0x9c04081670502 0x1ac103803f05ea 0x29416a807b1826 0x9e40ba400f8216) (w 0x3c0e280cf0012 0xefc0b380a10296 0x81c01f82f50102 0xb5403d8c1300d6))))))) (q (q (q (q (q (q (w 0x1e92004c10b014a 0x24a445b8bcf1422 0xbdc0048cf306f6 0x1ec08f8c1302ce) (w 0x403580a50142 0x28c05a800705aa 0x29403d81dc8013 0x135c0f0400f80d6)) (q (w 0x158c2b081d7192a 0x11c13d80b28023 0x110c2ae8ac1013e 0x22c012c1d7083e) (w 0x71410c818f1352 0x442938cf30362 0x1c05a8009001e 0x28403d811f0296))) (q (q (w 0x1dc2000c00100d6 0x1e4a3837b02c2 0x2c4446400985ee 0x2c440c400f90e6) (w 0x153a008c80d0ef6 0x19bc0d98e97035a 0x6e46c681a0804f 0xae00080cd00d6)) (q (w 0x1dc1678159024d 0x1a1400a81af04b6 0x2d9200ac06b08ee 0x83c0304037876a) (w 0xb8416e80e102fa 0x39ac1338037034e 0xbf455b89470186 0x2fa01bc0010296)))) (q (q (q (w 0x296c5048a2b088e 0x1e1407383f71caa 0xdc3c387930f1a 0xdf201bc4a90002) (w 0x13840e0840f005a 0xc142b084cf09ba 0x1e6c1ae8a1105ee 0x14b45e8875b02de)) (q (w 0x20343bd88191016 0x540a580370f6e 0x2d400180a308de 0x133c4e740158002) (w 0x19f418e84550bd2 0x3a013c021004e 0x2adc16f8a5102fa 0x3e26b80e505fa))) (q (q (w 0x2f426881350035 0x69c060859501ce 0x1e4c3c6878b0766 0x400787870eea) (w 0x135c112400f8296 0x20343bd88111032 0x36467c8027001e 0x5405a8021022e)) (q (w 0x6ba00ac0010146 0x6e035812715fe 0x193416f80df0415 0x1b1c0c2860704fe) (w 0x52c04388e30d92 0x4343ab80370002 0x41bd83470036 0x442718b0a804f))))) (q (q (q (q (w 0x9c3db877b102e 0xd1c00d810d06fe 0x405a814b06f6 0x4600a896f0146) (w 0xb0c05383e31119 0x99c20b84970d62 0x22e434b86991d06 0x52c12e837b06fe)) (q (w 0x5d409b8218804f 0x21c1bd8347024e 0x2d4035814b003e 0x3c00a896f0022) (w 0x4405a80210146 0x72c01783a2801f 0xab409b817f09d2 0xdec1a3812702ea))) (q (q (w 0x1d5c40c801f0232 0x1dec40b80a3022a 0x40358147001e 0x52c00a8d4112de) (w 0x2a7a007c011016a 0x61413f82df00ae 0x52c043837b068e 0x1e4c7248044803f)) (q (w 0x21401486990eea 0x9a42c5861304ba 0x7c1bd837f004e 0x15c013401f8296) (w 0x3c00f88170146 0x440108d41016a 0x92a007c01512de 0xbbc0528ef503be)))) (q (q (q (w 0x6dc085814f01ea 0x400780cd0296 0x1dc3e28b5a8023 0x1ac01581b90352) (w 0x1d5c09780cb0246 0x33405a80a30022 0x9d2008c001001e 0xf409787970d3e)) (q (w 0xbbc05281811dea 0x6dc085814f01ea 0x5600080cd0296 0x5440188ae30165) (w 0x5d40a4839f084a 0x11cc0af81590aaa 0x1dc1b98069068e 0x6e40d480eb0462))) (q (q (w 0x4066806b0056 0x3c00880b50296 0x32c67c8116803f 0x4405a8015003e) (w 0x2452007c001001e 0x19f415b84f30b82 0x387a008c00f0002 0x5616f82e305fe)) (q (w 0x3a00fc171001d 0x44049402782da 0x3af400340118002 0x19bc09c80108053) (w 0xe000814b0006 0x1a9c08e80330a05 0x3cc5fd80dd0012 0x3e40b684ef08de)))))) (q (q (q (q (q (w 0x4940a5801f001e 0x28c3ab80030002 0x133c79d4009816a 0x52412d864d0d4a) (w 0x355c3aa401180d6 0x197435b8b6506ba 0x441018cf30fbe 0x3c00382f7048a)) (q (w 0x8400081250296 0x1d5c001800900f2 0x5b400f80a3016a 0x19341054003801e) (w 0x6c436481850c0e 0xd1c00d8c53021a 0x407c88e31d92 0x1d5c0a5801f001e))) (q (q (w 0x9c0518003016a 0xddc02b876e800f 0x52c76481631d76 0x9425689d48013) (w 0x19c0cf8ac103a6 0x19404380150016 0x1ec13f803b006a 0x49c05b80a9023e)) (q (w 0x3b241a3800903e2 0x401380070042 0xc05a814b003e 0x2f4401440078146) (w 0x3c0b6811319e6 0xc00387570296 0x4051801f016a 0x840138e7c8013)))) (q (q (q (w 0x7c00180070012 0x1d5c55781308007 0x70c08d821d0196 0xc4c23e800b007a) (w 0x1ec03580a505ee 0x68417783d50576 0xc06680f701ea 0x34000c00f0002)) (q (w 0x1e1cc80008007 0x2004c38f0001 0xe74000400b8716 0x3e0098000801b) (w 0x2008c0170001 0x1f040004013871a 0x5e41e8000802b 0x3c00180110045))) (q (q (w 0x184c13683a68037 0x1c00580011536 0x1582003c009001a 0xedc4ea850b017e) (w 0x1c0b788431c32 0x336c22284471066 0x20dc1fb8dfb0032 0x5c05a8847032e)) (q (w 0x44001800f002a 0x1e00980090002 0x296c70c817b10a5 0x13540cb88371d06) (w 0xc00780010036 0x2e00980090022 0x1c64280a31085 0x211c0cb883707ee))))) (q (q (q (w 0x4c0008009016a 0x2640908004800f 0x5bc3c087a10442 0x540cb883702e2) (w 0x4c0048001002e 0x6d42ae89d4800b 0xecc3e98447143e 0x2c4278a9b1086)) (q (w 0x211c0cb88370b3a 0x400a8017016a 0x12005c0130012 0x1c4e48095012e) (w 0x160088003001e 0x37ec048808f0015 0x640cb883707ee 0x1400e88330422))) (q (w 0x6c00080b5108e 0x980090006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576964 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4033,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1044,Z1886,Z2787⟩,⟨⟨Z288,Z4150,Z288,Z288⟩,Z1236,Z2112,Z3013⟩,⟨(R u79 Z550 79),Z1403,Z2281,Z3559⟩,⟨(R u82 (R u65 Z859 65) 82),Z1659,(R u34 (R u18 Z2561 18) 34),Z3927⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1081 18),(R u98 Z1936 98),(R u120 Z2889 120)⟩,⟨(R u79 Z334 79),Z1271,(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z625,(R Z1446 u96 96),(R Z2326 u125 125),Z3697⟩,⟨Z924,(R u98 Z1736 98),(R Z2641 u123 123),Z3948⟩⟩,⟨⟨⟨Z139,Z4091,Z139,Z139⟩,(R u82 Z1121 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),Z2211,Z3223⟩,⟨(R u79 Z658 79),(R (R Z1497 u95 95) u125 125),Z2362,Z3816⟩,⟨Z962,Z1792,(R u120 Z2690 120),Z3990⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4122,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1180 u95 95),Z2077,Z2968⟩,⟨Z515,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2241 48),Z3359⟩,⟨(R u80 (R u79 Z755 79) 80),Z1532,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3907⟩,⟨(R u82 Z999 82),(R u98 Z1829 98),Z2733,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R Z1900 u103 103),(R u120 Z2794 120)⟩,⟨⟨(R Z296 u66 66),Z4155,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1247,Z2117,Z3071⟩,⟨(R u79 Z556 79),(R u32 Z1411 32),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3933⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1088 18),(R u98 Z1944 98),(R u120 Z2898 120)⟩,⟨(R (R Z377 u16 16) u136 136),Z1280,Z2170,(R Z3123 u128 128)⟩,⟨(R Z640 u15 15),Z1464,(R u48 Z2330 48),Z3726⟩,⟨Z936,(R u98 Z1742 98),(R Z2645 u123 123),Z3955⟩⟩,⟨⟨⟨Z174,Z4097,Z174,Z174⟩,Z1132,(R u48 (R u39 Z2020 39) 48),Z2946⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),(R Z2220 u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z664,(R u32 Z1501 32),Z2374,Z3848⟩,⟨Z966,Z1799,Z2697,Z3996⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4127,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1187 32),Z2088,Z2989⟩,⟨Z532,Z1381,Z2253,Z3430⟩,⟨(R u79 Z765 79),Z1536,Z2499,Z3912⟩,⟨(R u82 Z1010 82),(R u98 Z1839 98),(R Z2750 u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,(R u34 Z1906 34),(R u127 (R u120 Z2834 120) 127)⟩,⟨⟨(R u39 Z307 39),Z4160,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1256,(R u34 Z2128 34),Z3091⟩,⟨Z565,Z1424,Z2307,Z3637⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1695 65) 98),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1107 82),Z1955,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u80 Z399 80),Z1286,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3196⟩,⟨(R u79 Z648 79),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2339,Z3765⟩,⟨Z941,(R u39 Z1752 39),Z2656,Z3960⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4101,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u120 Z2056 120),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),(R u48 Z2224 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R (R Z695 u16 16) u142 142),Z1507,(R Z2378 u112 112),Z3868⟩,⟨(R u18 Z972 18),(R u34 Z1810 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4003⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4132,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u120 Z1212 120),Z2094,Z2994⟩,⟨Z541,(R Z1391 u123 123),Z2265,Z3493⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1549 u96 96),Z2525,Z3917⟩,⟨Z1023,Z1852,Z2761,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4049,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1072,(R u34 Z1917 34),(R u127 Z2847 127)⟩,⟨⟨(R Z321 u15 15),Z4167,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1264,(R u98 Z2145 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z607,Z1436,Z2315,Z3644⟩,⟨(R u82 Z914 82),(R u98 Z1730 98),Z2623,Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),(R u39 Z1971 39),Z2920⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2197,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z653,Z1490,(R u48 Z2344 48),Z3799⟩,⟨Z951,Z1766,(R u120 Z2679 120),Z3984⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4117,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,Z2067,(R Z2963 u125 125)⟩,⟨Z501,Z1344,Z2233,Z3325⟩,⟨(R u80 Z713 80),(R u32 Z1514 32),(R u127 (R u79 Z2424 79) 127),Z3900⟩,⟨(R u18 Z983 18),(R Z1824 u164 164),Z2727,Z4007⟩⟩,⟨⟨⟨Z244,Z4144,Z244,Z244⟩,(R u120 Z1224 120),Z2103,Z3003⟩,⟨(R u79 Z545 79),(R u32 Z1395 32),(R Z2272 u112 112),Z3500⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2541,Z3922⟩,⟨Z1037,(R u39 Z1867 39),(R Z2779 u56 56),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4034,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1051,Z1887,Z2788⟩,⟨⟨Z289,Z4151,Z289,Z289⟩,Z1239,Z2114,Z3015⟩,⟨(R u79 Z551 79),Z1404,Z2283,Z3561⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3929⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),(R u98 Z1937 98),(R u120 Z2891 120)⟩,⟨(R u79 Z340 79),Z1273,(R u98 Z2160 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z628,Z1447,(R Z2327 u125 125),Z3703⟩,⟨Z926,(R u98 Z1737 98),(R Z2642 u123 123),Z3950⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4092,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1126,Z2011,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),(R Z2217 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u79 Z659 79),(R Z1498 u125 125),Z2363,Z3817⟩,⟨Z963,(R Z1793 u103 103),(R u120 Z2691 120),Z3991⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4123,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1181 u95 95),Z2080,Z2969⟩,⟨Z520,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2242 48),Z3382⟩,⟨(R u80 (R u79 Z757 79) 80),Z1533,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3908⟩,⟨(R u82 Z1000 82),(R u98 Z1836 98),Z2736,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,(R Z1901 u103 103),(R u120 Z2795 120)⟩,⟨⟨(R Z298 u66 66),Z4156,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1248,(R u34 Z2119 34),Z3085⟩,⟨(R u79 Z557 79),(R u32 Z1412 32),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3632⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1689 65) 98),Z2594,Z3934⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u98 Z1948 98),(R (R u120 Z2906 120) u128 128)⟩,⟨(R (R Z378 u16 16) u136 136),Z1282,Z2172,Z3177⟩,⟨(R u79 Z645 79),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 Z2331 48),Z3745⟩,⟨Z937,(R u98 (R Z1745 u66 66) 98),(R Z2646 u123 123),Z3956⟩⟩,⟨⟨⟨Z184,Z4098,Z184,Z184⟩,Z1135,(R u48 Z2026 48),Z2947⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),(R Z2221 u123 123),(R Z3228 u125 125)⟩,⟨Z669,(R u32 Z1502 32),Z2375,Z3849⟩,⟨Z967,(R u34 Z1800 34),Z2700,Z3997⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4128,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1190 32),Z2089,Z2990⟩,⟨(R Z533 u15 15),(R Z1388 u95 95),Z2257,Z3447⟩,⟨(R (R u79 Z776 79) u95 95),Z1545,Z2511,Z3913⟩,⟨(R u82 Z1011 82),(R u98 Z1840 98),(R Z2751 u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4045,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1069,(R u34 Z1910 34),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u39 Z310 39),Z4161,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1259,(R u34 Z2131 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z585,Z1428,Z2309,Z3639⟩,⟨(R u82 Z909 82),(R u34 Z1714 34),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),(R u39 Z1959 39),(R (R u120 Z2910 120) u128 128)⟩,⟨Z402,Z1287,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z650,Z1478,(R u48 Z2341 48),Z3773⟩,⟨Z948,(R u39 Z1763 39),(R Z2670 u56 56),Z3981⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4102,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2059 u103 103) u112 112),(R (R Z2960 u123 123) u125 125)⟩,⟨Z455,(R u82 Z1332 82),(R u48 Z2228 48),Z3317⟩,⟨(R u80 Z700 80),Z1510,(R Z2379 u112 112),Z3895⟩,⟨(R u18 Z973 18),(R u34 Z1811 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4004⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4141,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1214,Z2096,Z2995⟩,⟨Z542,(R (R Z1392 u95 95) u123 123),Z2269,Z3495⟩,⟨(R u80 Z814 80),(R Z1550 u96 96),Z2537,Z3918⟩,⟨Z1025,(R u39 Z1854 39),Z2762,Z4024⟩⟩⟩,⟨⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1074,(R u34 Z1918 34),(R u127 Z2850 127)⟩,⟨(R u79 Z328 79),Z1265,(R u98 Z2148 98),Z3111⟩,⟨(R u80 Z610 80),Z1440,Z2320,Z3661⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1731 98),Z2624,Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2921⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2198,Z3220⟩,⟨Z654,(R Z1494 u95 95),(R u48 Z2345 48),Z3800⟩,⟨Z952,Z1770,(R u120 Z2680 120),Z3985⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4118,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),Z2070,(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z509 u66 66),Z1349,(R u48 Z2235 48),Z3327⟩,⟨Z722,(R u32 Z1515 32),(R u127 (R u79 Z2427 79) 127),Z3901⟩,⟨(R u18 Z985 18),(R u98 Z1826 98),Z2729,Z4008⟩⟩,⟨⟨⟨Z275,Z4147,Z275,Z275⟩,(R u120 Z1227 120),Z2106,Z3004⟩,⟨Z546,(R u32 Z1399 32),(R Z2274 u112 112),Z3503⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨Z1038,(R u39 Z1868 39),(R u120 Z2781 120),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1052,Z1898,Z2789⟩,⟨⟨Z293,Z4152,Z293,Z293⟩,Z1242,Z2115,Z3016⟩,⟨Z554,(R u32 Z1406 32),Z2285,Z3602⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3930⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4058,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R u98 Z1942 98),(R u120 Z2892 120)⟩,⟨(R u79 Z343 79),Z1274,(R u98 Z2163 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z637,Z1452,(R Z2328 u125 125),Z3704⟩,⟨Z934,(R u98 Z1739 98),Z2643,Z3951⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,Z1129,(R u48 (R u39 Z2013 39) 48),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),Z2218,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u79 Z660 79),(R (R Z1499 u95 95) u125 125),Z2364,Z3823⟩,⟨Z964,(R Z1794 u103 103),(R u120 Z2692 120),Z3992⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4125,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,Z2083,Z2971⟩,⟨Z522,Z1369,Z2247,Z3422⟩,⟨(R u80 (R u79 Z759 79) 80),Z1534,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3910⟩,⟨(R u82 Z1007 82),(R u98 Z1837 98),(R Z2747 u125 125),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1063,(R Z1904 u103 103),Z2799⟩,⟨⟨Z300,Z4157,Z300,Z300⟩,Z1251,(R u34 Z2122 34),Z3086⟩,⟨Z558,(R u32 Z1413 32),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3633⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1692 65) 98),Z2597,Z3935⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),(R u98 Z1949 98),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u80 Z387 80),Z1283,Z2174,Z3194⟩,⟨(R u79 Z646 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2332 48),Z3747⟩,⟨Z938,Z1746,Z2647,Z3958⟩⟩,⟨⟨⟨Z185,Z4099,Z185,Z185⟩,Z1141,(R u48 Z2029 48),Z2948⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),(R Z2222 u123 123),(R Z3229 u128 128)⟩,⟨Z671,(R u32 Z1503 32),(R Z2376 u112 112),Z3854⟩,⟨Z970,(R u34 Z1801 34),Z2706,Z3998⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1196 32),Z2091,Z2991⟩,⟨(R Z534 u15 15),(R (R Z1389 u95 95) u123 123),Z2258,Z3488⟩,⟨(R u80 (R u79 Z804 79) 80),Z1546,Z2512,Z3915⟩,⟨(R u82 Z1012 82),(R u98 Z1841 98),(R Z2752 u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,(R u34 Z1911 34),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u39 Z316 39),Z4165,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1260,(R u34 Z2132 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z600,Z1429,Z2311,Z3641⟩,⟨(R u82 Z910 82),(R u34 Z1715 34),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),(R u39 Z1962 39),(R (R u120 Z2911 120) u128 128)⟩,⟨Z406,Z1288,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z651,Z1479,(R u48 Z2342 48),Z3774⟩,⟨Z949,(R u39 Z1764 39),(R Z2673 u56 56),Z3982⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4114,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2064,(R (R Z2961 u123 123) u125 125)⟩,⟨Z488,Z1341,(R u48 Z2229 48),Z3318⟩,⟨(R u80 Z701 80),(R u32 Z1512 32),(R Z2381 u112 112),Z3896⟩,⟨(R u18 Z974 18),(R u34 Z1813 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4005⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u120 Z1215 120),Z2100,Z2997⟩,⟨(R u79 Z543 79),(R (R Z1393 u95 95) u123 123),(R Z2270 u112 112),Z3496⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R Z1552 u96 96),Z2538,Z3920⟩,⟨Z1027,(R u39 Z1855 39),Z2763,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4052,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1075,(R u34 Z1922 34),(R u120 Z2886 120)⟩,⟨Z329,Z1267,(R u98 Z2151 98),Z3112⟩,⟨Z615,(R Z1441 u96 96),(R Z2323 u125 125),Z3665⟩,⟨Z917,(R u98 Z1732 98),Z2626,Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1119 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2922⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),Z2200,Z3221⟩,⟨(R u79 Z656 79),(R (R Z1495 u95 95) u125 125),Z2354,Z3810⟩,⟨Z960,Z1780,Z2681,Z3986⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4119,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1177 u95 95),Z2074,Z2965⟩,⟨(R Z510 u66 66),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2236 48),Z3328⟩,⟨(R u80 (R u79 Z752 79) 80),(R u32 Z1516 32),(R u48 Z2446 48),Z3902⟩,⟨(R u82 Z997 82),(R u98 Z1827 98),Z2730,Z4011⟩⟩,⟨⟨⟨Z276,Z4148,Z276,Z276⟩,(R Z1229 u96 96),Z2109,Z3007⟩,⟨Z547,(R u32 Z1400 32),(R Z2275 u112 112),Z3517⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z1039,Z1872,(R u120 Z2782 120),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1053,(R Z1899 u103 103),(R u120 Z2793 120)⟩,⟨⟨(R Z294 u66 66),Z4153,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1245,Z2116,Z3017⟩,⟨(R u79 Z555 79),(R u32 Z1407 32),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3604⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3932⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R u120 Z2897 120)⟩,⟨(R Z349 u103 103),Z1277,Z2166,(R (R Z3122 u123 123) u128 128)⟩,⟨Z638,Z1455,Z2329,Z3706⟩,⟨Z935,(R u98 Z1740 98),(R Z2644 u123 123),Z3953⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,Z1130,(R u48 (R u39 Z2016 39) 48),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),(R Z2219 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨Z663,Z1500,Z2365,Z3847⟩,⟨Z965,(R Z1795 u103 103),Z2693,Z3995⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4126,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1184 32),Z2086,Z2972⟩,⟨Z528,Z1370,Z2252,Z3428⟩,⟨(R u79 Z763 79),Z1535,Z2488,Z3911⟩,⟨(R u82 Z1009 82),(R u98 Z1838 98),(R Z2748 u125 125),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,Z1905,Z2804⟩,⟨⟨(R u39 Z304 39),Z4159,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1254,(R u34 Z2125 34),Z3087⟩,⟨Z562,Z1423,Z2303,Z3635⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1694 65) 98),Z2598,Z3937⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R u120 Z2908 120)⟩,⟨(R u80 Z388 80),Z1285,Z2179,Z3195⟩,⟨(R u79 Z647 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u48 Z2333 48),Z3756⟩,⟨Z940,(R u39 Z1751 39),Z2655,Z3959⟩⟩,⟨⟨⟨Z187,Z4100,Z187,Z187⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u120 Z2053 120),Z2958⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2223,(R u127 Z3260 127)⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1504 32),(R Z2377 u112 112),Z3866⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),Z2707,Z4002⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1199 32),Z2093,Z2992⟩,⟨(R u79 Z539 79),(R (R Z1390 u95 95) u123 123),Z2259,Z3489⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1547 u96 96),Z2513,Z3916⟩,⟨Z1021,Z1850,Z2753,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1071,(R u34 Z1916 34),(R u127 Z2843 127)⟩,⟨⟨(R u39 Z319 39),Z4166,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1262,(R u34 Z2134 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u80 Z604 80),Z1430,Z2313,Z3642⟩,⟨(R u82 Z912 82),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),(R u39 Z1965 39),Z2912⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z652,Z1481,(R u48 Z2343 48),Z3794⟩,⟨Z950,(R u39 Z1765 39),(R u120 Z2678 120),Z3983⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,Z1156,Z2065,(R Z2962 u123 123)⟩,⟨Z489,Z1343,(R u48 Z2230 48),Z3324⟩,⟨Z706,(R u32 Z1513 32),(R u127 Z2420 127),Z3899⟩,⟨(R u18 Z981 18),(R u34 Z1814 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4006⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4143,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u120 Z1218 120),Z2102,Z2998⟩,⟨(R u79 Z544 79),Z1394,(R Z2271 u112 112),Z3498⟩,⟨Z830,(R u32 Z1617 32),Z2539,Z3921⟩,⟨Z1032,(R u39 Z1866 39),(R Z2776 u56 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u98 Z1932 98),(R u120 Z2888 120)⟩,⟨(R u79 Z331 79),Z1268,(R u98 Z2154 98),Z3113⟩,⟨Z618,(R Z1442 u96 96),(R Z2325 u125 125),Z3668⟩,⟨Z922,(R u98 Z1735 98),Z2630,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2932⟩,⟨(R u1 Z424 1),(R u18 Z1302 18),Z2201,Z3222⟩,⟨(R u79 Z657 79),(R (R Z1496 u95 95) u125 125),Z2361,Z3813⟩,⟨Z961,Z1781,Z2682,Z3989⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4121,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1179 u95 95),Z2076,Z2966⟩,⟨Z512,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2240 48),Z3357⟩,⟨(R u80 (R u79 Z754 79) 80),Z1525,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3905⟩,⟨(R u82 Z998 82),(R u98 Z1828 98),Z2732,Z4012⟩⟩,⟨⟨⟨Z281,Z4149,Z281,Z281⟩,Z1235,Z2111,Z3010⟩,⟨Z548,(R u32 Z1401 32),Z2276,Z3553⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R u34 (R u18 Z2560 18) 34),Z3926⟩,⟨Z1043,Z1877,(R u120 Z2783 120),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
