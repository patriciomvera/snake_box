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
private def s1872408 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1466419) (lf 68725718605853) (lf 3490139)) (node (lf 3422740499) (lf 68723570745373) (lf 108807751488355205353373736) (lf 12483428368)) (node (lf 8043618171440365453450) (lf 129207314768011) (lf 132507057856689) (lf 16241680498)) (node (lf 15637749927) (lf 16443449557) (lf 139104597409980) (lf 133055269191766))) (node (node (lf 13355786375) (lf 7852204085) (lf 1827035) (lf 3457383)) (node (lf 954862087519273109) (lf 811075) (lf 1630361895557480490) (lf 12215058456)) (node (lf 14966546575) (lf 15906611405) (lf 134156727894226) (lf 16912859260)) (node (lf 129205167055019) (lf 999917878962176150) (lf 3383707) (lf 16644874360))) (node (node (lf 5033287691) (lf 101167352135846) (lf 827491) (lf 3482023)) (node (lf 14429905047) (lf 1026937276964864194) (lf 59930564993069) (lf 11678220316)) (node (lf 1384611) (lf 7583965201) (lf 139104664576213) (lf 14362820694)) (node (lf 12685025453) (lf 136903762043081) (lf 3162419) (lf 12685025453))) (node (node (lf 1171471) (lf 1116994424628740264) (lf 131407143526567) (lf 3187075)) (node (lf 50029725442059) (lf 13490512009) (lf 9298226494919463764140) (lf 1490979)) (node (lf 127005875314855) (lf 120410953375891) (lf 136905641107641) (lf 15435874371)) (node (lf 1071952929991475342) (lf 122610379350219) (lf 3408207) (lf 1071952929991475342)))) (node (node (node (lf 1597575) (lf 133602945179827) (lf 139103053766869) (lf 3408225)) (node (lf 10403111059) (lf 139100906021037) (lf 136904835915945) (lf 119856431841296)) (node (lf 14832345243) (lf 1053962173196812426) (lf 1085498367919390896) (lf 1523886)) (node (lf 15637881001) (lf 16443416725) (lf 1958111) (lf 15369715802))) (node (node (lf 11208417415) (lf 16443154611) (lf 23623073872) (lf 3391851)) (node (lf 1252013892092182534) (lf 1859779) (lf 130307900334251) (lf 117657945423896)) (node (lf 1253521) (lf 183623811153990) (lf 133605831098546) (lf 14362787926)) (node (lf 8633913991695816810658) (lf 1777753) (lf 3277079) (lf 133056342933606))) (node (node (lf 13624254603) (lf 1515577) (lf 1908965) (lf 3391859)) (node (lf 48929945346069) (lf 6912925767) (lf 110016824868412175078228012) (lf 13087506460)) (node (lf 1482921) (lf 50033618231379) (lf 139104933028021) (lf 15436562534)) (node (lf 97318524510375) (lf 136903761928345) (lf 3408193) (lf 97318524510375))) (node (node (lf 9731956875) (lf 103916399648939) (lf 1071984270166999206) (lf 3416479)) (node (lf 12550643867) (lf 15638143177) (lf 16175194287) (lf 1597475)) (node (lf 127005875298439) (lf 8043744303020015894674) (lf 1121530463204868280) (lf 16107044931)) (node (lf 97318524526737) (lf 122610245066907) (lf 3539279) (lf 97318524526737)))) (node (node (node (lf 1335443) (lf 133603213631667) (lf 139103053766813) (lf 3514795)) (node (lf 14161240211) (lf 851282596235411612) (lf 9150666052579048063176) (lf 131951059927056)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 1666395641519816786) (lf 14631157850)) (node (lf 1342096881098178570) (lf 1540279456911376406) (lf 3227907) (lf 133055537627226))) (node (node (lf 1122313) (lf 12685058197) (lf 63229100089443) (lf 3178861)) (node (lf 14429659287) (lf 1679555) (lf 1071986469458690250) (lf 126454038577176)) (node (lf 352291) (lf 1712209) (lf 68727329415253) (lf 15436529766)) (node (lf 3288703019) (lf 5973401625) (lf 3522845) (lf 133056611369066))) (node (node (lf 11476885643) (lf 101717107974297) (lf 1612345848116297798) (lf 3539315)) (node (lf 14563877015) (lf 127008023044231) (lf 139104127639757) (lf 126454307012636)) (node (lf 1876149) (lf 50033618214931) (lf 9298276040562678857908) (lf 16644522104)) (node (lf 96218744414351) (lf 1117012018962432152) (lf 3195205) (lf 96218744414351))) (node (node (lf 11745239183) (lf 846779546229620890) (lf 1071983720075411622) (lf 3539325)) (node (lf 120409073885339) (lf 6107537483) (lf 1080995317913796782) (lf 14630469667)) (node (lf 3825541159) (lf 1744981) (lf 1711436585663037532) (lf 16644595832)) (node (lf 132503030849681) (lf 999919527894007962) (lf 3424599) (lf 132503030849681)))) (node (node (node (lf 1543626759) (lf 8929043885775664726162) (lf 995415378645057692) (lf 3342691)) (node (lf 29139004497941) (lf 1597507) (lf 1925227) (lf 85772107743256)) (node (lf 1237135) (lf 14832738507) (lf 134706483716307) (lf 15704899690)) (node (lf 102815948431499) (lf 119311441649815) (lf 3350935) (lf 15705350250))) (node (node (lf 900812294652559497) (lf 101717107957911) (lf 133606435250403) (lf 3375473)) (node (lf 14429642899) (lf 1876169) (lf 1071985919098699946) (lf 136349643374616)) (node (lf 1400995) (lf 7583965257) (lf 112434676557187076642734132) (lf 16644489336)) (node (lf 11879686315) (lf 8120901705) (lf 3326245) (lf 138554572243056))) (node (node (lf 24740957888523) (lf 136901614297241) (lf 131407277777123) (lf 3408249)) (node (lf 119309428007049) (lf 7047028745) (lf 139104396091565) (lf 136349911810076)) (node (lf 100617059377319) (lf 120410953392339) (lf 1693419988130136120) (lf 14630469699)) (node (lf 792729753094504590) (lf 1558296054712647706) (lf 3342661) (lf 792729753094504590))) (node (node (lf 1187857) (lf 102816283967642) (lf 62129454243881) (lf 9663963152)) (node (lf 14698111115) (lf 99740291233316286277107722) (lf 1657386792527921200) (lf 15435874339)) (node (lf 7046766601) (lf 14832804051) (lf 139104664527037) (lf 15369683030)) (node (lf 1080961229026328744) (lf 8389369947) (lf 3359067) (lf 1080961229026328744))))) (node (node (node (node (lf 1138823) (lf 1378130076700524562) (lf 8389369941) (lf 3539291)) (node (lf 5570224147) (lf 103916399665309) (lf 136905372803303) (lf 9664225296)) (node (lf 1286173) (lf 1053962173263995074) (lf 1085498367919587536) (lf 16644333688)) (node (lf 12416589993) (lf 14564368533) (lf 139104597278908) (lf 136353804124246))) (node (node (lf 10134610055) (lf 12416622771) (lf 1827031) (lf 3506535)) (node (lf 1237015) (lf 1630403) (lf 131407546245347) (lf 12483493912)) (node (lf 122056126677134) (lf 14832738445) (lf 134156727894194) (lf 1523894)) (node (lf 129204361715851) (lf 972895731106496662) (lf 3211535) (lf 16913309820))) (node (node (lf 9597722763) (lf 101167352135830) (lf 893029) (lf 3506545)) (node (lf 118209782145159) (lf 1630279) (lf 68727060930637) (lf 12215091228)) (node (lf 1417379) (lf 114912656949392) (lf 139104664576181) (lf 14631256154)) (node (lf 15906250925) (lf 119311441666201) (lf 3277107) (lf 15906250925))) (node (node (lf 1140973579) (lf 1116994424628740248) (lf 127008828350631) (lf 3219847)) (node (lf 1270030489893355530) (lf 14564335817) (lf 9298240007367613317292) (lf 1491107)) (node (lf 100617059360903) (lf 133605092909203) (lf 136905574121688) (lf 15436636262)) (node (lf 1450033) (lf 121510733439179) (lf 3440975) (lf 1450033)))) (node (node (node (lf 1204363) (lf 102816485367955) (lf 121510733455517) (lf 3440993)) (node (lf 12013723795) (lf 139100906021021) (lf 136905372803273) (lf 15369109520)) (node (lf 121508719730843) (lf 1679437) (lf 1085498367650955440) (lf 1425475)) (node (lf 15637749897) (lf 1761367) (lf 1949918) (lf 126458467762266))) (node (node (lf 13355901063) (lf 12685090997) (lf 23623041104) (lf 3457387)) (node (lf 10268893331) (lf 696397) (lf 131407411962059) (lf 119856968712216)) (node (lf 10470228112) (lf 183623811153934) (lf 2007157) (lf 14631223386)) (node (lf 8633859947400709554314) (lf 5973401685) (lf 3522841) (lf 136354877866086))) (node (node (lf 10403045515) (lf 8120639529) (lf 1941733) (lf 3424627)) (node (lf 10330573028832560988180) (lf 5839052807) (lf 139104396091627) (lf 117658213859356)) (node (lf 1876137) (lf 63228026200147) (lf 9298276040563618513076) (lf 15704997994)) (node (lf 97318524510351) (lf 1117012018962530504) (lf 3522881) (lf 97318524510351))) (node (node (lf 96216999387275) (lf 103916399648923) (lf 8781695141208057757862) (lf 3441021)) (node (lf 14698127515) (lf 15638012041) (lf 16040943847) (lf 1335363)) (node (lf 6715398561535624495238) (lf 8929188018558074372242) (lf 136904768684216) (lf 16107724912)) (node (lf 132503030849709) (lf 999920078253867210) (lf 3342675) (lf 132503030849709)))) (node (node (node (lf 1597587) (lf 133602945163411) (lf 139103053717661) (lf 3539297)) (node (lf 14161436819) (lf 1135011022027194524) (lf 8855486620552901755048) (lf 133050571571216)) (node (lf 1269911) (lf 7315529805) (lf 1666395641519816754) (lf 1425509)) (node (lf 102816082665643) (lf 1540278906820018198) (lf 3260675) (lf 136354072559706))) (node (node (lf 92918464454791) (lf 16443220149) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 100615582834823) (lf 1745091) (lf 1071986469458690218) (lf 128653061865496)) (node (lf 417827) (lf 663629) (lf 68727329415221) (lf 15704965226)) (node (lf 7315234859) (lf 48934106505241) (lf 3178789) (lf 138554169589866))) (node (node (lf 13624369291) (lf 136901614297269) (lf 1612345848116297766) (lf 3277173)) (node (lf 12416393365) (lf 1035945575462789314) (lf 139104127639725) (lf 128653330300956)) (node (lf 1026919682631073954) (lf 63227757748243) (lf 2039929) (lf 16912957564)) (node (lf 131403384971431) (lf 1117012018828214424) (lf 3227973) (lf 131403384971431))) (node (node (lf 11745222795) (lf 103366643826858) (lf 1908841) (lf 3383707)) (node (lf 12550627475) (lf 7181393995) (lf 1974385) (lf 14631067738)) (node (lf 7046766631) (lf 7852433491) (lf 1711436585663037500) (lf 16913031292)) (node (lf 132503030833297) (lf 1810525) (lf 3473751) (lf 132503030833297)))) (node (node (node (lf 4764852231) (lf 8929061900174174208146) (lf 1135028616763703452) (lf 3359079)) (node (lf 46731190542357) (lf 581699) (lf 1630362445917470794) (lf 10200834072)) (node (lf 1826967) (lf 15906480331) (lf 134706483716275) (lf 16107552880)) (node (lf 129205167038635) (lf 122609976631495) (lf 3449251) (lf 16108003440))) (node (node (lf 1138699) (lf 101717107859607) (lf 8634112179769926238370) (lf 3408241)) (node (lf 118209782145171) (lf 1745101) (lf 1941613) (lf 138548666662936)) (node (lf 1466531) (lf 925777) (lf 139104933028083) (lf 16912924796)) (node (lf 12684992683) (lf 8120901657) (lf 3211559) (lf 136355683172466))) (node (node (lf 95117487743115) (lf 136901614280857) (lf 128108608643271) (lf 3424633)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 132507057627309) (lf 138548935098396)) (node (lf 96218610196615) (lf 133605092925651) (lf 1693419987324829752) (lf 14631329882)) (node (lf 1071953480082866342) (lf 1558296054712582170) (lf 3342667) (lf 1071953480082866342))) (node (node (lf 7674638247921714299016) (lf 1548349) (lf 66527500755017) (lf 10939924496)) (node (lf 14698373275) (lf 129207314784459) (lf 1657386792527724592) (lf 15436374118)) (node (lf 11879653543) (lf 16443416787) (lf 139104664395965) (lf 126458199326806)) (node (lf 1080961229026328720) (lf 6241869853) (lf 3391835) (lf 1080961229026328720))))) (node (node (node (node (lf 1204359) (lf 102816619602099) (lf 6241820701) (lf 3318163)) (node (lf 5570256915) (lf 139100906021045) (lf 132506789404841) (lf 13087408144)) (node (lf 10478164998020038606868) (lf 981896882577490058) (lf 1085498367919587504) (lf 16912769148)) (node (lf 15637815465) (lf 16443482325) (lf 139104060407996) (lf 138552827412566))) (node (node (lf 11208351879) (lf 12685058227) (lf 193520221225040) (lf 3309929)) (node (lf 47830433718291) (lf 1663171) (lf 131407546245323) (lf 10201096216)) (node (lf 1286297) (lf 15906480269) (lf 134156727763122) (lf 1491011)) (node (lf 129205167022219) (lf 999917878962077846) (lf 3244303) (lf 128658296356966))) (node (node (lf 10403029131) (lf 101167352037526) (lf 958565) (lf 3539313)) (node (lf 7896026202252887867526) (lf 5839069255) (lf 68727060930605) (lf 12483526684)) (node (lf 1482915) (lf 131955422724240) (lf 134706483601589) (lf 1523813)) (node (lf 12684992653) (lf 136903762043033) (lf 3211577) (lf 12684992653))) (node (node (lf 1140973575) (lf 1116994424628641944) (lf 131407143297191) (lf 3375485)) (node (lf 10537361555) (lf 15638077641) (lf 16175194347) (lf 1523747)) (node (lf 127005875364007) (lf 133605361344659) (lf 136905574121656) (lf 15704342595)) (node (lf 3288670225) (lf 121510733439131) (lf 3457359) (lf 3288670225)))) (node (node (node (lf 1335435) (lf 133603213615283) (lf 139103053766861) (lf 3473761)) (node (lf 14161207443) (lf 139100905971869) (lf 136905372803241) (lf 126453501706256)) (node (lf 14832607389) (lf 5436448843) (lf 1085497268139327664) (lf 1597614)) (node (lf 8560118009301034123400) (lf 1540279456911474758) (lf 3162371) (lf 128657491050586))) (node (node (lf 13356032135) (lf 12416622741) (lf 193520221225040) (lf 3506539)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 131407411962027) (lf 10201374744)) (node (lf 1335331) (lf 183623811121166) (lf 68727597867123) (lf 1491045)) (node (lf 8633913990596238000266) (lf 5973401673) (lf 3244315) (lf 138553901154406))) (node (node (lf 11476787339) (lf 8120639513) (lf 2007269) (lf 3473779)) (node (lf 10330573028832560988168) (lf 6912794631) (lf 132507057873101) (lf 119857237147676)) (node (lf 1482925) (lf 63227623530515) (lf 9150688575524852891828) (lf 16107651184)) (node (lf 131403519221931) (lf 977398781112287384) (lf 3547567) (lf 131403519221931))) (node (node (lf 9731956871) (lf 103916399583387) (lf 1044962122311188646) (lf 3473789)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 16040943791) (lf 1597603)) (node (lf 8486285992611741450374) (lf 8929206032956583854226) (lf 2072701) (lf 16241279043)) (node (lf 97318524493969) (lf 999920078253867162) (lf 3359063) (lf 97318524493969)))) (node (node (node (lf 873787397950750854) (lf 133603213598867) (lf 139103053652125) (lf 3162467)) (node (lf 7748434236364146507923) (lf 499769) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 1269903) (lf 100344827939109294114947084) (lf 1666395641519685682) (lf 1876142)) (node (lf 96218878664843) (lf 119311441748119) (lf 3293443) (lf 138553095848026))) (node (node (lf 900812294115631238) (lf 9002857885867424759956) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 118209782161559) (lf 1679561) (lf 1071986469458493610) (lf 131951596797976)) (node (lf 811043) (lf 7583965261) (lf 68727597867093) (lf 16107618416)) (node (lf 7315267629) (lf 66526426882073) (lf 3195173) (lf 133057014022256))) (node (node (lf 13624500363) (lf 101717107875993) (lf 1612345848116068390) (lf 3252619)) (node (lf 12416393353) (lf 963880284776317062) (lf 130307900154029) (lf 131951865233436)) (node (lf 1368103) (lf 63228026183699) (lf 1693419988130267224) (lf 14362001475)) (node (lf 131403384971407) (lf 1794139) (lf 3260741) (lf 131403384971407))) (node (node (lf 11745222791) (lf 103366643826842) (lf 66528037642343) (lf 83572547584016)) (node (lf 14698111123) (lf 6107521035) (lf 62129722695761) (lf 1335397)) (node (lf 3825606697) (lf 6241853525) (lf 1711436585662906428) (lf 119861129461846)) (node (lf 132503030800529) (lf 6241869909) (lf 3490135) (lf 132503030800529)))) (node (node (node (lf 2617434119) (lf 1482805) (lf 1135028616763637916) (lf 3408231)) (node (lf 954862087250813074) (lf 614467) (lf 1630362445917470762) (lf 10939990040)) (node (lf 1826959) (lf 14832771277) (lf 134706483585203) (lf 16241770610)) (node (lf 129204227498123) (lf 122609976533143) (lf 3482023) (lf 16241279077))) (node (node (lf 1812062219) (lf 100617327796375) (lf 8929260084949279064226) (lf 3441009)) (node (lf 12282159239) (lf 1876173) (lf 68727060930667) (lf 10469269532)) (node (lf 1859747) (lf 663569) (lf 136905641320661) (lf 1523779)) (node (lf 11611234445) (lf 136903762043093) (lf 3309863) (lf 138554706460786))) (node (node (lf 95118293049483) (lf 136901614182553) (lf 131407277777095) (lf 3449251)) (node (lf 1269787) (lf 14564270279) (lf 9298240007368016167084) (lf 1425443)) (node (lf 127005338443943) (lf 133605361361107) (lf 136905641238745) (lf 1597541)) (node (lf 1071953480082866318) (lf 1558295504352788506) (lf 3440973) (lf 1071953480082866318))) (node (node (lf 1204243) (lf 8389107741) (lf 66528037642313) (lf 11678122000)) (node (lf 120409073868947) (lf 120410282221707) (lf 1657386792259289136) (lf 15704809578)) (node (lf 12416524455) (lf 14295916693) (lf 139104127525053) (lf 128657222615126)) (node (lf 1080961229026295952) (lf 68725718605909) (lf 3440987) (lf 1080961229026295952))))) (node (node (node (node (lf 1335431) (lf 100617462112403) (lf 8389369885) (lf 3375457)) (node (lf 12013707411) (lf 103916399599773) (lf 136904835915977) (lf 117657408552976)) (node (lf 10537361549) (lf 1053954476615417994) (lf 8892402629997261095088) (lf 1491118)) (node (lf 12416524425) (lf 14832803989) (lf 1139544861982818492) (lf 14630559834))) (node (node (lf 13355835527) (lf 12148170901) (lf 23623073880) (lf 3359083)) (node (lf 47830433718279) (lf 1728707) (lf 131407546245291) (lf 13087473688)) (node (lf 1286289) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 1597622)) (node (lf 6862972516324592599178) (lf 999917328870719638) (lf 3326223) (lf 131956831289446))) (node (node (lf 11476770955) (lf 100617260679318) (lf 1876195) (lf 3359091)) (node (lf 1253401) (lf 6912811079) (lf 110016382146554406048989228) (lf 10469531676)) (node (lf 1417385) (lf 1728595) (lf 139104933028053) (lf 1876154)) (node (lf 15906349229) (lf 136903762026649) (lf 3350935) (lf 15906349229))) (node (node (lf 1215980696489771014) (lf 1116994424494424216) (lf 1071984270166999238) (lf 3391869)) (node (lf 10537361547) (lf 14027399305) (lf 16175194343) (lf 1523875)) (node (lf 127005338427527) (lf 8929206034056162730178) (lf 136905573990584) (lf 15705071722)) (node (lf 7583703057) (lf 122610245066955) (lf 3490127) (lf 7583703057)))) (node (node (node (lf 1597579) (lf 102816619585683) (lf 121510733389981) (lf 3490145)) (node (lf 12013756563) (lf 139100905906333) (lf 136904835670185) (lf 128652524994576)) (node (lf 121508719730837) (lf 6241755211) (lf 1990771) (lf 14362722390)) (node (lf 1400875) (lf 1540279456911474710) (lf 3195139) (lf 131956025983066))) (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 1859683) (lf 3539307)) (node (lf 12282175639) (lf 1646787) (lf 129207851638955) (lf 15369175064)) (node (lf 319523) (lf 183623408467982) (lf 66528306159701) (lf 1876150)) (node (lf 1417261) (lf 8120901719) (lf 3326235) (lf 131957099724906))) (node (node (lf 13624270987) (lf 11511308765289616048152) (lf 1892455) (lf 3506547)) (node (lf 12416393367) (lf 118210990497927) (lf 132507057873069) (lf 15369207836)) (node (lf 1876141) (lf 63228026216531) (lf 9298262528114529304756) (lf 16241868914)) (node (lf 97318524477583) (lf 1117012018962530456) (lf 3178821) (lf 97318524477583))) (node (node (lf 96216999387271) (lf 102816351084699) (lf 1071984270166769830) (lf 3506557)) (node (lf 102814874558603) (lf 1663051) (lf 16040911023) (lf 14362632278)) (node (lf 8486322021408760414342) (lf 8929206034056095482002) (lf 68727329366109) (lf 16241942642)) (node (lf 132503030849705) (lf 999920078253801626) (lf 3408215) (lf 132503030849705)))) (node (node (node (lf 1105927) (lf 6863008549520194945170) (lf 1135028616763703500) (lf 3309923)) (node (lf 15944596496403) (lf 175925887434800) (lf 9150666052578913616040) (lf 138548129792016)) (node (lf 1826971) (lf 14027432139) (lf 1666395090623021106) (lf 15436464230)) (node (lf 129204361732267) (lf 122610110881991) (lf 3326211) (lf 15436914790))) (node (node (lf 900812294652502150) (lf 101717107957927) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 12282159251) (lf 1745097) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 1368227) (lf 663625) (lf 68727597867061) (lf 16241836146)) (node (lf 7315365933) (lf 8120901717) (lf 3309861) (lf 136355548954736))) (node (node (lf 7453250302387237781643) (lf 136901614297257) (lf 1612345298024710182) (lf 3375481)) (node (lf 14564139161) (lf 1035937878814244998) (lf 139104396091597) (lf 133051376877596)) (node (lf 1324080283297005574) (lf 102158438020455122562727954) (lf 1693419988130267192) (lf 14362894422)) (node (lf 131403384938639) (lf 1558296054712647754) (lf 3293509) (lf 131403384938639))) (node (node (lf 783705509597364358) (lf 103366643761306) (lf 62129454243913) (lf 85771570872336)) (node (lf 12550627467) (lf 7181262859) (lf 1657386792527921232) (lf 1876131)) (node (lf 7046897705) (lf 14564368595) (lf 1711436585126035516) (lf 14362124374)) (node (lf 797232803100295312) (lf 6241869901) (lf 3539287) (lf 797232803100295312)))) (node (node (node (lf 11208302727) (lf 7852171315) (lf 14967070935) (lf 3424615)) (node (lf 954862087519248530) (lf 680003) (lf 1630362445917274154) (lf 11678187544)) (node (lf 10403111055) (lf 15906513101) (lf 133605898215603) (lf 16644423800)) (node (lf 102816082649227) (lf 999917878962176198) (lf 3547567) (lf 16242221170))) (node (node (lf 2885804043) (lf 828762948696850582) (lf 8929278099347788546210) (lf 3457393)) (node (lf 14429642887) (lf 1876181) (lf 68726792478765) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 7583965201) (lf 136905641320629) (lf 1597626)) (node (lf 15906218155) (lf 119311441764505) (lf 3309867) (lf 138555109113976))) (node (node (lf 918828891648401546) (lf 833265998702641304) (lf 131407143526599) (lf 3506553)) (node (lf 50029725442067) (lf 15638012103) (lf 8855504637150434525356) (lf 1425571)) (node (lf 100616656707719) (lf 133605361377491) (lf 136905641238713) (lf 1876163)) (node (lf 1071953480082833550) (lf 122610379350227) (lf 3359055) (lf 1071953480082833550))) (node (node (lf 1812127763) (lf 68723570810909) (lf 66528037642281) (lf 12214992912)) (node (lf 120409073868939) (lf 129206375243915) (lf 132507192074449) (lf 16107462768)) (node (lf 11342766217) (lf 14832836821) (lf 139104597410012) (lf 131955757547606)) (node (lf 1080961228892078224) (lf 68725718605901) (lf 3473755) (lf 1080961228892078224))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca23e0c1e70cf9 0xb8c16047c38676 0x1f1e339861a8f8b 0x1f263db83bb0d69) (w 0x196a2cfc59f0b95 0x197431e45cb8cba 0x10e423347cb8cb6 0x1f3e1e182c08f9b)) (q (w 0x196c3e8c65d0c15 0x15643eac42b0fa7 0x1f6623a85548faf 0x195a3edc6730cad) (w 0x1f6422887dd8f8e 0x167431047df88ea 0x90a3f0c4570c43 0x125a3f1c24702fa))) (q (q (w 0x19cc31c47e58302 0xc9e19382c08fcf 0x13242e986550c65 0x6840f045d3855a) (w 0x1fa610882428c67 0x1b2a3f5c3410855 0x1dd435483fb024a 0x10ac21483af0776)) (q (w 0x4ec10a80148fdb 0x170633085c08fdf 0x15423f8c0c10245 0xb8c1d247f3845e) (w 0x1f9c30d47f585b6 0x11d422a84f70fef 0x1f2c27c47f9897a 0x1fee25e84750ab6)))) (q (q (q (w 0x85a3fec04f0969 0x6fc2c047ff8446 0x132c28148018376 0x20160b284689007) (w 0x1822403c53b0a49 0x52404c6670cd2 0x52405c7570dde 0x1c9c371880d80e6)) (q (w 0x2034390480f8e0e 0x1992406c7050ee6 0x184430748118b42 0x179632085e49027) (w 0x17e22f3c6110bcd 0x205e30388158ce6 0x1bce3ad86f30029 0x5240cc8150cc9))) (q (q (w 0x52382c7050ee6 0x1762373c73f0dce 0x1dce2dc82ad0b32 0x76a1dfc3bf0f9d) (w 0x1bdc00a47cf82ca 0x3d407c80148def 0xa9415383ea9037 0x112c226857e903b)) (q (w 0x208632e85f0903f 0x52411c6730bd9 0x178a371c7270dc6 0x59412348259042) (w 0x20a620682c0904f 0x20ae39483af0e71 0x199a416c8230c0d 0xf142b3482f8cd2))))) (q (q (q (q (w 0x20ce0c081529063 0x4fc2e286630b69 0x1de437781528b8b 0x112c22685808ddf) (w 0x4fc2cc85b88ef3 0x5402581e08b33 0x9dc139808f046e 0x14ec2b345b98326)) (q (w 0x113429f8832906b 0x20ce09b85670ad6 0x111c41bc44d0a45 0x20ee02682789073) (w 0x91a41ec0fb0245 0x1bca41fc1370276 0x210607d80f701e6 0x3dc421c0730245))) (q (q (w 0xa8c15383a6908b 0x21260d084b4908f 0x148a425c8090859 0x10e4259484d8a76) (w 0x214633985de909f 0x215619688538c0e 0x17bc2fdc6690bf5 0x1ee242cc3d910af)) (q (w 0x158a42dc7ad0906 0x18842f9485d8a76 0xe1c087809e90bf 0x19742f1410f8462) (w 0x594277846e90c3 0x21960b281e090c7 0x219e3d4834f0f15 0x21a6360827d0e41)))) (q (q (q (w 0x21ae15182a908e1 0x93a436c47508a9 0x1c3400a424f8b8a 0x20fc00a45c58dbe) (w 0x27a437c847107f 0x11342904871844e 0x67c0ee4873888e 0x5b609b816c90eb)) (q (w 0x142428282e50929 0x1124226856490ef 0x21ee107824290f3 0xba4285487d815a) (w 0x167431f487f85c6 0x22061d7871e8b3b 0x71c25a48838e1e 0x19cc31348858376))) (q (q (w 0x9940a482628c4f 0x99632e864a84c7 0x1412325c6730c8d 0xc7c27048878976) (w 0x52c0c4850b0a0a 0x204640886469113 0x19aa445c6570ab5 0x166e32d85750b36)) (q (w 0x9d2270c44b09c1 0x1962446c2230456 0x19842c6488f905e 0x14be29785588b1b) (w 0x195a448c6690c91 0x19a430e48938c96 0x192628b84570c92 0x225605e80b70029)))))) (q (q (q (q (q (w 0x145244bc82f0c75 0x6e40d648998a5a 0x227607d83ec9137 0x10f244fc0a30245) (w 0x12e221ec13d088e 0x156a450c05100a6 0x156a216c42d0fa6 0x132c25948a388ea)) (q (w 0x1f9e3f385de914b 0x13f2453c52b0afd 0x22ae23a88a98682 0x9da414c4091051) (w 0x14ac2c143e587ca 0x190431548ad87e6 0x6ec0e081dc915f 0x22ce0bd81dc9163))) (q (q (w 0xdaa314c6690c51 0x12ec28148b586f6 0x22e61c28584916f 0x22ee15282a707e1) (w 0x10b61a084750859 0x1b9a45ec52b0ab1 0x1f0438d48bf81ea 0x230e25e85769183)) (q (w 0x48a462c8230c71 0xe0c05048c78052 0xfc2050c095045a 0x12f427d422d86be) (w 0x232632e861e8707 0x232e014802d074d 0x177a466c37f0581 0xc641f647db8fb6)))) (q (q (q (w 0x14240c28494919f 0x224c2ac48d18a06 0x234e0a382669127 0x191e2d086470a21) (w 0x153a46ac3790581 0x235e2b1856b045e 0x7ea46cc3b50ab1 0x97a0fdc1fd028e)) (q (w 0x62424941fd8446 0x15aa46dc5630ace 0x68c0f048dd830a 0x23860be816c91bf) (w 0x239612388e38486 0x1a76353869d0029 0x15da473c63d09f9 0x173a2d0c5a10cca))) (q (q (w 0x163615680010b1a 0x173e27784ed0875 0x23a62bd82330aa1 0x52475c18302a5) (w 0x84412341418282 0x23be108827891db 0x15fa3b9c773027d 0x14ec2bf48f18702)) (q (w 0x15ec119829291e7 0x10ee223843a91eb 0x107247bc2dd05a9 0x190a20dc41b0576) (w 0xe14290441d8c22 0x123c1e0856291f3 0x158c0c4856691f7 0x23fe2c1872091fb))))) (q (q (q (q (w 0x52427c4eb109d 0xfc2480c0bb0186 0x84429448cf919e 0x118e231843c9207) (w 0x1632482c2070485 0x11ba483c2f105ea 0xc1a484c2e505b6 0x242e1f683eb00a6)) (q (w 0x15fc11581c702a5 0x9d2486c56711fa 0x16842fc490f81f6 0xd3c39445a187ae) (w 0x244621084230e56 0x126a489c8530849 0xb8401b4915897a 0x142a010c1870042))) (q (q (w 0x20b421549178906 0x23aa48dc3911233 0x158c2b588d70a7e 0xd441a4858c91d7) (w 0x18ac32085fe8b1b 0xbcc315c4a107ae 0x8a41198272923b 0xeec3ea855a923f)) (q (w 0xd6418247d588ea 0x782490c2a50582 0x205c21348b39166 0x1844327492387b2) (w 0x183a492c6010a22 0x844291441d883a 0x24a619d8428924f 0x9dc285857909c5)))) (q (q (q (w 0x5ac10b814702f6 0x1542495c2290b12 0x54c2b5892d89a6 0x8a44958161046e) (w 0xda423485210a52 0x23dc15b82df05b6 0x10e42c484b305aa 0x24be26784969257)) (q (w 0x24c62a2853d02a6 0x8dc0a98567125d 0x148429183770412 0x24be0c082c11262) (w 0x24c6386842306d1 0x14a4114892d02a5 0xadc24389310a42 0x11c40c0816b125e))) (q (q (w 0x1c3438a86df08ce 0x24aa496c4390b12 0xbfc029892d0846 0x1b7c25c84b30602) (w 0x10e42c4870d0e2a 0x214c19442ff8016 0x19f2496c42b1257 0x9da497c33d0252)) (q (w 0x132c390493184f6 0x24d626781529267 0x159c47e88db0446 0x24ce499871a926f) (w 0x17c62f887d1084d 0x11a23e8c1a511dd 0x138c49cc161090a 0x6742a2854102a6))))))) (q (q (q (q (q (q (w 0x1b7c21c82ff0a42 0x6762c482bb0e2a 0xbfe38387d10e11 0x19f249dc4210e21) (w 0x5ec0b6493d867a 0x185c21b8450927f 0x250e10887089283 0x241a4a2c53d0a4a)) (q (w 0xe441ed801d08f6 0x17b42fc845708a2 0xd4430886730c46 0x109c491860f0c0e) (w 0x39c38886c107f6 0x1b7438588830842 0x1c3c16480dd0e26 0x18142de49478e3e))) (q (q (w 0x40b981570b2a 0x251a2dec45708a2 0x14425c842f06e2 0x25140ce87170b12) (w 0x676383842305fe 0xbfa4a2c1110d81 0x69a0cec19d00a6 0x14a425c87ef037e)) (q (w 0xb5c1d142ff8b12 0x24fc28543a39202 0x1c6c23983310482 0x1f642aa84250492) (w 0x19a432c86090ab2 0x16241fc85710cce 0x1c7c441893b0e2e 0x14f42a087210746)))) (q (q (q (w 0x84c292852b0702 0x12ec17f84390e0e 0x1b7c386819d002a 0x1c34210830485ff) (w 0x6760ce82bb05fe 0xfec390828b0d81 0xfe447f82ff87f2 0x22140a943a387e6)) (q (w 0x14940af82730a8a 0x240c10888ed0952 0x17662ec82ac91ff 0x199c3348609084d) (w 0x24fe1fc85711203 0x251e29585410e42 0x10ac1fc833b1265 0x24ce3398607084e))) (q (q (w 0x1b7c44a88ff0e11 0xc2c4870d0e2a 0xc1244ac19d0e0e 0x225421082bb0e1a) (w 0x236a0cec19d0006 0x83444ac8fd126a 0x24d63ff856691ff 0x14844a4c4a30b15)) (q (w 0xe7c4a6c3811297 0x67429e894a929f 0x13dc3fb845092a3 0x254e23a833b0fef) (w 0x252a2fac6110be9 0x1fba4aac4bb128e 0x220c4aa4957834a 0x1c3416b894f12a2))))) (q (q (q (q (w 0x69a4a7c19d0e22 0xe7a4a8c2170016 0x1c3440d495985ae 0x6744a783f10dbe) (w 0x253e252858a9037 0x13da40dc81b033a 0x1c6c23a87d90f96 0xac1d0495b8e2e)) (q (w 0x25364a6895d873e 0x2556388819d12a9 0x1c5436f88ff1269 0x9642b348ff8a7a) (w 0x14f434f852511fe 0x1c3c00288830762 0xea40ce881b129a 0xe144a5481b92aa))) (q (q (w 0x206e40d819d07d6 0x23fe38d833b12b5 0x206e0ce894f1035 0x24d627b841d0849) (w 0x6742c5494b8676 0x15aa0cec81b09d6 0x13dc21284730752 0x25744ac481b8676)) (q (w 0x19a43048928929b 0x14ac2b8894f8cce 0x2566390852112ab 0x9124adc0c1074d) (w 0x15aa4afc02d0056 0x25244ac496184ae 0xfe4266871b0976 0x67416084d10e42)))) (q (q (q (w 0x220a4a4c7150e1a 0x1c7c23a89350846 0x182431d881a92b3 0x15c412b86670cd2) (w 0x1c84290852b0aa2 0x18ee38a86df02a6 0x15941d484731269 0x256440dc8db04ae)) (q (w 0x54c31d851b0676 0x12ec36f87070412 0x133438b871b09aa 0xb04268872107f2) (w 0x252438a870d033a 0x18ec4aa85248c77 0x133438d84bb07f2 0x67416084d10e42))) (q (q (w 0x5b231dc7150e1a 0x90412189498052 0x90c0a4894892ab 0x11cc3fb49498482) (w 0x1c4421083ea8fef 0xb04190831b0c76 0x18ee38a870d033a 0xb40b0895712a1)) (q (w 0x1544244846708d2 0x14a425c822902a6 0x18ec21c84eb0a42 0xb0418d84d109aa) (w 0x1c3438a86df033a 0x82440d8152833b 0xea4212463b8a3a 0x19a412088330c12)))))) (q (q (q (q (q (w 0x15c40a9866704ae 0x18ec291852b0a7e 0x1c5436f84a30676 0x128e38d819d0976) (w 0x162a31dc8170851 0x1c841fc87070946 0x236a251c4d109aa 0x128c160837706f6)) (q (w 0x128e0ce870d0e2a 0x18fc320860d0851 0xfe419d84f70c7f 0x11d425d84d10e42) (w 0x1c5c38d84a30e3e 0x13dc462838c8c83 0x220c40dc33b0592 0x1904160835b0e1e))) (q (q (w 0x1c6c251871f08ea 0xd1c25d870d0e2a 0x1c1a251c717033a 0x1b7c2b3889504a6) (w 0x24cc2f646418e2a 0x20ce44182c9071a 0xddc1bd870f0c82 0x128c26682c106b6)) (q (w 0x6741a3870d0e2a 0x11d440d44a38e2e 0xe32320c71f1106 0x24641c6481b8592) (w 0x10dc3fb48c58676 0x181412e86170ad6 0xab429f85d702a6 0xec41d588db0d3e)))) (q (q (q (w 0x23141d48617875a 0x1b74385833b0592 0x143c38a87130dbe 0x6741a384bb0932) (w 0xc2c26a871b0e2e 0x1c341ae82c1099a 0x1c441af870f0e2a 0x1c6c320819d0946)) (q (w 0xd7438782c1099a 0x1c54251871106be 0x6741a384bb0e1a 0x13942c544a38e2e) (w 0x128e21184a28fef 0x23141d486171105 0xc2c26a833b0592 0x1c4c36f86dd0e16))) (q (q (w 0x12ec24c850f0e2a 0x1c6c38b819d068e 0x190230bc4a30e1e 0xb041bb837b11b6) (w 0x1c54251870f0c2e 0x6741a384bb0e1a 0x1142251c71b0e2e 0x60c122461788ea)) (q (w 0x12a413987088c83 0x225449b822b0a46 0xdec1bb86df0ace 0x1c3425184cd0582) (w 0xe3a44ac19d0e2a 0x20ca48cc60b1042 0xd743888347112a 0x1334160835b0e1e))))) (q (q (q (q (w 0x67438a870d0946 0x23412144a38e2e 0x11a40be856a9067 0x13540a948958912) (w 0x24ce1bd853f0582 0x13ac21c88950ace 0x25461118152926f 0x252a4acc1a70971)) (q (w 0x252e1cd846708e6 0x160a4b1c16108d1 0xb041bb8379121a 0x1092486c4d10a76) (w 0x19cc30389658676 0x12e417783d70bf2 0x17e615d84e3037e 0x128c4b3c4eb0b15))) (q (q (w 0x10e444a893292d3 0x6741d484a309d6 0x25ae36f87150e1a 0x1c8425d852b127d) (w 0x1c54386819d121a 0x17e41b4493f8dbe 0x24fc29180931296 0x13ac21c83470976)) (q (w 0xf544b4871b0946 0x674486872107f2 0x17e636f87150e1a 0x1ffc13b80e910d1) (w 0x1c3c1d8869f04b2 0xb04177835b0b42 0x6fc26a81c70972 0x148c111809302a6)))) (q (q (q (w 0xea44b58895126e 0xd1c25d83f90bf2 0x1c8425184eb0872 0x1c54386819d121a) (w 0x8944a245f98dbe 0x54c2038523044e 0x11cc24489351266 0x12ec46282c308ce)) (q (w 0x128c2758439068e 0x1c340ce890d0e42 0x89e19d86df0e2a 0x24dc34f825b02a5) (w 0x89c1d483b1112a 0x1c3c16084d5064a 0xfa41af835d07be 0x1b7c4b485f90e22))) (q (q (w 0x10e40ce870d0e2a 0x89e38d84a309d6 0xc9627b88970ae1 0x119c234802d05a9) (w 0x119c3f284708bf3 0xcec23984f68fcb 0x17b433986390bf2 0xe6c3878883071a)) (q (w 0xd1c25d870d12d2 0x1f94161871b033a 0x128c21c84eb044e 0x8cc13a42278e2a) (w 0x1f9618289588737 0xc16a816b08e1 0x54c104820d0fca 0x13ac21c85f9090a)))))))) (q (q (q (q (q (q (q (w 0xd741ad837b0a46 0x89c26784cd0582 0x67438687150dbe 0x1c1a0cec4a30872) (w 0x89e38682d712b6 0x1c1c06188ed0e11 0x250c383435d9196 0x89e1ae82268947)) (q (w 0x9121aec5610485 0x108c11347e584b2 0x23163038428844f 0x165423b86051281) (w 0xd4400c80010b1a 0xcb41c6839105ea 0x188c2ef85ed0f86 0x183c30386110ce6))) (q (q (w 0x163619d82c9084a 0x15ac486c1810925 0x96405782451267 0xea41d8869f126f) (w 0x1c4c36e870b0b1a 0xc2c24c850f0e2a 0xfe438787170e36 0x250607d8708927f)) (q (w 0x1c5438682c1119e 0x1c34160893f0e22 0x24fe38382270e2a 0x250e29f82090a49) (w 0x20a41d4858d0e21 0x14ec47988db07e6 0x1c2c49f89458e42 0x126428787130dba)))) (q (q (q (w 0x1c34160830b0e2e 0x1c6c113870f0e2a 0x24dc383493f833a 0x16341d483b10d3e) (w 0x1c4c36e870b07f2 0x1c3c38d87170e2a 0xc2c24c850f126f 0x89c38a870d0582)) (q (w 0xe4441684249297 0x24fc4a5893a92b3 0x1c2c113870f128a 0x126428787130dba) (w 0xb041858717033a 0x89e38d87150e1a 0xe7c1d380b507a5 0x25162eb82ac927f))) (q (q (w 0x16dc2288605058e 0x5d4290813f085e 0x13f429585350a6e 0x188c32187d90ab6) (w 0x131430786110cbe 0xcec23a8935084a 0x1c4417d83ea82eb 0xea40ba83f307f2)) (q (w 0x1c4c36e870b129a 0x1c34160830b0e2e 0x89c38f871b0e2a 0x14a411485508a6b) (w 0xfe40ba45b78a42 0x1b7438588830cbf 0x1c5c38f830b0e26 0x89c38d870d0582))))) (q (q (q (q (w 0x5d24a5c5350e2a 0xbec1f583f31106 0x1c2c29a894b0e22 0xc2c38b87130dba) (w 0x1c6c38a870d0582 0x239a29ac2270e3e 0x196c264865d036a 0x19842aa88ff0c62)) (q (w 0x10dc29086150a56 0x1c4c36e870b085e 0x1c5c23a84990a1e 0x15fa264c71b0676) (w 0x19cc303842507e6 0x11443ef861b0a56 0x1c6c19d871708ea 0x1f641f988a68c2b))) (q (q (w 0x18c63038657084a 0x185416180b1074d 0x25341d483d30992 0x1c34160830b033a) (w 0x1c84113871f0e2a 0x132430a465b8a6a 0x67444184c98592 0x1c3c38f830b0e2e)) (q (w 0x31c054465d8e42 0x14d432d865c8cc3 0x89c38a870d0582 0xedc0da85d28a6b) (w 0x18c427b84fd0772 0x11d4389870b0c72 0x1f4c2aa41b58e42 0x1b74385865e876f)))) (q (q (q (w 0x1c7c18587170e26 0xee426487208773 0x1c6c18587171106 0x14d4211870f0e3e) (w 0x1c5438682c1044e 0x15bc21243b9833a 0x186c3398607036a 0xcec22889530fbe)) (q (w 0x12c4441842f0592 0x1c3c1dc871105f6 0x11d429a85890846 0x126438d82270e3e) (w 0xb041858717033a 0x12020dac7150e1a 0x5ce228845702e6 0x54a113c7f70369))) (q (q (w 0x8944428503091a 0x14942c08319063a 0xc2e272853b11e6 0xee619588530851) (w 0x912240c423044d 0x28c29087070abe 0x11541c8842f02aa 0x19cc31185ed08a2)) (q (w 0x11cc30786070c22 0x54c4a187068993 0x109419e867d03e6 0x140c284848d0992) (w 0x14d616487150dbe 0xf340a9825d0489 0x115c475894302aa 0x141431181b90e0e)))))) (q (q (q (q (q (w 0x183c264842f0c22 0x109425884b50146 0x14d4198831712b2 0xc2c39083f909ca) (w 0x1c540ce870d0582 0xc2e38782c90dbe 0x1c2405782590fd1 0x174e1d8869f0e0e)) (q (w 0x1c5c240870f0616 0xd24483430b836a 0xe3423d801d06a2 0x17b422884570652) (w 0x184433986230bbe 0x10944ac860f0c0e 0xa2c384401d8592 0xfec39086c10b0a))) (q (q (w 0x1c3c441801d07f2 0xc74258842f0846 0x1c7c4688331062e 0x1b7438582270616) (w 0xb0438b819d0e26 0x6d427287150e1a 0xc2e210858a836b 0x89a23dc8550855)) (q (w 0x6d60da87110842 0x89e38683bd1299 0xbc433985df0f85 0xfe4212858d0c0e) (w 0xea41bf88f30e42 0x1c6c46d82c90676 0x1c4c36e870b09ca 0x67424c850f0e2a)))) (q (q (q (w 0x1802240c53d0e2e 0x12042c545df8c22 0x89e0da82270e1e 0x12ac46d837f07d5) (w 0x3fc1f8448189ca 0x1c44240858a8bdb 0x14f42908715044e 0x12062118227836a)) (q (w 0xcec17889130f85 0x236c1d489370592 0x1c5c28787150e36 0xbc61fc870f0a7a) (w 0x15940fa81b912a1 0xd0c21284c90a0a 0x1c5436f85350662 0x174c16485890a4a))) (q (q (w 0x1092264c3f90e2e 0x162429a83311256 0x12d417785d30592 0x67424c82f10992) (w 0x16240da853d0576 0x1c5c240870f044e 0xa2438442f187f2 0xdfc11288fd02a6)) (q (w 0xbc439088f30b02 0x14940ce87150dbe 0x89c49d81b50a7a 0xfe4261858c844f) (w 0xbc43fb871a85e3 0x25343878883128e 0x1c3438986dd0e16 0x1c5c11384990a1e))))) (q (q (q (q (w 0x6d42a087210702 0x1f0c3ed87d8884b 0x2344198892c8903 0xb24240871b09ca) (w 0xbbc4a6870f1106 0x1c54212871107d6 0x89c38f819d0e1a 0xe141c0852b0e2e)) (q (w 0x130c49a4425836a 0x1c441fc81750903 0x1c6c1f5833b08ea 0x1b7438584e50956) (w 0x89c38f858b0e26 0x1c841d485210e2e 0x10940da837f0afe 0xbc44a944c9833a))) (q (q (w 0x1c4c36e870b1106 0x143c38782c90e3e 0x185229ac7170e36 0x126429a87211106) (w 0x1394290842f0e3e 0x14d638b870f0592 0xfac1f9888312c9 0x19cc30385350e22)) (q (w 0x11d416484510c36 0x12ac4a6871b0e1e 0x1c5c0ce870d09ca 0x148421782270e3e) (w 0x10962c584c9084a 0x12cc25880550609 0x11cc32c85548957 0x7d433385070cd2)))) (q (q (q (w 0x6bc0db81530aea 0x175c3028635098e 0xccc19e82ad0cfa 0x1c6c00e8331066e) (w 0x1c2c25582f1085e 0x1c5438986df0dba 0xfe41ea84990e1a 0x6de0608706835f)) (q (w 0x11d40ba833b0901 0x254c2b787de82eb 0x187a0bac2c902ea 0x185439042f190c2) (w 0x1b74385871b02ea 0xb24290842f0e26 0x15fc39041758e2e 0x1c2c00e83f307f2))) (q (q (w 0xcc449d87130dba 0x1c54441817511a2 0x1c3c2c4871f0e2e 0x89c2128521085e) (w 0x6bc4a3401d833a 0x14ac1b882bb0a1e 0x24ec2a087210a8a 0x7444185890e2e)) (q (w 0x6d438f84250e1e 0x10942118227033a 0x5d61648328803b 0x6be13481bb034d) (w 0x154386830b0609 0x10e4258884f0576 0x6d600e84eb033a 0x12240a9819b0e11))))))) (q (q (q (q (q (q (w 0x89e11487150dbe 0x5444a821302d5 0x11a42fc802d072e 0x16142db822708ce) (w 0x14a402a81af0a42 0xb0418c86df109e 0x12c438a870d036a 0x74275819d0872)) (q (w 0x7600e84eb0b16 0xcb20b5c4830a05 0xaa421e419d8586 0x6d60438870835f) (w 0x10ea113c2a308c5 0x4ec10d4371827a 0xda615383688437 0x153a1cbc44d0a99))) (q (q (w 0x4f421f4425889a 0xb4e15182d28877 0x86216ac2a305a9 0xa9c1b642198276) (w 0x69e09c81a686db 0x6b20d4c1390351 0x4e40d541ad8272 0xc1615283048357)) (q (w 0xdaa1b3c2a706cd 0xa9c1b7436b854e 0x5be09b816e86df 0x152a16bc2a305ad) (w 0x4ec10b443d889a 0x10fe22687f2842f 0x137a231c44d0aa1 0xa9418344818896)))) (q (q (q (w 0xc0e1528302860f 0x1242184c2a50611 0x112424944918892 0x125e22484968927) (w 0x1372263c44b09c5 0x112424a44c98896 0x137609d87fe892b 0x22d2116c41f0459)) (q (w 0x4e444d44df854e 0x141e09e85ce89c7 0x23a229ac2a311ed 0xa7417c4545870a) (w 0x14e6222853885f3 0x55a099c1330405 0xa7c1ab4157825e 0x64609881908407))) (q (q (w 0x10ca1abc1350869 0x4d421b4433826a 0x10d603988de826b 0x241a21bc4210245) (w 0x50c2dc454b853a 0x15362ca80008287 0x22a7c5970001 0x164400045518b1e)) (q (w 0x62c980008adf 0x4fa2c6c5b3027d 0x1744156413f8b6a 0xab62ea82ac8b1f) (w 0x16aa18ac5dd0629 0x17342d845918b9a 0x154633185508b27 0x163a09fc663027d))))) (q (q (q (q (w 0x19542b7458f8cc6 0x631b80008adf 0x1532156c6370559 0x18144a2454d8c0a) (w 0x165e2e385a68b2b 0x153a2d3c5c70b5d 0x4dc00a454f8b8e 0x5160a28014826f)) (q (w 0x5209ec13d0029 0x4e400a412d825a 0x4ee09d80148273 0x522d5c6eb0029) (w 0x1bec00a45af8dea 0x16ce38080148b63 0x522dac6ff0029 0x1c0c00a45b98d7e))) (q (q (w 0x173637e80148b8f 0x54a00ac67b0029 0x340a94007800e 0x460088152801b) (w 0xd5a0a9c6ed02a5 0xa8421943578542 0x4d615081348867 0x10ca1abc44106ad)) (q (w 0x110409a44338882 0x173e3af86f6826b 0x10ea2e8c2a906e1 0x111c283443b888e) (w 0x151622685448a0f 0x4b209ec2a90279 0xa642d5412d8dd2 0x16be3ae85ae8b57)))) (q (q (q (w 0x10d20a9c75f02a5 0x1d8c2d8443589da 0x16ce3b785b28b63 0x16e22dac76b0b69) (w 0x1dc42e345b98d92 0x17363b385cc8b8f 0x5d200ac6850029 0x17ec2f0417585e6)) (q (w 0x51c24a850a8ba7 0x5b224ac4e10386 0x24c29144e1803e 0x175e01282468bab) (w 0x177600680070275 0x175629085d506d1 0x6aa300c3210a11 0x6ec0d5460580a2))) (q (q (w 0x244307c27904ea 0x209419746118016 0x186e1bc88f88c2b 0x187e291837b0a51) (w 0x162a318c85707b9 0x71c240463589ce 0x3a413a46378b06 0x196640c83da8cab)) (q (w 0x196e05e80b70279 0x171232ec08d06d1 0x197e0068011000e 0x13ea331c3470a49) (w 0x2dc1214667867e 0xd8c1d346698426 0x144413285e28ce7 0x194166832c8cf7)))))) (q (q (q (q (q (w 0x1a161aa854a859b 0x16822e9c5d307ad 0x188a35fc4bd05e6 0xb2422883d70bbe) (w 0x167c14b46df85e6 0x1712338c6710dd3 0x160a375c0bd016e 0x9409b46ed86f6)) (q (w 0x166e2cd85588deb 0x1bde296840104fa 0xb2c37dc2c50a95 0x126c45785f28dfb) (w 0xbcc1648431071a 0x3ec1f746ff869e 0x131426187728e03 0x1c0e25e84f68987))) (q (q (w 0x18de2a386370afd 0x17f23aec233072d 0x24941eb475f84ca 0x1f6e01383a68ee7) (w 0x1d762bf875d0b09 0x197a3efc8130855 0xbfc2c2465f8e2a 0x108c2c547e987e6)) (q (w 0xe823ffc4e70fe7 0xb0240cc4230162 0xf5a427c413082a 0xdfc478485585de) (w 0x21c625e857090c3 0xf5c1618347073d 0x2341b6489b8f86 0x10a2453c3a5073e)))) (q (q (q (w 0x11cc45b48b5925e 0x237e0928868916f 0x1412473c0b10749 0x1f32172c50905ca) (w 0x10e425847cd89d6 0x15041ad852091d3 0x150e2a1852291d7 0xc3e188830f0651)) (q (w 0xca402080190a9d 0x20c10185eb065a 0xfba101c38d0722 0xcec21543118842) (w 0x200e27288028bd7 0x21c2478c9010ae9 0xc041f748f78a5a 0x6d406d48f981fe))) (q (q (w 0x241e177832a91ff 0x244e23882df08d1 0x249613c82890355 0x252248cc919084d) (w 0x12aa495c463087e 0x12ae21c88e90632 0x862168c2d10749 0x9e413b88e9844a)) (q (w 0xb8c1748802925f 0x24de077827685c7 0x24c308493b834a 0x250e16483908c23) (w 0x12e4258819b098d 0x251e0cd8276928b 0x9024a4c30707dd 0xa2432f494b8422))))) (q (q (q (q (w 0x103c20582c092a3 0x103e40485768817 0x91c12282230435 0x254e05e81691013) (w 0xb024adc48b0581 0xb424b2c3c1077a 0xb742fc49698186 0xf1c160496b88ce)) (q (w 0xc743e243c78792 0x122c46b47c586fe 0x94c2b248d7856e 0xa242c2496d8a92) (w 0xa142c1496f89a6 0x23c10c49718a92 0x6ba4b9c27304ee 0x11cc233497589d6))) (q (q (w 0x22d630388b492ef 0x159a4bcc20f048d 0x81413a497b84a6 0x10924bfc28312fb) (w 0x12244b049818466 0x14140c1856a9307 0x261626584e5091a 0x17121a5c34b0d09)) (q (w 0xb0c4964685841e 0x109c40b83da930f 0x262e01585349313 0x148a4c6c34f1035) (w 0x14fc4bd435d86ba 0x8440cd827292f7 0xcec25e8934931f 0x214440a889a926b)))) (q (q (q (w 0xc8418d83ea9137 0x264e20688f29323 0x25924cac8130c59 0x26461af841f1322) (w 0x9d23efc7df0c85 0xcec38149978422 0x14fc10685248e07 0x266e31084509333)) (q (w 0x26464b289911325 0x23cc2c0828b0831 0x13642c049938a76 0x25461158950933b) (w 0x124a4aac21112a9 0x151c46d499f830a 0x87c29c49a1856e 0xb0229cc5110a2e))) (q (q (w 0xd0421446378c6e 0x191e21786469347 0x15d24d2c8230719 0x1f4c21349a78a5a) (w 0x26a61a383a68fa7 0xe824d5c2b70831 0x14824d6c3630176 0xfc229ec35b0a7a)) (q (w 0xe824d7c36501fa 0x218416049b186c6 0x1252171c4cb05c6 0x90a24ac8d10636) (w 0x85413c49b3815e 0x235618c88d4936b 0x12822e1c5c30265 0x1f7c27b49b7831e))))))))) (q (q (q (q (q (q (q (q (w 0x1f7e1d7842a89ef 0x10aa4dcc37706d9 0x17d432743b7876e 0xaec26b875c9377) (w 0x122412e856a8ebb 0x26fe15d8480937b 0xd043f5841d09f9 0xe3e1a7838e9383)) (q (w 0xe321dfc3bf11cd 0x1fbc13a48e7869e 0xf5c42b83929387 0x271e1da871e938b) (w 0x160a4e4c5490acd 0x174c0ba49cb8a92 0x179c31649cd85e6 0x2746049836a939f))) (q (q (w 0x109a4e9c1c30b01 0x1092207c407081e 0x8cc2b249d58702 0x91405b821a93af) (w 0x101c47849d98482 0x144c1a6813293b7 0x18642e084330a22 0xd3626185990b1a)) (q (w 0xd32219c52d0b35 0xa0413f847f08fa 0x23dc2b885550fb2 0x181c325852d0aea) (w 0x182c2e58609105e 0xa061d8870e84ff 0xd36014808d026d 0x6840ef816706e1)))) (q (q (q (w 0x11f605f812286e3 0xfec39d828b0d85 0x67c13b447f87f2 0x155612687388a27) (w 0x17a22b8c1a104f1 0xbcc1ed47d98dd2 0x277619e842891ef 0x9e24efc2f30e65)) (q (w 0x3ec1f849e1834a 0x2796112827893c7 0x3437149e784ee 0x19fa4f4c72f0022) (w 0xfec49149eb867a 0x27a600389e893db 0x14824bbc42f12ed 0x9da4f7c38106ee))) (q (q (w 0x1bc0ef49f18516 0x27d60f881dc93e7 0x27ba4fbc1a104ed 0x7ac0ee49f98872) (w 0x27f61bb836893f7 0x21624ffc2250b05 0x78242cc8e7069e 0x77a271c1df09c6)) (q (w 0xddc32e4a0183e2 0x280e17984a08cbb 0x208c4454a05915e 0x281e19e892c9117) (w 0x205e213881707ad 0x185616486151319 0x18c61a786311319 0x282607b80f30dc5))))) (q (q (q (q (w 0x12e4259831b0609 0xf3c15b83d09417 0x21440ba8202879f 0x1cbc4f443d19046) (w 0x156c3ee845493d3 0x283612684750fbb 0x283e106853f0a45 0x9ca508c15d03b5)) (q (w 0x2342509c277011e 0x1c44f548d18642 0x61c01c49eb8e0e 0x20a41f6403981b2) (w 0xd0442588c281b3 0x285611482189097 0x285e1cf834d0749 0x28660a381eb10ed))) (q (q (w 0x70450dc2250525 0x287e11e8278943b 0x4ea510c9b90749 0x9640954a238116) (w 0x289e16e82d6944b 0xf4a514c3a70742 0x67c4974a2b81ae 0x28be0b28244945b)) (q (w 0x28c609c813703c1 0xe9a519c2e908dd 0xc8420c4a359442 0x9ac51bc5830b02) (w 0x21e43d04a398a46 0x28f61d485629477 0x1fee1dd824d0ff5 0xe9251fc2290b01)))) (q (q (q (w 0x187216fc2e905be 0x290622b84a10c52 0x159c47e822b04bd 0x26062bd89809487) (w 0xe9c1d08027144d 0xfbc19084b6944f 0x71c26342fb85f6 0x940138470898f)) (q (w 0x124616f8490948b 0x291e07a808d0245 0x292605e80b71015 0xfba492c92504e9) (w 0x292e2f6836b06f2 0x316001800b0189 0x91412080bd1445 0x223e4478572949b))) (q (q (w 0xadc20486ed01b1 0x12f42b940d99176 0x37c04b81048813 0x1bb629d89268ae7) (w 0x89425b8269042d 0x13442bf85810632 0xf8c13484b689a3 0xf921f1c57f0b02)) (q (w 0x16241f743e58afa 0xf9c2c5457d8972 0x9ac2be43e7894a 0x160a1f2c3e50b06) (w 0x129c134858b07be 0x13741f183e707ca 0x259417485d50aca 0x24c26882a70582)))))) (q (q (q (q (q (w 0x27bc29d85230a42 0x85c1f1899287bf 0x27bc1ef81510896 0x148c290809309a2) (w 0xa242c042178a76 0x88c22485dd09a6 0x159c47e856309ba 0x14841538093042e)) (q (w 0x12e210bc53b0a46 0xcb218dc4b30636 0xcec27b43df8592 0x162c276870687c7) (w 0xf9e0c1856487cb 0x129627284cf0965 0x9da253c0b104bd 0x18ec1ed44d181f6))) (q (q (w 0x15342df44f787f6 0x1c2d941918322 0x1b9a2a6c79f001a 0x15f63a3800d000e) (w 0x5ba2dfc0fb04f1 0x5be0ee81d909de 0x1c09c813703b5 0x193a31dc153001a)) (q (w 0xebc4914a4f9026 0x76c02586f494a3 0xd3c49146f583ba 0x2956008857c94a7) (w 0x1cea52bc2f309ed 0x29661f984010b0a 0x1bd252dc0f704ed 0x4431d4a5d9426)))) (q (q (q (w 0x297652e82768c77 0x230a0a1c1c10285 0x19c613e84010ce2 0x196617986591185) (w 0x1bd2447c88f0aad 0x91a52fc4e903d6 0x223a530c1630166 0x2862447c4bd08ea)) (q (w 0x187c21f4a1989d2 0x13a40ed4a638a46 0x2ac079812294cb 0xbcc19e84f694cf) (w 0x65403a813894d3 0x7ac53284e903be 0x29b606b881894d7 0xee23e9c7d30ab1))) (q (q (w 0x6ec13a4a6f867a 0xbcc1dc4a7184f2 0x244c16a43b9867a 0x160429d821894e7) (w 0x8ac1394a7584e6 0x60c0be81da94ef 0x29ee1fd863e94f3 0x294253ec5cb1179)) (q (w 0x1f842ff4a51869e 0x29fe03083b88fc3 0xc1a540c28912e5 0xe5a541c3f1119e) (w 0x13a424048b99172 0x160c2c081ab0642 0x13a40d54a859002 0xe142c281bf0902))))) (q (q (q (q (w 0x1d22543ca850576 0xb0c164847310c6 0x21442e5832d0ab6 0xebc21586070c16) (w 0x1a0440c833d0e82 0x48c09480d700c2 0x1c2412c87510492 0x7840cb84e29513)) (q (w 0xcac29786fc9517 0x182c42885cb065a 0x1a0419e842b0c0e 0xebc545806100e2) (w 0x108c21087410e86 0x1d3c0088a890b12 0x1d1437287510e12 0x83c10980930e8e))) (q (q (w 0x95412c82510492 0x1bf6123807d0016 0x2a2613c819b0c21 0x9443848a710cbd) (w 0x29c637e823704aa 0x112c14984190afd 0x49422682bd057e 0x64c53380110842)) (q (w 0x2a3613c827503a2 0x15d4337881313b9 0x2a461fd83b8951f 0x1a34347852d111d) (w 0x1a5c34986950d22 0x1d041d7881a8d1b 0x20bc4d3874f06c6 0x10a430386091046)))) (q (q (q (w 0x223e1a3827d080e 0x181c1d782c91349 0xd941b187ed0e82 0x136450c49a5868e) (w 0x65c26984b29433 0x114c218874b09da 0x79c27e86390f8e 0x1d3c50c874d08ea)) (q (w 0x223c3a989a5035e 0x1d243a88747067a 0x34c3628681012a 0x11ea069c1250252) (w 0x34c008488f867a 0x29c40b28a8d0e8e 0x94437e8155046e 0x1d32069c25504b2))) (q (q (w 0x7ac1d783fb085a 0x7743a087430d8a 0x16242118421024a 0x65409481230d02) (w 0x162454546fd80e6 0x58c03a89a58246 0x16244324a718dce 0x65437e81230e92)) (q (w 0x1d442be8a7100e6 0x64c45882768dfb 0x9e411b81e094e3 0x112423482d2951b) (w 0x1c01784470572 0x2a340cf8a3102c6 0x108c06a8a7102a6 0x95412881230b12))))))) (q (q (q (q (q (q (w 0x11cc43185b081ab 0xcb42ad82c30592 0x181c30588510b96 0x202c19e83af0856) (w 0xb4a549c42305a7 0x171c00a8a9310de 0x18403a807300e2 0x94412486fd01aa)) (q (w 0x356069825504b2 0x11bc23684eb0875 0x182c2e5855b08e6 0x1c3416888830856) (w 0xb2423d42d18e3e 0xe94169c70f1106 0x9c47682d10e2e 0x1c42168c061004a))) (q (q (w 0x1bf61f983fb07de 0x254438e89a71019 0x9e413b821104f6 0x17140cc82590e3e) (w 0x954128865f0e12 0x10a4304882f101b 0xb442e2804f0dfa 0x35c360867d067a)) (q (w 0x1c2412481250252 0xb4606a80d304b2 0x11bc1d181691019 0x156416184730a56) (w 0x20bc2e5832d0ab6 0x181c304860b10a2 0x924169842b0e2e 0x1c3c1d780610e12)))) (q (q (q (w 0x19f419e82590e3e 0x108c21087110252 0x35406982d10b12 0x1c744d3872081a7) (w 0x84413d895105a3 0x1c6a169c27904ee 0x141439088df1096 0x6e40df88010e32)) (q (w 0x11cc29582d30336 0x20bc2e5855b0ab2 0xcf421486090c16 0x1b0433e83af07f6) (w 0x494094870f0e22 0x48c2c484230842 0x1c2432f871f01a6 0x94412c825501aa))) (q (q (w 0xee433f40d38492 0x184038873301ab 0x5f40ed81df0342 0x162439187070306) (w 0x241a169c4210e56 0x1ccc303884910a2 0x71c33f8a7f0852 0x9dc030807113d6)) (q (w 0xb4c4f4819314e2 0x108439585890e0e 0x1b0a169c723111a 0x1cac16983fb024a) (w 0x162a169c0d30842 0x29fc39983a389da 0x11aa406c70707f6 0x10ec4f487310312))))) (q (q (q (q (w 0x64c0ea81d10592 0xd8413c87290342 0xbbc1f889af0126 0x1c9c196832b0586) (w 0x27a2483c88d00c2 0x9e4415819304ba 0xfcc1f6809306c2 0x214430384290856)) (q (w 0x2034395888d120e 0x27ac361867f101e 0x48c092812900ea 0x34c391870705a6) (w 0x88c53b40d3819e 0x684534873285a7 0x1c1c094867f01ba 0x3ec39580e90d86))) (q (q (w 0x1c8a406c0d30e46 0x762483c80d05a6 0x1cea4d7c18302fa 0x9ec13e84bb14ea) (w 0x167c2ce829709f6 0xd0421486130c1a 0x98452f873503ce 0x203448389af13d2)) (q (w 0x1b0c094867f07f6 0x3cc07480750e56 0x1c8c3938a0901f6 0x98606982490e0e) (w 0x277221ec8b90879 0x1e1227dc8150c0e 0x9f43df87bd14a2 0x10a4309859f052e)))) (q (q (q (w 0xf641a38819067a 0x9f434644fb89f6 0xc9227dc4fb0d2e 0x14b425e84750682) (w 0x1b4436a86d30cee 0x13ec36d86d70db2 0xfe41fd86da864b 0x2a3a192c32509f7)) (q (w 0x1e4413e84070a5a 0x1e543c986cd0d12 0x23b421e8581064a 0xc9605780dd01f6) (w 0xfcc29585870ea5 0xa5c214855704fa 0x18f42cf88130b96 0xd0427e86450c86))) (q (q (w 0x1d2434086c508ea 0x35c19287510e9a 0x7040e181e9024a 0x76427684ef03c6) (w 0x240b18a5f03c2 0x9440698249000a 0x1d0a192c26104b2 0x1d2c34086c514d2)) (q (w 0x37407b80f90aaf 0x3cc07a85568b0f 0x29a4420455781ba 0x542e685b90dce) (w 0x155e06e85870aae 0x161e27681250252 0xfec31ec63f09f9 0x1b143a184750682)))))) (q (q (q (q (q (w 0x1d443a687490d02 0x18fe07980e501ea 0x13f43628a7b0e85 0x11d41a080e701f2) (w 0x1d343a486810dce 0x9cc27ec63f0ea2 0x7ac0f4823702ca 0x7740f088b103c6)) (q (w 0x96406983250b0e 0xc96069811504c2 0x18fe1ec88151169 0x182c1088a7d0a49) (w 0x220c1a784270e3a 0x9241a38a6d0e1e 0x1c441fd82590e3e 0x3a436082611282))) (q (q (w 0x18fc321c0d30e12 0x1c4407486c107f6 0x37419289410e12 0x13a40ff432581a6) (w 0x21bc0b181e103b2 0x244094857d01ee 0x2bc12a825114da 0x1d1c008463f8846)) (q (w 0x1d4437464581e6 0x3dc05784230c7e 0x94412a86450afa 0x1e7c1fd8a508c7f) (w 0x23b43d086cf0f12 0x197c0578163000e 0x1b6e09b82468d1b 0x18fc377868d107d)))) (q (q (q (w 0x15f407b80fb01d2 0xc940a9865f0c8a 0x96412880d301ba 0xc9613080af04aa) (w 0x15f407d80e90d19 0x54c32286ef0272 0x248a31fc05101ba 0x37432183fb1106)) (q (w 0x3a436080fb0e22 0x954192863f0326 0x34c130825104b2 0x10141e886068c87) (w 0x10b419f842b0d8a 0xebc09286810592 0x13bc28781290e92 0x29ac0ef88090e9a))) (q (q (w 0x65c0b180750e96 0x1b943a887090e82 0x1400486430e7a 0x18fc0dc80af0492) (w 0x984128825904aa 0x149a1e8c32501a6 0x182c3a785cb117a 0x5942138a510ba2)) (q (w 0x161c54583af07f6 0x1d043a880dd0492 0x95431f8709032e 0x23c130825104b2) (w 0x1d0c07286c50122 0x1441e886e701ea 0x91a202c0d3064a 0x1b9c047840503a2))))) (q (q (q (q (w 0x98402880af0e12 0x10161e8832501a6 0x101407981930b89 0x964128863f07a2) (w 0xc94028826104aa 0x35c50b43d181a6 0x9bc09c8247005a 0x108c423805101e6)) (q (w 0xd7c08040d7815e 0x298410d812514da 0x29b2202c251000a 0x1c24202886f0122) (w 0x1441e8842301ae 0x34c13080af064a 0x91c0b282d681a7 0xe9c1d082dd011e))) (q (q (w 0x108c060886f0122 0x2394232858a84c3 0xe9c047824704c2 0x304211886f0122) (w 0x289c0b2807684c3 0xf462838522864b 0x15f2202c3a913d9 0x1ec3a881e904a6)) (q (w 0x1a8c4f6812b0776 0xb5c16d86c501a6 0x37406983a50042 0x12c02280e70016) (w 0x594514834702fa 0x1d0c21180c10e12 0x1d0c202826101f2 0x37451483470d8a)))) (q (q (q (w 0x30413080f901ce 0x8638481650846 0xf8a022c2bb0685 0xeec355440588ea) (w 0x7a409544658f26 0x160433887528b0f 0x1d2c3a681c10386 0x147436287430afa)) (q (w 0x13bc27481e31452 0x26bc21a81e103b2 0x91c40482230e12 0x14407380f90042) (w 0x924130800b0096 0x1f52010c0c10846 0x75c2c54261867e 0x21bc5138093048e))) (q (q (w 0x843f880c100e6 0xb0c447463f8846 0x190e1d083a70752 0x1840b282470126) (w 0x1fc403886810182 0x1cc437863f0846 0x108c06080210fe2 0x18fe277858a8043)) (q (w 0x1c22322c4e710fd 0x88c12340218042 0x34c384826702c6 0x77c27681ac8ce3) (w 0x5f4384807503b2 0x1a3600181470306 0x19f438b82610e35 0x19c2130c71f0d3e)))))))) (q (q (q (q (q (q (q (w 0x19c6010868d0182 0xe9401783c10071 0x6fc1a28326805f 0x14f40d68309029e) (w 0x77c27484ed0a0e 0xc24193403983b2 0x2a2c27685070a7a 0x7fc1a2814f0386)) (q (w 0x3ac08382cf0072 0x211c095802f0212 0x108c03a81230006 0xe842b08520805f) (w 0x404093802e8073 0x2a2c283803906be 0x2024091857d14d6 0x94c384816300ea))) (q (q (w 0xc002868d0ce2 0x34c06088470042 0x13bc51440218846 0xe61fd86c4805f) (w 0x1412083c1d50b15 0x18641ab43098996 0xbcc19443278b32 0xd5e179832a868b)) (q (w 0x52010c0210e45 0x14f603a807100e6 0x97c111822b04e1 0x1b8c0cf857d935e) (w 0x34c05f80c10226 0x28822ccc53d0042 0x295a338c8cb005a 0x9f432c468d8676)))) (q (q (q (w 0x296439d87330e6a 0x2a1426486c30e56 0xb4c0d0858b09d2 0x3740a6822f0456) (w 0x48c07b80e901f6 0x8429e84230b32 0x1ccc34687348993 0x68427486c30e56)) (q (w 0x60c0be89af03be 0x37406984c904be 0x166409180e901f6 0x1326010853d0846) (w 0x1e6434781e90bb9 0x1b3c346879a901b 0x4ac0f485dd0f12 0x78427484ed101a))) (q (q (w 0x88c13789af03b2 0x21bc4238163048e 0x3dc07d80e90992 0x14f42cc812301ba) (w 0x1326010842301a6 0x83c12381d104f1 0x28605083a08b33 0xbcc21389950941)) (q (w 0x166433f468d87f6 0x3cc05c812300e2 0x132601084230992 0x2fc2ccc0750245) (w 0x21ba406c4230d9f 0x21bc504483f8182 0x91a45ac0f30846 0x34c09548b982c6))))) (q (q (q (q (w 0x290245ec4c900f2 0x2e437149078862 0x41c21187f10246 0x108c45e80e9101a) (w 0x203a083c021033e 0x13b4505480f80ea 0x1cc3f8857c917b 0x97a2bec42301ee)) (q (w 0x41c40789af05a6 0x4aa4a0c0d30042 0x304437880d01d2 0x132403c84231282) (w 0x34c01081070afa 0x18421186428afb 0x8407981230992 0x13262be80b90846))) (q (q (w 0x1324321c09304f1 0x84083857d01e6 0x1c4417f8922820f 0xb41a383a50752) (w 0x3ec079886f1196 0x9e413980dd01ee 0x3040108423046e 0x4aa264c1070e0e)) (q (w 0x34c12b865f050e 0xbfc219457d8e0e 0x1c84388871d0776 0x34c124871f0d3e) (w 0x34c095828b04f6 0x21bc03482ff8afa 0xdb41bb83a5004e 0x48c111897911da)))) (q (q (q (w 0x108c123802104d6 0x10ce08387070182 0x108c034806d10dd 0x293c28a457d8182) (w 0x14b419e842b1283 0x1c7c33e87210e3a 0x21bc01383a50752 0xfbc32f804f04ae)) (q (w 0x4ac08682870516 0x80447683470866 0x9ac091857d0446 0x3044bc8423048e) (w 0x41c383802101a6 0x13c2f682fe8867 0x10cc1d3802710de 0x108c13581230afa))) (q (q (w 0x88c010897911da 0x41c38380c1048e 0x1694033832c85ff 0xbd41a5856f066e) (w 0x181c428881507b6 0x27b41fd8355084e 0x1b74388871d0d82 0xea416187130e16)) (q (w 0xcde00b83a1074e 0x1c6438d84e50971 0x145c21484310676 0x17f440a82650c0e) (w 0x1c7436083fb07b2 0x25a40d787170e22 0xafc15d83771242 0xcdc1a3836d056e)))))) (q (q (q (q (q (w 0x3a4437812b00f2 0x1fc406e80f701f6 0x844bc88ed0846 0x34c26482470402) (w 0xcde08387070182 0x3dc02181110255 0xde41d2802710de 0x304211837706fa)) (q (w 0x21ba021c36d0afa 0x10c1d3802714b6 0x25e417f833709a2 0x34c01084c911da) (w 0x41c38380c10846 0x134013886e8087 0x21bc4658246866f 0xcdc3f880f704de))) (q (q (w 0xd2e21180c1074e 0x28409181270649 0x2c079820f12f2 0x304211834b000a) (w 0x2a24446865e8143 0x25e40be8707041e 0x10c05080c101e6 0x34c01081070e0e)) (q (w 0x6f42058110864b 0x197c09583c1029e 0x11ba0dec0d304ce 0x14b44a0434b89d6) (w 0x1c74390871f084e 0x17c08883f30822 0x4ac1d483d3056a 0x2740de814704ae)))) (q (q (q (w 0xbfc1b682010446 0x941bb88ed048e 0x15f419b886f074a 0x108c4238123009a) (w 0x10c05083470182 0x34c01081070e0e 0x12b42c5405f864a 0x53411781ab0a46)) (q (w 0x174204ec0d304ce 0x94c1ae865f0336 0xe941bb836d013a 0x91c0b4817d005a) (w 0x3dc07d826f10de 0x10c050832500be 0x108c06987070182 0xcba010c1070042))) (q (q (w 0x101c3ca40438ba6 0x1a4a02fc4fb0d9a 0x174204ec6970a5a 0x1602050c4e509ce) (w 0xb2448d41078a76 0xbfe2f8838e837b 0xb4a192c4310e61 0xc842404337839a)) (q (w 0xf06164888e86ab 0x18ca1edc1a11179 0x68425c440b89da 0x132629586628867) (w 0x174e15c84490bf1 0x160a2f6c1a114f1 0x77a1aac58106aa 0x27ca2f8ca4502ce))))) (q (q (q (q (w 0x1bc0ec463382b6 0x77a037c1ed02b6 0x1062331c0230052 0xe14427831d1052) (w 0x248627689fa917b 0x15942b382e91219 0xe0415b8932921b 0x112499c90d084a)) (q (w 0x1340d64045856e 0x51c53c894183be 0x13e24b4c18302fa 0x209419444f988ea) (w 0x22f42c24995871a 0x139c28248bd8b02 0x3c41f649eb8906 0x229c00282d6949f))) (q (q (w 0xb743e648a786da 0x122423447cd85d2 0x16362e0858c94af 0x27122e0c3f30b09) (w 0xed43514a59869e 0xed42e34a5f8ea2 0x13a42c54a618d3a 0x29d609b8a4c94db)) (q (w 0x1ae251dc3af1475 0x1aa253bc3af0762 0x24c10d4a7b8776 0x29fe164845494fb) (w 0x10c41a7867b02e9 0x29dc53d87828cf7 0x29ee114824094ef 0x2192542c86f1015)))) (q (q (q (w 0xec4359486589de 0x1cc049886e8d67 0x1fc440683a10486 0x2962406c0c10846) (w 0x1340ed4a898592 0x2a4e03081d8951f 0x77a54ac2d70749 0x26ec28b4a8f951e)) (q (w 0x77a54bc34f071e 0x2a1254cc1850302 0x3043f880f701e6 0x2a7605b887a9537) (w 0x9d243ac07310e9 0x144a54fc0f30416 0x72413b4aa181ee 0xe4416488669547))) (q (q (w 0xea42b58a7690cf 0x5742e9863a954b 0x17440ae863a8ba7 0x8140a94aa7888e) (w 0x4c37181590486 0xb2417989069553 0x1ccc483c7290e6e 0x774398818f0342)) (q (w 0x82c4f4817b02ba 0x108c2c481550fde 0x2aae210872b026e 0x159c303882b084d) (w 0xd9c1eb8377102a 0x8c42918095068e 0x142c39a40958466 0xd1c4e683310676))))))) (q (q (q (q (q (q (w 0x60439889070a52 0xbcc04a89e90ba6 0x16240aa847f0e52 0x9d4210872b0846) (w 0x68439981c9031e 0x247204aca9d04f2 0xa0c292805f068e 0x10ec55382850466)) (q (w 0x7243998095085e 0x9d413c818f0342 0x4dc54e872b1556 0x45c53884211552) (w 0x217c22b40958b12 0x1e64164898d0862 0x84425987970a9a 0x112c3c48a3b02ca))) (q (q (w 0x177437789e9088e 0x21d413c822502f6 0x3c005819f1542 0x108c08b8a71012a) (w 0x2560aa85890842 0xbcc21887e107b9 0x8c41ed87668463 0x1dbc2d8834f0592)) (q (w 0xa9c504890302ca 0x22d409b813d1016 0x3ec07b884101e6 0x158a2e9c15501ba) (w 0x113415f8449079a 0x72431d87998572 0x22344f48267151a 0x25453880d302fa)))) (q (q (q (w 0x174c09185890846 0x9dc0cf8a22812b 0xaec1e647e184ea 0xaa421d48b5856a) (w 0x141e15485068877 0x19721a6c2a70699 0xe144c04395872a 0x212627688488cbb)) (q (w 0x29220b5c4e702d5 0x108c3f849078182 0x235615388d48fe3 0x291a2eec0110bb9) (w 0x13bc50849818842 0x28660a78a189423 0x2482407c80f0e0d 0x13941844921832e))) (q (q (w 0x22e606188b88613 0xba46bc2b911ad 0x2074485402f8b12 0x16de43985b6903b) (w 0x254a485c2bf1341 0x108c1df4953800a 0x4c60988190877f 0x243206cc2bf01b1)) (q (w 0x110c261419190f2 0xdc628383708887 0x12c425980550609 0x17760a985dc8987) (w 0x2a6a486c00b1459 0x13ac25549a18846 0xdc600483708957 0x1cc2240c1bf0901))))) (q (q (q (q (w 0x29524a1c4ef1286 0x118c2914a2d8e8e 0x8c3ed44638c3e 0x20260b188088fb7) (w 0x227a51dc34f13d9 0x13bc3f9489f80c2 0x29265368734948f 0x1a5a52ac813084d)) (q (w 0xcf433b4a8d867a 0x2a9e05b89049537 0x2942554c3170609 0x84c2944a5187f2) (w 0x2ab608d858a9557 0x2abe15e844b0985 0x24c5144ab1888e 0x2ace010824310de))) (q (q (w 0x230a55ac0230489 0x64255bc609105e 0x181c3f54ab982ca 0x2dc10982469577) (w 0xd1c2178526957b 0x2b0619e8690957f 0x1bd2561c42b0bd6 0x244c24b46f580a2)) (q (w 0x2dc09c4ac588d2 0xf061e08694958f 0xe42564c0750b69 0x222e16484751116) (w 0x42565c33b0379 0x11d43df4aa7954e 0xcec5604acd8f5a 0x2ace2118ab29583)))) (q (q (q (w 0x69a567c52d13b5 0x69e25984b100aa 0x1c42230c4610a45 0x120c2b24ad18616) (w 0x29340b1813695a7 0x26261fd898895ab 0x2b5e05b80bd1461 0x2b662b282290485)) (q (w 0x2b6e3d484750f75 0x8fa56ec0111461 0x11c211fc163017a 0x108c4234a7394e6) (w 0x2b7e004880b120e 0xb0c1c888231575 0x1e0429687849577 0x2b8e19e81bc95c3))) (q (q (w 0x149a572c0210485 0xbac01b4ae78a56 0x125618b8494806f 0x29462d98a510e09) (w 0x90a574c08904e9 0x12a42824aeb816a 0x298e1088a6295db 0x2672577c34f0a21)) (q (w 0x90a578c4d9087a 0x5ec4a54af38d0a 0x4409e4af592aa 0x2bde2238007001a) (w 0x4da57cc2050bb9 0xdec2124afb8022 0x2bfe19f869295fb 0x2c063dc852d0f69)))))) (q (q (q (w 0x2c0e39b852d0e71 0x2972582c3b51115 0x2512583c1a109da 0x251615482a50562) (w 0x2572584c35f0a41 0x2adc4944b0b86be 0x230c44b8382956f 0x2c3627489f4912f)) (q (w 0x9e413b828715f1 0xa0c1028270961f 0x12d44ba84b69623 0x2c4e13f842692eb) (w 0x90a58ac21104e5 0x2c5e108894b0052 0xa40af8af90485 0x10f621e85809633))) (q (w 0xe9c42382dd1199 0x26fc1cb48cd8742 0x2ad24dfc355087a 0x8142124ab5804a) (w 0x4258422 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1094503916161794222),(16,1761465),(23,8818512056613516525702),(27,1049431082355728518),(28,102265051127899),(33,3394610782213591580686),(34,14295900304),(47,138553096110173),(55,788223404620783751),(74,6899870505321450553478),(78,9298248963432396005392),(80,16175194339),(98,963870386017198219),(105,1515673),(106,6715263420006664986638),(107,64986662719836433367130265),(108,9335052420825128337562),(131,1139547611231781052),(135,121508719665298),(150,80273610948643),(152,2435168399753973153798),(153,168228769128466),(154,194621209395299),(155,873790146729820294),(156,873792345753075846),(157,873796743799586950),(158,124804368777350),(159,14499591230488700059682),(160,873791246241448070),(161,4827693862928448474993343451209862),(162,873797843311214726),(169,107214464712872),(171,161630893957126),(181,1121528814205984976),(182,1035923583082487942),(183,55012618834602977764950150),(185,7302553858654636807934968194465862),(186,12322906983029065572432),(200,9187577558973266985127),(206,183631797157902),(211,71939794188743396533059756),(212,1053944579064430763),(213,1053937981860438154),(214,1053944578930204810),(215,16242229475),(218,116560246309013),(219,14429831319),(222,463919145969909782),(253,131953275027600),(254,833265998635532440),(257,465561775529085388878530137027915274534946),(267,9335174031210683580598),(268,1089971177462849682),(269,1089973376486105234),(275,133056142303399),(278,1094495120404332698),(280,284758551601751306392154980378),(287,828762948696924295),(295,297135834677144667480610062360),(304,74962256289185971425116216),(305,136351858475160),(306,3449203),(319,480499473734255572127530993747382554083357),(320,117659421843481),(342,14794739153262386675778),(358,1504258905759424519),(360,114857251112369696667303996),(361,102816753819818),(362,117661167575174),(363,126457260597382),(367,1049460773398061206),(369,76473450479740094625972418),(370,1085498367919333552),(376,2941263),(380,12175328519691929477130),(381,71032730830600308289519770),(383,4243165518152600313878),(385,128657491853515),(386,119860459298954),(387,128656552321162),(388,1139543212648366256),(389,1949915),(391,183624683593798),(392,120960977551514),(394,126941195970631135958482956),(397,1071985919098724522),(402,1035927977571737699),(403,282281160255261575416230772770),(411,8818385942080457679023),(418,1504261105521393734),(421,1058473471284658342),(422,116009685147786),(426,9335151511563211866284),(427,1504261105521393678),(430,75264598406563314047271062),(435,1089990970954121427),(436,981902380739747986),(437,1089988771796639890),(438,1089990970819895442),(439,1089990970954113170),(440,68613440138143526198296711),(449,13577366650333239574576),(455,12618090910408166268950),(458,119861331779735),(459,1117027414004367540),(461,1103484725191131290),(465,15772401839),(475,544999333566283856),(476,481935743770566670),(479,8412683683694915371161),(480,74958714018888823222231054),(483,9187505488733100589209),(487,136354006220952),(488,9003105614084372316335),(493,8670987648018593210506),(495,1504258906229702670),(497,62129655578712),(498,15772401846),(499,1121530463204548777),(514,544997684567400536),(516,14020088509751939129404),(517,1058448728514674830),(519,563009332955283485),(525,138553297944732),(526,3023201),(530,9298262511619103187123),(534,36574175471424535953604625),(537,8781708649256550097071),(538,129204361674891),(539,120406859235470),(541,16242262243),(542,9335169527061367193780),(543,1135043461982617785),(545,2535581007851665260734022372622370),(560,9003105614086855344295),(561,9298276039463032750258),(562,1117012564556595289),(573,48383880904718),(574,999917325112164487),(575,851283146124795995),(576,1080994218401956011),(584,74962256302727561331007638),(585,1080992019110232232),(586,41875712501565594266667604022872596680),(587,1117024664621220008),(593,16308920494),(594,1085496717980573866),(595,7932933217693809836183),(597,73450951463264434129682626),(609,8781713157805590659276),(611,1135039063399170237),(612,133602609111123),(616,120409141239978),(622,837771247731761298),(623,1103514963975757970),(624,1035923583082487945),(625,71939720181062681064751242),(635,409871551522119706),(636,13577348635934797389872),(637,138548934844507),(638,614090803521065522759348568112),(643,16040878255),(649,846779546028163211),(663,13872496542212319518776),(666,119311374540934),(668,921139219441970303187357958226),(670,96217066496016),(673,1139544311555596466),(674,136355885326525),(677,247615514018863101733507317766),(678,8929034874177625145458),(679,15089733908562725388294),(680,14499438098204019736582),(682,136351656124441),(683,1053928085114716294),(695,14647012050793696149510),(696,1058448728716075162),(697,85837127803408787347546131),(702,968374534997680271),(707,797233352923119768),(710,11326751249810657181730),(711,14499591248083033849922),(712,3547417),(713,3547421),(714,14942313105852063088706),(715,3350799),(716,999895334879674503),(717,37783396497491139636985912),(718,3481969),(719,3547457),(720,37782916774058281973399612),(723,3350811),(725,80273610948675),(727,80273610948709),(728,1035908187906162790),(729,1089951383434608754),(730,1080944184179867760),(731,9298276039463033012434),(732,702641815480746012),(734,7261357683376656222094747609677830),(735,120409074057386),(736,139104060145757),(737,219905815633938),(738,95667310641286),(739,1116972981198831736),(741,3449209),(742,1053922586415644778),(743,125903880405126),(744,15705358563),(745,6899870505321786163334),(746,9003105606939157643476),(747,824256598411174023),(748,15052993570294320398402),(750,1026919683100868776),(751,3514715),(754,3481935),(755,3514703),(757,23623245912),(758,8781708627814932406441),(760,8781690634856295686279),(762,3514711),(764,71939646596776410226426050),(765,3416411),(768,8892402621749313249456),(770,1053937981860438171),(775,8633918497494601515146),(776,1053958323832209555),(778,34760417753075723381850126),(779,13208413754460270772294),(781,133605831188693),(783,133605831123122),(784,3481959),(787,3383659),(788,3416427),(789,32342381650910976496189482),(792,34760417753075723381850138),(793,8781442908838773792903),(794,16175128798),(795,5132066196407620016681475903127746),(797,71939498793112749145948328),(798,508963938672181296),(799,15503966383),(800,824256049930616982),(801,950362337122140307),(802,1085494518353567920),(803,1860111448459337810),(804,34760417784597621097512998),(805,3383667),(810,103366643826845),(812,37783101309053563839152154),(813,124806851911818),(814,134706416558269),(815,98967724851368),(816,1252084810592174086),(817,1071953480082710663),(819,1657386792527462417),(820,133603012305043),(824,599230082440861446846909923463),(825,8966117537150907105427),(829,35063092001902990348443728),(834,6899906540717149864070),(838,3948044634571011342365),(846,684627416971264024),(857,1053925882802675799),(863,37783101309053563839332412),(871,999917326521548935),(877,58639654561363699512197254),(879,264950604278852041718247383122),(881,100065357152390),(883,102264380407942),(884,238048294404144),(885,100616992120970),(886,9335174031210079281335),(887,963869287847886934),(889,981864992377716826),(890,71938244396500787288752267),(891,37783396492986990253768733),(893,2028466291749552949036331521163270),(894,8191264191519616901149),(895,34760602292582301121052759),(896,999920078253801659),(897,1657393389933256808),(898,1134987379708313724),(942,9335169527061703000269),(943,3039579),(953,35063091961364546388115530),(956,16980418748),(972,136904567341208),(992,95667176218673),(993,183626025746502),(994,1026942225639678146),(995,3383655),(996,1117024659184681049),(997,3088753),(998,1094503917571219657),(999,8781690611216795689130),(1000,8966176068551893532811),(1001,544999332760977464),(1002,4464621029225822355481),(1003,544999332492476472),(1004,184172224643120),(1005,999917328870269063),(1006,36573843430029008950460454),(1007,193522167373904),(1008,58639839069350577686372486),(1009,100617260703894),(1010,1121496923670519958),(1011,3023183),(1012,9335115453625107456091),(1013,193521630511121),(1014,1585386929964130384),(1015,8965991420966902775942),(1016,118209782169742),(1017,1949911),(1018,999917328803635350),(1019,16175161566),(1020,309521583996834513706021339174),(1021,37783396483988588098617369),(1022,8781713157801831948427),(1023,16175128791),(1024,139104596893867),(1025,1139543212648366288),(1026,8781695141208057634991),(1027,1139547611231568050),(1028,73146875099735434166681735),(1029,963850593868234838),(1030,7969961814929763066010),(1031,12215009423),(1032,3121523),(1033,3514721),(1034,3383643),(1035,414381199403401290),(1036,118761685926041),(1037,1540287703315832914),(1038,8634076146574324023500),(1039,16980418780),(1040,3449175),(1041,3383639),(1042,2810191),(1043,1040432131183337622),(1044,9335079443522806939842),(1045,136353804632153),(1046,2892119),(1047,3416445),(1048,1121530462063755417),(1049,950360688727310483),(1050,1139547611231617208),(1051,133606032556210),(1052,16309330098),(1053,842270997189091467),(1054,999919526350078094),(1055,8191322743262038540422),(1056,102814740168794),(1057,999895334879674507),(1058,999901933358727307),(1059,122060220686486),(1060,1062978718233223343),(1061,37783101309053563637825553),(1062,1139547611231699122),(1063,9335079443521531822237),(1064,3383631),(1065,2892111),(1066,1558357077675171922),(1067,2842967),(1068,34760011924706101771681818),(1069,9298280537558256320614),(1070,1139547611231748312),(1071,2941271),(1072,139104060383445),(1073,1044962120432017583),(1074,1040432130981970062),(1075,846824135369770900105581977622),(1076,138550143320125),(1077,130857387450534),(1078,13208413754460270542886),(1079,67103315912804819283296390),(1080,14020088509751939129436),(1081,16309330130),(1082,1071959527463968907),(1083,614091106047893552814687125672),(1084,16711983288),(1085,842274297670189203),(1086,842274297670213779),(1087,1085498366644265136),(1088,136351119515735),(1089,136353804566617),(1090,1071985917487980717),(1091,1085498367650693229),(1092,623994626362167563072124059817),(1093,36574175471422336863240214),(1094,102816753819802),(1095,48383209381902),(1096,3416435),(1097,1670901989993283640),(1098,9187550532427432263849),(1099,37783101309053563100954672),(1100,13651153631026661179442),(1101,1022605575802674494876865486922),(1102,999920078253867195),(1103,122056125636623),(1104,1071985919098314891),(1105,13872496541113814548536),(1106,9335137999664885547178),(1107,4908912643605202259445476209877192),(1108,1657386792259026961),(1109,13577348635934461394961),(1110,139100838338653),(1111,3481963),(1112,1071960626908471438),(1113,1071952929991499918),(1114,119311374590104),(1115,1085498366039531625),(1116,968374537145409671),(1117,122060489121946),(1118,76473265980763713637466300),(1119,986390583378526342),(1120,131953073455153),(1121,14020088508102268911676),(1122,27649605712),(1123,999890936833097863),(1124,3449191),(1125,999917328870465671),(1126,68916963067816319242567830),(1127,999919527894032538),(1128,5030634340744122614717987021234376),(1129,1116994424494465176),(1130,1026942225236975816),(1131,9298280542513911234761),(1132,13872496542762007986201),(1133,75264635363109006095352008),(1134,1121515066820534441),(1135,138550143295549),(1136,1035929630799093894),(1137,69519986937908557633470598),(1138,8486326530506415587462),(1139,12618090910408166268998),(1140,1089975025887764626),(1141,1139544311555875029),(1142,1094477526070509718),(1143,1094477526070542490),(1144,563013731270459452),(1145,1139547611231781084),(1146,1103503417425625244),(1147,1558304301117038618),(1148,8670969634721742938251),(1149,1121530462063894697),(1150,136905573990569),(1151,534854176828931903333271257224),(1152,25569230936),(1153,1094498968359362743),(1154,828762948898046099),(1155,100615448510550),(1156,1071983718934585510),(1157,9335174029561080512725),(1158,8929066404873044705419),(1159,120409141239986),(1160,122607761252435),(1161,1071983720075436198),(1162,13356005721448725102666),(1163,9187564047074940551344),(1164,414379550068850710),(1165,396364601333694486),(1166,3948044635120968810538),(1167,134702725243050),(1168,1085496714558021774),(1169,414381199403401242),(1170,76473192009122789901680778),(1171,1099011914909311159),(1172,23623245916),(1173,623996742240588306150480822446),(1174,48383880937542),(1175,8929066404872709161106),(1176,102815746965565),(1177,5111783787408652626005323712725159),(1178,4612194984016132931672),(1179,846779545692643467),(1180,8892402627248079167657),(1181,1058449279075721355),(1182,11678122065),(1183,614085362801592058547415859383),(1184,589330187723269991831885406374),(1185,103371975940469372958203926),(1186,9298240007917838819515),(1187,1058449279075852442),(1188,70730351792736861997449354),(1189,1094477526137757862),(1190,69521425955105635693035714),(1191,25569402972),(1192,9334903784443359903912),(1193,1089998115900416135),(1194,73450729886136926427529384),(1195,73450914385104509913620614),(1196,3394597274163891191830),(1197,75264524651118265860980930),(1198,999917878962176135),(1199,109413756493959),(1200,1121523865061089449),(1201,8781695141208057634985),(1202,9187505488733838868674),(1203,15772475614),(1204,8781704123665549222057),(1205,71939646596776410427867330),(1206,1139547610493149365),(1207,1139539913106481325),(1208,1139547609687875765),(1209,8929070911221921120426),(1210,1090000867967975594),(1211,1071983718195601507),(1212,842273746773524627),(1213,1121529912375042229),(1214,846779546565255322),(1215,842273747780214938),(1216,120410684416142),(1217,1121523315305275561),(1218,9335174030111171870889),(1219,109407313199178),(1220,409875949568630810),(1221,119311374540951),(1222,12618090917005437370455),(1223,8966176069101918019757),(1224,626472924476817990714052501698),(1225,626472924476854018960980017339),(1226,3247018815225808371782),(1227,1094478076094898330),(1228,1121529911972421813),(1229,1914087023150121030),(1230,1139544862318100653),(1231,1080992019110232241),(1232,7932942225440269975638),(1233,193521630543889),(1234,460566591502090734002978799754),(1235,14020088512500852293692),(1236,999917328065019987),(1237,995415378108162204),(1238,8966117537701804040339),(1239,833262149740863630),(1240,8966117537701803770003),(1241,101167352135833),(1242,1094477525197996179),(1243,1630397080533745738),(1244,1089990971155439762),(1245,3039575),(1246,1121523315305160857),(1247,626472622208523650349258932396),(1248,508963938403483665),(1249,73449401725068866288173190),(1250,27808651550416138681237526),(1251,1116988371072901145),(1252,1139547609419415733),(1253,1139547609687883957),(1254,32342566118351713927315536),(1255,2974031),(1256,1089988771796639923),(1257,1139544858761240749),(1258,1135041812513890484),(1259,1121523863249158325),(1260,8929061902373466046630),(1261,563013731001794589),(1262,23623073809),(1263,128655075008587),(1264,1058448728715903115),(1265,999919527894007995),(1266,851283146058317978),(1267,102816485294234),(1268,100067639132328),(1269,1121528814205984944),(1270,409875950105501722),(1271,133605831155925),(1272,1139513521471725722),(1273,8781442908838572466311),(1274,8892402596457995182222),(1275,1058449279075868826),(1276,1094503917571219669),(1277,8892402596458196713614),(1278,981904030141407378),(1279,1139544860908757171),(1280,8892402596457726746766),(1281,1630361895557619754),(1282,1914088672081961002),(1283,48383478251537),(1284,102816552280198),(1285,8781708649257623699594),(1286,36574175471422335722242073),(1287,1121529913046163637),(1288,1040428282691272873),(1289,103366643761299),(1290,1103514961828012178),(1291,67103352950434546278785162),(1292,9335169526511208620205),(1293,1135011021960085660),(1294,1135011021960126620),(1295,6899906535768877908119),(1296,599230082440861471039386992786),(1297,873796744135131270),(1298,1121498024323022992),(1299,8486502191235264069775),(1300,8486502191235264069766),(1301,1117012018828214457),(1302,102266662387880),(1303,1040432681274695830),(1304,71938244391981243870298246),(1305,8781690629910171271334),(1306,73148203422956721666179218),(1307,9335151499467107565724),(1308,5132053817913626334644123978662043),(1309,4243161012903637917722),(1310,136905574121561),(1311,1139540460714762419),(1312,32342566145363964701524006),(1313,9187577545776375971992),(1314,1071983720074961031),(1315,15503909039),(1316,122058005930096),(1317,4908892835657731691631724427624587),(1318,873799495061913738),(1319,8191345281055680061597),(1320,5111766427230119391734943841968154),(1321,4243165518152600313882),(1322,28790456408),(1323,9187550532427431878822),(1324,34760011924705551143452694),(1325,103366643761291),(1326,71938244450550581296488618),(1327,1116994972370542679),(1328,74959009283906837427200087),(1329,76171477315281164759933111),(1330,1085464278964977830),(1331,999901931882307726),(1332,481935189854076945),(1333,8892204438074592379026),(1334,16175055023),(1335,50582501072910),(1336,8781492448434943377550),(1337,8781690634858845749382),(1338,7158165463545855164550),(1339,136353804386393),(1340,1071958427885191337),(1341,1103483076057931942),(1342,1089987120784113843),(1343,1612345848116207654),(1344,76473487157030168680571050),(1345,8634076146023963771018),(1346,67102135172563114608607318),(1347,76473376688251951876759690),(1348,34760417757580972276662294),(1349,71937949244090909535092874),(1350,138548129792081),(1351,1071953480082833547),(1352,481935189854003214),(1353,792729753094504463),(1354,69521425955105635021537414),(1355,34760233285634986286137366),(1356,1071984816164249742),(1357,85771571306524),(1358,102816686727315),(1359,103366643851411),(1360,103366643802251),(1361,6936818042163634167962),(1362,1044952773643403353),(1363,8412544060559849750675),(1364,119860794843274),(1365,1094498968359329939),(1366,1949847),(1367,1071985919300223194),(1368,130857656164570),(1369,8486470648441659801734),(1370,101167351849095),(1371,563012083009683516),(1372,75264635363083714307678375),(1373,7342313096478644682769),(1374,133602945056915),(1375,1099011911687364691),(1376,16107307089),(1377,193530153795672),(1378,74962256325246109491724454),(1379,7158160953349493571718),(1380,8855225365589321138288),(1381,508963388647989270),(1382,9298276032309361516649),(1383,4612231017210124402717),(1384,15973335130),(1385,1121530463808970936),(1386,7158165463547801387146),(1387,71938244428025984411877514),(1388,9187523484988258820246),(1389,9150675058121249792105),(1390,39549157744366023161490262293113553030),(1391,878302542450212950),(1392,9298249001915302977622),(1393,463919145969434641),(1394,118209782366358),(1395,1094498968359288949),(1396,846779546229465235),(1397,968375087236792473),(1398,72846562340433964538658987),(1399,13651113095330339184727),(1400,76473708765689468830515373),(1401,56524071293057438420385926),(1402,73450729886136926427553966),(1403,124806650757288),(1404,8412557571359201657000),(1405,564559297457987292910505246854),(1406,1135041812513841332),(1407,1089950282312196177),(1408,9298249016208954138736),(1409,1117025760709681269),(1410,36574175471421785026797590),(1411,8670843516337842946223),(1412,1099011914909573335),(1413,8966117539351138852999),(1414,1085463728873414798),(1415,68915671624569631903293594),(1416,6899906541816393212058),(1417,20771641890461717246048053725839507485),(1418,1094478076094898346),(1419,1094477526137757831),(1420,68915671629080378624761991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872408,get4 s1872408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e2077c0ef1621 0x20bc4d34b1189da 0x26fc0e1843c9637 0x1b7e1a786de963b) (w 0x90258fc0bb0485 0x58457c4b2182ca 0x269a591c243048a 0x13242ba48119022)) (q (w 0xb2422b44c987b2 0x80e1648202964b 0x1594593c9d50ad5 0x2cae0608a2e9653) (w 0x2cb61698a7915ed 0x2cbe129825715ed 0x249a598c28504e9 0x154116439b8736))) (q (q (w 0x97c2b3422d80a2 0x2dc05e869c9667 0x34008869c966b 0x2cde35780070d5e) (w 0x17c259cc6110a49 0x56412245f18b12 0x64c5094b3b84aa 0x440038138967b)) (q (w 0x8ac0be8153167f 0xd0a5a0c2470486 0x1416282850b09ae 0x159236fc4310dbd) (w 0x13944524b438a76 0x16e41fd86f2914b 0x4400385b0968b 0x15323cbc797001a)))) (q (q (q (w 0x139c234454d8022 0x233c46683ec968f 0x782466c41f06be 0x8342a148cf80ea) (w 0x2d2e58c82449693 0x158a5a6c0b715a9 0x1e925a7c44d0892 0xcb419582c905e6)) (q (w 0x7e60c181f896a3 0xaa415382b30b6d 0x2d56108852496a7 0x2d5e43a8a9d15a9) (w 0x234a4fac07113e9 0x56c0ef48d3829a 0x7a40f686ee96b3 0x14b429b83268ddf))) (q (q (w 0x119c16d85f8864f 0x11a454c8ac48a6f 0x2d7619c82ac96b7 0x2cba099c58d0265) (w 0x68c0ee458d832e 0x11c452282d496bf 0x34c4d949139226 0x2d860e880949367)) (q (w 0x295a5b1c0d311a5 0x3740914a5782ba 0x2d9e0f388a896cb 0x2da6294861f06d1) (w 0x132641785fb0991 0x1dfa455c8ab0d0d 0xb9c2854b6b94da 0x14ec2c142e785d6))))) (q (q (q (q (w 0x13a4184896896db 0xcec3ea4b6f8312 0x2dce1fc857496e3 0x11b209ac13508ad) (w 0x28f25bac34b0876 0x70c25a4a3d88e6 0x136c4ad4b778372 0x288a26dc5090a16)) (q (w 0x28bc1208a8f0cc6 0x8ac2c0466382ca 0x2dbe0f78b6e92b7 0x145a4adc22f12b5) (w 0xb9445e4b798862 0x22f6056880a85cb 0x20d45a182e9133d 0x2db4174884e933f))) (q (q (w 0x159a5bdc8351686 0x25b42a4849305d2 0x258e0c4896296fb 0x9022a1c2090a85) (w 0x27625bfc2250456 0x244428a4b8182b2 0x1cdc303864b0a5a 0x29c44f4820d0e76)) (q (w 0x25228ac2750402 0x77c39c851516b2 0x2c0228ac4270e0e 0xdc442588770a46) (w 0x12ec04a873302ce 0x182441785770aea 0x68439c873b03be 0x544119842703ba)))) (q (q (q (w 0x29c413482930292 0x1454383827b03ba 0x148c217868c86e3 0x1cac39989db1606) (w 0x63c0d0873b0d86 0xa4c119822504f2 0x5d4193451584f6 0xcf434684bf0496)) (q (w 0x1b8420789db052e 0x1cac399827d0e5a 0x2144309859f0d86 0x1ce439d84270c0e) (w 0x145413b818f0342 0x287413b424b94e2 0x78c1258706864f 0xe2c415842106e2))) (q (q (w 0x2d5a125c42100be 0x81459d8a7102a6 0x237c16843718486 0x1c7c2138609105e) (w 0xb4602f838b1106 0x29c41b882931545 0x914108820505a2 0x45c08d824b0486)) (q (w 0x27a2125c11d0842 0x24da168c283050e 0x4941254371833e 0x182458d86928497) (w 0x90c13e84270422 0x108408d867700be 0x1a541d7867f024a 0x1b6a125c24b0d2e)))))) (q (q (q (q (q (w 0x54c0088007001a 0x34c12544bf95f2 0x9e40dd82928497 0xd1c5aa451584ea) (w 0x1b6e0df82768cef 0x4a4125484b838e 0x135626a84b48497 0x68413b8a1b04f1)) (q (w 0x14ac1d489da90ef 0x1b3246fc5650ad6 0x13ee27d84070842 0x1c1c39981550815) (w 0x1cc40ba82c908aa 0x11cc5b387350906 0x19fc19e827d11be 0x21443e3859d01a6))) (q (q (w 0xcf421486070c1a 0x1084094872b0cfe 0x92c27d86c3023a 0x7044f548df824a) (w 0x237c39d4937838e 0x90c068897a91bf 0x2a8e12c82110a2a 0x90c11980d10acd)) (q (w 0x34612c851504ea 0x2c6e5388b3b15f1 0x10bc25d84b10e31 0x145c2bb82ef05e6) (w 0x2054325882f07ae 0xcf421486070c12 0x1c74388867d069e 0x4a427d8b1b10d2)))) (q (q (q (w 0x80408e84210236 0x21e408b8aa301a2 0x2c6c39044fb84b2 0x96443c811d0236) (w 0x237c27d811701a2 0x1352068c24b024a 0xebc34a424b8336 0x1f7a26ac9dd084e)) (q (w 0x1f7a27dc6d91536 0x13ec20387bf151a 0x120c39a44d589aa 0x11cc53f44fb8e62) (w 0x101c13f89a28d2b 0x1f7e244846e8db3 0xf3246fc3850849 0x159c2b2837f05d2))) (q (q (w 0x29fe1fc82fe9347 0x1a8254dc1e903b9 0x5640ef45558aaa 0x19040ef4aa383da) (w 0x3459f4b1b82b2 0x96c2b34b3b82a6 0x14ec2ea4b3f8a92 0x2e0e04f80da8bab)) (q (w 0x7ce0f981f50bb9 0x15325c2c8730f3d 0xa244a3454d8f3e 0x1b6e14486da928f) (w 0x6e42a382e509b5 0xa2436d8277133a 0x2cc5a542e58b12 0x2e0a26dc25910f2))))) (q (q (q (q (w 0x21fe28282b710fe 0x177410886db0879 0x207a4cec77904ea 0x207e15e82bf0832) (w 0x1c5a4cec2891339 0x2144388871902ea 0x2d2e5608ac30c0e 0x7c0b480db0752)) (q (w 0x27c15882e50276 0x16040cc83850832 0x1b6c4a382770b0a 0x108440f887d0512) (w 0x34c1218205048a 0xc6c1e3401f8e0e 0x2d2c2e2800f034a 0x15ac1d483c90a0a))) (q (q (w 0x2c8c0bd8181035e 0x162400f865f09b6 0x914210881f10fa 0x34c12182050422) (w 0x51c4ce401f8e0e 0xb962c4887e8563 0x1c4438e898d0e2d 0x1416303882309b7)) (q (w 0x60417288811586 0x197c591817f02f6 0x844102801f0562 0x4a440f8243048a) (w 0x49421081170236 0x344069870710fa 0xcec31e401f8b12 0x1ee41fc878e81a3)))) (q (q (q (w 0x1a5c1fc868885cb 0x177459d82788c7b 0x21fe211870e8db7 0x276200fc709003e) (w 0x120c2b5488182c2 0xaa41518466933b 0x2c5c09e8b689587 0x66c2594b4b8422)) (q (w 0x2cc25c1c5891096 0x1b6a5c3c00d15f2 0x177236dc2850512 0xc16b4b898452) (w 0x263e144898e9717 0x2e36269828f020d 0x16240c4817d08d1 0x168e2a885a2971f))) (q (q (w 0x16b62b785ad01c5 0x16244894085810a 0x2e462c48a0a9227 0x185a51fca3f0879) (w 0x10bc22b46178592 0x214441182029727 0x3457b8b908407 0x28b25c8c4211676)) (q (w 0x2dda146c28f051a 0x442da428f85de 0x13825cac00d000e 0xfe43c644e182fe) (w 0x14fc5694b978f66 0x2e6e18c85849733 0x192616484310c91 0x12ca5c9c1551725))))))) (q (q (q (q (q (q (w 0xa242ee4b9d838e 0xf861f08584973f 0x2cea26bc4d702d5 0x2e860c281b98372) (w 0x2e8e2ee801116d1 0x2e8a5d2c5dd16d1 0x148a5d1c4210846 0x2e8a5d3c2250466)) (q (w 0x2bc1224ba395ee 0x2d447f8aea9753 0x2e4457b8aae91ff 0x2bae4d18582955f) (w 0x2e460088af71749 0x4400680070de5 0x2e563cd8b94974b 0x1d425d2c7891749))) (q (q (w 0x94c4e44bab8776 0x1aec1dd87be975b 0x2eae5d586a28f7f 0x109c214833b0f91) (w 0x2ebe1d886b08f93 0x1e425d8c0e904ed 0x1e54378878f04fe 0x9fe3ac87930d9a)) (q (w 0x1e143c18ae10ae9 0x2ece2ee884c8eb3 0x20d44f7848f0799 0x132c0d3448f9686) (w 0x29fc3da41a789ca 0x274253fc7b90f1e 0x1044527827501b2 0xb451440d981e2)))) (q (q (q (w 0x4f2208c245074e 0x22024e8c0bb0186 0xb0c4d448818292 0x54c0038afa9353) (w 0x274c1aa4afb801a 0x20d41ca852093a7 0xb741e94bb58a76 0x6425dbc3a1074e)) (q (w 0xe43a141918a76 0xac1cc85348073 0x241605689048733 0x276643c893313b1) (w 0x1a3c34884bd09f1 0x14b420444f98d2e 0x1e9c3d687a90f4a 0x5840c284688813))) (q (q (w 0x2ee60d28a748d1f 0x1df25ddc8c30f1d 0xec43a046b38d66 0xec43654bbd8d46) (w 0xec43554bbf8d32 0xc2e230830a9783 0x118653a81691499 0xd7c07c88731199)) (q (w 0x219e433891890e7 0x2c2a01bc18b006d 0x304572418b883e 0x2b960578b34919b) (w 0xa3249cc4e71271 0x3c56f428d8516 0x26861c589a095bf 0x27d2402c4ef1009))))) (q (q (q (q (w 0x162458d49f589d2 0x2b661298ad89617 0xe6a574c08b15d1 0x141c596439b840a) (w 0x198e27786629637 0x2aca158c14d0561 0x5345784ab38182 0x2cb60dd8b4095e3)) (q (w 0x36259ac2151671 0x21e449940d98516 0x9fe3c3827e9267 0x1c1256fc01315bd) (w 0x16cc2dc85c7159e 0x2d060278a4a9673 0x2ee253fca7f0efd 0x2f45634945928a))) (q (q (w 0xde415d8948958f 0x2d044a4ca8306d6 0x1db447387549773 0x19c44d0476d8536) (w 0x456060811501f6 0x19c63ed80271441 0x16ca0dfc1bf1675 0x21045a2880b14a6)) (q (w 0x27023edc0f701ba 0x10c42d84a2188ea 0x90c53e841094a7 0x2d160058b4094fb) (w 0x2a5a5e1c2a70a41 0xc144ba4bc58862 0x297e52f8740978f 0x2f263a184010d89)))) (q (q (q (w 0xe441c782c90f15 0x4409b8a729797 0x2f360a98007001a 0x208c41788670eb1) (w 0x1d663e486070c12 0x1ea23e4c20f0275 0x2c0421687ad0a5a 0x2b6a216c7d3013a)) (q (w 0x172c2ad8acd0a5a 0x1fac1a0860b0fae 0x10b431e82e50f5b 0x5942778ac485cb) (w 0x1d245108680885b 0xebc3a0463d8e9a 0x170e00085c28fd7 0x594277886b0cc5))) (q (q (w 0x1c8456786c08cc7 0xb9c01a48678e3a 0x12ce27684b285cf 0x2682510ca6d0e11) (w 0x91456a816300e6 0x3044668021041e 0x24fa567c38b15be 0xeda5e7c2a30566)) (q (w 0x14b423a83bb0682 0x1d3c3a486a30d02 0xede0a48b808683 0x171a5c0c5df11ed) (w 0x10162da85b1080a 0x76a30bc4310c2d 0x22ac3bd49419282 0x1fac3a848ab875e)))))) (q (q (q (q (q (w 0x2f461078b1e8fd7 0x1012589c4071625 0x64c59d4405897a 0x2a3c0ed85cf17a7) (w 0x2f3a5eac20f046e 0x13e25e7c2af054e 0x270227cc4751152 0x1ee434b87bf159a)) (q (w 0x1d4c1a0874c8d2f 0x56454743418ea2 0x2b361098b1e8f7f 0x2eda58fc06b16bd) (w 0x84c05d85250702 0xc9a1c0c363135a 0x1a72193c0f7024e 0x9341304b5f849a))) (q (q (w 0x21a443342618d3e 0x5b2433c261024e 0x29dc4334bd782fe 0x2f6e05b897897b3) (w 0x2e5c3c587fb0d55 0x78c3ac869707f2 0x8f413d83a303b2 0x28c53b827904ee)) (q (w 0x3dc09180a314fe 0xb945af819f00e6 0x1022172cbd914ee 0x78c2ce882f09f2) (w 0x17ac0ec860d0c12 0x48c180827b047a 0x1cc52584d104f2 0x52204c0fb033e)))) (q (q (q (w 0x29dc2048b5f0f5a 0x1f5a172c2e517b2 0x2c0435a824d1582 0x1ada172ca7705ca) (w 0x93414a86bb134e 0x2b841c78ada8813 0x172c20485590ab6 0x182c13f8823105e)) (q (w 0x17c21386070c12 0x29dc09180a3024e 0x102607487da84ff 0x48c13f80a314fd) (w 0x76213fca770812 0x67c13c823d064e 0x2b54193c0710246 0x1c413f80fb1176))) (q (q (w 0x99a27ccbd905ca 0x223419388bb0282 0xb94038827f01f6 0x2c0213fcbd909f2) (w 0x2b043eb809d0f5a 0x3cc124812300e2 0x29dc13f8a9d016e 0x49c362409d97b2)) (q (w 0x1b943a783411626 0x1d4c3a687450e7a 0xa4a04ec09d14ee 0x9d40cc85d10736) (w 0x3dc09388ef0fa2 0x2384476427f8422 0x9fc2e28669016e 0x247a130c09d04c2))))) (q (q (q (q (w 0x298c231894b03a6 0x2d4c108850707a2 0x17441cd846284ff 0x23b2172c2110fa2) (w 0x982193c21111c6 0x27604e858b04fe 0x1a8c130c24d16e1 0xe6e3a683418e92)) (q (w 0xe6a27cc30109e1 0xeec433409d813a 0x156604e8acf0d3e 0x2ee10780bb11c9) (w 0x84413f80c111c9 0xe6c04e85590b16 0x1c6c36c871c813b 0x1c8438986dd0e16))) (q (q (w 0x4a4092867d0d82 0x1cc04a82448737 0x17322acc0d3015e 0x21f42ac8705080a) (w 0x16d2202c3a301a6 0x34c43e84050ab2 0x2a7442285b4880b 0xe6a34bc0d3015e)) (q (w 0x22aa1cdc09d080a 0x134440c87ed083a 0x13450d837d1582 0x48c092809f0f82) (w 0x3dc0a380db0252 0x1714102816d17ae 0x34c43e8243048a 0x27e38d80af0752)))) (q (q (q (w 0x21f456785591015 0xe6c1d7809f01a6 0x23844bc409f813a 0x2a121bec0ad10fa) (w 0x298c53a439b816a 0xc9a202cb53027a 0x27c2c5827f015e 0x24045b9409f813a)) (q (w 0x79c31e427f87f2 0x1d3420ec1290d02 0x2b022acc09f013a 0x1d2c0aa87f90252) (w 0x1d343a483a3048a 0xb0c38480d30ea6 0xebc3a080b5074a 0x27404f85590752))) (q (q (w 0x83c4718978813b 0x48c03485c5013f 0x1c5c130869e8ab3 0x1f044e0867c84c3) (w 0x1c5c23a82610252 0x34437e86c084c3 0x12c02781250f82 0x2d44d0886f0252)) (q (w 0xeec441869f06fa 0x12e38b847504c2 0x249c5b4857b07dd 0x9d413c85d100aa) (w 0xa245c342618fa2 0xfec17f437d84ee 0x7b456587968c7b 0x8f409581d90dde)))))))) (q (q (q (q (q (q (q (w 0x9e414582850512 0x3dc03980a30fc2 0x2b3c007819f108a 0x2d7c5b885b08db3) (w 0x1c409546ef8d3a 0x9d4091828b0dfb 0x83c05b875981e6 0x270236cc6d90dde)) (q (w 0x16c400a847503ce 0x2bc54e88450252 0x202a00ac6d901a6 0x34c0578a9d108a) (w 0x1b6656783af14ee 0x5604e804b002a 0x12e00a841d0681 0x4a434081e709f9))) (q (q (w 0x2eac3f580d3101a 0x54384804b0752 0x4ac0f681d8802b 0x9e41be828b047a) (w 0x67c07b80730fc2 0x1e6c05b85b5001e 0x16d410787588097 0x1c6c34b804b108a)) (q (w 0x5604e80150e9a 0x2e1a025c21104c1 0x12a04ec37d0332 0x27c4095404b8016) (w 0x9860918069009a 0x9dc13a820f0271 0x2d605a88bc8683 0x3dc07980e90b71)))) (q (q (q (w 0x3dc07985b486fb 0xd1c1f98918883b 0x1d0227ec3f107de 0x1a5e1d483af0742) (w 0x3d607a890710dd 0x2d604480b50d39 0x1a72377c35b0a49 0x83c13c439b8736)) (q (w 0x31c13347598342 0xe6c53a8141028a 0xf7a3cbc38b179e 0x5438f47ad90a6) (w 0x2bc53b8aca8f83 0x2b3c42287830146 0x1f0400a87b70f56 0x18403883c08f6f))) (q (q (w 0x1e0c069812314ee 0x171c5678a9d016e 0x1f0400a87ab0f6e 0x1e0e03987f08783) (w 0xf0600a83c10ea1 0x2c7a3d5c04b05c9 0x1edc3a847c189da 0x3cc2e347b7802a)) (q (w 0x1d441e080150f6e 0x3dc2e34015802a 0x141421343c181e6 0x4aa282c8830e1e) (w 0x21144fa87b7815e 0xfec36047db833e 0x1f6c3d585050e22 0xb241798a068a0b))))) (q (q (q (q (w 0x220c38c870f0cfa 0xe2408847ab8e2e 0x112c1a185028223 0x3415c82bd0892) (w 0x21d407788b303d6 0x1eac274819f00e6 0x1fdc00a8505024e 0x7ac5d24389802a)) (q (w 0x1cc43a88b301de 0xe2438884e9033e 0x2a52077c0150a0a 0xe261b682b706ee) (w 0x1e0c0608327144e 0x3be077800b0fe2 0x27a035c06b1619 0x1e5a282c5c5016e))) (q (q (w 0xd3c5bc47ab8176 0x29b407785048fb7 0xa9409d40ef802a 0x1d640d082790972) (w 0xe261c48a288973 0x3bc38445058182 0x1efa077c01514da 0x6ec57847bf83de)) (q (w 0x1f4a0d3c1a7114a 0x14b41fc827f052a 0xc1213fc74f0ea6 0x13a426584b10eba) (w 0xc1618c8304852b 0x76a14ac4b1052a 0x1d7627481ef02b2 0x292a3e9ca210029)))) (q (q (q (w 0x13441a080550016 0x144c1a047ed9176 0x1de03b89808683 0x12e4289c3011495) (w 0x93444947f98eb2 0x4941a3869f0a22 0x23c436083f3149e 0x1c5c218852d13b6)) (q (w 0x1fee38e87190e42 0x1544228a1f03c1 0x214e0058a4b009e 0x1252433c11915ad) (w 0xfbc18382b5057a 0x2a72183c4e910a6 0x43459c812b01a6 0x219c0918071060e))) (q (q (w 0x9ec3fd84e910a6 0x3bc45d80150fda 0x49c03b85c4860f 0xfcc36088f907da) (w 0x14b413d88f113b6 0x1de38e87210fda 0x1da24ac00b0a25 0x5418384e50ff2)) (q (w 0x24c203bc0ef035e 0x1fc43d587fb009a 0x1fdc03b80ef159e 0x2f5c47f4077802a) (w 0x49440c824506b2 0x1a7c44180210182 0x1343f843078752 0xc1c077435984ee)))))) (q (q (q (q (q (w 0x1dc36c80770776 0xc42c880cc80ef 0x9340fa807b0bee 0x1a7c09583910662) (w 0x28c05782c9037a 0x292c5a080490246 0x2492018c70f0016 0x36401840498d0a)) (q (w 0xefa018c715013a 0xfbc447840d0586 0x984030804f0cfa 0xc40db87f10ab2) (w 0x1fdc38a87170092 0x1dc07780151176 0xc41dd83068063 0xc600a8a6d01de))) (q (q (w 0x27fa024c0931065 0xc438440778452 0x36a018c01514da 0x101206cc2dd05c2) (w 0x28c57141f585ca 0x15403588430d02 0x7d43a087490dce 0x1d041d78709002a)) (q (w 0xfbc1b2835f03ea 0xb86077803107da 0x9d41b2854516a9 0xb84384821103ea) (w 0x10fa0fac0ef0062 0x84c3348525070a 0x5453681f485c3 0x2494116804a83eb)))) (q (q (q (w 0x1c2410888ef0fee 0x3bc01881f5002a 0x3dc018c01514da 0x1bcc528880a8097) (w 0x1e5a077c0dd01e6 0xc402580ef01e6 0x12c13f87428097 0xebc282874081df)) (q (w 0x7d6025800b01de 0xe6c05a80910d2d 0x3bc1d783bb0e82 0x12e018804b03ea) (w 0x3ec05ac0f9117d 0x3d607c80f481df 0x12e01880ef0095 0xc407b87970811))) (q (q (w 0x202a077c03101e6 0xc407b81f58f2e 0xc407980ef075e 0x155a077c03101f6) (w 0x404028870900d6 0x1ae07780150062 0xc403580e70dcd 0x28ec362406b81de)) (q (w 0x8b63a0874f0e86 0x8b404880891451 0x24434b80dd01ca 0x3bc018806b0112) (w 0x69c450829480d7 0xc403584e50996 0x3bc00a804b035e 0x12c05a80308097))))) (q (q (q (q (w 0xe2c07a404b81de 0xda407b879680d7 0x844481861f0122 0x1f4c2e8804b0062) (w 0x12c07d80308097 0xc600a8a6d0e12 0xc601887f70029 0x105a025c37f1299)) (q (w 0xc438f40898c36 0x1fb2077c01514da 0x60c5e940f586b2 0xe920d3c1df03c2) (w 0x14338422d805a 0xa560cf827884ff 0x14a2172c5410ddd 0x99a183c21306c6))) (q (q (w 0x3fc5254359935e 0xbf41f543658016 0xa9c151839e85fb 0xd84027886e8547) (w 0x1ac514812307de 0x2bc13343618182 0x4dc09d8a75048e 0x1bda0a2c1450282)) (q (w 0x2744339439b849a 0x20721ddc43b027a 0x3dc41d42fd85fa 0x26c21dfc9a10422) (w 0x79c44b43eb8172 0x10160f3866687df 0x148a204c27d1185 0x7f62b388fd03fa)))) (q (q (q (w 0x5440a5825f10f1 0xfbe13e83ee881b 0x130a21fc1a50271 0x23dc3ca45058996) (w 0x2eec3c645138f66 0x20bc2fd851307b2 0x9c01183a48a27 0x1fc41d282d70a83)) (q (w 0xadc20b42d78182 0xc840444559856a 0x1802044c4ab0872 0xc645bb8601863a) (w 0x19c624689608ccf 0x25da339c63f0e11 0xd1424d87030586 0x19b442886270b3a))) (q (q (w 0x230c25e833b0cca 0x42416b466d85e6 0x2d3c46d46978846 0x158c22d85208db3) (w 0x4243f8439f873e 0x1bbe19d878e8213 0xe9237bc2f31229 0xb5c06081011716)) (q (w 0xc8447584188203 0x26aa16bc4ab0872 0x11741d244ab856a 0x129a22ec0c10b16) (w 0x116c51b83a50456 0x117426e884d05ca 0x14ec47e8563106a 0x137429142e587d6))))))) (q (q (q (q (q (q (w 0xfac17285d10202 0xe8a080c8350a76 0x84449542e58846 0x8b419343a5924e) (w 0xcfc1f7422d91da 0x3041df8a8487d7 0x108c53643bf8716 0x8340c985dc87df)) (q (w 0x11761b889c288b7 0x23dc01e80650109 0x214440a832b07ae 0xbcc19e84290c0e) (w 0x9dc22d8274807b 0x116e0b389f2810b 0x23b2253c7ef0c1d 0x4e226ec1690186))) (q (q (w 0x2c544cb805101da 0xaf418e88d08a47 0x186c2748559082e 0x1c1a15ec7ff0ba2) (w 0x186c15e8709074a 0x1c2215ec7ff0ba2 0xfbc38343a587de 0x844060835c87df)) (q (w 0x15641f7860f8d2e 0x1ffc2e882bd074a 0xe541ae42bd8836 0x13bc0ae87de86bb) (w 0x3b409c8272874b 0x3b61b8845d0fde 0x9021b8c4ef14ad 0xfbe1088b2f02c2)))) (q (q (q (w 0x1c2438384dd0a45 0xd74481445d821a 0x291c22e435d8422 0x1674381445d8836) (w 0xbcc23a83d70bfe 0x1d4c3a687510e92 0x11f2291c3f30e96 0x3a4367447d81d2)) (q (w 0x3b2381c4230d2f 0x148c38187ab821a 0x106c15e85b7068e 0x148e22e85d10c36) (w 0x148c2dbc4f10fe5 0x1192291c2bd08ba 0x1e2c23a8935024a 0x1e543c6878f0f26))) (q (q (w 0xaf420d83f30a46 0xf429e446588ba 0x1b9408183f30212 0x1c2439183070e7a) (w 0x4e2084c5d10e96 0x1a5c3d54523833e 0x108c20d845d0212 0x42615e845d0b6e)) (q (w 0x1caa15ec52304f1 0x4243a185590c1e 0x106c22e85d108ca 0xb9638482e50213) (w 0x117619083191091 0x118a025c3790095 0x9d413c8283095a 0x255c2a0847c8507))))) (q (q (q (q (w 0x2534141851f096e 0x3a4092858b07a6 0x105c19083190096 0x1564172841b0096) (w 0xa0e21181090112 0x118e1bc838516a9 0x11964a685190db1 0x105c391845d0e0d)) (q (w 0x4242ac80890096 0x266447e8b3288fb 0x11f21c2c379070a 0x1394333447d8846) (w 0x148e1d187088a33 0x14642588b2f15e9 0xc6419084e50c02 0x10fc25b451988ba))) (q (q (w 0x8b423289ad0186 0x2c5408588ee8187 0x162c061835d095a 0xc6419085590836) (w 0x118c20b851908ba 0x424141808908fa 0x2c5c5e889448187 0x12c425a824b165e)) (q (w 0xc6428c80c30b12 0xb9423184170642 0x11f408480890506 0xf4c05889a88113) (w 0x205444d834507ae 0xcec494860710a2 0x12c39a82f30846 0x1c1c211863f14da)))) (q (q (q (w 0xfcc25587330e56 0x42616b80888187 0x1174211804b0831 0x30c08484ab0e0e) (w 0x1c0c07640c38e46 0x224061828b0e0e 0x1bf409140c38e46 0x4260c1899e81db)) (q (w 0x1b641e2839501d9 0x174447585211472 0x14ec3918a6d0c7e 0x42e04480c30956) (w 0x17740a0806d0255 0xe54144812304c2 0x148451c81fd146e 0x284025884d141e))) (q (q (w 0x1034255853b09ce 0x22406187230b16 0xa0e1bf83848497 0x1a40a0c06d0281) (w 0x2d0c0fc818700f6 0x5020fcc45915ee 0x17741ca812304c2 0x7e442685211472)) (q (w 0xa14206812b1486 0x13c429d8a370512 0x42c2c58b350496 0x1064191831d0a76) (w 0x22406187230506 0x21345cf8a368217 0x14ec39185d10096 0x12e25580890186)))))) (q (q (q (q (q (w 0xa240a0caf71765 0x12c1cf8379146e 0x2d3c41a88fd04b6 0x14ec391810b078a) (w 0xf9421180890186 0x33c16f404b8846 0x162452e801e819f 0x12042e881fd019e)) (q (w 0x121c2458b7b13a6 0xa2c3bc89650ac6 0xb4c57b40cf8a76 0x33c10b84d30952) (w 0x14ec20a8b7b11f6 0x264c1458779109e 0x30c02584150826 0x24fa025c0890e46))) (q (q (w 0xf5c1bf82c3068e 0x214440a889b0f86 0x28843a689290c0e 0x12ac21182f307e6) (w 0x30e3a587430096 0x33e19d889b1189 0x9343ea86730e91 0xcec06783c30d46)) (q (w 0x108c3a88a210e9a 0x30c427874b05e6 0x2241f987470e86 0x2c5c06b88d28187) (w 0x2c5402887970356 0xc1c4938545132e 0x2862c58a6d0142 0x1464cb80511629)))) (q (q (q (w 0x12c06184dd077d 0x151402881f4819f 0x174427889271172 0x162c108838b019e) (w 0x28602580c30142 0xc1c1dd845f1451 0x2c1c08363015a 0x12c2c580a1000a)) (q (w 0x108c29180a18846 0x8b45158242815b 0x106422e82110182 0x22423184ab05ae) (w 0x28602580ad0142 0x28414580e9132d 0x108c044804b015a 0x205c1d481008143))) (q (q (w 0x19cc2e88521068e 0xbcc29d83f30956 0x22405087430e96 0x174411c884c815b) (w 0x20d42b1848705be 0x2b420a884f12ca 0x224050853b0096 0x108c29184230e8e)) (q (w 0xa241f78af6815b 0x137409e8051050a 0x14ec5aa83630dda 0x33e1ca82428187) (w 0x17444c78b2f106a 0x1bb41088b550186 0x12c05080ad0a76 0x240c371404b8112))))) (q (q (q (q (w 0xa9c004800f0026 0x4e025873f0552 0x2b4c24184d9164d 0xb4c121404b93d6) (w 0x912044c4bf15f2 0x1624044815914f2 0x4ec01181e08113 0x9e2050c20f047a)) (q (w 0x7740908b5717aa 0x16240ed816302b2 0x30e1548bc2815b 0xe4a067c0cf0a4d) (w 0x2d443be40d7868e 0xf7c3ba410185e6 0x8c13f410b8f16 0x94c53d85668047))) (q (q (w 0x29cc0cb843a83eb 0x13bc0f4845b03b6 0x260c29a846c83f3 0x287c0ec41fd8912) (w 0x124a10bc19f01fe 0x79c349422d85be 0x96e27489fa8497 0x245a078c0f1161d)) (q (w 0x5ac0e1826189ce 0x70e1b9844282d7 0x96a13fc07503bd 0x3dc4f0428380e6) (w 0xb7e00586f485af 0xb9627681a11165 0xf82183c33b08f5 0x16242698b770382)))) (q (q (q (w 0xc7621084948633 0x2a0a190c5d711c9 0xf72191c0fd011a 0x4da1aec5170ebe) (w 0x9141218163041e 0xde650e81d886c7 0x67c53888b30019 0x17bc2fd83d68703)) (q (w 0x144410f8132870b 0x2d0409d41338a2e 0x1fb40dd8279041e 0x91a1cfc0fb0842) (w 0x20944c643bb84d2 0x59423843bf87be 0xf4e0b38094878b 0x10a1f0c1630129))) (q (q (w 0x14b446c43e585e6 0x2c5c08a824487df 0x104e05f80f30846 0x286c50e814702dd) (w 0x2ed44c8883482df 0x12341f3850a882b 0x17d447343e78b12 0x106e1a783dc882f)) (q (w 0xdaa21fc9bb0725 0x1c56e44439302 0x116e4908459801a 0xd9222fcb810c59) (w 0x4aa231c1ab00aa 0x139c56144658516 0x1845b2447b8906 0xd9a23ec6150c62))))))))) (q (q (q (q (q (q (q (q (w 0x17e2243c547114e 0x118c0d444939586 0x22544c2843a88c7 0x1256246885d09ce) (w 0x1d0a256c0f70139 0xe4a25fc74f14b2 0xc5c26144d9869e 0x14c18243178962)) (q (w 0x16245bb896f128e 0x244c54c846880a7 0x1322182c589158a 0x65c54d44b18802) (w 0x406080832a8987 0x132611982250a49 0x1376122898b0ad5 0x13c624284e70a15))) (q (q (w 0xb5228cc22b13ad 0xfa41b44523804e 0x9d4294861f0122 0x862106c20d174e) (w 0xf4c0f042198126 0x5342a4835487d3 0x11ac16d85228a4b 0x12140ae84f103be)) (q (w 0xf4c0ef42db89d2 0x10f43e2849488d7 0x200c0a484cb0b0a 0x125621d81af090a) (w 0x148e56989d51339 0xb4c44684cb0c09 0xeb42ec42d392b6 0xcd42ec43ab8756)))) (q (q (q (w 0xa451143358672 0xe3a014c40b0ae2 0xce61d8842b105a 0x562c484ef0029) (w 0x58c3b5841d0681 0xa141448b94871f 0x90a1c7c159071e 0x1e6c57c8b950456)) (q (w 0x58c20e43ad82b2 0x10041a783e48a53 0x1841cf878f0592 0x2b3c05681230efe) (w 0x1ed40d784b30f5e 0xa1c36a852911de 0x5340e081c70376 0x1e9c0b1876b075a))) (q (q (w 0x2b61c787b902ca 0x2b43b581630681 0x914056c163083a 0x29e40e08b94871f) (w 0x21121cfc22b03b6 0x67c056839f0b12 0x2b221c7caa1071e 0x6ec0ec839f92f2)) (q (w 0xe3c0568b950382 0xe7c4d743ad8456 0x11f21cfc38f015a 0xeec1cf43e585e6) (w 0x1dac1b180ad075a 0x10c41ae439f871e 0x1e9c06e87af05e6 0x1d443281230816))))) (q (q (q (q (w 0xe3c100820f0b6a 0xe7c268878f069e 0x23b43da8acf0efe 0x1624467435d815a) (w 0x91c107835d0b6a 0x69a1aec38f015a 0x91c2da820500ea 0x1e6c2c4824512f2)) (q (w 0x16d21cfc38f015a 0xe3c107826f0b32 0x2b41ae8247073e 0x13bc5228864815b) (w 0x16d420e829486bb 0xe3e05680b7017a 0x521cfc0ad0472 0x2821d6c0ad017a))) (q (q (w 0x8f41d681e100e6 0x286056876b071e 0x1dac050819f158d 0x1dac5a640a1815a) (w 0x2ae21c7c39f015a 0x9c404e89330466 0x2b43cd823d02b2 0x107447780a1073e)) (q (w 0x67c03988650006 0xbf43c7409d871e 0xea426f865d152e 0x2e540c2856b0aca) (w 0x162421882770382 0x76410082050f5e 0x274120840b03c2 0x23bc43287b50f4e)))) (q (q (q (w 0x30420e80730efe 0x2841cf80ad0146 0xe3c0cf800b0006 0x239c1a78384813b) (w 0x2b604783f08143 0x2a0a138c1ef1421 0x3f600580fd0c22 0x19521c2c28b1761)) (q (w 0x69452d438f8516 0xeb61448272873f 0x29941ddc1eb0bb9 0x10ca20ec2050eba) (w 0x294c2e6443389da 0x145a23ec3a309de 0x278c379834f087e 0x13bc23e85b10592))) (q (q (w 0xa9c05182010b16 0x16cc483813b054a 0x10fe3428211041e 0x77c1e688dd0371) (w 0x1a1421f858903c2 0xacc08c89a1015e 0x83c09d85cf055e 0xace11e8239040a)) (q (w 0x159a21fc8df1345 0xdae57e836b06ee 0x25d223ec2c909b1 0x2f415944b38336) (w 0x13460cf841c8567 0x44646f81110849 0xfb408c830300ad 0x3dc15d837f0236)))))) (q (q (q (q (q (w 0x1294060820f06d6 0x12342ee82b30332 0x148c0d788791652 0x15e1088239040a) (w 0x1c6438b8bc50e21 0x9da181c71d0e1e 0x2bc1e68057038a 0x664060848b01ee)) (q (w 0x2ca424685dd0566 0x84411c820510f2 0x716140869e80af 0x176143805d0221) (w 0x16c03d84ff1559 0x2bc01b81f300d2 0x1edc10285dd0006 0x177402b856700ba))) (q (q (w 0x8141088b29091a 0xacc07b823910f2 0x15e210889c806f 0x2dd40d788a50606) (w 0x9dc1c288f50732 0x16e1d480c10146 0xc0c02ec4210fd9 0x9a40d284951272)) (q (w 0x15941d484df00b6 0x12b40a3848d0ce2 0x134406080f7006e 0x83c108820110f2) (w 0xc11e82390146 0xce201bc2b3001e 0x1c3c38d87110676 0x304051869f0e3a)))) (q (q (q (w 0x16e1088037015e 0x7b459483850255 0x4460e085dd030a 0x67c03981d90682) (w 0x8e4102821100b6 0x2bc0078003047a 0x15a202dc2b301ee 0x113415f8449079a)) (q (w 0x30411c805b0572 0x10fc02b405b815e 0x13e40fe84ad06d6 0x81410788790b16) (w 0xdc001823d0472 0x3dc18e843b015e 0x844060842106ca 0x2b2a01bc2b300b6))) (q (q (w 0x44410b41f38762 0x9a45a08879006e 0x3dc02d805d0842 0x83c10880c1015e) (w 0xacc0018239040a 0x16e1bd836c806f 0x1624539839d08e1 0x21e412c879880bb)) (q (w 0x7f619f832c8223 0x85e0be888d1675 0x25ea140c2531731 0x94c104853f019e) (w 0xc5228a8a819f 0xace0b284ef14e6 0x102a15fc47b0ed5 0x28ec360430387a6))))) (q (q (q (q (w 0xdae38480dd01d2 0x1d321cec3e10815 0x5644a043e18996 0xdc12244258c76) (w 0xb401588ec887f 0x125657b88368917 0x84447781bb042e 0x240a265c22b02fa)) (q (w 0x134609c813d054e 0x265a26ccb1515d2 0x84412182470996 0xb6e0f782da8997) (w 0x142a26fc14d1501 0xebc21344f989d2 0x148e0f8850a89ff 0x13e221fc43f0481))) (q (q (w 0x2f4091448d891a 0x10fa27cc0fb00ea 0x57e0af852984ae 0x2cea0dfc44b037d) (w 0x13a43df4495892a 0x148629d85208a7f 0x1c222a0c4210e01 0x944482454592a2)) (q (w 0x2ee00280ba84a3 0xb7a035c42300d5 0x65414142df801e 0x156621089e28507) (w 0x285a26cc05109b1 0x1404f45638546 0xc7607d831c813f 0xd9a191c00b0645)))) (q (q (q (w 0xc6402943678886 0x56274801480a7 0x25aa151c2a31299 0x1fa438443199586) (w 0x12e627684b88887 0x116229bcac30a6d 0x534169415382a6 0x456211811485a7)) (q (w 0x3d21b0c41f06c1 0x139422d40f581ee 0xe0607b8380883f 0x96a22cc55d090d) (w 0x65c27484cf0ffa 0x11b41cc896088b7 0x12240b08257048a 0xc62a980308733))) (q (q (w 0x12a236c4e50a09 0x94c5be404b829a 0x139607f8b44890f 0x3d208ac0f30229) (w 0x1cc1c040f58842 0x116629d84588703 0x1742282c3f90cd9 0x3fc14a45998912)) (q (w 0x1e7c009857e81ff 0x42a2dac44d0896 0x162455741018202 0x181c42881008217) (w 0x2ef2080c9290676 0x1dc2ee45b7815e 0x142455484b480ef 0x133c0cb845b03d6))))))) (q (q (q (q (q (q (w 0x14245d0850283d7 0xc5e18d84cd062e 0xc6e351824d0ea1 0x7820bdc17b0c81) (w 0x116e2c484e3032a 0x2db447981c70bb9 0xc5c23644cd909a 0x11b612687d4862f)) (q (w 0x140e5b681c711e5 0x14260f685890c65 0x173e50189cf065d 0x175e362827d0ea5) (w 0x21b21ddc1ef0775 0x209a178c32d05e2 0x10bc0d785170402 0x49c34045d98a1e))) (q (q (w 0x134c44281068bf3 0x12360f7848c8c03 0x206a175c2eb01b5 0x2c52302c5eb105a) (w 0xc9a0d5c0510356 0x14ac5694327962e 0x184629d88fc8c1f 0x122c16a46158282)) (q (w 0x252c0c4846e85ab 0x15b426a448b82c2 0x37c0d8813089ab 0x127c1c1801b01c2) (w 0x189c2ce834511ee 0x181c3068851102a 0x1a4456084bd1252 0x4c617984070d06)))) (q (q (q (w 0x181c098885106ad 0x101c3488ac11252 0x6c2d180668263 0x181c428832b068a) (w 0x13dc21480e101be 0x64c12d401b85e6 0x26cc54e8af90a7a 0x12341d8867501a6)) (q (w 0x1a1c34584d5084e 0x1a4a070c681159e 0xd1c1a7852b16aa 0x205441783d70aea) (w 0x3820d8c6070c12 0x1a0c00d81310662 0x1a1c0d881030cf2 0x19fc340867d159e))) (q (q (w 0x386179840104fa 0x4c618683130935 0x5c60bb817108a5 0x5de4f5831f04c1) (w 0x18445a7822b0281 0x1d220a0cb6d106a 0x1cca0d8c74b0862 0x71c25b430d864a)) (q (w 0x140c0a043139436 0x27e43e682c08283 0x2ce05987e4863f 0xc9624d84f508a1) (w 0x1e1c3ce8aef0eed 0x170a195c4450882 0xd1610f80818102 0x914123818915f1))))) (q (q (q (q (w 0x1440443578892 0x24404684ca8707 0x246108890316d2 0x101e13d80510bad) (w 0x2d6a220c4cf12e9 0x1452222ca4502ce 0x2f42dc4453911a 0x67c4f2448d816e)) (q (w 0xa8a24dc7e10702 0x108c15b83bd06b6 0xcb6030832c8547 0x1b0434f839b0e3d) (w 0xef627783c48737 0x19941e2c9a70e3d 0xf5c38d88150906 0x21a417984010d7e))) (q (q (w 0x133e2b687190d82 0x132421783470c55 0x7bc0428b91041a 0x63c17985050e6a) (w 0x21dc0ef81e10e66 0x47408d8a7107a6 0x100413e858b022e 0x1b0c39784ef148e)) (q (w 0xf5439187370e0e 0x183c3a644c98ada 0x10242ba82490636 0x189c2cf8665052e) (w 0x1b145e48a030c5e 0x21940c7819f0e96 0x2a3c039840703c6 0xf5405e80af027a)))) (q (q (q (w 0x10ec55e84ef085e 0x1d32203c56d02ca 0x175c5c88a6b0a0a 0x844b482090e96) (w 0x101c517882711da 0x15b41ea843b157a 0x59427784470552 0x76c0a18b1a880f)) (q (w 0x293420581a100ea 0x101c21c84350e9e 0xaa426484ef02ca 0x3dc5bf85148287) (w 0x23b405e86eb09b2 0x18aa203c7090422 0x14540c782330cee 0x84402880f711de))) (q (q (w 0x3cc253405185e6 0x101c0b480510b8a 0x1c7420084390e32 0x10bc0a186c10e12) (w 0x146264856d0552 0x1c7410888cd0121 0x82441341438e12 0xd7401589631676)) (q (w 0x13bc53982b312be 0x201422483bd02ca 0x129e0108b2a880f 0x209c0dcc2230371) (w 0x9c015896303be 0x129c539895f06ba 0x5941de88050892 0x1440a1835d89de)))))) (q (q (q (q (q (w 0x282a028c3d50992 0xc01583570336 0x11c42348a73099e 0x1c3c1a7870907aa) (w 0x1c6a015c05106ba 0x13ac27387190d7e 0x235c53b839a877b 0x1afc18c84930e36)) (q (w 0xef42878719099e 0x1b04200870f069e 0x114a1cdc56d10d2 0x114e16b85c501e6) (w 0xac0b482370736 0xd3c1de870901a6 0x21a436084010e1e 0xae2b6805106ba))) (q (q (w 0x2be2264c6eb15e5 0xb5c1cf81a5173a 0x1c540b081690992 0x11c44af8a7289ab) (w 0xadc0da80d889cf 0x124c23380af1366 0x139c26a84cf0736 0x1c3c1a783bd0056)) (q (w 0x1b04200870910d2 0xae2b6805106ba 0x6d636084010771 0x6d438c84eb09a9) (w 0x2684030857d0cfa 0x3045e8824502d2 0xd74384802b0042 0x9141138a348057)))) (q (q (q (w 0x84060842317a2 0x22142ef8854836b 0x132428b839f0c9e 0x90c59181690402) (w 0x114a113c4eb048a 0xe6e3848169046e 0x1c7c25d84b3165d 0xf5c1f7857705de)) (q (w 0x192c2ef86570cca 0x91c10085170c9e 0x924069869f0736 0x21a4223842f044e) (w 0xd3c21d86c10802 0xac38481b50e1e 0x1441ea856d0a1e 0xdc4e38a96844f))) (q (q (w 0x1bac34f82d70402 0x1c3c11380a3015e 0x10bc1ea8709036a 0x144287802b0876) (w 0x1d442c681da836b 0x195c14b83ef03c6 0x1764328864b0b3e 0x175c3a086a3069e)) (q (w 0x10d432d80d30492 0x89e2b6850f0876 0x102c4bc80750279 0x10d4526865b044e) (w 0x13ac0da8165094e 0x143c01582a90876 0x46c1f4402b80a2 0x13bc0d083a3023a))))) (q (q (q (q (w 0x18403880d4836b 0x6d439986c30802 0x35601587230e0e 0x1ca427d882b0141) (w 0xb0c48884230d7e 0xf4c23884690b16 0x1004277844f01aa 0x143c21d86c304fa)) (q (w 0x6d439982f300a2 0x2ab401587230e0e 0xae015870709de 0x6d41fc803d0e65) (w 0x1b8439281270cfe 0xac08187230e0e 0x35621d835c80a3 0x10d420580750275))) (q (q (w 0x2b1a09dc5710eb2 0x23bc05e88390936 0x4ec06a88ed0422 0x13bc0b2886b01d2) (w 0x4f403a84e2844f 0x1d3450086808737 0xca4197833500ca 0x38c2d685a70596)) (q (w 0x18b42f385df11ee 0x2474501834906a2 0xec0398865031e 0x2af4203842f0736) (w 0x13bc3a580d505e6 0x1cf43a286e502ca 0x101a01dc4a70e82 0x29c1c940658872)))) (q (q (q (w 0xf6417a85ad0596 0x193c2fa85df07ae 0x196c09e85d900fa 0x1d3c1ae8953069e) (w 0x293406986a300ca 0x1cf43a0803b086a 0x129c43582270dca 0xee08184ef02ca)) (q (w 0x29405382f50b59 0xd3c17f88171246 0x1c7421c814281c7 0x21fc21181c501c6) (w 0x1b7438583d512ce 0x71452a42278d3e 0x63c2178a030c5a 0x128c4778143119a))) (q (q (w 0x3a409283d50a1e 0x205a19ac7190e12 0xbcc387834f038a 0x184537867c8693) (w 0x1c741a487f1024e 0x89c38c82f3066a 0x1c2407481250206 0x714071403b8076)) (q (w 0x40c265871d044f 0x49434f86dd0e16 0xcd6387870901d2 0x1a7c36e870b044d) (w 0xec01542278e1e 0x6e2015c3f900a2 0x77c56a824702f6 0xf43a584ed03c2)))))))) (q (q (q (q (q (q (q (w 0x40c093868107f2 0x1cfc3a3873d0dca 0x1b9c05e807502c6 0x77a01dc0e501ce) (w 0x2b5412381e10372 0x2f409185891616 0x1cfc3a386e702c6 0x18640aa813480a3)) (q (w 0x1d3c3e3854f157a 0x38c30382f5014e 0x2ef4214892d12b2 0x1a041fc803d067a) (w 0x1f409286a3024e 0x1fc43a082c900a2 0xec39e86e50206 0xcf43d6842880a3))) (q (q (w 0x2acc3a0807d87f2 0x18403880750d02 0x1c8c015874900a2 0x2c443e38b9280a3) (w 0x181c17784350346 0xf4213892d0e96 0x4943408bbd067a 0x1cf43728103024e)) (q (w 0x1e0c1fc87410592 0x1d24391803b00a2 0x8f404a403b8056 0xc2c4827903c2) (w 0x3ba028c19f00e6 0x1444218279006e 0x29e0748003033e 0x1a0c071c3b101c5)))) (q (q (q (w 0x1f434986750cf2 0x4045b5407d87f2 0x2b3c08183f900fa 0x48c0308127024a) (w 0x3a426581af07b6 0xf54015803b014e 0xbcc1fc8a5880fb 0x24416485cd0b66)) (q (w 0x2f432d890707b6 0x2b3c03e80a3016e 0xf54015803b014e 0xfe407185b280fb) (w 0x241c09685ab0122 0x2dc05e865b15ca 0x165c03340e587aa 0xcf401f80190756))) (q (q (w 0x10c050862b0666 0xbcc21889cd14b2 0xb242d585af0b9a 0x1e6413340e7869e) (w 0x2b5458580d3034e 0x14004816300ea 0x9e2077c589159e 0x83c4bc810196c2)) (q (w 0x16cc1fc80e6826b 0xf6c07781351016 0x25fc07284cb035e 0xf5456780a700fa) (w 0xec07481030056 0xb4408e88b280fb 0x6844fb84ed0746 0x19fc1fc803d0e66))))) (q (q (q (q (w 0x40c3708725024e 0x1ea201ec03b01d2 0x3941fc80e30996 0xac37c87610ef6) (w 0x29c03e81250d62 0xec074803d159e 0x271201dc02b0206 0xa5a01ec043113e)) (q (w 0x15cc099817103ca 0x164c310826501c2 0x17fc2fe89f50b3e 0x2740c781b30c06) (w 0x1afc31583d70b42 0xbcc218827d0802 0x232437b817280fb 0x17842f186250c52))) (q (q (w 0xecc1da832f0b2a 0x10c409183e500c2 0xd3c01e83fd07fe 0x174a053c2f30592) (w 0x1f2070c24702c6 0x2442e685b3069e 0x2b9409685af07b6 0xf542d8865b120e)) (q (w 0x2f405b8acf0056 0x9e411e837880fb 0x1cc0cf80f70682 0x1232072c0bd001e) (w 0xec2b680e500fa 0x193c2ef83d680fb 0x17343ed834f05e6 0x83c2d8880b0b66)))) (q (q (q (w 0x54459640e58402 0x39413c851504ea 0xf5426581af07b6 0x39407040e7959e) (w 0x174c09e88ed07b6 0xac1ea80e701e6 0x1f42b68acf0076 0xd3c28940e58802)) (q (w 0xa5c3be87b10b92 0x91404e82490cb2 0x7640f081e309d2 0xf5406e80e104de) (w 0x23b413e8401159e 0x39403a839d02c6 0x91a073c56d00fa 0x39c09180ef040a))) (q (q (w 0x1f4072816300ea 0x3dc028884281cb 0x34c5df80a081cf 0x1b4c179836300be) (w 0x132c0d786d707b6 0xb2436480e707aa 0x1b442b68acf0d96 0xfc29980808267)) (q (w 0x280c1c985110a2e 0x22bc4108265065e 0xf742ff85fd0bca 0x1b4c1a782f30862) (w 0x1d4476839d0dae 0x3741be801702c6 0x1b1c36582c90266 0x39c07286d10d7a)))))) (q (q (q (q (q (w 0xec0158acf00fa 0x1ccc32c8a4880fb 0x100406e81170746 0xec03e86c304fa) (w 0x19fc1f587348103 0x1fbc5ac850903de 0x83453885151746 0x15b42c48423023a)) (q (w 0x39639786c30e4e 0x162c40781d51369 0x174407241338246 0x47453888770e66) (w 0x3962b681330b12 0x1b7c2958a3d1605 0x24443948773102e 0x1cdc01587310846))) (q (q (w 0x2a4433f413385e6 0x4cc091806100e2 0x6bc1ed8733061a 0xf5404080e50e6e) (w 0x1f436184010056 0x16240f040818076 0x67c07b8843012a 0x206040800300e6)) (q (w 0x67c13c816f0fc1 0x46408987270006 0x292413e8ab681cb 0x46407280290e66) (w 0x100404081130236 0x15b403e87270d86 0x14ac2cd40298076 0x297c3a8831b0a4e)))) (q (q (q (w 0x12fc0678209068e 0xa0c1648153007a 0x46443387410a7e 0x30405781130236) (w 0x1d1c39183d50146 0x2da203ec4e90e7e 0x2b643f540818412 0x1d3c36f80a108e6)) (q (w 0x1e0c3a082c90102 0x20600582f307aa 0x20416f81f10aad 0x1cc29f828302a6) (w 0x12643a387230006 0xcc445b408189d2 0x19940ba84550aee 0x17fc40a85e50c42))) (q (q (w 0x2aac3a740e58592 0x3941eb8347069e 0x58c55986e70e82 0xbcc3a484e302aa) (w 0x39627484990ba2 0x1d3c2ba821315cd 0x17841a3834f105e 0x1d04164832f0086)) (q (w 0x18403a8ab30dce 0x1d2403e808101ca 0x175c1ea8bc90e46 0xbcc01d856d0052) (w 0x10e01584990ba2 0x2f240218ab70e99 0x15b401485d707aa 0x88412740438076))))) (q (q (q (q (w 0x31c14b847508f2 0x1a0409581e71152 0xf5a03ec7450dca 0xbbc23b84790386) (w 0x68c0f184b501a2 0x94c5538ad50f82 0x1a8c10e846d0ea2 0x130c0948aa3145a)) (q (w 0x20542ce807d00e2 0x184c303860d0b3e 0x12ec26289290676 0x1d244a785770aea) (w 0x1cf437287230056 0xf545e4873f0e8e 0x13b401d856d0bae 0x1f601480430e96))) (q (q (w 0xe3422b8abf0e9d 0x181c41187c711ce 0x2ef410382c9084e 0x58c55986e70e82) (w 0x2a8c51681a302aa 0x130c4fa8a010252 0x206276874900e2 0x20c42b286950e81)) (q (w 0x82420f40e581a6 0x14b4018874f023a 0x5640b180e50ea2 0x1d244d9824502aa) (w 0x34c295873f0e8e 0x10a430387c7015e 0x204340812b067a 0x2f24391802b0a56)))) (q (q (q (w 0x10c3a583d50076 0x1f6014807d0e9a 0x20609489dd0d01 0x108c3a083b113b5) (w 0x204c04086a30b16 0x13b403e85750cde 0x2f2436280430e96 0x15b401485d707aa)) (q (w 0x3241c940298076 0x17f42c98821020a 0xd3c42c83d90c06 0xd3c208870e8077) (w 0xb1c1964043868e 0x37406f854b0246 0x14c402183d907ae 0x205441782cd0aea))) (q (q (w 0x10a4303860910a2 0x1c74094867d067a 0x34c057801f064e 0x1c2401587170e0e) (w 0x15b443486dd0e26 0x1f601486c10802 0xa4c324839f0e31 0x17141c481470e1e)) (q (w 0x804102815502da 0x90c122809f156a 0x1c1c1ea81230086 0x10e28787090e2e) (w 0x6942bb84bb096d 0xbcc2f78719105e 0xd3c01e839305de 0x6dc375870f0592))))))) (q (q (w 0x1c2438b87070146 0x1b04200856d10d2 0xac28781af0052 0x134189839e8103) (w 0x23043ec81fc8193 0x1b433e87f70e36 0xbbc38c80c90b8a 0xb241a7803d014e)) (q (w 0xc8412480210e1e 0x27c091804300c2 0x1c1c28781af0102 0x1c4c384802b0e2e) (w 0x10042b688690e16 0xa4360807d0d3e 0x7b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,133605495619799),(10,1117024111509758086),(13,264946977058590260970924515344),(14,1094503916161794222),(15,14966702233),(16,1761465),(17,8929224050653896237191),(20,11745075291),(21,15503171675),(23,8818512056613516525702),(24,1035949972367917177),(27,1121499123834839191),(28,119859250954333),(29,2332704912893443053711115734433817),(30,8191057014939695603803),(34,14295900304),(36,116010826260627),(37,75264561580636857687212205),(40,8228090130621837557899),(41,9335110969817562489005),(43,120960977617083),(45,1103514964244193426),(46,8523413698176286384262),(47,138553096110173),(50,73450914551752540003164335),(53,986406528176316550),(55,788223404620783751),(59,9335079442970366541992),(62,85772175646811),(66,73450656103665879947215002),(68,564568062428483459448483168406),(72,8966135553199758074039),(74,6899870505321450553478),(78,1080966727188471920),(79,8486344547653704138899),(80,34760011924706101771714630),(86,8191340772507713429651),(89,1121496923670519943),(90,120409006760070),(93,8486470650642897944723),(97,16376553667),(98,963870386017198219),(103,9187573047676252905653),(104,62129387044912),(105,1515673),(106,1089999768187756719),(107,1540347076876484630),(108,7416487435122425118868),(112,6899906540167461298326),(113,284754017687187870566702088217),(115,842273747377504395),(118,8191142584434073731222),(119,552177781555665661646884388999),(120,68916852234211894783967389),(122,73148092607368896418242694),(126,8634076146022420430995),(127,986391134678147211),(128,56523849896095908864639110),(131,1139547611231781052),(132,76473745663680668939722921),(133,8670974137219241312424),(135,121508719665298),(136,136904567341239),(138,8929192508411927126171),(150,80273610948643),(152,1630361895557537869),(155,873790146729820294),(156,873792345753075846),(157,71031550081333810697650330),(158,124804368777350),(159,14499591230488700059682),(160,1139547611231650008),(161,1017933374835507314),(162,9150458859502760444038),(169,71939498793112199188775054),(171,161630893957126),(175,1121499123834757255),(181,1121528813870252205),(182,1035923583082487942),(183,5111635216467800335646038409986182),(187,1121528813870227632),(189,100617193595030),(197,1094495120471548039),(200,76473745663680668939780263),(206,183631797157902),(211,589328374371474593181169139854),(212,1053944579064430763),(213,73450877464594764998754476),(214,1053944578930204810),(215,16242229475),(216,1053968769125081187),(218,129208119943343),(222,463919145969909782),(223,130304208887976),(226,117659422359641),(245,8892402629446565486765),(249,508963388580372502),(250,1121515066753458342),(252,73148535446313658018480273),(253,131953275027600),(254,1504264402646474766),(257,68623707732133950399835851584589807650),(267,68915671633577930871070874),(268,1089987120515678387),(269,1089973376486105234),(275,64683951500930683224416284),(278,72544146395566073649102998),(280,284758551601751306392154980378),(287,828762948696924295),(293,1089950282312196145),(296,100617461899411),(301,1085463729074946190),(304,1121528813870252208),(305,136351858475160),(306,3449203),(312,1085494515534741673),(319,1071953480082833543),(320,9187573055923462529205),(321,132502896615563),(326,139100905865373),(327,1071985915810127947),(330,842270998598467723),(337,1121529913314828501),(342,14794739153262386675778),(344,9335169496821240537242),(345,69823804974938738677637293),(350,58639802135330033620893830),(351,136904701403248),(360,851283146125410461),(361,9335137971623983227054),(362,8966081500107618345143),(363,129205167079563),(365,8892371099301103132841),(368,76171477315278417524351123),(369,76473450479740094625972418),(370,1058448728514699406),(371,72846562074686396581355654),(373,70427898891316682393043092),(376,36574175471417937675730958),(380,12175328519691929477130),(381,71032730830600308289519770),(382,8634076146574324023435),(383,4243165518152600313878),(385,8671010148973494321294),(386,614090803558139192279955792038),(387,62128313122830),(388,1139543212648366256),(389,9003105609688003526823),(390,1053968768856645731),(391,183624683593798),(392,120960977551514),(394,126941195970631135958482956),(395,626470506440742850864405495988),(396,8781695141208057913558),(397,136351925338169),(398,8929282597998741119115),(399,73450914551760238665105602),(401,8634076146022420242579),(402,7343118675746135497015423893323846),(403,73450729886136926427529366),(405,1666464917665529957),(410,64684283641426295435001947),(411,8818385942080457679023),(412,4243161012353412309014),(416,58639839069354977142194310),(418,35363515423647907258122246),(421,1058473471284658342),(422,116009685147786),(426,9335151511563211866284),(427,8597025012095827361942),(428,74960226922158432969752718),(432,8486493186235368398982),(433,58639802162356030840946826),(434,73148203427459771806474379),(435,1089988771796639886),(436,981902380739747986),(437,6420165058821192613975),(438,1089990970819895442),(439,1089990970954113170),(440,1121523315976298665),(448,8781677102617205268619),(449,8929061901823173116039),(450,139100771664029),(452,599232500440088165882096926854),(455,139100771729565),(458,119861331779735),(459,1117027414004367540),(460,1121523315976364201),(461,589330189235948041871939485834),(462,8670811988390866763918),(463,129205234262155),(465,15772401839),(466,1121523314097250473),(470,1139513522008727722),(475,8929061902373466005673),(477,8892357563211104788655),(479,34760417753075723381899278),(480,1116995522328051832),(482,114857103232145393892163644),(483,9187505488733100589209),(487,136354006220952),(488,9003105614084372316335),(489,8523238031402606968974),(493,8670987648018593210506),(495,1504258906229702670),(496,1139541013624733808),(497,62129655578712),(498,549690716404177469393544609879),(499,9187577559522553233577),(501,4612194984015327109137),(503,113643639274792352479641625),(514,202317723697169),(516,14020088508102268911645),(517,1058448728514674830),(518,136904567079064),(519,563009332955283485),(521,7932942225992777425031),(522,5132066197314093011453614564507799),(523,15827824379233628250182),(525,12765664862997775466522),(526,596756014607177867081553363110),(530,4827792910523117849955081175556268),(534,74962256293718160435437736),(537,1058470170803527855),(538,129204361674891),(539,120406859235470),(541,16242262243),(542,9335169527061367193780),(543,1121499123901980838),(544,8929309628391792943274),(545,1139540459774517339),(546,74962256325246109491781767),(556,5132066197918740406719914658390216),(557,70730388533078430749868174),(558,1058467422225785007),(559,1634865494782337050),(560,8523269561548874596490),(561,599233709365912283562754015403),(562,1139514622124163216),(565,71939609505102388794671246),(573,136905372786883),(574,12618090917005437362198),(575,851283146124795995),(576,1080994218401956011),(579,76473745650164369345388712),(581,73451025232208186234560681),(583,626472924476808980763803721880),(584,74962256302727561331007638),(585,8781695141208057888968),(586,8965928365623847772328),(587,1117024664621220008),(589,4827778044966813816112489472024710),(593,16308920494),(594,1085496717980573866),(597,121510666248348),(598,9335079424828693086347),(600,1032515441575152628214060523546),(604,581900129672843494267743715462),(611,1135039063399170237),(613,1094477526070411414),(614,626472924476817994562544238760),(616,73449143448125039587704966),(619,9335174030110903369933),(620,8965964399369407094918),(621,103372086837130242600665175),(622,75264192524140601371189414),(623,9335142475223409205418),(624,126455515504777),(626,73148203427459770799480971),(627,71939609680763665587298470),(632,1085494517749383337),(636,8191340759862054609031),(638,67103463572327997010272278),(639,193522167414871),(641,1139547611231649965),(643,16040878255),(644,1004398935513636999),(650,9298001285247925452954),(652,136904768463029),(656,1139547611231699154),(657,8892402627796626956433),(658,9335174029561348718773),(660,1121499123834757286),(663,13872496542212319518776),(666,119311374540934),(667,8781695141208057888977),(668,921139219441970303187357958226),(671,1085468127255666827),(672,120960977551547),(673,1139544311555612853),(674,1139514621990125736),(678,1089970077414260850),(679,15089733908562725388294),(680,14499438098204019736582),(682,136351656902713),(684,120410617757883),(689,8191327264457341853834),(695,14647012050793696149510),(696,1058448728716075162),(702,968374534997680271),(707,797233352923119768),(711,14499591248083033849922),(712,3547417),(716,1121524965713928361),(719,3547457),(728,1035908187906162790),(729,1089951383434608754),(730,1139536614437609586),(731,963872587120828505),(734,7261357683376656222094747609677830),(735,120409074057386),(736,139104060145757),(737,19949194714727321077628934),(738,95667310641286),(739,1116972981198831736),(741,3449209),(742,1053922586415644778),(743,32342381646398030214414350),(744,15705358563),(745,6899870505321786163334),(746,76473745663672971553325268),(748,111834013960417611940257874),(750,1026919683100868776),(754,3481935),(757,23623245912),(758,8781708627814932406441),(760,8523413698176957669511),(762,3514711),(764,12483534864),(765,3416411),(768,76473745663679569763844269),(770,508963388647989330),(776,1139547611231617193),(778,76473745663674070930456748),(779,108203325485551235583762519),(784,3481959),(789,32342381650910976496189482),(794,16175128798),(795,5132066196407620016681475903127746),(797,71939498793112749145948328),(798,4243161012903637917718),(799,15503966383),(801,950362337122140307),(802,1085494518353567920),(803,1860111448459337810),(804,34760565381070958495154214),(805,3383667),(813,124806851911818),(815,98967724851368),(816,1252084810592174086),(817,1040432681274704047),(820,133603012305043),(825,15503966394),(829,35063092001902990348443728),(838,3948044634571011342365),(839,8781690634856765464745),(846,684627416971264024),(857,1053959970750283865),(871,999917326521548935),(876,9187577558973267247304),(877,9335079425928473149594),(881,100065357152390),(883,102264380407942),(884,238048294404144),(885,100616992120970),(887,131956025802833),(889,981864992377716826),(893,2028466291749552949036331521163270),(895,34760602292582301121052759),(897,968376735967191175),(898,1134987379708313724),(942,1085468127255675049),(950,12618662935181008764995),(956,16980418748),(961,968374536943911051),(995,3383655),(996,7158178974346951868550),(997,3088753),(999,8781690611216795689130),(1000,8966176068551893532811),(1003,544999332492476472),(1005,111829881547431942942285874),(1006,36573843430029008950460454),(1009,100617260703894),(1011,3023183),(1013,136353804664921),(1016,118209782169742),(1017,1949911),(1018,999917328803635350),(1019,16175161566),(1024,139104596893867),(1026,1044962122311065775),(1027,1139547611231568050),(1029,963850593868234838),(1030,7969961814929763066010),(1031,12215009423),(1032,13688047119174080364604),(1034,3383643),(1035,414381199403401290),(1037,1540287703315832914),(1039,139103590629532),(1040,3449175),(1041,3383639),(1043,1040432131183337622),(1044,9335079443522806939842),(1045,136353804632153),(1046,2892119),(1047,3416445),(1050,1139547611231617208),(1054,999919526350078094),(1055,8191322743262038540422),(1056,102814740168794),(1057,999895334879674507),(1058,999901933358727307),(1059,122060220686486),(1061,130304678666394),(1062,1139547611231699122),(1064,3383631),(1067,2842967),(1069,9298280537558256320614),(1070,1139547611231748312),(1071,2941271),(1072,139104060383445),(1073,1044962120432017583),(1074,1040432130981970062),(1076,138550143320125),(1077,130857387450534),(1080,14020088509751939129436),(1081,1094495120403906699),(1084,16711983288),(1085,842274297670189203),(1087,14966702166),(1088,8929264565456276480169),(1089,136353804566617),(1091,1085498367650693229),(1092,623994626362167563072124059817),(1093,36574175471422336863240214),(1094,102816753819802),(1095,48383209381902),(1096,3416435),(1100,13651153631026661179442),(1105,13872496541113814548536),(1106,1139543212648317098),(1108,1657386792259026961),(1110,139100838338653),(1111,3481963),(1112,1071960626908471438),(1114,119311374590104),(1116,968374537145409671),(1117,122060489121946),(1120,131953073455153),(1123,999890936833097863),(1125,999917328870465671),(1126,14429905074),(1127,1071952929991475335),(1130,1026942225236975816),(1132,13872496542762007986201),(1138,8486326530506415587462),(1139,12618090910408166268998),(1140,1089975025887764626),(1142,1094477526070509718),(1143,1094477526070542490),(1146,1103503417425625244),(1153,1094498968359362743),(1155,100615448510550),(1156,1071983718934585510),(1157,9335174029561080512725),(1158,8929066404873044705419),(1159,120409141239986),(1161,8523413698179507732623),(1165,396364601333694486),(1167,134702725243050),(1169,414381199403401242),(1171,1099011914909311159),(1174,48383880937542),(1175,8929066404872709161106),(1179,1121528813870096557),(1180,1085494518957400233),(1181,1058449279075721355),(1182,11678122065),(1185,103371975940469372958203926),(1187,1139539910891774106),(1188,599233709365912283561411625098),(1189,1094477526137757862),(1193,1089998115900416135),(1194,73450729886136926427529384),(1197,139104060121269),(1198,999917878962176135),(1199,109413756493959),(1201,8781690634856899731625),(1202,9187505488733838868674),(1203,15772475614),(1204,8781704123665549222057),(1206,1139547610493149365),(1208,1139547609687875765),(1209,8929070911221921120426),(1210,1090000867967975594),(1212,842273746773524627),(1214,846779546565255322),(1216,120410684416142),(1217,1121523315305275561),(1219,109407313199178),(1220,409875949568630810),(1222,12618090917005437370455),(1223,9335147005211651268781),(1226,3247018815225808371782),(1227,1094478076094898330),(1229,1914087023150121030),(1234,460566591502090734002978799754),(1239,833262149740863630),(1241,12282380441),(1243,1630397080533745738),(1244,1089990971155439762),(1246,1121523315305160857),(1247,626472622208523650349258932396),(1248,508963938403483665),(1252,1139547609419415733),(1253,1139547609687883957),(1260,5111783787408652625982233968566452),(1263,128655075008587),(1267,102816485294234),(1268,100067639132328),(1270,409875950105501722),(1271,133605831155925),(1274,132502896590993),(1275,1058449279075868826),(1278,981904030141407378),(1280,8892402596457726746766),(1281,1630361895557619754),(1282,1914088672081961002),(1284,102816552280198),(1286,36574175471422335722242073),(1288,1040428282691272873),(1289,103366643761299),(1290,1103514961828012178),(1292,9335169526511208620205),(1293,1135011021960085660),(1295,6899906535768877908119),(1297,873796744135131270),(1298,1121498024323022992),(1300,8486502191235264069766),(1302,102266662387880),(1303,1040432681274695830),(1304,71938244391981243870298246),(1305,8781690629910171271334),(1307,9335151499467107565724),(1308,5132053817913626334644123978662043),(1309,4243161012903637917722),(1311,9335169527061367193779),(1312,32342566145363964701524006),(1315,15503909039),(1318,873799495061913738),(1324,34760011924705551143452694),(1327,1117010367815549017),(1328,74959009283906837427200087),(1331,999901931882307726),(1332,481935189854076945),(1333,8892204438074592379026),(1334,16175055023),(1336,8781492448434943377550),(1337,8781690634858845749382),(1339,136353804386393),(1340,1071958427885191337),(1342,4908912643605091443856000754811030),(1345,8634076146023963771018),(1347,76473376688251951876759690),(1348,34760417757580972276662294),(1350,138548129792081),(1351,1071953480082833547),(1353,792729753094504463),(1355,34760233285634986286137366),(1356,1071984816164249742),(1358,102816686727315),(1359,103366643851411),(1362,1044952773643403353),(1364,119860794843274),(1368,130857656164570),(1370,101167351849095),(1373,7342313096478644682769),(1374,133602945056915),(1376,16107307089),(1377,130857454854339),(1379,873798944500670602),(1381,508963388647989270),(1382,1094492919300546707),(1383,118210050842799),(1384,15973335130),(1386,7158165463547801387146),(1387,71938244428025984411877514),(1391,13087727702),(1393,463919145969434641),(1394,100615448510488),(1397,76473745668169972097417368),(1398,72846562340433964538658987),(1403,124806650757288),(1404,8412557571359201657000),(1405,1026919682631073959),(1407,1089950282312196177),(1410,36574175471421785026797590),(1411,8670843516337842946223),(1412,1099011914909573335),(1419,1094477526137757831),(1420,68915671629080378624761991),(1422,626472622208523650349258932401),(1424,1040432681274720431),(1425,69823878640316744065187990),(1426,1612345298024849446),(1429,1040449723772100783),(1430,68915745411550324989280394),(1431,1121521114201645228),(1432,1139513522210095258),(1435,810742502202212376),(1437,1026919682631098536),(1438,846779546028318867),(1439,1139547609419391129),(1441,1139547611231748280),(1443,1085495069049110694),(1444,1139544311555645621),(1445,601704753445912548736354107530),(1450,1099011913835569335),(1454,121198982830933380784816194),(1457,16644513965),(1459,202317723664401),(1463,9335137971074227364009),(1464,544997684231471129),(1466,1089998668676251814),(1471,103916131229862),(1473,8670987650767372263578),(1474,15369650290),(1476,1103507265045233832),(1478,9335174031210683146397),(1479,1040455773703315625),(1482,1080962878159519856),(1485,1139540461855793340),(1492,101167352037529),(1494,1139547609419407541),(1495,1035911484024758359),(1499,74961592138866218084008086),(1500,4908922547125553426953226511597711),(1502,117660227666009),(1504,981868287691006039),(1507,73148720008353628869181578),(1509,103371644061172647422779414),(1510,589329282578656984473988858024),(1512,968376736571383955),(1517,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872408 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c2e881a5158d 0x1c1c38e814311de 0x2632021c7090e1a 0x108c0e28427105a) (w 0xf54021803d10fe 0x1f4200802b0e2e 0x2c9201ec0290d82 0x12c40aa870f0c3a)) (q (w 0x128c476842f119a 0x1c5c1ea871d0286 0x37443486c10056 0x1c2401e80f70dd6) (w 0x20601487070ada 0x104a01dc2c90075 0x20401d870f0042 0x37407980f70b8a))) (q (q (w 0x100403e869f007a 0x1c1c2b686c110d2 0xa4384802b0e2e 0xe2401187f08077) (w 0x1c3c43f80c10176 0x10c28787090e0e 0x9ec01b83c48047 0x20bc38c893b05ae)) (q (w 0xe4c54485ef05e6 0xb2438380a30dd6 0x10c011834f0e2e 0xa4384803b01d2) (w 0xcd41fc83d50056 0x3a4011838b07f2 0xa438387090076 0x22a2014c3d50056)))) (q (q (q (w 0x59c467402b8fce 0xa5c13d83408077 0x9241ef85e90b3e 0x2b3c54e87a90f02) (w 0x2bfc079873701aa 0x1d403980710b66 0xd0201ec76f00c2 0x25f4077407d8ede)) (q (w 0x1f400180bd0246 0x2dfc077407d8e6e 0xc05e81630246 0x2544bc85b28103) (w 0x93458240a781ce 0x1c4125803c8177 0x3fc39b8ac70246 0x9e43b7871d0ae2))) (q (q (w 0xa43c884210e9e 0x2b1c123403d8f7a 0x1cdc0cf81590193 0xf45988b3b0e3a) (w 0x1e7c13a82790376 0x1f201ec74f0ede 0x1c7439b834100ea 0x9a406fc74f0ede)) (q (w 0x16ca072c03d0e9e 0x1ada082c07500e6 0x2bc099c7bb0176 0x26bc053843f0146) (w 0x3543d481050102 0x83c0ac87810276 0x153438e8737159e 0x39413b82250512))))) (q (q (q (q (w 0x20601e874f0ede 0x2bc01b81330f51 0x41405388650146 0x2b3c10784f90f02) (w 0x37c38e82690e6e 0x1e44210803d0e9e 0xf604087bd0052 0x2cc0af8587000d)) (q (w 0x1ef41ce81d9163a 0x81401480bd02c6 0x1cdc3c885b3020a 0x3ec07480f70e3a) (w 0x1e7c047826f04d6 0x20601e84f30e9e 0x1cdc2d980bd01c1 0x1d3c07b80f30e3a))) (q (q (w 0x153201ec081007a 0x6ec44681cb1112 0x252413c8a9d1302 0x108448780ff1506) (w 0x13a43de80290f22 0xf43da8737159e 0x2063a7871d0ae2 0x9e41c08ac71659)) (q (w 0x1e7c0408b3104ea 0x1ed439b84e90ede 0x20638e874f007a 0x127c053c3f308bd) (w 0x256c17985830976 0x1ec40c7826d045e 0x1ef41ce81e1034e 0xa456b8163047e)))) (q (q (q (w 0x3cc3c881050b66 0x20406e80fb01ee 0x1e7c38e873709d2 0xf43da874f0ede) (w 0x1cdc0b1841c8103 0x3cc13785b30e3a 0x1ed43a7879f01ee 0x772059c081007a)) (q (w 0x4141dd807d04d2 0x1d3c3cf820f040a 0x1ed427480b30102 0xf638e8737007a) (w 0x4aa03ec4e91401 0x56429440819402 0x9cc48f8af9137e 0x121457640b386aa))) (q (q (w 0x37e2c482db04e2 0x9dc21d81c9168d 0x120c29b40e593ee 0x7bc06f40ff82d6) (w 0x416111882681bf 0x77a099c0af145d 0x594018413580e2 0xac0fe414382c6)) (q (w 0x198c10483ba8057 0xa4355415f9642 0x2c2400941718d76 0xa9421941738a0e) (w 0x45c44641758552 0x6de2268b888367 0x6e65a185990a41 0x1d8a0e1c50f0879)))))) (q (q (q (q (q (w 0x201c01e41c99586 0x79608e8a988397 0x231a106c8ef0e71 0x70445881d90b12) (w 0x224091421380ea 0x23a403a80bd0426 0x9dc002820d0f42 0x8762108a828427)) (q (w 0x84c2e3820f0e71 0x243400a83808443 0x834110821313ce 0xe8a109c2790f42) (w 0x1c421b42218842 0x8fe2108a6c844b 0x108454180930b7d 0x93e01487528497))) (q (q (w 0x16240f681e902a5 0x9c62c487ce84d3 0x86a13ec35f0079 0x82401e421b8a1e) (w 0xa4e21c803c8413 0x10ea152c50f072d 0x146c01e42a98a1e 0xb3628f803c858f)) (q (w 0xf216fc50f06d9 0xd6c01e42f58a76 0xc86287836e8627 0xf2196c51d0079) (w 0x85401e42118422 0x6be28781ae842b 0xf2199c9030079 0x1f4401e43358946)))) (q (q (q (w 0xd26476803c8683 0xf21a8c6690079 0x143c4a9401d803a 0xd764aa803c86b7) (w 0x24321afc9ef0079 0x28e401e436d8a1e 0xde6426803c86df 0xf21bec3d10079)) (q (w 0x2c5c01e418b8316 0xeae493803c872f 0xf21d9c94b0079 0x2d5401e4107820e) (w 0xeee5a1803c8773 0x25d21decb490079 0x20d401e43c58a1e 0xfa62a1803c87a3))) (q (q (w 0x136a1fecb4b0079 0x143c4b943ff8a1e 0x101e2878a3e8803 0x29f2208c50f13b1) (w 0xc2c01e44138a1e 0x107e2878bc68617 0xf2214c50f0ed9 0x64401e4433891e)) (q (w 0x10de439803c8323 0xeda21cc50f1101 0x143c27243b78a1e 0x45628781148877) (w 0xf2170c2e10079 0x143c1c4443d959a 0x3d628780f48713 0xf21b2c50f06c9))))) (q (q (q (q (w 0x21401e40138026 0x114e5c6803c810b 0xf222ac98f0079 0x143c18e41098212) (w 0x12e287804a863b 0xf222fc50f16e9 0x143c231446791de 0x11b6287894888c7)) (q (w 0xf223bc5d50079 0x30c01e44798a42 0x123642e803c8187 0xd9a20ac4150079) (w 0x143c0fc43678a1e 0x123e2878a1483f3 0xf224cc9970079 0x125401e42818502))) (q (q (w 0x127e268803c892b 0xf2251c4cb0079 0x143c49744a789b2 0x12ce28789b88963) (w 0xf202dc50f00b5 0x143c26f40cf819e 0x12fe281803c896b 0xf2245c48b0079)) (q (w 0x185401e44c38c02 0x1326266803c898b 0xf20d5c1ab0079 0xc9c01e44cb8c22) (w 0xb5616a803c864f 0xf2032c0650079 0x143c06a431f863e 0xcae287832a81ab)))) (q (q (q (w 0xf21c1c50f0705 0x143c22041418282 0x86628782188883 0xf2151c2a30079) (w 0x2af401e40918122 0x2ce28780b2899b 0xf2072c50f01c9 0x5cc01e415f82be)) (q (w 0x6e60dc803c82e7 0x2ee201ec20d0079 0x4740f0420d8a1e 0x133e0b28589032e) (w 0x36c0bf81290069 0x8dc0458087000a 0xd404382ea806b 0x9645d6856b0436))) (q (q (w 0x23c4d28010806b 0x25e4123825704a6 0x2e05b800b048a 0x16d419683ad15f5) (w 0x74c28383bd06de 0x248c39540118626 0x374381801100be 0xd1c1d4815b02c6)) (q (w 0x3ec00288cb0966 0x108c01685630d9e 0xa439d40118006 0x1de4059402d8e56) (w 0x19fc534872a80bf 0x13b406e87330d86 0x1b3c07d8703159e 0x9bc1ac408b8846))))))) (q (q (q (q (q (q (w 0x23e12288b90446 0x7a40db83550059 0x9ac13781d900de 0xb414289e88167) (w 0x764139806f03d2 0xef402d8bb682b7 0xb44f48355150e 0x6320bfc0050006)) (q (w 0x64c136817f0066 0x98c059815b039a 0x13a42838491011e 0x1b3c07d84ed09de) (w 0x2fc04581290022 0xe82047c42300ea 0x2572059c55d08b2 0x2cc02d818d0ac2))) (q (q (w 0xb3c002835506f2 0x16c00383a70066 0xb41aa83790a4a 0x140e6819304da) (w 0x13bc27684e90a0e 0x8b428c80068067 0x764139806f03d2 0x13a436780fb0066)) (q (w 0x1d4206801109de 0x2fc0458129011e 0xcdc2b240338846 0x7a411681b7000e) (w 0xcc13781d900de 0x13bc27486cf081a 0x2fc04581290022 0x2b3c047842300ea)))) (q (q (q (w 0x108c41f40118fe6 0x3cc07b8a090067 0x190c017405b8022 0x1b8a017c58b03aa) (w 0x4401740338066 0x16c21180b90246 0x5ca017c0110066 0x43424d816f0af6)) (q (w 0x4413e8057170a 0x108c4228073001e 0x9dc13c878306da 0x4602d802f033e) (w 0x16c0178783005a 0x1a845b8873480df 0x105401e85550e62 0x16d4283800d135e))) (q (q (w 0x2c4007858b148e 0x29b400889e706da 0x1e0c211884500e6 0x67c13b806f0512) (w 0x4da007c05b005e 0x108c36788471086 0x68c1548a728023 0xf60d08722805f)) (q (w 0x140431580e50619 0x123c03b858107e6 0x47413a81df153e 0xbcc5368285022e) (w 0x53401e87330e46 0x63c274872f0292 0x27a201ec729069e 0x13a401e81df03de))))) (q (q (q (q (w 0x29b408e8193001e 0xb24520403d8e46 0x5541e9830d0e62 0x47439982f3007a) (w 0x29b40d087290236 0xf60c78723001e 0x1c4202dc50108d1 0x1d0a037c7210052)) (q (w 0x1744067408b849e 0x20b4473408f8502 0x2c61fd83af09fe 0x26542f984f51335) (w 0x1bfc179881b0592 0x2e619d892c8167 0x2fe3a5874d05e6 0x1c8c067c00f0e0d))) (q (q (w 0x11744ef83d681cb 0x1c8c3958419069e 0x28c4a1415b87e6 0x3ec1e4858b01da) (w 0x1c1c0ad88290842 0x208c40a80e50e52 0xfcc1bf84270c0e 0x1c8c1d487270e5e)) (q (w 0xd9c0ea85be81db 0x10841bb82190b16 0xc34059405780ae 0x1cd427787330e62) (w 0xea4536858b0746 0x277c40b40b3869e 0x29c40a982e507f6 0x2cc2c48117023a)))) (q (q (q (w 0x1c1c02b872b069e 0x1c8c1d4872f0e52 0x1b0c0768971019e 0x75412540578e46) (w 0x11b41bb836701db 0xe8c1b6858b1506 0x3ec072870702b7 0x15c01680e58842)) (q (w 0x3ec0ad40578e46 0xc0c399415b8842 0x205c16482f30e62 0x46c08e80b107f6) (w 0x56c395834f0166 0x1ca439c87230752 0x1c8c02b80cf0e0e 0x64c25a40578d86))) (q (q (w 0x7b409a40b393d2 0x170a09ac15d09de 0x11cc2ad415b843e 0xb74519416f8b96) (w 0x80c1b9881a82e7 0xf3a0bfc8230676 0x15c3918125019e 0xf424085c0819f)) (q (w 0x3a41c280e313ee 0xf1c39486a10e0e 0x1c8c14580cf12ca 0x1c9c39286e1005a) (w 0x1cac02b81030e5e 0x33c0728722819f 0x49400783cc819f 0xaec15a80570e46)))))) (q (q (q (q (q (w 0x54a02bc707019e 0x112424940cf9532 0x20418240e38572 0x162418183d30552) (w 0x20608d811d0846 0x2262072c0d30d45 0x65c15441259022 0x16240ef81db1226)) (q (w 0x65e0b2863b031b 0x162415784970391 0x28440d082a88393 0x21920e6c183171e) (w 0x1b6a0e9c82704de 0x73434f41d5903e 0x66c5548440839b 0x3fc49b82a9073e))) (q (q (w 0x108c210858902d6 0xa240298b0681ff 0x2cdc0b8869f01aa 0x1a9c0d981cd04be) (w 0x39621080e501a6 0x1a841c08b3d15a9 0x53435386af0d3e 0x3942c481710512)) (q (w 0x122459b416b8842 0xea455281b39392 0x6ce0d9856a839b 0xf340b9815d0d3d) (w 0x2bac2a48547166e 0x118210cc5890366 0x12a41cf84011426 0xa9415b84930552)))) (q (q (q (w 0x70e21185890386 0xe3c06e89ed0d31 0x8a40e1421b84ea 0x28c59186a08387) (w 0x1ad210fc6af05fe 0x70c239848507c6 0x87c1f9858300ee 0x29dc10d84070976)) (q (w 0xd3c35386af0432 0x5c40b586a90d56 0x1de210842301ca 0x172c37d85550a5d) (w 0x1fc30582cb1646 0x109c40b80b10146 0x29dc35c863d1246 0xd3c356869b0d5e))) (q (q (w 0x191a03fc3fb0d52 0x159418c86070a56 0x7340d98489084e 0x1a6459b83fb00fe) (w 0x5c403b828b050a 0x1aac354834f02d6 0x39421084230b12 0xb402b89c880ef)) (q (w 0x239c16183a513d2 0x1fe21386071046 0x11c457d89710059 0xab43298539085e) (w 0xcac16182c5074a 0x208c32588e70852 0xfcc394834f0aa6 0x2c61fb83f507f2))))) (q (q (q (q (w 0x2a3442d85230f71 0x4d4560416b8662 0xf1c18c84d715ee 0x7c21185890ad6) (w 0x2e520b8c33110f2 0x25c40b884830912 0x17ac21582bf02d6 0xfcc1fc80b10c0e)) (q (w 0x10842c4844f00fe 0x108c00f81330e52 0x12d4016407f90f2 0x4cc210807f0326) (w 0x4cc210872b003e 0x1524059407f803e 0x159c4de8421005a 0x7c099807f0752))) (q (q (w 0x37c15482da80ff 0x6dc08b8b308163 0xe1c51b40b3829a 0x160c210838f046a) (w 0x3dc1b640df850a 0x4cc210802c82d7 0x16c2f84171803e 0x37c10586e302ce)) (q (w 0x5c414280b30b02 0x2c4099816b0b12 0x16e1548423003e 0x24003816714d5) (w 0x47412d40b3800a 0x2cc5398afb0326 0x162415480e300b6 0x16e211801f0162)))) (q (q (q (w 0x3cc51881670815 0x68408589e70242 0x2c402d81eb02ea 0x5ac21184210b12) (w 0xaa202dc01f0266 0x1d422281670816 0x47420540b18b12 0x47453840b3803e)) (q (w 0x279c059815d15f6 0x6841ed813d01e6 0x7c21085891562 0x2ac08e80948167) (w 0xc140ae81c9026e 0x16c05880b30552 0x5ac211844f00fe 0x39403b801f0266))) (q (q (w 0x7c099872280b7 0x16e063805b01ca 0x28c203bc13d14e5 0x38a017c86b005e) (w 0x5dc160407f888e 0x4aa055c3cb08f6 0x63459d40b180b6 0x7140b2827103ea)) (q (w 0x162403f8a771306 0x162403f81968167 0x2a3c11180c881bf 0x16240b2866304e2) (w 0x22c5b7874c8193 0x6340d080c90c76 0x198c13880d510d6 0x108c03f842102ca)))))))) (q (q (q (q (q (q (q (w 0x21ac06440e38b12 0x108c2c4816501be 0xcc4278893d0193 0x93445687d681bf) (w 0x1c4438f82270516 0x396384869f00de 0x16c210842301c6 0x37e27980df0206)) (q (w 0x624030819d10c5 0x59433181df0192 0x181c42880e50b12 0x108c06f8ac10856) (w 0x37e081805b0842 0xe145d681bf0885 0x1bc3888709044e 0x2cc06f89830192))) (q (q (w 0x40c02d84210846 0x46c23540b18162 0x2ce2c48723023a 0x2c605887070162) (w 0x984560405780ae 0x11405540df8662 0x322022c64504c2 0x2bea055c66304ae)) (q (w 0x117c1548161128e 0xb0c239831912da 0x1c6c473836b1382 0x1c2403787110cfa) (w 0x11405588c10842 0x208c02b858900fe 0x37c1d4842b0c0e 0x16c21180b1079e)))) (q (q (q (w 0x16c1e780ab0e1e 0x11602b84230162 0x68402989070111 0xa406a8785086a) (w 0x1dd43a0870f02ca 0x108c03f84210e52 0x172029c0450b12 0x177202bc0bd0cb6)) (q (w 0x15c4138223099e 0x10d44358a4d0306 0x108c03f80d502ca 0xac202bc0450b12) (w 0x28c0bd81f701fe 0x19f41b5833d0672 0x1c2434f806f0e22 0x108402b81fb038a))) (q (q (w 0x14c022805b0846 0xc141b881fe80a7 0x78453882a9007a 0x45c08d81b507a6) (w 0x1c8c016872b023a 0x162402280530e0e 0x202022c4230842 0x9a40f886db0a4a)) (q (w 0x2cc1818117024e 0x1fc2108723005a 0x1c402d85890846 0x1c1c08d8045026a) (w 0x94c5978bcc80a7 0xba02bc07f04ae 0x2c02b8ad50006 0x108c0fc886b00fe))))) (q (q (q (q (w 0x1624029816503c2 0x412005c04500e2 0xaa40d18a4d15ae 0x7840a9800b085a) (w 0x4d443581f91402 0x108c03f816500e2 0x2e02980450b12 0x1c6419d801b044d)) (q (w 0x212c4a3871b0886 0x1c24022807901fe 0xdac36e870b00de 0x71443f84210e22) (w 0x6e02d800b0846 0x2c8c0b084ad0dd5 0x1fc00d8057087e 0x14c38485890846))) (q (q (w 0x6e005842100de 0x145c16184170c9d 0x1f8c217846f0402 0x197c0b08b8f0312) (w 0xac408d8b23111a 0x1c441a7836b0036 0x71443f870900de 0x1fc02d80530016)) (q (w 0x2e2c484210846 0x48c47380fb0e21 0x181c03080a31046 0xcec2f583071236) (w 0x117c1da82c30037 0x95c0b081890e3e 0x1c1c31a871b0e1e 0xbe069869f0016)))) (q (q (q (w 0x3cc12381690b89 0x2be4256888d0dd6 0x1c1c38a802f0cbe 0x182c0b7845e805f) (w 0x2c00d85eb0586 0x1c7c00dc24d076a 0x1a7c2568161087e 0xbc59180af0dd6)) (q (w 0x1c5438786350e36 0x1da017c00b0e0e 0xee27781a10076 0x162a022c4ef14e5) (w 0xbc029c4ef0016 0x106c17985cc805f 0x15e06e80f31082 0x1c6c38f801b0d3d))) (q (q (w 0x58449c8399015e 0x8342588af90246 0xaa423180fd0b7e 0x3ec38787150016) (w 0x6e017805300de 0xd2c4bc80270279 0x197c0b089630312 0x1bac5918123111a)) (q (w 0xc7438384eb0e2a 0x14c03780fb0036 0x51200dc00b005e 0xa342c0402f86b6) (w 0x1e2401487a3103e 0x16e225844d0296 0x13e401881110f41 0x1d1c567805b0842)))))) (q (q (q (q (q (w 0x197c2238449100a 0x53c0a8814b13d2 0x176210883c80b7 0xda415b837b0db1) (w 0x4a03bc08d072a 0x16c414401385be 0x3602d800c80ff 0x18da003c05b000d)) (q (w 0x16c171408180b6 0x23602d88d48113 0x2c62055c05b15f1 0x16c59140b180b6) (w 0x37e02d8b3a8193 0x212071c05b034d 0x16c0a9408580b6 0x3c602d80f081cb))) (q (q (w 0x109207ec05b0959 0x16c57d40ff80b6 0x41602d841c8207 0x1312085c05b042d) (w 0x16c264411180b6 0x49e02d83168243 0x57a09bc05b063d 0x16c067414580b6)) (q (w 0x33e060843680b7 0x3220a5c1ef03bd 0x209c0d481ab0456 0xd8a0a7c209029a) (w 0x1a9406980af01ce 0x1c2c39e82990762 0x12843b241518e4a 0x22bc4fa818f0342)))) (q (q (q (w 0xcf42f987690d06 0x5444ca838d0172 0x1cf43858acf0eaa 0xa7c150829d0536) (w 0x5740a541518e4a 0x2743a6414b89de 0x9dc26384b6813b 0x69418087f705f6)) (q (w 0x1b6036812282a7 0x3920aec2c30171 0x6841728a7113ce 0x16242f640e589da) (w 0x59e0ac8ba882bf 0x162401681e50775 0x59e12e801f02ce 0x95c0b084dd08dd))) (q (q (w 0xeea0b7c4890b12 0x1c1a0b8c4330b32 0x2041f38343026a 0x16240b983cd06fe) (w 0xbd406184cb116a 0x59c0b8817d04ae 0xd7c23b40818846 0x2042e841738846)) (q (w 0x1c1a040c4cb02e6 0x12a42c4825714f2 0x132c0b9808110c2 0x6440ed801c82ef) (w 0xddc43084a902ee 0x4240b98589056e 0x22d40408089026e 0xbd4061842302ce))))) (q (q (q (q (w 0x434148401d8996 0x57c25485810afe 0xeec12b870714f2 0x20400e83cd05d2) (w 0x162426582f502e6 0x59c0a381490846 0x1742040c02d003b 0x24410883fd05ae)) (q (w 0x74211808b06a2 0x108c0b7808104ae 0x27438d401d8102 0xe6c039845a8103) (w 0x19cc0058065099a 0x1c2427782b302ca 0x88c133409d8e46 0xe2061c24701a6))) (q (q (w 0x10ac213833d0bf2 0xf544c688230c0e 0x1fdc0d840398e92 0x1c4500815508ae) (w 0x181c215833d0d02 0x1d242f988230c42 0x42638484e90842 0x280411281630169)) (q (w 0x1c24274872300e2 0x16a4330812a826f 0x64091800101d6 0x1a04447806300c2) (w 0xe441a980a3026e 0xb243728109071a 0x1d0c0a884210e92 0x156c3e58b6680c7)))) (q (q (q (w 0x4263a8831b08ea 0x2a403c80c70255 0x16942d480eb00ce 0x1042b780010246) (w 0xd4c03080a30032 0x18141838acb0172 0x1d0c21080630102 0x1b9439182c90072)) (q (w 0x42000c1510e92 0x914019838901f2 0x108c1c18413040e 0x1c8c06088cd0042) (w 0xb9c20840118e12 0x36c0eb81cf006a 0x9641288087048a 0x210c3738bbd1366))) (q (q (w 0xe0c05a82250246 0x43f583a90e12 0x108439180110e82 0x443a080010b6e) (w 0xd412240398e46 0x2ef44d98259015e 0xea43f580390116 0x1c8c00887410002)) (q (w 0xc1c0f18a928003 0x2ef404080d10592 0x29ac40083f30e82 0x504239802101a6) (w 0xf445d6811105ea 0x133439f8709091a 0x21c417c40118e46 0x153c15584030bb6))))))) (q (q (q (q (q (q (w 0x640bf8203105e 0x181c30480410106 0x18142f580b9037a 0x544164833b060e) (w 0xe612c8ba8806b 0x1b943a08bbd0069 0xd604583d50ea6 0x840c5806b1019)) (q (w 0x1d32020c7090e46 0x104033c035047e 0xe438480110116 0x19c04540118e46) (w 0x23c51640418e12 0x1c2411f8a6b0112 0x19e39184cd0e7e 0x200423c850703c1))) (q (q (w 0x18145168061068e 0x19c0408487060e 0x22d4164804105ea 0x1c8c01c87090e82) (w 0x1d2400080110752 0x30401082448023 0x22a008c7230022 0x33c16680130242)) (q (w 0xa8c0198a290412 0x23340108423087a 0x4e39180010182 0x22c21080b50245) (w 0x82451682830322 0x2b5403981630486 0x1c8c000873f06a2 0x1fdc2e840338e12)))) (q (q (q (w 0x8f402083790322 0x1d24019811b015e 0x1c240b180130002 0x12ac04640338e46) (w 0x72c22982210986 0xde425f85d10a0e 0x94c11b8041145a 0x58c009803301a6)) (q (w 0x43a487090022 0xf842e840118e46 0x1f741f4895b08ea 0x1c8c12480d304ce) (w 0x4e3a880010e92 0x2fc0ee828f0171 0x28b450c81950102 0xd4456a82430412))) (q (q (w 0x1d0c04582c90026 0x47408d87410fd6 0x50c00a84230842 0x1cfc384815502c6) (w 0x1d4439180010e92 0x2f401840018022 0x91200ac11b0027 0x1d4400080150186)) (q (w 0x2192000c7230022 0x47408d8a2d029e 0x1fcc339809d00ca 0x1c2400084ef0e46) (w 0x4400586728023 0x2aec23740018002 0x28c040874114be 0x4cc0a28b2b030a))))) (q (q (q (q (w 0x3544b480ff145e 0x13bc0ac81470292 0x1c2409a86810e46 0x2b43a140118002) (w 0x2c1a7802f104e 0xa4c32d8741095e 0x29344b1802114f2 0x56439f8011086a)) (q (w 0x1c8c38484ef0002 0x14d41638568802b 0xedc5908b2b12be 0xdc412b8489074a) (w 0x43848723002a 0x10d40dc8040802b 0xedc1228a4d0182 0x56439f803904ae))) (q (q (w 0x1d2438487230002 0x297c4458080805f 0x30429f831b0e82 0x91452680a3015e) (w 0x1c8c00081590e7e 0x1d24019c7510e12 0x18c5b880808083 0x9243a88749069e)) (q (w 0x1c8c12a8a5f0d46 0x10401087410002 0x1a8c5b8875080cf 0x13a413f813880d7) (w 0x56439f875d0a7e 0x1e638487230002 0x133403c806b0101 0x92412a818300ce)))) (q (q (q (w 0x543a4802f0082 0x1c24391800102b2 0x13bc0358748802b 0x95c12a82490e12) (w 0x1b9a020c0010e46 0x77c03a8a8f099a 0x5640c180810082 0x19e38487230002)) (q (w 0xb0c32685e503f9 0x1d24022845f0bb2 0x19c56386810212 0x2a3c030807500e2) (w 0x297c0208a7903be 0x95401081830312 0x40ac873f04ae 0x10639180810e12))) (q (q (w 0x11bc00885350ad1 0x1a3c0c28065058e 0x198c5958439017a 0x5642778a2f1642) (w 0x4638487230002 0x443a4802f0065 0x5600a80410023 0x12bc17082db00c5)) (q (w 0x108405a83f107da 0x297c3a0808b07aa 0x95c12a802116de 0x1e40d680050022) (w 0x543ae853f03de 0x40a387090e46 0x2b1c0498246800b 0x1d7429f81ef00f2)))))) (q (q (q (q (q (w 0x1c8c00081590e7e 0xca008c0050e12 0x141a380110082 0x10d40b88034802b) (w 0xedc1228a4d0182 0x1cfc3a480150072 0x204384800102b2 0xd1c00880410e46)) (q (w 0xb342734015800a 0x13bc5908b2b0872 0xd1c0088041002a 0x1c240008159000a) (w 0xc2c03740018e46 0x66424a80fd0466 0xecc2338b2102c2 0x118407b84990422))) (q (q (w 0x1600082a70092 0xdc25e8883081d 0x1c6441e87210d82 0x13c13d85150cc6) (w 0xa2414381c1063a 0xc841b280f5029a 0x3dc002801b0016 0xa9c02484610006)) (q (w 0x9341f740058002 0x19ac34f871f0b96 0x20f420480af006e 0x10ec38c83f30d82) (w 0x1c8418e82fd01e2 0x11840cc80fd00de 0x51c0058005041e 0x1c3c38680010036)))) (q (q (q (w 0x3f42df806e8023 0x4412186eb0332 0x46000801b028e 0x5606a84350075) (w 0x40088a9d02ca 0x287c0cc81028023 0x171425380f70466 0xe5c1218b2102c2)) (q (w 0xee410883b306a2 0x1600080050022 0x108400286350101 0x40b080fd00de) (w 0xecc00586348023 0x1404080010022 0x1bac43d84608023 0x46000870d0022))) (q (q (w 0x2a740b280150289 0x400280810022 0x12c092871e800b 0xf1438c83eb0102) (w 0x71c360834707e6 0x150433e827b0382 0x15f407a80f10ab2 0x1fc40378721009e)) (q (w 0x66408a816901fa 0x80419a8461028e 0x2f4456f80c9048a 0xe2c06088cd001e) (w 0xbb2002c001000a 0x4ac1e187f501b2 0x43c0868a1b00fe 0xd8407a81470302))))) (q (q (q (q (w 0x942be85c502da 0x45427087f10046 0x2f4456f8245064e 0x304466800f0846) (w 0x4600280010716 0x4210843b1079 0x1594178871e802b 0x19f41e2833f0af2)) (q (w 0x6940308069009e 0x1812011c001073e 0x8c091801f038a 0x1c640d288a50102) (w 0x54388834f0c92 0x1c5c008870f0592 0x80400080f7035e 0x7e001800511ca))) (q (q (w 0x4400f801500dd 0x17d40e28390802b 0x1c6421884570c46 0x28c057823d05ae) (w 0xc0b68181002a 0x4438782c90002 0x560aa80050e2e 0xf1200fc05d0001)) (q (w 0x66c269841f1736 0xa241a786490e32 0x80400f806f0e22 0x17141218ab50162) (w 0x40aa80150dd6 0x1438b80110e1e 0x8e0d288a4802b 0x1f6c38884210061)))) (q (q (q (w 0xfbc39080230e32 0x17bc41188910cae 0x9341da80810722 0x2bc100869f0176) (w 0x90438f80a3017a 0x5421f8245149a 0xb243868001035e 0x1438b80110e1e)) (q (w 0xc4408688f4802b 0x119c2e880550756 0x51c07b83410086 0xc9c1ae85c5094e) (w 0x8e0028001072e 0x962f98a050e21 0x20f2017c3e50e21 0xce00080fb041a))) (q (q (w 0x27a00ac0150045 0x140008015016e 0x19241a7875a802b 0x8442e685d3043a) (w 0x1d8c0ba81550402 0x90c00482a70eae 0x140738363048a 0x400a8a9d0022)) (q (w 0x115c42f847c8013 0x87416484310eb6 0x16c456a85cd0666 0x28c54e834d120e) (w 0x15c42e88155017a 0x2411e8001002a 0x540008295000a 0x1d9a008c009047a))))))))) (q (q (q (q (q (q (q (w 0xccc164834f0462 0x241c2d88ad507b6 0x3ec420865b069a 0x55400880dd01ee) (w 0x400a8a9d000a 0x202008c009017a 0x2b942d881050176 0x3dc13783c1120e)) (q (w 0x28c00a8a9d000a 0x421f8009017a 0x1d6a011c0110482 0x1d9c10e8431152e) (w 0x16c425c8a61054e 0x5454e8a23120e 0x2405780bd0146 0x41d981af087e))) (q (q (w 0x441208201000a 0xc410940358046 0x8c01a819f00a2 0x140008011087e) (w 0x1600480bd002a 0x24423e885700ad 0x47c32d88410816 0x8405180bd0476)) (q (w 0x407d80f7000a 0xfc052815a8013 0xe4c3ed85110032 0x2084132832f1406) (w 0x17fc2fe85e5115e 0x15c1a782f30862 0x2104096869d0b9a 0xb2400080f301ee)))) (q (q (q (w 0xfc1a2401182a2 0x280c3ed832f0a22 0xd3c16482f30862 0x84359401582a2) (w 0x5200cc00501a6 0x17f42f288af04ca 0x8c420d812f0bfe 0x561a782c905e6)) (q (w 0x5436980191475 0x4400b80e901ba 0x3dc22781af07b6 0x14069800101f6) (w 0xbcc1fd86d2802b 0x17bc2fd83dd07b2 0x3741a7801508fa 0x113c0d783db01d2))) (q (q (w 0x5600080fb01ee 0xc3c09884c10629 0x163c09f805905ee 0xb640ab85bb0aa2) (w 0x5e404c809b012e 0x334065845708a2 0x16442f28621115e 0x2f2c2fb85f31042)) (q (w 0x54421882c9089e 0x140698bc08033 0x16f2011c00101f6 0x24b430382f70f8e) (w 0x10c437880170856 0x1a22018c1510f1a 0xc419e86ef00fa 0x64052816300ea))))) (q (q (q (q (w 0x1b34355878d0046 0x5c00a86f10f0e 0x9240d783db0022 0x3ec07b800501a6) (w 0xb24227800101d2 0x4410880e08023 0x2832004c0010012 0xb4c38f8081076a)) (q (w 0x174422a8af7165e 0xd24048815502fa 0x1a7c164844f0042 0x4037800501a6) (w 0x34c01081c48023 0x5e51d8015800a 0x1bac38886c10022 0x3ec07b80dd0012))) (q (q (w 0x1b02004c00101d2 0x3ec06e8711002e 0x2622008c00101d2 0x1e943c586d105e6) (w 0x2f403a839d03a6 0x407480fb01ba 0x3dc02985b0802f 0x2eba00cc00101e6)) (q (w 0x2f403a801703a6 0x34c00080110032 0x1c5a008c009000a 0x196c1a480e102d2) (w 0x441088091027a 0x3dc00280210012 0x2600080f301f6 0x63c2c180a71405)))) (q (q (q (w 0x38c0f08285045e 0x7a451240118002 0x26bc0ec805f04ce 0x384102826f04d6) (w 0x1dec218801109d2 0x74c1a487850efa 0x1d40b18029073a 0x1c3c40589070eea)) (q (w 0x3ec07980e90012 0x8400080dd01ee 0x3ba004c00501a6 0x2f403a8123111a) (w 0x2400280010006 0x5e4bc880a8023 0x4400080e7012a 0x6600280210e1e))) (q (q (w 0x6405b82390579 0x443ab80090002 0x6600280210e1e 0x640398907002d) (w 0x84000870f0022 0x2413c4017800a 0x1d5c00c80730f92 0x8438780110002)) (q (w 0x74400b4023800a 0x8438780190046 0x133424f4017800a 0x66000819f0022) (w 0x1bcc011c2f30b9d 0xa9c21882c9043a 0x2409c85cd0b62 0x14c5ed818f002e)))))) (q (q (q (q (q (w 0x6840cf801100c2 0x2018c0190002 0xd60048005111a 0x16c412b80bb0b8d) (w 0x20405180b715ca 0x37c2c484e90246 0xc400d803501c6 0x440c9819f0032)) (q (w 0x2400280210002 0x4c0914019802e 0x1b02009c0090b12 0x1c44217838f0d1a) (w 0x14010809100de 0x13f400082d70e32 0x1c7c1da80130036 0x66402a800d04ae))) (q (q (w 0x223405186eb0472 0x8400085890246 0x1a7c0c780170012 0x2302009c00501a6) (w 0x127425d82970a1a 0x17cc03d859f115e 0xb541c889090bee 0x6240c3848b0586)) (q (w 0x28c13d800d0306 0x128c24c842f111a 0x84124801b14e6 0x140c780170012) (w 0x11c0cc80030026 0x6400081a50e32 0x195c3e386168007 0x11d4051855b0946)))) (q (q (q (w 0x1412480010176 0xc600b83b50012 0x7c1ff84310049 0x5c00480010946) (w 0x280c56840258e2e 0x236429583ab0862 0x17cc41188af0cae 0xb2401280a30722)) (q (w 0xed400187170ba2 0x1a7c0c780170492 0x1c64009800501a6 0xe00c8001034a) (w 0x1c7c12b82530019 0x1400081990006 0x49c38c40038032 0x6bc30280250102))) (q (q (w 0x2c1a781c50e2e 0x48c446806f0e22 0xc37584a3003e 0x34c01080010026) (w 0x63c00b8009000a 0x195c45140038032 0xffc18488230102 0x5c002824900de)) (q (w 0xd1c2ac400d8e2e 0x208c197881b05de 0x1c841f7865710a2 0x3418380810612) (w 0x95c0c181890e3e 0x1a7c124819b0cbe 0x4251800501a6 0x5c38b82c90012))))) (q (q (q (q (w 0x1c44210820c8027 0x1c64218802312f2 0x1840c780050042 0xc02686eb0946) (w 0xb2400480010032 0x95c38f4023802e 0x66c009865f076a 0x5c00087170046)) (q (w 0x18400280d30d3e 0x64001804d0dd6 0x20042af845e8027 0x83409c806f004e) (w 0x2c4bc8b630336 0x1c3400280210036 0xc02686eb0946 0xe00480010032))) (q (q (w 0x4001888d0025 0x202001c009000a 0x20f403083070fee 0x1c7c1da800d0842) (w 0x197c1ab82570306 0xb24069869f08ce 0x8e444680170e2e 0x4004800304f2)) (q (w 0x2304374400d800a 0x1f24197806d0bd2 0x1bc0a982ef00c2 0x129414483c50246) (w 0x9ec00681c71706 0x92413c82770472 0x119c0d7870d000a 0xb2400480010006)))) (q (q (q (w 0xf92006c0170e2e 0x41068711002a 0x5c00480050042 0xa2403740138e32) (w 0x24000842104ee 0x540098122802b 0x4e004800108ce 0x84000820d005d)) (q (w 0x1c6400b8009000a 0x1c4419883be802b 0x542c484210a16 0x1bfa00ac01700c2) (w 0x48c3888589110e 0xc40408015003e 0x95c0c1871f076a 0x814009865f06ae))) (q (q (w 0x119c00b8979048e 0x1a7c00080090006 0x1c6438b800501a6 0x9e4000400d801a) (w 0x5614482768027 0x5403789670419 0x3400d800b0246 0x84009820f0472)) (q (w 0x14004800308ce 0x4ec019400d8002 0x16fc45d820f0472 0x119c00280210842) (w 0x3400480010006 0x1dc412b80aa802b 0x16c438280310512 0x5d43b380530052))))))) (q (q (q (q (q (q (w 0x2043e4869d0de6 0x83c11c810501ce 0x14069827904ee 0x24000800308ce) (w 0xe00a800d0022 0x8ec11b80110201 0x2400080050006 0x42a28274801b)) (q (w 0xc11b817d0012 0x42a008c00d000a 0x44037890f0376 0xc11b800d0026) (w 0xe00080050012 0x1ca411280a303e5 0x8fc39a80fb001e 0x42c584ef0e62))) (q (q (w 0x1600187070842 0x7c2ac80a301ad 0xf7c194806105de 0x101431c88511046) (w 0xb2411f8735067e 0x10842c584ef0e62 0x4383800f0e52 0x1435040098006)) (q (w 0x299a002c0030252 0x5ac236802b00c2 0x20ac2b583d108e6 0x1cc416480fb0752) (w 0x1ca4210858b09de 0x12f439d81e7001e 0x1cd4002867f0012 0x8843998001047e)))) (q (q (q (w 0x3600180d30e0e 0x2b2c03080a3003d 0x8fc39a800d060e 0x162c27787310592) (w 0x1c1c00787290842 0x203a006c0030002 0x3ec422883d01da 0x1084000858b0442)) (q (w 0x41a008c0030e0e 0x2ec236873908ca 0x440518323018a 0x12f439d800d0d42) (w 0x1433f80090976 0x1ccc39a84ef0e62 0x3ec110823f0b16 0x1c1c00787290842))) (q (q (w 0xca2002c0030002 0x179431088af064a 0x1cd4186847d0be6 0x39439982f314da) (w 0xb2439581130232 0x46c2c584ef0e62 0x1c1c0078729000a 0x11e2004c0030002)) (q (w 0x141c536800f00ee 0xb408d858b09de 0xc3838001000a 0x20ac560891a801b) (w 0x4605d86a10252 0xb24004800d0e72 0x162c39a84ef0e62 0x3c394811b14da))))) (q (q (q (q (w 0x2600080030e0e 0xb2439c80110e69 0x4383800f0e52 0x16c285400d8006) (w 0x19fc19883bd03e2 0x39457181bd0ba2 0x29b408e81171056 0x1cc400684e91432)) (q (w 0xb4383800f0e52 0x460008003000a 0x4e04282d103a9 0xb4383863f022e) (w 0x560018001000a 0x2a6439a815d08dd 0xf4c179801503de 0x20ac08e80b30e66))) (q (q (w 0x44277863f036a 0x143958707001e 0x4600480010006 0x1c1c31f801d0029) (w 0x4a00bc003000a 0x1c1c0008117003a 0x4e0018005005a 0x11dc10a89fd1215)) (q (w 0x162c2e8837d08f2 0x5c00983a314da 0x3c393801105ea 0xc002802d0e0e) (w 0x2d7432940118002 0x224429c8329061e 0x17cc2f783750bca 0x2a24164847d07ca)))) (q (q (q (w 0x13bc1798731061a 0x29b42c587330e6a 0xb42b6872d0746 0x1ca4008834f0012) (w 0x1cac0008707001e 0x260a88003000a 0x22bc4e589b70801 0x29642f983f308fe)) (q (w 0x1ccc164847d05e6 0x2c0728731061a 0x154c004811d022e 0x1cac383800f0e52) (w 0x40018005005a 0xf413c40098022 0xc3454b800d0402 0x2c41580e50e62))) (q (q (w 0x3c394811d022e 0x14016872b0e0e 0x2400880010006 0x3427787308023) (w 0x240088a6d0b16 0x20aa004c0030e0e 0x40018707001e 0x1cc416480b8801b)) (q (w 0x1ccc39a84ef05e6 0x461d18a6d0b16 0x1cac383800f0e52 0x340018001000a) (w 0xef42848006802f 0x27d4500803d012a 0x24b439a833d0cfe 0x1cc42e882c90172)))))) (q (q (q (q (w 0x24051800f0e52 0xbcc2c48a71001a 0x45c08e80e50e66 0x40168707002e) (w 0x1e00180050e56 0x52c2378ac1130d 0x2cc1e98a9903da 0xbcc003801b002a)) (q (w 0x45c0728a710e66 0x3400b8589023a 0x143958707001e 0x2405180010006) (w 0xfcc23f8584800f 0x1bfc16480a10976 0x2c399873105e6 0x47408b801301ca))) (q (q (w 0x1cac383800f0e52 0x40018005005a 0x3c3948011000e 0xc002872b0e0e) (w 0x34c2b340098002 0xec433d86a10a56 0x1cc448584770676 0x1ccc39a850709de)) (q (w 0x1ca41d18a6d0b16 0xb43958707001e 0x1c0008003000a 0x15aa005c0090752) (w 0x1a840698b3f00b6 0x47408b8a710762 0x241d4800b0b12 0x1ca4002802d000e)))) (w 0x40018707001e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h48 h55 h59 h61 h79 h80 h95 h96 h112 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872408 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1235,Z2339,Z3739⟩,⟨(R u1 Z420 1),Z1520,Z2673,(R Z3902 u29 29)⟩,⟨Z669,Z1898,Z2898,Z4012⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128),Z4121⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1303 18),(R u127 (R u79 Z2424 79) 127),Z3789⟩,⟨(R Z511 u66 66),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3923 u27 27)⟩,⟨(R u79 Z765 79),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),(R Z4033 u23 23)⟩,⟨Z1064,(R Z2219 u123 123),Z3341,Z4150⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u79 Z557 79),(R u98 (R Z1745 u66 66) 98),Z2763,(R Z3943 u23 23)⟩,⟨(R u82 Z901 82),(R u48 Z2031 48),Z2997,(R Z4054 u29 29)⟩,⟨(R u82 Z1113 82),Z2257,Z3553,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R Z1442 u96 96),Z2633,Z3866⟩,⟨Z627,(R u98 Z1829 98),Z2804,(R Z3983 u27 27)⟩,⟨Z952,Z2103,Z3113,Z4091⟩,⟨(R Z1181 u95 95),Z2304,Z3682,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1265,Z2361,Z3759⟩,⟨(R u65 Z443 65),Z1535,Z2682,Z3908⟩,⟨(R u80 Z701 80),(R Z1904 u103 103),(R Z2909 u128 128),(R (R Z4018 u23 23) u29 29)⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),(R u127 Z3260 127),Z4126⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3803⟩,⟨(R (R Z533 u15 15) u27 27),(R u98 (R u65 Z1695 65) 98),Z2733,Z3929⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),(R Z4039 u27 27)⟩,⟨Z1071,Z2223,Z3427,Z4155⟩⟩,⟨⟨(R u65 Z227 65),Z1394,(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨Z569,(R u39 Z1763 39),Z2778,Z3948⟩,⟨(R u82 Z907 82),Z2065,Z3004,(R Z4059 u29 29)⟩,⟨Z1156,Z2269,Z3615,Z1156⟩⟩,⟨⟨(R u79 Z328 79),Z1478,(R Z2642 u123 123),Z3875⟩,⟨(R u79 Z647 79),(R u98 Z1839 98),(R u127 Z2841 127),Z3990⟩,⟨Z963,Z2112,(R Z3121 u123 123),Z4095⟩,⟨Z1211,Z2315,Z3688,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1274,Z2365,Z3763⟩,⟨(R u65 Z450 65),(R Z1547 u96 96),Z2694,Z3914⟩,⟨Z722,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),(R Z4024 u23 23)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2195 u47 47) u59 59),Z3321,Z4130⟩⟩,⟨⟨Z141,(R u82 Z1331 82),Z2499,Z3810⟩,⟨(R u79 Z545 79),(R u98 Z1731 98),(R Z2747 u125 125),Z3934⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,Z2971,(R Z4044 u27 27)⟩,⟨(R u18 Z1077 18),(R u48 Z2230 48),Z3458,Z4159⟩⟩,⟨⟨(R u65 Z237 65),Z1423,(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨(R u80 Z598 80),Z1792,Z2787,Z3955⟩,⟨(R u82 Z914 82),Z2077,Z3017,(R Z4063 u29 29)⟩,⟨Z1167,(R Z2274 u112 112),Z3633,Z1167⟩⟩,⟨⟨(R u79 Z334 79),(R Z1494 u95 95),(R Z2646 u123 123),Z3879⟩,⟨Z654,(R u39 Z1854 39),(R Z2855 u103 103),Z3997⟩,⟨(R u18 Z972 18),Z2117,(R (R Z3198 u61 61) u64 64),Z4100⟩,⟨Z1218,(R Z2328 u125 125),Z3719,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1285,(R Z2377 u112 112),Z3774⟩,⟨Z471,Z1659,Z2700,Z3918⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1936 98),Z2946,(R Z4029 u23 23)⟩,⟨Z1057,Z2205,Z3328,Z4144⟩⟩,⟨⟨(R Z193 u66 66),Z1370,Z2525,Z3826⟩,⟨(R u79 Z551 79),(R u98 Z1737 98),(R Z2752 u125 125),Z3938⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2017 39),Z2991,(R Z4048 u27 27)⟩,⟨(R u82 Z1103 82),(R u48 Z2240 48),Z3496,Z4164⟩⟩,⟨⟨Z255,Z1430,Z2621,Z3859⟩,⟨Z611,(R u34 Z1815 34),Z2794,Z3959⟩,⟨Z948,Z2091,(R (R Z3094 u59 59) u64 64),Z4083⟩,⟨(R Z1176 u95 95),(R (R Z2299 u47 47) u61 61),Z3641,(R Z1176 u95 95)⟩⟩,⟨⟨Z353,(R (R Z1499 u95 95) u125 125),Z2654,Z3898⟩,⟨(R u79 Z659 79),Z1877,(R (R Z2881 u55 55) u64 64),Z4005⟩,⟨(R u18 Z986 18),(R u98 Z2148 98),Z3221,Z4117⟩,⟨(R Z1230 u96 96),(R u48 Z2332 48),Z3733,(R Z1230 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1256 u27 27) u29 29),(R u48 Z2341 48),Z3741⟩,⟨(R u1 Z421 1),Z1532,Z2678,Z3904⟩,⟨Z671,(R Z1899 u103 103),(R Z2906 u128 128),Z4014⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),(R (R Z3226 u125 125) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R u127 (R u79 Z2427 79) 127),Z3791⟩,⟨Z512,(R u98 (R u65 Z1689 65) 98),Z2727,(R Z3924 u29 29)⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),(R (R Z4034 u27 27) u29 29)⟩,⟨Z1065,(R Z2220 u123 123),Z3384,Z4152⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨Z558,Z1746,Z2767,(R Z3944 u27 27)⟩,⟨(R u82 Z902 82),(R (R Z2059 u103 103) u112 112),Z2998,(R Z4055 u29 29)⟩,⟨(R u82 Z1115 82),Z2258,Z3559,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 Z304 39),(R Z1443 u96 96),Z2636,Z3868⟩,⟨(R (R Z639 u15 15) u29 29),(R u98 Z1836 98),Z2805,(R Z3984 u27 27)⟩,⟨Z960,Z2106,(R (R Z3118 u123 123) u128 128),Z4092⟩,⟨Z1182,Z2307,Z3683,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1267,Z2362,Z3760⟩,⟨(R u65 Z446 65),Z1536,Z2690,Z3911⟩,⟨Z707,Z1905,(R Z2910 u128 128),(R Z4020 u23 23)⟩,⟨(R u82 Z1012 82),Z2170,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4127⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1325 82),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3806⟩,⟨(R u79 Z539 79),(R u34 Z1723 34),Z2738,Z3930⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2965,(R Z4040 u27 27)⟩,⟨Z1072,(R u48 Z2224 48),Z3439,Z4156⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1412 32),(R u98 (R u82 Z2586 82) 98),Z3837⟩,⟨(R Z588 u16 16),(R u39 Z1764 39),Z2781,Z3950⟩,⟨(R u82 Z909 82),Z2070,Z3013,(R Z4060 u29 29)⟩,⟨Z1158,(R Z2270 u112 112),Z3619,Z1158⟩⟩,⟨⟨Z329,Z1479,Z2643,Z3876⟩,⟨(R u79 Z648 79),(R u98 Z1841 98),(R u127 Z2843 127),Z3991⟩,⟨Z964,Z2114,(R (R Z3122 u123 123) u128 128),Z4096⟩,⟨Z1212,(R Z2323 u125 125),Z3706,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1277,Z2374,Z3764⟩,⟨(R u65 Z452 65),(R Z1552 u96 96),Z2696,Z3915⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),(R Z4026 u23 23)⟩,⟨Z1051,(R (R Z2196 u47 47) u59 59),Z3323,Z4131⟩⟩,⟨⟨Z173,(R u82 Z1332 82),Z2511,Z3813⟩,⟨Z546,(R u98 Z1732 98),(R Z2748 u125 125),Z3935⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 (R u39 Z2013 39) 48),Z2972,(R Z4045 u27 27)⟩,⟨(R u18 Z1083 18),Z2232,Z3488,Z4161⟩⟩,⟨⟨(R u65 Z238 65),Z1424,(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨(R u80 Z603 80),(R Z1793 u103 103),Z2788,Z3956⟩,⟨(R u82 (R Z916 u66 66) 82),Z2080,Z3071,(R Z4064 u29 29)⟩,⟨Z1168,(R Z2275 u112 112),Z3635,Z1168⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1495 u95 95) u125 125),Z2647,Z3881⟩,⟨(R u79 Z656 79),(R u39 Z1866 39),Z2859,Z3998⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64),Z4102⟩,⟨Z1224,Z2329,Z3721,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1286,(R Z2378 u112 112),Z3784⟩,⟨Z472,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨(R u80 (R u79 Z757 79) 80),(R u98 Z1937 98),Z2947,(R Z4030 u23 23)⟩,⟨Z1058,Z2207,Z3333,Z4146⟩⟩,⟨⟨Z194,Z1375,Z2537,Z3827⟩,⟨Z554,(R u98 Z1739 98),Z2753,Z3939⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 (R u39 Z2019 39) 48),Z2992,(R Z4049 u27 27)⟩,⟨(R u82 Z1107 82),(R u48 Z2242 48),Z3500,Z4165⟩⟩,⟨⟨Z276,Z1436,Z2623,Z3860⟩,⟨Z615,(R u98 Z1826 98),Z2795,Z3960⟩,⟨Z949,Z2093,(R (R Z3096 u59 59) u64 64),Z4084⟩,⟨(R Z1177 u95 95),(R (R Z2300 u47 47) u61 61),Z3670,(R Z1177 u95 95)⟩⟩,⟨⟨Z402,Z1500,Z2655,Z3899⟩,⟨(R u79 Z660 79),Z1886,(R (R Z2883 u55 55) u64 64),Z4006⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3222,Z4118⟩,⟨(R Z1232 u96 96),(R u48 Z2333 48),Z3735,(R Z1232 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1262,(R u48 Z2342 48),Z3756⟩,⟨(R u1 Z424 1),Z1533,Z2680,Z3905⟩,⟨(R Z694 u16 16),(R Z1900 u103 103),(R Z2907 u128 128),Z4016⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128),Z4123⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3799⟩,⟨Z516,(R u98 (R u65 Z1692 65) 98),Z2729,Z3926⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),(R Z4036 u27 27)⟩,⟨Z1069,(R Z2221 u123 123),Z3385,Z4153⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨Z562,(R u39 Z1751 39),Z2768,(R Z3945 u29 29)⟩,⟨(R u82 Z903 82),(R (R Z2062 u103 103) u112 112),Z3001,(R Z4057 u29 29)⟩,⟨(R u82 Z1119 82),Z2259,Z3582,(R u82 Z1119 82)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1445 u96 96),Z2639,Z3873⟩,⟨(R u79 Z645 79),(R u98 Z1837 98),(R u127 Z2834 127),(R Z3985 u29 29)⟩,⟨Z961,Z2109,(R (R Z3119 u123 123) u128 128),Z4093⟩,⟨(R u32 Z1199 32),Z2309,Z3684,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1268,Z2363,Z3761⟩,⟨(R u65 Z447 65),Z1545,Z2691,Z3912⟩,⟨(R u80 Z713 80),(R u34 Z1906 34),(R Z2911 u128 128),(R Z4021 u23 23)⟩,⟨Z1021,(R (R Z2191 u47 47) u59 59),Z3317,Z4128⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1328 82),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3808⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),Z2739,Z3932⟩,⟨Z830,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2966,(R Z4042 u27 27)⟩,⟨Z1074,(R u48 Z2228 48),Z3445,Z4157⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1413 32),(R u98 (R u82 Z2587 82) 98),Z3839⟩,⟨(R Z590 u16 16),(R u39 Z1765 39),Z2782,Z3951⟩,⟨(R u82 Z910 82),Z2074,Z3015,(R Z4061 u29 29)⟩,⟨Z1159,(R Z2271 u112 112),Z3620,Z1159⟩⟩,⟨⟨(R u79 Z331 79),Z1481,(R Z2644 u123 123),Z3877⟩,⟨Z650,Z1850,(R u127 Z2847 127),Z3992⟩,⟨Z966,Z2115,Z3177,Z4097⟩,⟨Z1214,(R Z2325 u125 125),Z3716,Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1280,Z2375,Z3765⟩,⟨Z455,(R u32 (R u31 Z1607 31) 32),Z2697,Z3916⟩,⟨(R u80 (R u79 Z752 79) 80),Z1929,(R (R Z2935 u59 59) u61 61),(R Z4027 u23 23)⟩,⟨Z1052,Z2200,Z3325,Z4132⟩⟩,⟨⟨(R Z190 u66 66),Z1337,Z2512,Z3816⟩,⟨Z548,(R u98 Z1735 98),(R Z2750 u125 125),Z3936⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2014 39),Z2977,(R Z4046 u27 27)⟩,⟨(R u18 Z1089 18),Z2233,Z3489,Z4162⟩⟩,⟨⟨(R u65 Z239 65),Z1428,(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u80 Z608 80),(R Z1794 u103 103),Z2789,Z3957⟩,⟨Z917,Z2083,(R (R Z3092 u59 59) u64 64),Z4081⟩,⟨Z1171,Z2276,Z3637,Z1171⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1496 u95 95) u125 125),Z2652,Z3895⟩,⟨(R u79 Z657 79),(R u39 Z1867 39),Z2871,Z4003⟩,⟨(R u18 Z981 18),(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64),Z4114⟩,⟨Z1227,(R u48 Z2330 48),Z3722,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1288,(R Z2379 u112 112),Z3786⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨(R u80 (R u79 Z759 79) 80),(R u98 Z1942 98),Z2948,(R Z4031 u23 23)⟩,⟨Z1059,Z2214,Z3335,Z4147⟩⟩,⟨⟨(R u1 Z205 1),Z1381,Z2538,Z3828⟩,⟨(R u79 Z555 79),(R u98 Z1740 98),Z2755,Z3941⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 (R u39 Z2020 39) 48),Z2994,(R Z4051 u29 29)⟩,⟨(R u82 Z1108 82),Z2252,Z3505,Z4166⟩⟩,⟨⟨Z281,Z1440,Z2626,Z3861⟩,⟨Z618,(R u98 Z1827 98),Z2801,(R Z3981 u23 23)⟩,⟨Z950,Z2096,Z3111,Z4089⟩,⟨(R Z1179 u95 95),(R (R Z2302 u47 47) u61 61),Z3674,(R Z1179 u95 95)⟩⟩,⟨⟨Z406,(R u32 Z1516 32),Z2664,(R Z3900 u23 23)⟩,⟨Z663,Z1887,(R (R Z2884 u55 55) u64 64),Z4008⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),Z3223,Z4119⟩,⟨(R Z1233 u96 96),Z2335,Z3737,(R Z1233 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1264,(R u48 Z2345 48),Z3758⟩,⟨(R u65 Z440 65),Z1534,Z2681,Z3907⟩,⟨(R u80 Z699 80),(R Z1901 u103 103),Z2908,(R (R Z4017 u23 23) u27 27)⟩,⟨(R u82 Z1010 82),(R u98 Z2161 98),(R Z3229 u128 128),Z4125⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1322 82),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3801⟩,⟨Z521,(R u98 (R u65 Z1694 65) 98),Z2730,Z3927⟩,⟨(R u80 (R u79 Z805 79) 80),Z1955,(R Z2962 u123 123),(R Z4037 u27 27)⟩,⟨Z1070,(R Z2222 u123 123),Z3390,Z4154⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3833⟩,⟨Z565,(R u39 Z1752 39),Z2776,Z3947⟩,⟨(R u82 Z906 82),Z2064,Z3003,(R Z4058 u29 29)⟩,⟨(R u82 Z1120 82),Z2265,Z3613,(R u82 Z1120 82)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R Z1446 u96 96),(R Z2641 u123 123),Z3874⟩,⟨(R u79 Z646 79),(R u98 Z1838 98),(R u127 Z2837 127),(R Z3986 u29 29)⟩,⟨Z962,Z2111,(R (R Z3120 u123 123) u128 128),Z4094⟩,⟨(R u32 Z1202 32),Z2313,Z3686,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1273,Z2364,Z3762⟩,⟨(R u65 Z449 65),Z1546,Z2693,Z3913⟩,⟨Z716,(R u34 Z1910 34),Z2912,(R Z4023 u23 23)⟩,⟨Z1023,(R (R Z2193 u47 47) u59 59),Z3319,Z4129⟩⟩,⟨⟨Z139,(R u82 Z1329 82),Z2488,Z3809⟩,⟨(R u79 Z544 79),(R u98 Z1730 98),Z2745,Z3933⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2968,(R Z4043 u27 27)⟩,⟨Z1076,(R u48 Z2229 48),Z3449,Z4158⟩⟩,⟨⟨(R u65 Z233 65),(R Z1418 u27 27),Z2594,Z3840⟩,⟨(R u80 Z597 80),Z1781,Z2783,Z3954⟩,⟨(R u82 Z912 82),Z2076,Z3016,(R Z4062 u29 29)⟩,⟨Z1161,(R Z2272 u112 112),Z3632,Z1161⟩⟩,⟨⟨Z332,Z1490,(R Z2645 u123 123),Z3878⟩,⟨Z652,Z1852,(R u127 Z2850 127),Z3996⟩,⟨Z967,Z2116,Z3194,Z4098⟩,⟨Z1215,(R Z2326 u125 125),Z3718,Z1215⟩⟩⟩,⟨⟨⟨Z88,Z1282,(R Z2376 u112 112),Z3773⟩,⟨Z460,(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2699,Z3917⟩,⟨(R u80 (R u79 Z754 79) 80),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),(R Z4028 u23 23)⟩,⟨Z1053,Z2201,Z3327,Z4142⟩⟩,⟨⟨(R Z191 u66 66),Z1369,Z2513,Z3823⟩,⟨(R u79 Z550 79),(R u98 Z1736 98),(R Z2751 u125 125),Z3937⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 (R u39 Z2016 39) 48),Z2978,(R Z4047 u27 27)⟩,⟨(R u18 Z1094 18),(R u48 Z2235 48),Z3495,Z4163⟩⟩,⟨⟨Z244,Z1429,(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u80 Z610 80),(R Z1795 u103 103),Z2793,Z3958⟩,⟨(R (R Z938 u23 23) u27 27),Z2089,(R (R Z3093 u59 59) u64 64),Z4082⟩,⟨Z1174,(R (R Z2297 u47 47) u61 61),Z3639,Z1174⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z1497 u95 95) u125 125),Z2653,Z3896⟩,⟨(R u79 Z658 79),(R u39 Z1868 39),(R (R Z2880 u55 55) u64 64),Z4004⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),(R (R Z3201 u61 61) u64 64),Z4116⟩,⟨(R Z1229 u96 96),(R u48 Z2331 48),Z3724,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1297 18),(R u127 Z2420 127),Z3787⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),(R Z3922 u23 23)⟩,⟨(R u79 Z761 79),(R u98 Z1943 98),Z2958,(R Z4032 u23 23)⟩,⟨Z1063,(R Z2217 u123 123),Z3339,Z4148⟩⟩,⟨⟨(R u1 Z206 1),(R Z1388 u95 95),Z2539,Z3829⟩,⟨(R u79 Z556 79),(R u98 Z1742 98),Z2762,Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2021 39),Z2995,(R Z4052 u29 29)⟩,⟨(R u82 Z1109 82),Z2253,Z3524,Z4167⟩⟩,⟨⟨(R Z296 u66 66),(R Z1441 u96 96),Z2632,Z3863⟩,⟨Z625,(R u98 Z1828 98),Z2802,(R Z3982 u23 23)⟩,⟨Z951,Z2102,Z3112,Z4090⟩,⟨(R Z1180 u95 95),Z2303,Z3680,(R Z1180 u95 95)⟩⟩,⟨⟨(R u1 Z417 1),Z1519,Z2665,(R Z3901 u27 27)⟩,⟨Z664,Z1888,Z2891,Z4010⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128),Z4120⟩,⟨(R Z1234 u96 96),Z2337,Z3738,(R Z1234 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
