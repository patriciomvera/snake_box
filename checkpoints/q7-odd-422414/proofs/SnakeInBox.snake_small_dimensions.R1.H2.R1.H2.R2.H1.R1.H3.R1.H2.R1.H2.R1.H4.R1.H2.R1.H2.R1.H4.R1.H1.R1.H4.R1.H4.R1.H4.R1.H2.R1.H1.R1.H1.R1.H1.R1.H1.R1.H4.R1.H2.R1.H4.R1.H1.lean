import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524493969) (lf 108807751488355205353373736) (lf 126454307012636)) (node (lf 113811198697607) (lf 1531963) (lf 2039991) (lf 119859250413626)) (node (lf 120409073868939) (lf 50033081294923) (lf 3277107) (lf 16913309820)) (node (lf 11879653543) (lf 2040009) (lf 3506547) (lf 11879653543))) (node (node (lf 4765048839) (lf 63225610002451) (lf 130307900334283) (lf 14362001443)) (node (lf 3422773267) (lf 16980074653) (lf 2072701) (lf 15435874371)) (node (lf 1288081172622163990) (lf 7315497035) (lf 3547567) (lf 1288081172622163990)) (node (lf 90067113590792198824411146) (lf 1794205) (lf 3408255) (lf 90067113590792198824411146))) (node (node (lf 1812062219) (lf 1515701) (lf 139104127639725) (lf 100067235512366)) (node (lf 47830433718279) (lf 1728707) (lf 3260675) (lf 128656685744206)) (node (lf 10773348927599370633250) (lf 113813011087502) (lf 3539287) (lf 10773348927599370633250)) (node (lf 11879686315) (lf 133606435250403) (lf 15369109520) (lf 11879686315))) (node (node (lf 1140973575) (lf 31339772715033) (lf 1666395641519816786) (lf 12214362166)) (node (lf 1946378251) (lf 98530627489893313900199942) (lf 3490079) (lf 126458467762266)) (node (lf 56628540137479) (lf 1089990970954113218) (lf 3539303) (lf 56628540137479)) (node (lf 97318524477583) (lf 57731273252903) (lf 15369175064) (lf 97318524477583)))) (node (node (node (lf 1597575) (lf 11879686289) (lf 136905372803273) (lf 136349911810076)) (node (lf 3288473613) (lf 172627285327898) (lf 1892567) (lf 128655343566906)) (node (lf 981886983818403978) (lf 120410416455883) (lf 3424567) (lf 136354877866086)) (node (lf 12416589993) (lf 136353804779672) (lf 3424633) (lf 12416589993))) (node (node (lf 11208351879) (lf 92487031319405306755432466) (lf 129758144512170) (lf 15435874339)) (node (lf 14161240211) (lf 2072749) (lf 208915800236148) (lf 16107724912)) (node (lf 2214830105) (lf 1679563) (lf 3211591) (lf 2214830105)) (node (lf 129205167038635) (lf 138553096503452) (lf 3539327) (lf 129205167038635))) (node (node (lf 13624254603) (lf 31339772796967) (lf 1974385) (lf 113261375242286)) (node (lf 47832446984211) (lf 1679555) (lf 3449251) (lf 138552290541646)) (node (lf 1876137) (lf 7583948877) (lf 3490139) (lf 1876137)) (node (lf 15906250925) (lf 1876069) (lf 133050571571216) (lf 15906250925))) (node (node (lf 43433863553039) (lf 66524279021593) (lf 16309313715) (lf 119858981978166)) (node (lf 50029725442059) (lf 127008023109831) (lf 3309861) (lf 136354072559706)) (node (lf 96218610196615) (lf 47834326425623) (lf 3342697) (lf 96218610196615)) (node (lf 96768768688270) (lf 1612345298024710182) (lf 133051108442136) (lf 96768768688270)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 9150666052578913616040) (lf 12214255651)) (node (lf 792713258540826760) (lf 12550758555) (lf 2039929) (lf 138550948364346)) (node (lf 1286293) (lf 120410416439435) (lf 3309881) (lf 136355146301546)) (node (lf 15637881001) (lf 1558297154224209946) (lf 3219847) (lf 15637881001))) (node (node (lf 7305658333200028598407) (lf 133603213631667) (lf 68727060930667) (lf 16107044899)) (node (lf 29139004497941) (lf 1507504) (lf 1056863) (lf 16644595832)) (node (lf 319523) (lf 15906480269) (lf 3457359) (lf 319523)) (node (lf 129205167022219) (lf 6376054863) (lf 95667175669776) (lf 129205167022219))) (node (node (lf 11476885643) (lf 1396146674501828630) (lf 16175169768) (lf 15369355310)) (node (lf 118207768879251) (lf 125358017413314) (lf 3383707) (lf 126458199326806)) (node (lf 1026919682631073954) (lf 50033618231379) (lf 3162467) (lf 1026919682631073954)) (node (lf 1433647) (lf 958565) (lf 10939990040) (lf 1433647))) (node (node (lf 5301723143) (lf 12416639145) (lf 68727597867123) (lf 131953610063926)) (node (lf 3959644171) (lf 598087) (lf 3326247) (lf 15705350250)) (node (lf 6715398561535624495238) (lf 12617996332616565440534) (lf 3285391) (lf 6715398561535624495238)) (node (lf 26941189365777) (lf 15504007335) (lf 95667980976156) (lf 26941189365777)))) (node (node (node (lf 1543626759) (lf 32439284441139) (lf 1630362445917470794) (lf 1597475)) (node (lf 96766755176584) (lf 1532061) (lf 1693423836756607032) (lf 14631329882)) (node (lf 6375612443) (lf 8634004080183119200394) (lf 3473723) (lf 138554572243056)) (node (lf 58827026571307) (lf 14698504347) (lf 3441021) (lf 58827026571307))) (node (node (lf 92919001391241) (lf 1482805) (lf 68727060930605) (lf 16643981347)) (node (lf 1677910035) (lf 680003) (lf 8658034801) (lf 119860592590926)) (node (lf 1368227) (lf 12322848423038629232654) (lf 3408215) (lf 1368227)) (node (lf 8633913991695749628042) (lf 63229100089443) (lf 113259361976336) (lf 8633913991695749628042))) (node (node (lf 15944059559947) (lf 828762948696850582) (lf 132506990739632) (lf 133052584837166)) (node (lf 12416393353) (lf 56630687948871) (lf 3490077) (lf 136353804124246)) (node (lf 56628540153895) (lf 63228026183699) (lf 3359079) (lf 56628540153895)) (node (lf 1360113478899417102) (lf 2007269) (lf 13087473688) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 12416524441) (lf 1135043461982748852) (lf 12482797626)) (node (lf 120407060603027) (lf 1908937) (lf 3440943) (lf 16242221170)) (node (lf 7046766631) (lf 14430134471) (lf 3482023) (lf 7046766631)) (node (lf 62125695672337) (lf 66528037642343) (lf 113260167282716) (lf 62125695672337))))) (node (node (node (node (lf 1138823) (lf 132503030849705) (lf 136905372803303) (lf 128653330300956)) (node (lf 783705509597364358) (lf 32439015923739) (lf 1990887) (lf 12483076154)) (node (lf 837755303000948874) (lf 58829979639883) (lf 3309875) (lf 128658296356966)) (node (lf 12416524455) (lf 1646745) (lf 3539315) (lf 12416524455))) (node (node (lf 79187223900077411688054791) (lf 63225878437907) (lf 130307900334251) (lf 14362632278)) (node (lf 5570453523) (lf 1482909) (lf 70926889558125) (lf 15436636262)) (node (lf 1288081172622163982) (lf 5167996941) (lf 3178821) (lf 1288081172622163982)) (node (lf 90068884532266470469812234) (lf 2072781) (lf 3441023) (lf 90068884532266470469812234))) (node (node (lf 5033287691) (lf 1482901) (lf 139104396091597) (lf 102266258800686)) (node (lf 47832447000599) (lf 1859779) (lf 3293443) (lf 131955220676686)) (node (lf 1417379) (lf 13893189774) (lf 3359067) (lf 1417379)) (node (lf 1417387) (lf 8634112179769926238370) (lf 126453501706256) (lf 1417387))) (node (node (lf 25839664226311) (lf 66524279136297) (lf 1666395641519816754) (lf 13087719478)) (node (lf 3959660571) (lf 118211393167559) (lf 3522847) (lf 128657491050586)) (node (lf 88858040197222780681601030) (lf 981902380672499858) (lf 3178857) (lf 88858040197222780681601030)) (node (lf 96218744414351) (lf 1612345848116297798) (lf 126454038577176) (lf 96218744414351)))) (node (node (node (lf 1204363) (lf 16174686381) (lf 136905372803241) (lf 138548935098396)) (node (lf 3288473609) (lf 1414162721943142426) (lf 1892535) (lf 131953878499386)) (node (lf 1286173) (lf 129206509478091) (lf 3506487) (lf 138553901154406)) (node (lf 11879653513) (lf 50033349713947) (lf 3449251) (lf 11879653513))) (node (node (lf 13355835527) (lf 102816619602099) (lf 129758144315562) (lf 15436374118)) (node (lf 14161436819) (lf 2072733) (lf 208915800236140) (lf 16241279043)) (node (lf 2214830097) (lf 15906480331) (lf 3260747) (lf 2214830097)) (node (lf 102816082649227) (lf 6376087639) (lf 83572547584016) (lf 102816082649227))) (node (node (lf 10403045515) (lf 31339772698647) (lf 70926084153393) (lf 117659421818926)) (node (lf 3691175943) (lf 1679561) (lf 3482023) (lf 119861129461846)) (node (lf 1482925) (lf 7583948873) (lf 3539291) (lf 1482925)) (node (lf 1417357) (lf 827491) (lf 136349106503696) (lf 1417357))) (node (node (lf 3154239499) (lf 11511025036863824265240) (lf 16309182643) (lf 15369420854)) (node (lf 50031738724379) (lf 118211393151111) (lf 3326245) (lf 138553095848026)) (node (lf 127005338443943) (lf 1540282755446358086) (lf 3359083) (lf 127005338443943)) (node (lf 96768768655502) (lf 15638257891) (lf 136349643374616) (lf 96768768655502)))) (node (node (node (lf 1597587) (lf 16174686353) (lf 1925227) (lf 12215148598)) (node (lf 792713258540826760) (lf 102816283967642) (lf 66528306077753) (lf 13826023502)) (node (lf 1286285) (lf 129206509461643) (lf 3359035) (lf 138554169589866)) (node (lf 15637749897) (lf 12765570287405265141786) (lf 3375485) (lf 15637749897))) (node (node (lf 13745036271623) (lf 133603213598867) (lf 62129722712109) (lf 16107462768)) (node (lf 46731190542357) (lf 1597507) (lf 25636634718) (lf 16912449603)) (node (lf 352291) (lf 1695823) (lf 3490127) (lf 352291)) (node (lf 6862972516324592599178) (lf 778327) (lf 100065222246416) (lf 6862972516324592599178))) (node (node (lf 13624369291) (lf 1396146674501730326) (lf 132506990739632) (lf 126455514972206)) (node (lf 1253401) (lf 1630279) (lf 3522823) (lf 128657222615126)) (node (lf 1368103) (lf 63228026200147) (lf 3260771) (lf 1368103)) (node (lf 26941189349415) (lf 1876195) (lf 95667712540696) (lf 26941189349415))) (node (node (lf 5301985295) (lf 12416639129) (lf 68727329415221) (lf 133053121708086)) (node (lf 6107127819) (lf 7047028807) (lf 3162411) (lf 16107044965)) (node (lf 8486322021408760414342) (lf 14430134471) (lf 3375473) (lf 8486322021408760414342)) (node (lf 62125695688749) (lf 15503777959) (lf 100066027552796) (lf 62125695688749)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 1630362445917470762) (lf 1597603)) (node (lf 1812127763) (lf 2072763) (lf 1693423836756508728) (lf 1876035)) (node (lf 1812127759) (lf 8634058123378647646346) (lf 3506491) (lf 136355683172466)) (node (lf 32438747488267) (lf 120410617757850) (lf 3539325) (lf 32438747488267))) (node (node (lf 110512261177481) (lf 3825639475) (lf 139104396091627) (lf 16644333688)) (node (lf 1677910023) (lf 811075) (lf 3162371) (lf 13825253454)) (node (lf 1400995) (lf 113813078204559) (lf 3424599) (lf 1400995)) (node (lf 3288703019) (lf 106993846205060452603936802) (lf 117657408552976) (lf 3288703019))) (node (node (lf 24740957921293) (lf 1515577) (lf 1990771) (lf 136351119769646)) (node (lf 828746454143238280) (lf 47834057990151) (lf 3408159) (lf 138552827412566)) (node (lf 30239724199943) (lf 102158438002440724053245970) (lf 3408231) (lf 30239724199943)) (node (lf 1360113478899384334) (lf 1892455) (lf 113259898847256) (lf 1360113478899384334))) (node (node (lf 113809185431687) (lf 16711622825) (lf 2040051) (lf 13087752250)) (node (lf 102814874558603) (lf 1646729) (lf 3457327) (lf 16643981413)) (node (lf 3825606697) (lf 1761481) (lf 3359091) (lf 3825606697)) (node (lf 11879702701) (lf 66527500754985) (lf 117658213859356) (lf 11879702701))))) (node (node (node (node (lf 1204359) (lf 11879702673) (lf 132506789404873) (lf 131951865233436)) (node (lf 927820697673220230) (lf 172627285393450) (lf 1990871) (lf 15369453626)) (node (lf 981870491076804746) (lf 50033081278475) (lf 3359031) (lf 131956831289446)) (node (lf 11342766217) (lf 2039961) (lf 3375481) (lf 11342766217))) (node (node (lf 9597689991) (lf 92484965266054652776169490) (lf 129207851638955) (lf 14631067738)) (node (lf 12013707411) (lf 2072757) (lf 1711438235534524524) (lf 15705071722)) (node (lf 1288081172622131214) (lf 893005) (lf 3260741) (lf 1288081172622131214)) (node (lf 102816082665643) (lf 1679517) (lf 3473791) (lf 102816082665643))) (node (node (lf 2885902347) (lf 2007221) (lf 9298226494919463764140) (lf 11677491246)) (node (lf 3691175955) (lf 11953940565911115726914) (lf 3326211) (lf 133054732320846)) (node (lf 1417385) (lf 13893157006) (lf 3391835) (lf 1417385)) (node (lf 15906218155) (lf 8929260084949279064226) (lf 128652524994576) (lf 15906218155))) (node (node (lf 3154255887) (lf 66524279136281) (lf 1666395090623021106) (lf 113261912113206)) (node (lf 6107144219) (lf 127007486189767) (lf 3178789) (lf 131956025983066)) (node (lf 88859811084653856798556166) (lf 1089988771729391762) (lf 3211625) (lf 88859811084653856798556166)) (node (lf 792729753094504590) (lf 1612345848116297766) (lf 128653061865496) (lf 792729753094504590)))) (node (node (node (lf 1335435) (lf 11879653521) (lf 132506789159081) (lf 11677319203)) (node (lf 82208726765350394861289480) (lf 12550824107) (lf 1761463) (lf 133053390143546)) (node (lf 1279039888305635348) (lf 129207314784459) (lf 3522871) (lf 131957099724906)) (node (lf 15637815465) (lf 1558297154224275530) (lf 3539321) (lf 15637815465))) (node (node (lf 11208417415) (lf 102816485367955) (lf 129207784521898) (lf 15704342563)) (node (lf 7748434236364146507923) (lf 1135009372759752860) (lf 2072821) (lf 16241942642)) (node (lf 2214797329) (lf 1941709) (lf 3342667) (lf 2214797329)) (node (lf 129205167055019) (lf 6376087631) (lf 85771570872336) (lf 129205167055019))) (node (node (lf 11476787339) (lf 30239992635415) (lf 13577380161132188991536) (lf 119858445107246)) (node (lf 5838659591) (lf 1876169) (lf 3514795) (lf 14362124374)) (node (lf 1876141) (lf 7583948817) (lf 3318163) (lf 1876141)) (node (lf 1941677) (lf 860261) (lf 138548129792016) (lf 1941677))) (node (node (lf 5301723147) (lf 11511308765289616048152) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 3959644179) (lf 8486466154191170060422) (lf 3211559) (lf 15435874405)) (node (lf 100617059360903) (lf 1540282755446358038) (lf 3391851) (lf 100617059360903)) (node (lf 96218677297294) (lf 15638257863) (lf 138548666662936) (lf 96218677297294)))) (node (node (node (lf 873787397950750854) (lf 8855234388183685070992) (lf 59930565173291) (lf 12482723875)) (node (lf 96766755192972) (lf 1532085) (lf 1693423836756607080) (lf 14362001475)) (node (lf 2214813719) (lf 129207314768011) (lf 3391803) (lf 133057014022256)) (node (lf 1400875) (lf 14698569931) (lf 3391869) (lf 1400875))) (node (node (lf 84122371432583) (lf 8929061901273753084066) (lf 68726792478765) (lf 16241279011)) (node (lf 86321931657363) (lf 581699) (lf 8658067577) (lf 16913031292)) (node (lf 417827) (lf 5302214727) (lf 3162451) (lf 417827)) (node (lf 8633859947400709554314) (lf 778319) (lf 102264245534736) (lf 8633859947400709554314))) (node (node (lf 13624500363) (lf 1396146124410372118) (lf 16175169712) (lf 128654538260526)) (node (lf 31337759301641) (lf 47834058006599) (lf 3490065) (lf 131955757547606)) (node (lf 30239724216359) (lf 63228026216531) (lf 3309923) (lf 30239724216359)) (node (lf 25841409253391) (lf 1908965) (lf 100065759117336) (lf 25841409253391))) (node (node (lf 96216999387275) (lf 12416622745) (lf 68727597867093) (lf 136351656640566)) (node (lf 6107389979) (lf 1646791) (lf 3309867) (lf 16108003440)) (node (lf 1384489) (lf 1761491) (lf 3408241) (lf 1384489)) (node (lf 62125695688745) (lf 1044962122311188646) (lf 102265050841116) (lf 62125695688745)))) (node (node (node (lf 4764852231) (lf 32439284424723) (lf 1630362445917274154) (lf 13825064995)) (node (lf 3422740499) (lf 16980074677) (lf 2040041) (lf 1597541)) (node (lf 1288047087359016974) (lf 1679437) (lf 3522875) (lf 138554706460786)) (node (lf 58827831894059) (lf 1794253) (lf 3359103) (lf 58827831894059))) (node (node (lf 900812294115631238) (lf 7852204085) (lf 132507057873101) (lf 16912449571)) (node (lf 3691192343) (lf 1630403) (lf 3187075) (lf 15369617486)) (node (lf 1466531) (lf 13893189830) (lf 3473751) (lf 1466531)) (node (lf 7315234859) (lf 106994141352965631956762658) (lf 119856431841296) (lf 7315234859))) (node (node (lf 918828892453707914) (lf 31339772813337) (lf 64329148555315) (lf 138550143057966)) (node (lf 1269787) (lf 56630151012359) (lf 3440927) (lf 14630559834)) (node (lf 56628540203047) (lf 120410953375891) (lf 3424615) (lf 56628540203047)) (node (lf 1360112928808026126) (lf 57731273482311) (lf 117657945423896) (lf 1360112928808026126))) (node (node (lf 113811198713999) (lf 16711622809) (lf 2040039) (lf 113262180548666)) (node (lf 120409073885339) (lf 15638012041) (lf 3506479) (lf 16644874360)) (node (lf 7046832169) (lf 2040023) (lf 3391859) (lf 7046832169)) (node (lf 132503030849709) (lf 66528037642313) (lf 119857237147676) (lf 132503030849709))))) (node (node (node (node (lf 1335431) (lf 16174686383) (lf 132506789404841) (lf 133051376877596)) (node (lf 927837190347636870) (lf 172627285393434) (lf 1990839) (lf 126456320278586)) (node (lf 981886983818403986) (lf 99740291179273090748661770) (lf 3408183) (lf 133056342933606)) (node (lf 15637749927) (lf 16711753881) (lf 3408249) (lf 15637749927))) (node (node (lf 11208302727) (lf 92487031301390908245950482) (lf 129758144512202) (lf 1876003)) (node (lf 12013723795) (lf 1417373) (lf 1711438235534524524) (lf 16107044931)) (node (lf 1288081172219478030) (lf 630797) (lf 3293509) (lf 1288081172219478030)) (node (lf 129204361732267) (lf 2072733) (lf 3506559) (lf 129204361732267))) (node (node (lf 9597722763) (lf 1499191) (lf 9298240007367613317292) (lf 13087653934)) (node (lf 5838659603) (lf 1646787) (lf 3350935) (lf 136353267253326)) (node (lf 1482921) (lf 113813011087502) (lf 3440987) (lf 1482921)) (node (lf 1450157) (lf 8929278099347788546210) (lf 131951059927056) (lf 1450157))) (node (node (lf 5301739535) (lf 66524279119897) (lf 16309313747) (lf 117659958689846)) (node (lf 50029725442067) (lf 113812943986823) (lf 3195173) (lf 133055537627226)) (node (lf 100617059377319) (lf 1761367) (lf 3309929) (lf 100617059377319)) (node (lf 96768768688294) (lf 1612345848116068390) (lf 131951596797976) (lf 96768768688294)))) (node (node (node (lf 1597579) (lf 16174686377) (lf 9150634525732254580904) (lf 11678277678)) (node (lf 97316511015049) (lf 12550824091) (lf 1117025763931635894) (lf 136351925076026)) (node (lf 1279039888305635340) (lf 129207314800843) (lf 3211577) (lf 133056611369066)) (node (lf 12416524425) (lf 1558297154224275482) (lf 3187075) (lf 12416524425))) (node (node (lf 13356032135) (lf 102816619585683) (lf 1941613) (lf 15704809578)) (node (lf 15944596496403) (lf 1515697) (lf 2072813) (lf 16643981379)) (node (lf 18143888220177) (lf 1679501) (lf 3440975) (lf 18143888220177)) (node (lf 129204361715851) (lf 778331) (lf 10939924496) (lf 129204361715851))) (node (node (lf 13624270987) (lf 1396146674501828646) (lf 132507057856689) (lf 11677769774)) (node (lf 5838921751) (lf 1876173) (lf 3547567) (lf 15369683030)) (node (lf 1876149) (lf 1728595) (lf 3514795) (lf 1876149)) (node (lf 15906218125) (lf 893029) (lf 85772107743256) (lf 15906218125))) (node (node (lf 3154239495) (lf 12416639157) (lf 2007157) (lf 128655075131446)) (node (lf 6107127827) (lf 1646665) (lf 3309863) (lf 15436914790)) (node (lf 127005338427527) (lf 1540282755446259734) (lf 3457387) (lf 127005338427527)) (node (lf 1450033) (lf 15504007367) (lf 10940022812) (lf 1450033)))) (node (node (node (lf 1105927) (lf 1466419) (lf 59930564976683) (lf 12483584058)) (node (lf 96766755192968) (lf 1532077) (lf 13872528070710125199416) (lf 14362894422)) (node (lf 2214813711) (lf 8043708269824413548682) (lf 3440955) (lf 136355548954736)) (node (lf 32438747504683) (lf 14698569883) (lf 3416479) (lf 32438747504683))) (node (node (lf 92918464454791) (lf 8929043885775664726162) (lf 68727060930637) (lf 16241680498)) (node (lf 1237015) (lf 614467) (lf 8658067569) (lf 117661569302606)) (node (lf 811043) (lf 43435743043599) (lf 3359063) (lf 811043)) (node (lf 8633913990596238000266) (lf 1859683) (lf 13087408144) (lf 8633913990596238000266))) (node (node (lf 7453250302387237781643) (lf 12282290327) (lf 16175136944) (lf 131953073193006)) (node (lf 101715094462601) (lf 56630687899719) (lf 3391773) (lf 133055269191766)) (node (lf 56628003282983) (lf 50033618214931) (lf 3342691) (lf 56628003282983)) (node (lf 1360113478899417126) (lf 1941733) (lf 102264782405656) (lf 1360113478899417126))) (node (node (lf 113809185431691) (lf 16711622837) (lf 68727597867061) (lf 138550679928886)) (node (lf 102814874558611) (lf 15638012103) (lf 3408175) (lf 16241279077)) (node (lf 3825541159) (lf 1761479) (lf 3441009) (lf 3825541159)) (node (lf 62125695688721) (lf 1908841) (lf 13087506460) (lf 62125695688721)))) (node (node (node (lf 4764917767) (lf 63225878470707) (lf 1630361895557480490) (lf 13825761358)) (node (lf 5570224147) (lf 16980074669) (lf 2039993) (lf 1876163)) (node (lf 10551960966120767406094) (lf 630859) (lf 3350935) (lf 138555109113976)) (node (lf 58827026554891) (lf 2072795) (lf 3383707) (lf 58827026554891))) (node (node (lf 900812294652502150) (lf 1482931) (lf 132507057873069) (lf 16912769148)) (node (lf 5838675991) (lf 1663171) (lf 3195139) (lf 126457662455886)) (node (lf 1859747) (lf 113813011087502) (lf 3490135) (lf 1859747)) (node (lf 7315267629) (lf 106994141370980030466244642) (lf 9664503824) (lf 7315267629))) (node (node (lf 1171471) (lf 66524279136309) (lf 64329148424243) (lf 102266795671606)) (node (lf 1946378259) (lf 56630687883271) (lf 3473695) (lf 15369715802)) (node (lf 56628003266567) (lf 133605361344659) (lf 3457383) (lf 56628003266567)) (node (lf 97318524510351) (lf 57731273482279) (lf 119856968712216) (lf 97318524510351))) (node (node (lf 113811198697611) (lf 9150418326558640242840) (lf 2040023) (lf 117660227125306)) (node (lf 120409073868947) (lf 1663051) (lf 3522863) (lf 16912449637)) (node (lf 7046897705) (lf 1761433) (lf 3424627) (lf 7046897705)) (node (lf 11879702697) (lf 66528037642281) (lf 15369207836) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c86098813707c9 0x1562391c06503b1 0x162c27c45598b3e 0xd0a393c55d0e4b) (w 0x3d40904729809a 0x1cb602680828e57 0x1622397c07d0685 0x162c2bb47318b16)) (q (w 0xfe424a45778b12 0x1b8407a86868b13 0x13442ce84b28e67 0x1cde02f83428e6b) (w 0x144a2cec59f0b39 0x153427445138b3e 0x149e16281410a4e 0xfa439cc4cb0abd))) (q (q (w 0x16762ce85848e77 0x1cfe2c4873d8966 0x109a3a0c585092d 0xcf23a1c2bf0586) (w 0xc2c1a1474585d2 0x138e26784e28e8f 0x135203dc07b0689 0x6b40f644d58a9e)) (q (w 0x1d2e0ae81d68e93 0x13343a6c5a70965 0x15e426f474f89c2 0xb4c1a2475189f6) (w 0x1d5607a81228ea7 0x523abc19d03b1 0x129a3acc13d0466 0x1d44091475b88ee)))) (q (q (q (w 0x1d7e21d84508ebb 0x1a423b0c43b084d 0x523b1c2ab0532 0x164a3b2c6970c46) (w 0x15e429844d189a2 0x1d9e10782b08a63 0x1422299c54f0a65 0x167c2a144c98992)) (q (w 0x1da6266851a8a87 0x136c3b5c5970a29 0x1da63b485488edb 0x189634c86250029) (w 0x522a1c5430b25 0x523b7c63f0d6a 0x12ca30bc67b0c2e 0xe8c16845a38b46))) (q (q (w 0x13ea3b9c3830ee3 0x2c08344cb8996 0xecc36d41078212 0x1dd61d986b68213) (w 0x40e00780130205 0x14123bac3b50ee9 0x133428545058b3e 0x1de627082530eef)) (q (w 0x137429dc58b0a75 0x14da3bec36f0ef7 0x1dfe2c285378b3e 0x9523c0c4c909b9) (w 0x523c1c4e10eee 0x1692309c6630c26 0x12cc27d87858af2 0x13fa3c3c1db09f7))))) (q (q (q (q (w 0x15040ed84ff899e 0x14be29d852e8f13 0x13823c5c5970b29 0x7fc0a844cd899a) (w 0x1b3c311864b052a 0x19da3c6c1c70cfe 0x1e3e331866b0ee6 0x18fc32e81fb02a1)) (q (w 0x1df408f47918e02 0x1e440ff865c8f27 0x1b3c31181508f23 0x1c0431f81508c47) (w 0x50426384ea8c7f 0x13ae3b58506898f 0x1e5e12a8795850e 0x15123ccc3c10851))) (q (q (w 0x1e7629c879b8b2e 0x196a3cfc2e90689 0x12dc25a8717040e 0x1b5420186d08f43) (w 0x142639285088f47 0x1c962f684b70bcd 0xd1419e804f0105 0x1e9e15e82ec8f4b)) (q (w 0xb423d4c3b30d9d 0xcf43d5c2bf0652 0x1df63be81248f5b 0xca41ce810700ad) (w 0xecc1d786ca80af 0x1ec61d986968f5f 0x1b623d9c3af0dd1 0x191c00a47b58766)))) (q (q (q (w 0x187c00a460f8c1e 0x6ac0f4461f8d26 0x76c3a881248f6f 0x1a1c07186008f73) (w 0x169e2a785a68f77 0x1d3c09244e189c2 0x1efe17c84568f7b 0x16142b5c59f0ad5)) (q (w 0x1f0e1fb84568f83 0x9fa3e2c19d0511 0x15fa3e3c1450296 0x1f2628b857f8b16) (w 0x115a2cfc59f0af5 0xbac1a247cb8322 0xaf415f833c8f9b 0x19a40ae86e08f9f))) (q (q (w 0x1f4e2cb85068fa3 0xde619e83790735 0xab2268c4d10af5 0x161424d457b8482) (w 0x10c422a86d48fab 0x121438a47d7885e 0xf5c22247d98daa 0x122424287068fb7)) (q (w 0x1b4424186d68fbb 0x1e2c2c347dd8fba 0x142628481dc8fbf 0x12ea3f0c1c30369) (w 0x427287e38b1e 0x6640cf87e58282 0x1fa62cb857c8fcf 0x1b623f5c2fb0079)))))) (q (q (q (q (q (w 0x1b423f6c7090912 0x1fb63f6847d08fe 0x10623f7c40b08ad 0x11fc36b47f185fe) (w 0x121436c47f388f6 0x23fac7f30e36 0xd0a25dc4bd0976 0x1dac2ad44bd8622)) (q (w 0x99410f87f48ab7 0x15d23fbc25304aa 0xbc1a245758f16 0x1fee0e081b68ff3) (w 0x14543fec59709ed 0x7b43fd81ea8a2b 0x4e409d81ec8ff7 0x196a3fdc7fb0fff))) (q (q (w 0x772400c68f033a 0x133c28e480382ba 0x147623884a8899f 0xf12402c15d07d1) (w 0x10b2403c13f07a6 0xde2028c05100a6 0x13c2164053861e 0xfe43ea4379809a)) (q (w 0x20261fc849a8fab 0x93a405c43b0851 0x11ec1e2480d89d6 0x122c1e2480f88fa) (w 0xd741cd4811890e 0x1ff42be481381fe 0x1ff627582848afb 0x7a22b7c5790add)))) (q (q (q (w 0x7a22bcc1c3038e 0xb40b948158302 0xb60f481ed0302 0x15b240bc21f050d) (w 0x133c142456d8b2e 0x206e20284509033 0xe6a40ec1ef08ad 0x14d240fc2bf0582)) (q (w 0x1b2229ac5230b1e 0xc3c1cd482188e2 0x209617d80989047 0x12aa404c4b11011) (w 0x162c2ae48278862 0x162e1ce82d08abb 0x114422a818d081d 0x20ae1bd82d09053))) (q (q (w 0xb42416c38105a1 0x1f4c2a2482f85ea 0x20c6194882a8fa7 0xa4a419c4710931) (w 0x15bc20e4835842e 0x17642e88014906f 0x20e60f782b08ba3 0x148a41dc2410561)) (q (w 0x1f8e16280010fc6 0x20f610c821d0fc9 0x916256824508f1 0x11e614d82990751) (w 0x12b62de834d0dc9 0xa4a41fc2cb0711 0x71c15842318462 0x19241d8864a9083))))) (q (q (q (q (w 0x1b2c07585fa9087 0x192c1d5864c908b 0xf0e1e983c2908f 0xee0a4803b05a1) (w 0x16ca424c30f0679 0x8140f4484b80ca 0x213e194839a909b 0x21461d980bf0241)) (q (w 0x1262429c59709b5 0x11c442ac4b30b3a 0x21663cd85a090af 0xf1242dc4b3071a) (w 0x9421e2c4850912 0xd5410f838f0fa6 0xc0418287e28fa7 0xc163b682888603))) (q (q (w 0x49242ec0e310a2 0x111242fc2510f02 0x10941494445865a 0x21861078452884b) (w 0x115a431c4310831 0x214c2a248658806 0x3d41c8872b10a7 0xd5c1a887e290cf)) (q (w 0x21ae1c182d090d3 0x21b618180e50721 0x115c22881c90889 0x21c6071812090df) (w 0x21ce2d5812b0b9d 0x26404a8025007d 0x205640a81ec812b 0x138625984e10245)))) (q (q (q (w 0xc1c262851f0a59 0x1ddc29f452d8002 0x48243ac2510eef 0x1e0412848778e9e) (w 0x17c1a048798242 0xdb43bd81248683 0x21f610682b090f7 0x169e25985a70a7d)) (q (w 0x1d3c395487f86de 0x22062d084b28e9f 0x220e25285950b2e 0x16562ca85970b41) (w 0x221604b818f0561 0x157a443c0cf10fd 0xfe41f184b30f0a 0x153c29f455f8cae))) (q (q (w 0x12cc2ca84aa8a7f 0x1e1626785a88b2b 0x1432444c4b30516 0x9442d4850d8a42) (w 0x30c132888b8966 0xd0c015833c911b 0x224612d82b0911f 0x83c22b81910561)) (q (w 0x225628682549127 0xbb619e888f05d9 0x191c44bc32d05a1 0x33c09048998ca2) (w 0x15442c785229137 0xd2c23a83bf058a 0x22761fc83e28a47 0x10aa44fc0cf06d9))))))) (q (q (q (q (q (q (w 0xc2c17648a18e52 0xe42452c2d11147 0xebc25948a781ea 0x22a42ce849a9153) (w 0x1694259459d84ca 0xfa40bc84008b4b 0x70422a417987c6 0x14d629a82c49153)) (q (w 0xe6a2a4c54f0a91 0x1e1425948ab8202 0x22a6454842a8f0b 0x194a456c73f0cad) (w 0x22b4329455f8abe 0x22be4148656915b 0x10a42138055062d 0x1e163c282869163))) (q (q (w 0xe3a450c3131141 0x157a42cc4b310b2 0x183432288ad0a46 0x195c32982d90c9e) (w 0x20a4324831d0826 0x116c45287710cba 0x196c242864b1132 0x194432382d108f6)) (q (w 0x194445288428a47 0x148e24285230c8e 0x196c29184b9115d 0x148e44c865108f6) (w 0x148a421c40308a1 0x3941c745238906 0x16842cb85451133 0x19c09145458966)))) (q (q (q (w 0x201e16188068b43 0x5c21e1c13f0785 0xb041b141718272 0xf1e09f83c686c7) (w 0x6ca11bc13d046d 0x4ec0db41b38276 0x6d609d81b4836f 0xd8218bc2bf062d)) (q (w 0xb041b243618582 0x5ce09c817286cb 0x6e211ac13d0469 0xafc18d41b98276) (w 0xc6615f83188637 0x111a208c3d50821 0xf54207444787ae 0x203e09f880e881f))) (q (q (w 0xf12408c13f1021 0x12e42c443c5827e 0xc1e15b83068b13 0x10020d1c1330345) (w 0x4d41144401879a 0x89e09a82268453 0x58a112c1350449 0xae41ad41638262)) (q (w 0x68609981a086b7 0xb820b2c13102c9 0x4dc1de42e1856a 0xeee09b83ba877b) (w 0x1caa1dfc137077d 0x1ffc016472b875e 0x14b615b852c805b 0x1f9a02bc3a500ad))))) (q (q (q (q (w 0xadc18047e78266 0xc0615f8830856f 0x1eb23ffc2b910d1 0x4ec3f048318596) (w 0x21a6096872a8fc3 0x2261c4c30001 0x12fc00044c5898a 0x62608000897f)) (q (w 0x502011c4d30045 0x139c0a044c189ca 0x506274814089a7 0x12ca162c5250589) (w 0x165c26b44b38b52 0x13662a784d889af 0x1542011c5210045 0x163c27944e58b1e))) (q (q (w 0x12fe2c884be89cf 0x154a269c59109a5 0x15c429544e98ae2 0x62b8800089e7) (w 0x130a162c5710589 0x147c27844c38a9a 0x131628f84c489e3 0x5209cc1390029)) (q (w 0x4ec00a413f827e 0x4f609e80148277 0x520a1c1430029 0x18dc00a451f8c56) (w 0x149631980148a43 0x52295c5ef0029 0x18bc00a454d8c76 0x562d780148a9f)))) (q (q (q (w 0x542003c00702a1 0x440a8400d801a 0x54630d81508023 0xeea1dec2bb0779) (w 0xaec1df43bb8576 0xef61e583bc877f 0xefa1ddc3cb0775 0xb0c1e143bf8796)) (q (w 0xf1e1e983c68797 0x20422a8c2c3101d 0xf6412245538586 0xf1616183c4848b) (w 0x54209fc2c3027d 0x1a8c28f41518d3e 0x148635685208a3f 0x14aa292c6a90a49))) (q (q (w 0x1ac42a6452b8bee 0x153e352854e8a9b 0x226a00ac5b70029 0xebc43345718766) (w 0x15e19780568b1f 0x221a2c8c12910b9 0xb3c41845978766 0x16be1d587d28b53)) (q (w 0x17be328864705a1 0xa1a30dc329084d 0x103c22b462b8ed6 0x18be3ed81c9028a) (w 0x3ac14346339052 0x34003813c8c6f 0x1a7e1d1865c8c77 0xe941c780eb0be1)))))) (q (q (q (q (q (w 0x203e3cd88808fa7 0xa4a408c30310b5 0x2c05487e18fc2 0x217642981229063) (w 0xdb2433c4c30a05 0xbb23bfc4990efe 0x18ac26d48878612 0x14be29783388c57)) (q (w 0x5841a580410ffd 0xf9c19c8391071a 0x1d342ae85310a92 0xc0c16c85a30b4a) (w 0xbb432b864907f2 0x191c19683291052 0x194c306864f0ca2 0x196c32584870c82))) (q (q (w 0x211c2f7831d08f6 0x148c32a864d090a 0x195c22188288a47 0x194425a84b90cba) (w 0x110e2f7847b0cb6 0x17bc221839d0a45 0x148e027831a8887 0x1f6a423c345067a)) (q (w 0x226e22884570392 0x3ac25585430721 0xb6c16a87e2915f 0x22ce241844285ab) (w 0x129a45ac04d0369 0x1c30745758aea 0x2152307c00d0022 0x39442848b784ca)))) (q (q (q (w 0x165621885949173 0xe4245dc6550cae 0x150c1c748bd901e 0xe3c3ce836c917f) (w 0x1dfa460c355017e 0xd542a2477f8186 0x22460f788908a8b 0xe3a45fc8bf0951)) (q (w 0x18de254863708be 0x12a2461c43f08a9 0x1dec08f48c588be 0x1dee10f8878823f) (w 0x10b443cc1c5088d 0xa409c48c7884e 0x1dfe132877e9193 0x14f2270c06709c1))) (q (q (w 0xee41b584190ade 0x14f61aa830305b2 0xee42c487c110c5 0x19c3c947c188e2) (w 0x122c320479385b2 0x22de23888ad116e 0x14b2465c12d10a1 0x10dc29343218642)) (q (w 0x71c10a45278872 0x2fc3de48cd8562 0x231e18788c6919f 0x22fa31bc0eb0c6d) (w 0x17c432e80e508e2 0x194432383a50ee2 0x22cc32c83550bde 0x19543cd886c917f))))) (q (q (q (q (w 0x22fc32548d19102 0xc0c3e048bf8cb6 0x20a421386570caa 0x22fc24483c50ca6) (w 0x1964328832d0652 0x1a7c32d85ef1166 0x1a7e32686490bde 0xd6a307c6510c1d)) (q (w 0x10c4252435b8a6a 0x1f0610984568a6b 0xb6c1b780190671 0x234e1e08426917f) (w 0x109a46ac2a50c1d 0xac2186c43d061a 0x1e2c28e48d78426 0x11c429a48d99102))) (q (q (w 0x234c19488b08a6b 0x8fc11b48b18782 0x1d7a46ec29311b7 0x236432d48df85f2) (w 0x226a470c65d0cb2 0xb642af48e385f2 0x121c320455f8ca6 0xb64061887e91cb)) (q (w 0x120c24386530c82 0x239e16c836a90ff 0x22cc1c1887f0ba5 0x174a43fc8e10c96) (w 0x238632e8383116e 0x111a418c0ab1061 0x23a621684270352 0x226a34fc37b0d3d)))) (q (q (q (w 0x1a7a202c2cb080a 0x21fc19985ef073a 0x192a34fc87f06f6 0x17c4326854506f6) (w 0x191c3b883a7073e 0x151632c869f0ca2 0xe9c2f888df11a1 0x1514459839f0c9a)) (q (w 0x13c40b1487f8d3e 0x155c13482650182 0xefc24d83e706de 0x194c2af83f905b2) (w 0x116c32d84130906 0x1cc42ae853b0a8a 0x1ffa060c6570b46 0x22fc1c8834901d2))) (q (q (w 0x30432a83031022 0xdec1c1864b0ba6 0x169429d879b0a62 0x183432785a31102) (w 0x19341d385f105de 0x1a7c2a288b3073e 0x194a060c87f0cae 0xcb443c416388fa)) (q (w 0x1142278c427085a 0x10f42134545887a 0xe1e1c382d08abf 0x192a2f8c27d0561) (w 0x15fc230460d88fe 0xe7441644618b46 0x193432386510c9f 0xfdc1f3469f8182)))))))) (q (q (q (q (q (q (q (w 0x14fc067837090f3 0x194c32082d90e9a 0x1a7c1aa847d0902 0x30430680c10cb2) (w 0x1a7e1aa88e68c1b 0x183243fc0bd0241 0xbb2060c0c108f6 0x6ca306c33d05ea)) (q (w 0xc3c27848bf838a 0x1ca6394842c91a3 0x157a473c2e50679 0xaa446a455f8616) (w 0xfec0ac83e491ab 0xfee067812482b3 0x201c1f5c3eb0ebd 0x23ae16983e28ebf))) (q (q (w 0xe6a476c3130685 0x1142477c35f01fe 0xb2c45148f18656 0x23ce46f82d09147) (w 0xba43a285230689 0x23d617188468a47 0x226a317c32b0c5d 0x18bc41448f191e2)) (q (w 0x23de20388608c5f 0x1152119c2330525 0x1cf424d48f98876 0x23e047803c8e7b) (w 0x5c22c0c53f0b01 0xb9c1a241718302 0x23ee1aa836c85cf 0x192a47ec35506d5)))) (q (q (q (w 0x11c445648ff919e 0xfe42ce88e4915b 0x22dc32c84830ca6 0x174c32687c10cae) (w 0x21ac1d082f90cb6 0x19441d285ef105a 0x21ea2cec65d0c8e 0x1f5243dc0bf06aa)) (q (w 0x23fc2e947d58e6a 0xd1402f882b10d6 0x19241d285ef05ea 0x4b432386510182) (w 0x191c328886b0ba6 0x16761d2859d0b62 0x22b22d3c5a711f9 0xdf4174865b1052))) (q (q (w 0xba632880c10c92 0xb4c17485a70c95 0xea416585a9065a 0x197432680c10c92) (w 0x1da414442e98b3a 0x16c61ce882a8b4f 0x17bc41688e10cb5 0xba43238651073a)) (q (w 0xbd4424889a915b 0xe742f7c5ef05f2 0xba40608649115a 0xb2c2ce83a885d3) (w 0x167617486591166 0x17bc19e830f1175 0x1974060864905ea 0xba432c88b30596))))) (q (q (q (q (w 0xbfc42d42e98b3a 0xbd4325833d06aa 0x304324877106f6 0x196417486470ca2) (w 0x17be17a88468b3b 0x211a2cec59d0c99 0x216e16582f511be 0xe0432d826511c9)) (q (w 0x1cf445983830ba6 0x195c241865307f2 0x167445983810cb6 0xb2c47985ee8ba7) (w 0x19242ce88b30ba6 0xba432386510182 0x2352060c2e9073e 0x190a174c457041e))) (q (q (w 0x14e43cd87d3052a 0xdf432583550d3e 0x194c3288647105a 0x102420184430cb2) (w 0x12d432d840b0c1e 0x82c06084b70cae 0x167606084b70cae 0x10f4325853d0ca9)) (q (w 0x1944323882d06fa 0x12d432d84b70cae 0x167422a853d885e 0x102432984430cb2) (w 0x12dc32b86490806 0x110e06084b50cb6 0x22cc32c853d02c5 0x114425a865b0702)))) (q (q (q (w 0x195c324864d0886 0x58e060865d096e 0x191c221c3810ee1 0x196c0b1853d8ca2) (w 0x217a2cec0c10972 0x167432b45d3817a 0x191c17c87708b3b 0x16740b182e90ca2)) (q (w 0xba642e886c82c7 0x11422cec4cf0511 0x16ba321c2d1065a 0x210c30645af8186) (w 0x20b41be8329065a 0x196c32886470c93 0x30425b8657096a 0x14f4326c65d02c6))) (q (q (w 0x194e42d87708a7b 0x14f432d84b90cae 0x58c06086510c8e 0x87c3cb41638c9a) (w 0x12d4327865a8a7b 0x1972323c6510c8e 0x58c0608647073e 0x58e10584568183)) (q (w 0xa4a323c0eb071d 0xf04216464d835a 0x19560ca81e88ca3 0xff61fe83ff0a4d) (w 0xffe07680f10989 0xa4a32dc3a505a1 0x34309465d847e 0x5c23e9c66b0022)))))) (q (q (q (q (q (w 0xd020b8c02903c2 0x81c0f341e185fe 0x1f4e00387d290b7 0xd1a42ec07903d5) (w 0x5cc0f6485f80fe 0xbc0f648ad902a 0x1df605f877c9167 0x123a45bc5451059)) (q (w 0x1a7a1e1c3c308da 0xc5a297c2d90a5e 0x22ee21684290656 0xac23e9c66b0fa5) (w 0x237e10688d584f2 0xd0c1a28329105d 0x239609485f291c3 0x5ca479c3a510d5))) (q (q (w 0xbf404a43f387e6 0x5ca47fc0990326 0x5ac0f34901830e 0xa5c14a87d29207) (w 0x3941d78122920b 0x24261038454920f 0x115203dc2eb00f5 0x13fc0ec42eb83fa)) (q (w 0x2436053813c9217 0x7b2487c1ab11b9 0xa22488c13b0272 0x203414345158a2a) (w 0x244e1968446901b 0x22fe21688bf084d 0x10b248ac2d307d1 0x55c3f24917861e)))) (q (q (q (w 0x65441a415782be 0x13020afc1d704aa 0x13fc0eb44e789ce 0x246610f824e906b) (w 0x111a48dc7df092d 0xd94455491d839a 0x1f7e3ef84a6923f 0xbde44d82f70689)) (q (w 0x106a490c2190509 0x1dc2491c19d0772 0xbd43d349258bde 0x16402d87e4924f) (w 0x39c057810c80b3 0x24a61dc846280b7 0x24ae214832b0859 0x24b633e834d0b69))) (q (q (w 0x24be03980650b71 0x1ef227dc4fb03b9 0x5743c3493180e6 0x19f407185f88f0f) (w 0x1a2c07186049267 0x24de21f8428926b 0x2476495891d0851 0x1a3a40cc8190965)) (q (w 0x13d249cc65f0902 0x17220d0c1a10986 0x1c290493b840a 0x1a49ec6f9001a) (w 0x18ea49fc1ff03f6 0x185a4a0c1ff03f6 0x250e342800d000e 0x1c09d813903cd))))) (q (q (q (q (w 0x23224a2c151001a 0x23260f481e70096 0x25124a1c0111285 0x1f7c24b49458022) (w 0x25260e28454928f 0x252e0c4818303cd 0x11060d384410851 0x114a496c92d0d15)) (q (w 0x60c0b9494d8876 0xe6c4278318929f 0x254641086c48633 0x17224a9c4710e1d) (w 0x19924aac5cd08e2 0xee4336495785b2 0x7fc14a801092b3 0x6b445d495b83f6))) (q (q (w 0x25760d6842c9177 0x25121e1c4830785 0x257e14b82951296 0xac21d4c2cb0751) (w 0x5a442e496184f6 0x5a403c81e490bb 0x69c49b49638402 0x259e25b84a692cb)) (q (w 0x252c0f5804d036d 0x25a60c48183028a 0xe424b5c3f90899 0x67420d496d8606) (w 0xee439d85a492df 0x22f607588bc8e77 0x11524b8c3550c8d 0x9c41584973839a)))) (q (q (q (w 0x129a4bbc1ff12eb 0x1340f344d189a2 0x1604232497983d6 0x7aa2c0c35511f6) (w 0xbda4bdc18d030e 0xc6c1a142f78596 0x4a443f431b8596 0x83c10587d290ff)) (q (w 0x25fe07185f292fb 0x2606104820d0fa5 0xf1a4c1c0730cc9 0xf4c2a843c78586) (w 0x154e1e985528aa3 0x11121e2c3d30789 0xbc1f9444587ae 0xfce1d788a6805f))) (q (q (w 0x147231dc0110c75 0x12dc413451d896a 0x227e1d9889e904f 0x21b2453c3ab11f5) (w 0xebc44c486d875a 0x16861da85a09133 0x1a7a3aac3af0ea9 0x4a445c469f875a)) (q (w 0xfee1d983fa9173 0xd6a460c3ab1181 0x4cc0d0435b8572 0x1cfe25c873e8343) (w 0x221a42bc4b510ad 0xf3c29348878596 0xff61e683fc8a4f 0x55a43dc3af10f5))))))) (q (q (q (q (q (q (w 0xecc3be41578262 0x1e4e1d887928efb 0x109c2148055062d 0x18ee0a8863a862f) (w 0x14d247dc3ab11f9 0x2c48748fd8972 0x20461d68810921f 0x250a1d8c3b10a5d)) (q (w 0xee41f2452f8d0a 0x261618783429287 0x79c4bc81c5036d 0x9c41378944930f) (w 0x262e16587da9313 0xec24c6c557077d 0x9bc30743b18606 0xf5c229498f84e2))) (q (q (w 0xb64385445387aa 0x261c22a49918d92 0x262e4c5840e930f 0xd0a18dc31b0f4d) (w 0xd342e547a780aa 0x1c2c1fc871e9327 0x265e1638388932b 0x10a421380550365)) (q (w 0x1540e081b29333 0x1ffa02ac79911a6 0x24ac22341c185ae 0xfe438d47998852) (w 0x4448848d38e0e 0x54449f800d1337 0x147a4cec1fb03fe 0x7ec49f800d0022)))) (q (q (q (w 0x442a6499f83fe 0x268637e8007001a 0x268e36b84710db5 0x9fa4d2c303083d) (w 0xbf401f49a78f96 0xbf6198805c807f 0x20aa198c40d08ad 0xf4c4c449a9874a)) (q (w 0x1be423887009313 0x11c449e49ab8dfa 0x34008854d0ede 0x1b124d6c9ab000e) (w 0x10a24d7c5c9069a 0x4409f49b1835a 0x26ce1e98007001a 0x26d638c84710e29))) (q (q (w 0x22724dbc4710ce9 0xaf419e49b98772 0x77c1a1460d8c1a 0xafc16488e89377) (w 0x2c402c48e98586 0x2be087810d015e 0x2c607080df0989 0x7b2455c3151155)) (q (w 0x72421449bd82da 0x262c22b41c98f32 0x1343d3498b88aa 0x236625a88d8937f) (w 0x115a4e0c20f08a9 0x271610789c3880e 0x23224e3c1ff1205 0xaf417648c981fe))))) (q (q (q (q (w 0x271a4e4c30f1092 0x87c12849cb835a 0x13462688462939b 0x273e120894b1365) (w 0xcf24e8c3b30bb9 0xb444e882e30602 0xc061ce85d90bc2 0xc0618083af0bbd)) (q (w 0xc0618083b50bb5 0x178400680110ba1 0x153a2e8c5e1000e 0x1bc4008800d000e) (w 0x44003813a93a3 0x34003861e93a7 0x19924eac6bd0022 0x17f24ebc6bf02ba))) (q (q (w 0x48c3aa89d981c6 0x118c2be81d693b7 0x9541b484648afb 0x1ce4264857f07d2) (w 0x57414285190a2e 0xee442d860f033a 0x4ec28f880b13a2 0x87c0a889b30272)) (q (w 0xa9414d82a90a5e 0xf541eb84508273 0xaa4152800708a3 0x4e4228800c90b7) (w 0x188c23e847b127a 0xa9424087d308fe 0x4209cc85b0552 0xa94154813908a2)))) (q (q (q (w 0x216e10787ee8273 0xec433f41398272 0x1a2434686870d02 0x27761dc86e08763) (w 0x25124ecc0f513b1 0x6540f349df88a6 0x1a436249e182a6 0x33c05e85dc93c7)) (q (w 0x197c0ce866e93cb 0xa40db81e893cf 0x3942fa49e98006 0x175c05f867e93d7) (w 0x175405f866693db 0x2f42f149ef93ca 0x3400a49f182ba 0x44003851e93e7))) (q (q (w 0x24f24fac6ef001a 0x20d4259493d8022 0x27de25b85a4906b 0x21fa4fcc0cf04a5) (w 0x6540eb49fb81c6 0x27fe10e825493fb 0x8f40a0409b8136 0x25ba500c3d102ee)) (q (w 0x1a5c435496f8862 0xdfc36785fb074a 0x169e2d383909407 0x1dee33389ef0ef5) (w 0x48a0b4c16903d5 0x281e07a8a0580ca 0x28263d788d10ee9 0xef218ac3150859)))))) (q (q (q (q (q (w 0x97c2634a0b8aaa 0x124c25344c784c6 0x6bc0f4444d889a 0x283603e87748927) (w 0x106a3dbc0750f6d 0x38c2fd4a0f8ade 0x10c450789f69423 0x16762ce84b293ef)) (q (w 0x284e21e830b0855 0x115a50ac43f05d5 0x79c0f480291202 0x1dd418787ae942f) (w 0x1ebc07a87849433 0x105c1c84a1b8d96 0xbc1a244178956 0x6540f68815005f))) (q (q (w 0x133c3aa828900be 0x1fd425a84b309c6 0x6544264a1d81ea 0x1684144805f0b76) (w 0x12cc27184cf0eaa 0x287435b87f5096a 0x188a50ec0f508b6 0x1ebc50e4a1f854e)) (q (w 0x17c32a4a1d8d96 0x288609186558512 0xa9c511c2790c45 0x17ea512c2a30562) (w 0x36a513c0e30742 0x5cc13a80270486 0x6540ff899d03da 0x288405b89ef00be)))) (q (q (q (w 0x289c43b81230512 0x1b3c25984e3099e 0x12d43fa4a218906 0x19fc50e845b1442) (w 0x161e2c388089443 0x2022017c02f03d9 0x17c08e84dd0e62 0x1dac1448195005e)) (q (w 0x81c0ff86d50b0e 0xa2427587f6805f 0x7a40f5819502a6 0x20260a981e68b0f) (w 0x132414489e104a5 0x47426d84dd0ed6 0x27bc017858700be 0x1fd4443886b0bba))) (q (q (w 0x1dd42418a270da2 0x199c34b86cf1442 0xbe33f8a1d08b6 0x1dd43d7888710d5) (w 0x1fd413285dd1442 0x1a5c367802f0906 0x287a017c45b0cce 0x15ea50ec83b12c2)) (q (w 0x288651282b10af2 0x81c39585f113dd 0x146c36c86d5099a 0x286c14384b5096e) (w 0x199c10f86cb01ea 0x282425e81b69453 0x9940f686d90aa2 0x4744e6815300be))))) (q (q (q (q (w 0x21ac2ee89ef0fee 0x1dd426684c9073a 0xa1c3c2851b0a2e 0x7ec36a84b7144e) (w 0x128434b86cf040e 0x1b5c3338a29043e 0x54c0f247f78cfe 0x161c02f811c83cb)) (q (w 0xe7443585dd13de 0x289c143851b099a 0x87c34b86cf0fee 0x19fc36b86671452) (w 0x161e1518a1e823b 0x15ec12781c31011 0x4723fbc2b104b6 0x1db4093402f805e))) (q (q (w 0xa8c2fd411d8512 0x7ec2dd86230256 0x1e52404c1ff040a 0x12842fd87f701c6) (w 0x120c0b947958cfe 0x235451081e700f2 0xac4512857b0386 0x17ec09585bb0942)) (q (w 0x1fde0178809144a 0x282607a8a270d95 0x65402f8a0d0239 0x60c50481e703d6) (w 0x4a42dd85fb0b0e 0x1fdc2ee89ef025a 0xbc40482b10cfe 0x1e5651287948fef)))) (q (q (q (w 0xa1c25a81191115 0x141c50e876b0db2 0x27bc09489cd0bf6 0x1b5c10f87950bba) (w 0x2024158825b0fee 0xbe33f8667005e 0x94208cc0cb0975 0x1b3c3b9450793de)) (q (w 0x12bc22a47958d2e 0x202624186d08fef 0x90c06d80270fd5 0x214c43647eb8482) (w 0x24060148900941b 0xd6a198c33105a1 0x16c32383230166 0x135c3cd810f021a))) (q (q (w 0x2ce02f81e880b7 0x115a086c39f0f5d 0x87c3c243238812 0x7fc152862286b7) (w 0xbc36d840983f6 0x163c3bd805a89af 0x21fc4f7812909b6 0x177433386cd021a)) (q (w 0x188c46a85dd04ca 0x1b6433382a50552 0x1dc417785fb09ae 0x211436586cf0d2e) (w 0x1b6c1d3867f073e 0x2584311405b805e 0x16c20482a50552 0x205a017c02f0db6))))))))) (q (q (q (q (q (q (q (q (w 0xaa4311405b8ed6 0x1b543d184568813 0x163e39488be89af 0xbcc2004729861e) (w 0x1e12200c3e507d2 0x12cc286821d0136 0x15541df81588137 0x1dee25d84c30982)) (q (w 0x1e8e22a87bf112d 0xcbc422c8ff08b1 0x1ff41274897865a 0x287613187e48ffb) (w 0x1dea50fc15d0fb9 0x86414181270196 0x32c12f8a1c8ef7 0x26c3bd8255049e))) (q (q (w 0x14343a684cd02ba 0x66c2d1855d0966 0x93a3bdc7dd032e 0x163a50ec26302aa) (w 0x199c40186d10782 0x286428c84cb0c96 0x12d43b588810eea 0x1cdc01786db0db2)) (q (w 0x1dac44087751432 0xf0636d86d9096a 0x7640f787d70955 0x164c28c84cb096a) (w 0x1b522c7c2890a26 0x17c2c5882705ee 0x1ebc1e086d30b1e 0x1dac2c988810eea)))) (q (q (q (w 0x1a5c36782890a26 0x19fc504802f0c96 0xf0636d86d9096a 0x188436686950ef5) (w 0x163e25a819d08b6 0x1d1c129886b13dd 0x75441e86b704c6 0x163c02f806f00e6)) (q (w 0x1b3c36686950f0a 0x282433386970c42 0x67436981970336 0x163e25a84b30a1a) (w 0x183208cc0c50231 0x163c3ba8a190ca2 0xf040ca819d0da6 0xbc36d864b0db2))) (q (q (w 0x57426b43c18cfe 0x135e0ec81dd03de 0x66c0ad81551079 0x1d1c416458f832e) (w 0x1b3c02f80730d6e 0x11ec1e047378d2e 0x1dee2c9851c8783 0x144e10f82850a26)) (q (w 0x1b6a3ebc39d10d5 0x135a289c6d70a26 0x135e33385190996 0x1adc17b87ab0685) (w 0x135c02f80730e6e 0x1b3c36a8a090516 0x1eba26bc667043e 0x135c25b88190c9e))))) (q (q (q (q (w 0x1a5c36785130db2 0x199c36b821f0db6 0x1b6c46c86d689af 0x10bc1db84d08a27) (w 0x144c50c842b085a 0x87c36d84b51346 0x28243c244d18dae 0x200e1c289ee8a27)) (q (w 0x87c504862b024e 0x134436c87370dae 0x6743698667032a 0x10b2315c64b09ae) (w 0x1b643158a190aa2 0x6540ce86d309a2 0x199c33f83c109ae 0x20621e0c02f0c96))) (q (q (w 0x26340ac44d1833a 0x135e10e883d098a 0x1b52315c3a51059 0xaac5084737929a) (w 0xfe439b48198512 0x76c1f381ef07ee 0x253200fc019003e 0x7436a81db03de)) (q (w 0xf941f483f707f2 0x94c2638557077e 0x66c0cb84d7003e 0x1b3434a86d31032) (w 0x20621f3c15d0c42 0x7c3f244d7833a 0x9540cd819704be 0x1a541428a1d049e)))) (q (q (q (w 0x7e0ae86210d9a 0x1b4c00f821f07cd 0x13fc286855d09ae 0x12cc2d1809b0ed6) (w 0x102200fc15d1102 0x1ac261409b854a 0x282414443e780de 0x1f72204c4f70ed6)) (q (w 0x26a00fc667003e 0x194226bc8f9041e 0x194636b86d11432 0x199c10f810d003d) (w 0x75c0f787a2803f 0x67434b86cf0812 0x10240ae88088813 0x12e436a84d70da6))) (q (q (w 0x199c10f86d7003e 0x1e542ee401f8db2 0x7c33f440984ca 0x7e1e0802f0c96) (w 0x116c3338a1f0ff9 0x19440ae880c8e6f 0x12e422d85131412 0x67436984d70daa)) (q (w 0x10243338737032a 0xbc325867f0cce 0xbe00f86d90782 0x145c3b984c90a0d) (w 0x282434b86cf102e 0x1772204c6670dae 0x1b3c36c82650ee6 0x7c01784090d2e)))))) (q (q (q (q (q (w 0x7e1e086670cfe 0xe7c50d402f88f6 0x17ea204c667043e 0xe142ee887f0556) (w 0x199c40b851b099a 0x1b5c20484b11412 0xf0433f801f005e 0xbe0ce8284803f)) (q (w 0x11921e0c3b913ed 0x6dc0f344098772 0x1942dd41b792f2 0x144e17f833e89af) (w 0x1d52328c5690801 0x14543ab473780e6 0x1fac12c4515833a 0x161a3cac23f028e))) (q (q (w 0x161a3fec01f04e2 0x1ff63fe82b1041a 0x202600f82710135 0x2024158820d0135) (w 0x181c238860a9013 0x20664338228901b 0x1d46092875103b9 0xdc2433c08103d5)) (q (w 0x20624a6c2b50572 0x205240cc1350142 0x8443f7497980fe 0x263603287bc8423) (w 0x542504c08103d9 0xd5444c4a1b852a 0x24de0d48936943b 0x274a50fc0730249)))) (q (q (q (w 0x4124e9c151001a 0x14b2510c011001a 0x1be449e4327864e 0x181407286e48a5b) (w 0x28365068906927b 0x28964e98a210525 0x21da513c4e3120d 0x24cc43b4a2981c6)) (q (w 0xf3424a4a2b9262 0x33c3344a2d87a2 0x13344834a2f8d96 0x289631d8a249463) (w 0x27ce003801113e5 0x1c42519c0f50cbd 0x142412a48019002 0xe601c80da8a13))) (q (q (w 0x1b0a51ac2d907d1 0x14aa51bc6c10862 0x28e600680070022 0x3400380110a49) (w 0xdb40e0836e9477 0x11943e4828a8383 0x28f60ae89428f93 0x1a7e360869f0e05)) (q (w 0x26ca2a5ca270a95 0x1f12513c2a9054a 0x1a3c3048a3f81c6 0x19f43ab86c09483) (w 0x51c0a582149487 0x2916039867c842b 0x197a02dc05b09b5 0xf5c4cc497f92fe))))) (q (q (q (q (w 0x29261a685cc948f 0x1f22508ca110cfd 0x83c47c47c98772 0x3400386249497) (w 0x10ec47b4a4d8022 0x28ee37a8a3a949f 0x1a3a528c2d90e09 0x2932529c6e901ea)) (q (w 0x17044f94a4d8dbe 0x2fc03281248b83 0x214403285aa93e7 0x28142dd4a558246) (w 0x295e1068960940b 0x17b436d88b90c15 0x1d9e138876694b3 0x14b251bca370d91))) (q (q (w 0x29761538a5b8546 0x297e15382a31499 0x201c530c43b1331 0x1baa531c48b0552) (w 0xd12532c69101ea 0x2904388407780ee 0x1b444d1873e9483 0x215c38a4a678daa)) (q (w 0x16243004a698e32 0x674389480d901a 0xf0438b4a6b8d22 0x1c6c38487111002) (w 0x10c449143c18e3e 0x171c2e485cd0b6a 0x120436c49238b8a 0x29a438b4a6d891a)))) (q (q (q (w 0x291407a86b894d3 0x4940908a6f80e6 0x28465088a0494e3 0x29ce2fa80e50d01) (w 0x1340ec88ed125d 0x7bc0e481950366 0x1360e882b1054e 0x17142e3843112d5)) (q (w 0x26d449441c98b9a 0x254a476c7150e1a 0x14d438149538862 0x14d6382870b0e0e) (w 0x28e2461c20b1185 0x1cac2fe49b5841a 0x1d740ec4a7590e2 0x28e62ff8a388ebb))) (q (q (w 0xac414a82971369 0x17224dac2990bfe 0x64c01f49e393c6 0x73e0e782fc807f) (w 0x267a17ec1311401 0xb24443499f8dde 0xb2616488a2910f 0x1faa451c4b912d5)) (q (w 0x9043ca4147828e 0x163e09a858e8f2b 0x20f23f5c4b5128d 0xed4498483d826a) (w 0x13861da84e09263 0x2ba0e0c3ab0381 0xeb44b640af825e 0x251e1d78a06875b))))))) (q (q (q (q (q (q (w 0x1e8a1d5c3ab0b01 0x25442c4458188a6 0x1c123d1c6c30d7e 0xc62476c71711da) (w 0x23ec34a436586ca 0x274a47dc2b50d56 0xee428f41c5838a 0x25ae106897492a3)) (q (w 0x11c403288cf0bd9 0x27cc2e3496d92aa 0x19446749758bce 0x27ce2d685cf119f) (w 0x28062e188cf0bc5 0x281e2e488cf0bd1 0x172c2f588cf0db1 0x25d41fc8a00919f))) (q (q (w 0x25b42c284e3092a 0x281c46787350966 0x25d6467848b14ce 0x1ef240ec81d0119) (w 0x140c00083e7019a 0x4d411d82250a02 0x15fc23084630572 0x7c40d140018b46)) (q (w 0x16ac0ee81db09ea 0x33405f811b0986 0xee41ee83df06de 0x280400081370576) (w 0x37c07080e30916 0x215424a89f314aa 0x161426584e30a76 0x169425985a312da)))) (q (q (q (w 0x178a000c2470e6a 0x37e3dd86e11182 0x1f92000c001140d 0x23450281f101c2) (w 0x35426a84cd00b2 0x99c13480bb0172 0x188442b87bd0e9a 0x16ec03286950d9a)) (q (w 0x177436d85fb0dae 0x26342da40018002 0x29544f980e313da 0x1663a684cd1422) (w 0xe22046c0bf10e1 0x18dc37240b98752 0x1b6c46c86d88177 0x896075860a81ab))) (q (q (w 0x1a3c1aa880f0c8d 0x21544d042678dd2 0x99c3044269935a 0x116417c838884cf) (w 0x215c4ca43dd839a 0x4b446743df8e7a 0x1baa230c5cb0bd6 0x2fc453450394b2)) (q (w 0x16f409685de8c6f 0x1b5c45c86068fcb 0x4b42d648c18bd2 0x1f9446c88c0919f) (w 0x1334281846112ea 0x22e451c496d8e9a 0x25ac52685d10c46 0xa5c14c829512da))))) (q (q (q (q (w 0x241a4c6c74d099a 0x280603289f38256 0x28162e686eb0c16 0x281e3a684cd11b2) (w 0x17243738a010c0d 0x182450e86e89403 0x1e6c5008a070db2 0xa643a684cd1102)) (q (w 0x14b450e8622940f 0x281c4b589b5149a 0xa5c13988810f36 0x21a24c6c98d052a) (w 0x1a443758869817e 0x4b44a349b58bda 0x17742dd867f0d96 0x1a3443486e6928f))) (q (q (w 0x26d2434c5e90b92 0x266429a892311b2 0x164c0e8848b100e 0x1334440856d0e6a) (w 0x9c413449b58e9a 0x26d4434426984b6 0x251c4b682a7088e 0x133441f898d08c2)) (q (w 0x18dc2e848698e9a 0x14ec05c82a314be 0x236428140b98b46 0x1d3426680b9054e) (w 0xa8c15389a08173 0x35405c82670c6f 0x1b9c52e88c08173 0x1334434896b0172)))) (q (q (q (w 0x145205cc98d0e9a 0x1bac389806501ea 0x14d449188d90d22 0x201c156804d0782) (w 0x164c0e8848b042a 0x132c440856d0e6a 0xac40e381ef0b4a 0x1364c680b904e6)) (q (w 0x236434886470c15 0x236437543c186aa 0x236431f43c18782 0x1e6c1e082a310d3) (w 0x23cc13343c19102 0x3541e086fd0d62 0xac40e3804d12d6 0x1364c680b904e6))) (q (q (w 0xd341c188a50d89 0x1ab437c848b0b92 0xd2c18340d58e2a 0x89c28084f3058a) (w 0xe441a880a3086e 0x181c11c88990956 0x3544b588f30a5a 0x1e140ce819b0e1e)) (q (w 0x1c5437380f50b3a 0x1bdc36b868d0e3a 0x13435586f90d5a 0x263412382b1038e) (w 0x1cd42c980b904e6 0x182a026c8810f36 0x4a430240a38252 0x21cc46c80a28173)))))) (q (q (q (q (q (w 0x356230829912ea 0x25ac14b829510d1 0xa5c14a89a0844f 0x3544b5822704cf) (w 0x1724096897481ab 0xa5429642278bd2 0x89c4b582c5852e 0x236435840d581aa)) (q (w 0x5241c1858b0d6a 0xc1e43489a0844f 0x89e14a8297044e 0xf0637c86ad0fad) (w 0x35602680d5044e 0x71c10a83a10559 0x35402681d10562 0x17b40518058842b))) (q (q (w 0x9bc13488d9054e 0x16606a8461042a 0xa8c30580a310e1 0x17b4348863f017e) (w 0x13340e388d90db6 0x28c04642158e9a 0x1b6c2f686910c16 0xac413488d9054e)) (q (w 0x1d3426682151076 0x85602c896b01aa 0x1822113c12910e1 0x1a3c05f82270c6e) (w 0x25ac10a86d90bd6 0x3543a684cd00b2 0x89c1d0860680b3 0x17a436b868d017e)))) (q (q (q (w 0x1d34266804d00b2 0x1ad43eb405981aa 0x1cd4026877b0e02 0x1ac43eb40d580b2) (w 0x16402680d50dfa 0x13602680590782 0x1660a285531331 0x3564398129119d)) (q (w 0x229c29640018002 0x174405f83a114be 0x1d9c00085870546 0x11840268213038e) (w 0x1342d1853b0426 0xac41ee82688003 0x602680011076 0x14b210ac12b10e1))) (q (q (w 0x2812113c295060e 0x181a183c6b50b16 0x236434685c9042a 0x53c3ca80b7060e) (w 0x13341c188d7055a 0xac40e382270e9a 0x13400082730ece 0xa8c434852c842b)) (q (w 0x9cc15881c7042a 0x85602687670002 0x182405b812b0f79 0x172c151879500ca) (w 0xac40e382151342 0x1d9c000827311ae 0x1b82000c481009a 0x1361b788a705b2))))) (q (q (q (q (w 0xec43ab869f0dc5 0x249210ac92f1486 0x12bc02c8215132e 0x14ec26584cd128e) (w 0x5242d185a50e9a 0x16641f81d10916 0x1643a684cd1401 0x25ac0f782ab073e)) (q (w 0x166000829b0562 0x8563a684cd13b5 0x4ac10a8103103d 0x19ec00a852b00ca) (w 0x1dc4004800f0026 0x5244b580590706 0x166000829b0556 0x8561cf89711499))) (q (q (w 0x14b451c88810f36 0x16404dc09b0a5e 0xa9414d82a90556 0xe7c52640598002) (w 0xaa4155809a844f 0xa9402c82710536 0x3ac11340018002 0x6240800080b3)) (q (w 0x228a04dc5ef0711 0x20fc04d43078862 0xec64a686948137 0x1c5a04ac8250129) (w 0x121c00043dd9326 0x228c2bb85888003 0x11863ef8588886f 0x10da08fc0e5023d)))) (q (q (q (w 0x234a21bc43108e2 0x1b9a1efc73d07be 0x13ce28184711182 0x1a3434584370d0d) (w 0x214221bc6890d22 0x268c2f6850381c6 0x15de451873f0862 0x1cfc2bb89530e25)) (q (w 0x15de40685351146 0x1b542f3893510a1 0x16142c984cd0aee 0x10dc39a874d0ae6) (w 0x182405f8a28886f 0xb64468867c8aef 0x14dc453836f0d02 0x27b423885890b0a))) (q (q (w 0x1a44346868b0d0e 0x14de403868f0cfe 0xd3427988d10f45 0x1d344aa8585099a) (w 0x13ce403873f0e6a 0x1afc36888d101bd 0x1c1c3dd85c309c2 0x2ea06fc80709e6)) (q (w 0x1dac3cd878b11a2 0x232c3c984db0d86 0x179c49a8605017e 0x1c5438c86d50b8e) (w 0x14dc40380df0e0a 0x1b642bb85ea8177 0x1e6205dc5370176 0x27d206fc297035a)))))))) (q (q (q (q (q (q (q (w 0x129c2cc87310b12 0x26b431f8a3b0862 0x138614a829713a2 0x1a1c218847108c1) (w 0x1a24348868d0d16 0x143c046826a88c3 0x255411e81f909a6 0x28b4406817b1346)) (q (w 0x1cd42c283df0e7e 0xfe4390874d099a 0x18120fcc5a30aba 0x7e436a85e7011a) (w 0x1d342c984cd0a6a 0x138421b84610e6a 0x99c514868e83f3 0x1b6430485eb017e))) (q (q (w 0x37c30741f983f2 0x7e405d8295052e 0x406040bb900e 0x10c42ba88a284d7) (w 0x201c4cf80df13a2 0xa540ff8a3b03de 0x99c4d6848b038e 0xa543c8826b03fe)) (q (w 0x138221bc001038e 0x26244d0848b01be 0xac414b8271131e 0x10de00084371076) (w 0x7240fc812d10e5 0x1cd42b985930a6a 0x13cc09486008393 0x72405d88730172)))) (q (q (q (w 0x122c12381ff040a 0x7260f780010182 0x17ac2e5812f0175 0x7fc12381c90c12) (w 0x4060848b040a 0x26844d6873e8177 0x2ec151899f1476 0x30424581fb03fe)) (q (w 0xe0c3d540bb8002 0xd343d1860d0393 0x1cfc39a89550b0a 0x1186095887683f3) (w 0x7e430285c7126a 0x170c3dd846083f3 0x1e5405b81f90c02 0x7ec10282ad029e))) (q (q (w 0x1e4446c852c83f3 0x7ec0ff81f90546 0x421b80c10916 0x4ac51441f98176) (w 0xa8c3ca8609016e 0x7e449c89a10b96 0x7fc10281fb0176 0x421b80c1048e)) (q (w 0x7e61ef8a688177 0x164c21488270e21 0x7e438f87170e6a 0x201c13481cd0386) (w 0x2ec158825b1076 0x20ec4ef40bb8916 0x7e63b380c1040e 0x7e4134c20b12e5))))) (q (q (q (q (w 0x624380010176 0x1a1c2f1808d0c01 0x2e42f3408d8da2 0xf7e0c381b68177) (w 0xa1a21bc9bb0855 0x4a4303446181c6 0x28fc38744e18bd2 0x1602279c6070d1a)) (q (w 0x1234000450f8426 0x9ae246826a8003 0x28e229ac29b0001 0x35410485d10252) (w 0x15d60ca82848a6f 0x229a2bbc2d90ef9 0x7fc158411f823e 0xaac10a8a388b0f))) (q (q (w 0x14bc296874d0a92 0xa944bb8623090e 0x9ac29a80010552 0x9ae0a987fa842b) (w 0x180210ac48d0429 0x1d4249453590e2 0x162609d87988927 0x25a18dc31b0689)) (q (w 0x1d3c35c45ef831e 0x6bc18a460f8cfa 0xc5603f84bc835f 0x119231bc2d3108d) (w 0x102233fc135026e 0x70c405440986aa 0xcac414469f94c2 0x211c19e82cb059e)))) (q (q (q (w 0x80c0b381e68e43 0x1e461d986d28ef7 0x1e4e1d783b50d71 0x1b823cac3b50d79) (w 0xebc37547a3875e 0x20361d786de8fbf 0x20961e9814d148d 0x18921dac3b50c3d)) (q (w 0xebc372461f875e 0x21a61d986d090a3 0x259a439c3b30da9 0x10c4431856b0b26) (w 0x156444e48a38772 0x23f419e859305a6 0xbfc45148c18772 0x1b5c4d188a39182))) (q (q (w 0x1ed408681090766 0x121c3ba87910902 0x2342460c87310d2 0x121c40388c1021a) (w 0x247a460c7750f5e 0xebc37348cb8016 0x234e1d786e2919f 0x228a460c48d1181)) (q (w 0x228e37c86f11356 0x187e00780130c3d 0x18342c58a1911c5 0x1ebc44387a90f62) (w 0x436460810d11c7 0x18be31783d511e1 0xcb444d83d50c65 0xf5639082e31052)))))) (q (q (q (q (q (w 0x23c2086c48d0219 0x1834187862f05f2 0x123408687748c67 0x4c1da410d8916) (w 0x20aa1dac009001e 0x1bf2184c2bf0612 0x1bbc37a87011146 0x199a451c4890612)) (q (w 0x268a460c10d0766 0xebc33443b38766 0x2430f43af821a 0xed43ca882a8c3f) (w 0xaf43d643b5873a 0x11441ce837b1056 0xddc451833c8f2b 0x1e542448807118e))) (q (q (w 0xed41ce839f06fa 0x9941804377890a 0x1cc4258886b0932 0x21cc21884a50b32) (w 0xb944248791080a 0x12c43da848f0766 0xe7c08488c1021a 0xe743d482d10eea)) (q (w 0xe7441683770f62 0xece1bb87a90f62 0xbfc12489150679 0x15ac2cf886308c6) (w 0x12c425285930ab2 0x141a1dac4310772 0x21ac1804499842e 0x1ea43d8839d04ca)))) (q (q (q (w 0x11b2180c3771182 0x125c237886b0932 0x166c2cc850d0e62 0x1ec41ce810d0962) (w 0xc041d988c10f52 0x238a086c3770f6a 0x120c1bb8775073e 0x43441343018766)) (q (w 0xe743d4882e821b 0x432237c3770f62 0xfe4237833d072a 0x1e441e5830110e6) (w 0x1ed43ba839f0212 0xddc1d9848310d2 0x424187860c8213 0xddc3ba83b30906))) (q (q (w 0x148a084c3b308f6 0x1ebc1ea87450652 0x436084880d0f26 0x43439082e30ee1) (w 0x122430f880d0f26 0x246a086c1090f5e 0x12c423888fd076a 0xfe408483af0f26)) (q (w 0x1dc41d188f485c7 0x1e4c3d782e30fbe 0x424469861f101a 0x233c3d9810d10a2) (w 0x4243d784890f46 0x1e4c2af882a821b 0x1ebc1e2861f101a 0x1eac27842e38212))))) (q (q (q (q (w 0x42430f880d0ee2 0x43417183c506f6 0x1ebc24281090f5e 0x4243d7847f0212) (w 0x4fc0a185888213 0x19bc3e2865e821b 0xb8e0d588ac8287 0xc0615887c70af5)) (q (w 0x205a18bc43b062d 0x1cd21bbc9cd09d6 0x12d438c43958212 0x89437543af8972) (w 0xece13285e4844b 0xed625a84b70e2d 0x1d3c3de80670b79 0xf16084860f0212))) (q (q (w 0xf5608480f5071d 0xf52237c0670b99 0x203a24cc72b10a6 0x3d42d344a58212) (w 0x169a258c1090606 0xc0c275c10901d6 0x42425b85948a0f 0x12c60ce84b08a47)) (q (w 0x13ee084815d09f5 0xeb22acc32d1051 0x1c7a2b5c8270a86 0x7fc4b043af875e) (w 0x161e13c85868b13 0x165615182a71366 0x4822ccc30310c5 0x1b0a2cdc1090ef2)))) (q (q (q (w 0x1c322cfc6c70972 0x1b922d3c7110972 0x1c12307c6e90972 0x264a30fc7090972) (w 0x3d414347218972 0x1dd61bd87708e6b 0xeba2a5c54b1131 0x4a42ed43af876a)) (q (w 0x39443f43b58bf2 0x4242f586090cea 0x1e4644c85f88ef3 0x424386893d05d1) (w 0x1e4e03984fa85d3 0x1e562e1815d0b65 0x4ea3d1c97b0821 0x7bc4fe47a98356))) (q (q (w 0x1c140ae86708f5b 0x1c143c986708f5f 0x1ec603385b48f27 0x21622d1c1090b45) (w 0x10ec48447b38212 0x48608481208f6b 0xdaa092c1090249 0x424091436b8212)) (q (w 0x49e08481268247 0xe3a1c8c1090721 0x4241c6438f8212 0xdbe084836e871b) (w 0xdb21b8c10906e1 0x4241c9436d8212 0xce608483388727 0x1ee23dec1090f79))))))) (q (q (q (q (q (q (w 0x42442b47b98212 0x1f7e08488708f8f 0x2232406c1091115 0x42442a480f8212) (w 0x12ce08484b2905f 0x1d32428c1091101 0x4242d2474d8212 0x1dfe084877e8b4b)) (q (w 0x21da42ac1091111 0x42445748578212 0x30608480c090b3 0x191a434c1091179) (w 0x42439d46478212 0x1cfe084873e8e77 0x220a438c10910fd 0x4244ed48738212))) (q (q (w 0x21fe08488d890ef 0x27ea3c2c1090f09 0x4244fb48818212 0x105e08484169107) (w 0x472268c10909a1 0x42441a411d8212 0x1e1e0848786906b 0x174a2cec1090b39)) (q (w 0x4241ad45d38212 0x1d76084875c86b7 0x1d423eac1090fa9 0x42402647518212) (w 0x22260848a74809b 0x7e2046c1090119 0x42439e41f98212 0x222e0848a2a8e7b)))) (q (q (q (w 0xec2446c10914e1 0x42410a43b18212 0x60848000842b 0x1d3a08fc109023d) (w 0x42450f474f8212 0x42608485349133 0x21b229aca310e99 0x214c1c844a5894a)) (q (w 0x1ab437c864890a7 0x22e417f88528c93 0x228e23e870690a7 0x196438389e30aed) (w 0x17a410982071086 0x20b41c28581065a 0x1fcc36286ad0df2 0xe1427046498c92))) (q (q (w 0x2972324c6490216 0x1926324860710b6 0xdb2457c53f06dd 0x1e241b7487590ea) (w 0x1df23c4c0c302ba 0x22e6364899100e6 0x1922454c43f1151 0x111422c464988f6)) (q (w 0x17d20c4c1450312 0x1a0433e8689141a 0x21bc14a88be917b 0x162c3d58151001e) (w 0xac442d8163040e 0x154424e83810272 0x230601481728aa3 0x1546228849f0aa1))))) (q (q (q (q (w 0x178c34385910c01 0x136c3cd838e919f 0x9ec13b894491a7 0x79c48081e891b3) (w 0x1ae41aa879091c7 0x1cac4f546b78d6e 0x133409247918242 0x18fa27ec1d909fa)) (q (w 0x9dc47aca3b096e 0x11f40b9427784f6 0x24060f481e70052 0x181436a83550a95) (w 0x1c722a5c4b70dca 0x1b6a484c4b70536 0x19c09249158536 0x247e03281249237))) (q (q (w 0x13f2491c0e30245 0x5dc0eb44fd80ca 0x24e60c8852c924b 0x296a4a3c20d0a59) (w 0x9d4296494d841a 0x259e158895384f2 0xac24b6c0390a59 0x44c04c4947928e)) (q (w 0xe2417d82af0227 0x1ab41d2882d1056 0x138c25949718df2 0x44a4c4c12712eb) (w 0x21041c482fb129a 0xe94415882d12e2 0x94a4a6c6ad0df2 0x4b42e4458f8b1e)))) (q (q (q (w 0x1c724a6c5e9129a 0x12e425b871b0886 0x11624b8c6ad0df2 0x2534270498d895e) (w 0x84c09585c8929b 0x196c196860708aa 0xe0c35686f910d6 0x94047498f929a)) (q (w 0x23e296824301b6 0x36c09581110c0d 0x2534106818b0b92 0x15c29041118562) (w 0x41c2ce80ad032a 0x23c01a839d06c2 0xdfc43583830b92 0x36c071812b096e))) (q (q (w 0x90c34686070e3a 0xb1415182a5047e 0xac40e381110a5a 0x1c544a686ad0df2) (w 0x4ac3034035931e 0x254c10483a50b92 0x253435686f910d6 0x4ac04c85c880af)) (q (w 0x15c0e582a70c0e 0x253401a895301b2 0x24402f8988806b 0x181c071812b0b92) (w 0xa5c0e582a70d1a 0x35c38d84b9055e 0x1c544a6827d12a6 0x15e01a80b7131e)))))) (q (q (q (q (q (w 0x1cc362874710d5 0x133c09384f300be 0x1d3425980e3099a 0x83432c82c50d1a) (w 0x4ac2e4893b12e2 0x253435686f90c0e 0xd405b898f0e2a 0x1be447980570562)) (q (w 0x201ac94d0d5a 0xbd442440018902 0x23e0fb872280af 0x2472048c75306dd) (w 0x1eca06bc429087e 0x1ddc1b7410786aa 0x90e1aa83928223 0x266a1b0c3b90e21))) (q (q (w 0x73a1d2c00d000e 0x1261a180930092 0xe3a049c0cf0f71 0x1e9a0e7c79b01ba) (w 0x30221fc1b5116a 0x87c2be44f383da 0x154c1e1452182ba 0x1d0c35243c388da)) (q (w 0x3c00980148afb 0x1c8e23f8696802b 0xe3a3a3c0650245 0x17c3de475386aa) (w 0x1e9e1aa83708eef 0x1e4644487910d01 0xb5e1df82d707c5 0x1b221f1c0cf10ad)))) (q (q (q (w 0x14fc1b84889896e 0x24ee28684b2916b 0x49a4a6c3551021 0xcdc1b8498f80e6) (w 0x21c24c8c393024e 0x150c1c8499781ca 0x81c4af82b08a87 0x135c091495f835a)) (q (w 0x26ae09485dc9337 0x84c2fd82b104e6 0x26aa3fec01f0ffa 0x188c4d5c5fb04f2) (w 0xa5c41d82b10532 0x7a3fec7fd0426 0x1b5436d84b70002 0xa54000c7fd1012))) (q (q (w 0x202602e80988ffb 0x83415882991355 0x414b87fd0c46 0x1ff641b85a48003) (w 0x17ea085c10b1405 0x42dd810b0256 0x42c09685dc8217 0x302000c0010b76)) (q (w 0xa5c311410b82d2 0x15bc2d24169852a 0x10c425b8872906f 0x7a446081e69357) (w 0x26b639c85a49183 0x57e27f850d02bd 0x26d6158820d02d1 0x1b2c36786970fad))))) (q (q (q (q (w 0x27bc14c85fb120e 0x12dc25987bd09c6 0x192c26b801f0002 0x7c4da801f122a) (w 0x276e05582369377 0x288a4f5c29b003d 0x24ec12949ed84ea 0x12dc12d866713de)) (q (w 0xa5c4f689eb0db6 0x1b5a49dc9bb003e 0x574368848310fe 0x5a44b086d91276) (w 0x192c333801f055e 0xabe4f586db1376 0x1b6a49dc16f1411 0x7c369829b104e))) (q (q (w 0x1e324ddc3950b26 0x27b600f81d10502 0x26ec00f84b71229 0xe542c988269377) (w 0xa6c29186da93ef 0x241c36549fb8da6 0x23242fd84e300be 0x1e3414c856103d2)) (q (w 0xedc1fc864d07ca 0x1b443cc87f508d2 0x422d84830536 0x6b40e884490502) (w 0x1a5c15789bb052e 0x272c40346cb803e 0x6b414d81690f32 0x11244dd86cb052e)))) (q (q (q (w 0x79a365c01f055e 0x74414081ad0f1a 0x1b2c0a9801f055e 0x1d02157c01f13f6) (w 0x270c0b446cb872a 0xabc36a801f13da 0x115c1fb86ca8e83 0x1b2e10386db096a)) (q (w 0x1772483c207142d 0x262c2eec26511aa 0x241c0d681a50d96 0x1b5400f8667040e) (w 0x1d044f58491055e 0x81c3f781688d97 0x7c36586d90e83 0x7a365c2af0daa))) (q (q (w 0x1b6415786d50e82 0x27ac36d86cb08e2 0xfac1e346cb8dae 0xfae40382af0daa) (w 0x21ca3a0c265105d 0x10bc36c89a3096a 0x7c0b488f708fa 0x1b6c40382af0daa)) (q (w 0x268c25343eb87d6 0x1b6c0b4840b0db2 0x83c0b447ef885e 0x1b5422b801f105f) (w 0x5c41a24873855e 0x101c0b4417187ea 0x7c15786d510e6 0x1b4c4d68a3c920f)))))))))) (q (q (q (q (q (w 0x1eb440546d38dae 0x1eb4214480b91f2 0x13fc40587ef08aa 0x1b4c1ca84b30b26) (w 0xfdc48386d102ba 0x1b54333801f10e6 0xfac365864b055e 0x1b6442d816887d7)) (q (w 0xfac48a864b896a 0xfae15786d5003e 0x1ff2365c20b08a9 0x32c05846d38606) (w 0xd8a058c123024a 0x1402054c3970152 0x27411483bf09d2 0x574127825307ca))) (q (q (w 0x102c2ee86d88453 0x199c15786d5041e 0x125c23b822886c7 0x168c39884c90aba) (w 0x116c140866706c6 0x27ac36d864b07d6 0x7c20586d907ee 0xabc36a84070da2)) (q (w 0x10543ad84c08453 0x774092811903e2 0x16ec26b80e103b6 0x1ce44da83e51336) (w 0x16942c984ff09c6 0x57411483950966 0x6442fd86d90da2 0xa640ba840b080e)))) (q (q (q (w 0x1a5431086cd02d2 0x1b6c32586670002 0x7c15786d513d6 0x23544f741f187ee) (w 0x5a44bd805f0f7a 0x192c14080010f1a 0xabc36a89eb0db6 0x5a600f81f10182)) (q (w 0x3020f8c9750245 0x20bc36a4229840e 0x1b5200fc01f055e 0x7c0b482af08ae) (w 0xd541818392803f 0x5a633486650cde 0xd542a3853b113d 0xa944be8454855f))) (q (q (w 0x12e425a86710cee 0x12d433b84af0cea 0x65421543638cea 0x120c1e383f4872f) (w 0xfae457874c878f 0xbd43d5441585b2 0x274a215c343068a 0xac441d85790306)) (q (w 0x195c10281e903d6 0x1bd403380730b8e 0x10ac36144d780be 0x135e02f86f509ae) (w 0x1aa41d3862b075d 0xe041d744e98dea 0x1bd4354839f0b16 0xdf43ba83ae8a03))))) (q (q (q (w 0x1df22a3c6f50d52 0x179c05d85a905a6 0x1bd43548385105a 0x179c429833c8b77) (w 0xebc3b8877305ea 0x1b9449e86d50b76 0x13a428085470c0a 0xe42274c6f50d52)) (q (w 0x1e6c1cf86e5127a 0x1df4092833509b6 0x135c27486c30172 0xebc15580bf075e) (w 0x1bd435487728173 0x2e605c85e7075e 0xcd637a86a90885 0x1c5416c88b10e09))) (q (w 0xcb42a582e90efa 0x20b437285e70176 0xcd438c8501070a 0x1b0c37a86a90c0a) (w 0x2e41b384d709d2 0x1bd435480b90c56 0x5cc5470daa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362001441),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(15,14362787926),(17,130868802688602808906743815),(22,8486322025257252348046),(23,1414189110826254383),(26,16241279009),(28,6789163011584847675537),(29,918840987954061449),(31,128103306305670),(36,71636492556932600411832456),(38,103371644061172647355605014),(40,129207784136843),(41,1058466323385409690),(42,73450951463264431780536494),(43,129207314800841),(44,76471199693203329582866459),(45,1292596318933803034),(59,113812742217867),(61,118211392708743),(70,708171223601909577270332014624),(71,1360149213027319825),(72,1540344881544355862),(73,26296165934664915787972622),(74,792725903595675788),(77,9150639022733872717976),(81,1134992876326101017),(84,14363025563),(87,47189622254745054353503103640284569606),(88,1012721392766761445256486690830),(89,96768768688143),(92,16107184240),(93,1080949682677350433),(96,1425454),(106,85772108693537),(107,1135036313881649322),(111,9298240006267967332527),(129,107214867234971),(131,576523980329639962),(132,86446682307337513307734038),(133,792726452680319022),(134,76171182131329593450250374),(136,170979897163798),(137,96767560523912),(140,14351864157160289263626),(142,265735469504053262),(143,34759975013172765624811534),(144,157232310468630),(145,157232310468622),(146,157232310435854),(147,157231907782670),(156,16980582641),(157,873792345753075846),(158,873796743799586950),(159,124804368777350),(160,14905419600110310195234),(161,94909310753744476157894682),(163,815243352043864208),(168,107214464712872),(171,2089335797133173826439968242941962),(172,13208413748962376736809),(175,1072112596985051201050039861270),(177,16175136941),(178,10847144907794660253702),(180,7018293144695921571928420030791706),(184,70126220951337874474057905),(185,1035927981128999046),(188,7302553858654636807934968194465862),(196,9298244509318241525929),(208,163425616307353245215308726278),(209,10994736881380184383498),(215,1058470171944280203),(217,837765199746654346),(218,1053937981860438154),(219,8633913992795529773222),(220,1053944579064422538),(224,56826586155609843818239467277732888582),(226,1067478468093370536),(228,15302484121),(231,229258577010770),(240,113812741644303),(242,792729753094307879),(248,70370891874318),(252,132503433478190),(264,136905372278929),(266,16644497536),(274,9298140883638609731611),(275,1139509673315336282),(276,16174686254),(280,1094477526070542490),(281,1094477525197996179),(282,1089973376620331187),(283,1089971177462849682),(289,12765664862997775466522),(290,2031861),(307,136351992578168),(308,1974445),(309,8633913992243559088167),(315,9298280541410641150081),(343,1562812298723778615),(347,2028466290842674116885172300431366),(354,133053457694834),(356,1058472370632253645),(362,16617114724944771795730637837180223498),(363,886472062269703259057531052105),(368,12027664488512367419398),(369,69520134529876093897367686),(371,113812943519879),(373,132506990272685),(374,8486466158039662133442),(379,9298244509316563935374),(382,1819518574713471015),(384,76171477058551796005568664),(386,157783878352922),(387,111225787635561995961163824),(388,1026941125993816267),(390,1085496717980950733),(394,120410416210059),(395,76473450479738995181469900),(396,8634062630277010899082),(397,579425459663930110096941596806),(400,269902967976462551764787347462),(401,136905372541104),(403,262466865149147846887761592326),(408,8892357576406250946729),(412,1504245711217672206),(416,113813011087375),(429,576523978181894170),(432,9150638968851158327395),(433,136351656714294),(434,599233709255209296722970951818),(437,188022327492678),(438,188022327492630),(439,188022327394326),(440,1540278906820018198),(443,4243016880121228509206),(444,129207784038539),(451,1121521665232617625),(454,190221619183690),(455,190221619183642),(456,190221619118106),(457,1558295504352788506),(458,3383424),(459,129758144315435),(466,68915929865478614002499726),(468,138553096478876),(469,4243192539750297124886),(470,1558304301049831450),(471,138555110064257),(472,188030850195478),(473,8633760840166997958711),(474,927827295346475041),(477,194620672491619),(478,194621209362531),(479,194621209395299),(480,133055605055602),(481,614092012926716688527108096178),(482,539804123670973337397513945110),(483,1053969871657287846),(485,15705358563),(490,190221619183675),(494,1117024658647875663),(495,70730757467960454830981289),(497,576508584750481434),(499,14942159963120948363279),(501,70374583222294),(505,190221619118139),(509,1288077325875019790),(510,2535600816102142132265419658395682),(511,15089733922307694616582),(512,891425031574052344718489354278),(514,1135039612953878729),(516,111829881547431942942285874),(519,1117020816129196200),(520,1117024664621220008),(522,576517382991372310),(523,940939006663215165999992365082),(530,8670992143371883397274),(533,15302516878),(539,8707921662516351344815),(543,1053956123936522411),(544,1139539913509036205),(545,139104932888770),(546,138554371817644),(547,1135039063399170220),(550,7708226811946787259666526789640240),(552,1974501),(553,16175112368),(560,172627285393437),(567,1134986279256711183),(572,14631403707),(585,1058442681200550027),(588,409872650027139094),(594,576519582283063325),(598,1080983767000760399),(600,481935193209790511),(601,3539072),(605,14351864145614343323654),(606,120410415939723),(607,14499438098204019736582),(608,14315123789751604543522),(609,14942159955973048975366),(610,15089733908562725388294),(611,123617129618052973334986786),(612,3449143),(613,3481903),(614,3514655),(615,3547451),(616,576519580135342127),(617,14499591230488700059682),(618,3514641),(620,3514653),(624,1089956881932107809),(625,3547423),(626,3187043),(627,11031603344631304355874),(629,409868251980709917),(632,1135039063265132746),(633,93469629595694),(637,4722830383870988599310),(638,1771099123350495215633),(639,3547439),(641,10551929455767185498137),(642,3383607),(643,3948013102774603825181),(644,16624574905800796888285198),(646,3547447),(647,16174825617),(649,113812742193227),(650,3947868970543292301326),(654,208915598876787),(655,1035908187906162790),(656,2353044271366085089298874074783786),(657,8389533803),(658,1080944184179867760),(659,2535581007851665260734022372622370),(661,702641815480746012),(662,1089970077414260850),(663,837768498281513018),(664,3481935),(665,3514703),(666,576510782230208526),(667,6641625096038930120737),(669,3449175),(670,4243016879570331844630),(671,3514711),(673,209463072604186),(674,132506923630797),(676,3514715),(678,1116972981198831736),(679,1053922586415644778),(680,16712081627),(681,1859767),(684,9150670554529273585864),(685,2941243),(686,3449191),(687,1085496717980852429),(693,4612194984015260409882),(694,3416427),(695,3481963),(696,1288077325875019802),(698,172634801659954),(699,3800421135784605851662),(700,11745468558),(701,1135009373095297180),(702,15839289450),(703,3449203),(704,16174825648),(707,11745435801),(708,16711540905),(709,125359024046274),(711,51509613241051774149857492653679403030),(712,391845605993062425),(714,124806315090073),(715,70374583222327),(716,109412398870107956041179215),(717,2066283055127843782678),(718,70372703944730),(719,1117024662808698958),(720,1288072926284955665),(721,3440768),(722,3473536),(723,1117024664687747178),(724,13893214406),(727,284753715308032908034016755737),(728,125359024169154),(736,810742502202146832),(744,810742502202212376),(745,2066283061724913541134),(759,833262699429372046),(760,16711549081),(774,126458200187082),(775,1117024663614005338),(777,819735405792378934),(779,837749804301860922),(781,129758144512205),(783,1117024664419311718),(785,963869287847886934),(786,981864992377716826),(789,136904500068509),(791,76171477306278366437531848),(793,76171477306276166676168911),(795,1053962173465329735),(797,1026919683100868776),(799,1135006073687965820),(801,1085495068847571138),(803,1558295504352665629),(804,16712081522),(806,1058448728716075162),(807,136904500273346),(808,1010267275345448851108805279782),(809,9335137994166186401986),(810,11585348008035242688527),(813,125357748928669),(814,102816485294234),(831,203417369329699),(847,9335137998015013798062),(859,104580127140965141401460814),(869,16175169709),(873,4722852930459380867114),(912,1116971881083052111),(913,16711704662),(914,1135039057694302232),(915,2941231),(916,8670987648569691291822),(917,1288079525166710806),(918,783720353071489158),(919,113813010899089),(921,1035947773545725979),(922,172629432950834),(923,10551947481162623344672),(924,3481959),(925,4722884455657577693222),(926,70376865202232),(927,66528239034471),(928,576527280541982745),(929,15839617219),(930,127008023109834),(931,1288055334098911249),(932,1058448728514674830),(933,11142297321521979711530),(934,3506304),(935,576510784042172438),(936,1734183115005916004366),(937,1558308699096408090),(938,1288079525166710798),(939,11142315338119512449038),(940,8965991420966902775942),(942,1771099123350495248398),(943,1139543762806857955),(944,1139543212648317130),(945,10537107514),(946,963850593868234838),(947,16174735529),(948,2842939),(949,3416379),(950,2580767),(951,1134987379708313724),(952,139103523373250),(953,139103523324057),(954,139103523496130),(955,78623671582742),(956,86447346507247450219020379),(957,1085468127255675049),(958,391851652635893774),(959,38690090862199362336251929),(960,2547999),(961,1292563332980850710),(962,70372704010266),(963,4722830383871055749134),(964,255041944812156849504045441038),(965,3416445),(967,100065826799670),(968,10552519497145680920598),(969,594280738806801738289658585130),(970,8486322008206566809616),(971,2176963526167573512214),(972,9298240006267967209642),(973,3416411),(974,2842967),(975,127008023109774),(976,1116990023025008686),(977,9150666052577034363022),(978,932353986194964614),(979,12618090910408099020822),(980,7158178969948368552070),(981,15302484168),(983,8855473083357954695207),(984,837748700830187535),(985,70374851756058),(986,139104396075183),(987,842269899086766219),(988,1771099121151471960078),(989,1035930179346415643),(990,70370891841550),(991,16174882992),(992,16175136913),(993,16174678121),(994,1414189110826229786),(995,68727597850680),(996,284758551601710761349782781978),(997,132503567728809),(998,118211392684167),(999,1695939),(1000,8486484158686758821927),(1001,819754099772031030),(1002,576527280341049400),(1003,125359023997081),(1004,131949046661206),(1005,1135037413930401964),(1006,7651246166),(1007,1288061931168702486),(1008,8633918497494601515146),(1009,2028448957264014187361744988487686),(1010,981868291314892833),(1011,2170465435547780508135207559380998),(1012,3416435),(1013,4612231017761222754360),(1014,8053899350),(1016,1630414672786972770),(1017,16711041110),(1018,8053997654),(1019,16980517040),(1020,113810661818503),(1021,8633913992245169733770),(1023,2028466291749516060052333485178886),(1024,9150639005139001606187),(1025,136903560445975),(1026,13208332681418425950255),(1027,16242229475),(1028,61661710828964941218791560),(1030,576491542320398358),(1031,4722911466257004249113),(1032,576519582283087951),(1033,986406529451647123),(1034,96218677321870),(1035,1414193508872806426),(1036,282270278373146871828672757766),(1037,132506990731465),(1038,673512227711312025688995889160),(1039,14698438810),(1040,9298086821201158496334),(1041,1058466323049865370),(1042,129207985717422),(1043,208915598811243),(1044,9150670557827942875336),(1045,125358755643586),(1046,136904500150466),(1048,1053958323832209555),(1049,13872528072909484089400),(1050,576487143736950822),(1051,2973824),(1052,1507377),(1053,1482928),(1054,2028404386284037923462673126735878),(1055,136353804820632),(1056,1507501),(1057,136905372827879),(1058,8892393589807288295564),(1059,1053962173465329862),(1060,129207314800838),(1061,819734300642893839),(1062,96218677125262),(1063,120410617782426),(1064,3408000),(1066,576493191252230170),(1067,70370891874326),(1068,38690238400125353480118301),(1069,16712081577),(1070,792729753027223687),(1071,932356186829086859),(1072,132506990739625),(1073,13356005721448725102666),(1074,136905372786864),(1075,932341891634348167),(1076,576510785049026589),(1077,125358017364121),(1078,1558304301049831453),(1079,1135039612953886948),(1080,1288059731944095769),(1082,3210102794784923336726),(1083,10552519480646496944142),(1084,1612416766616059942),(1085,4243161012350191083534),(1086,12349415569),(1087,8389599347),(1088,1288061932712206361),(1089,563012083009732650),(1090,96768365830286),(1091,1035948325181448397),(1092,1135020364452995150),(1093,62266542601580736218923030),(1094,86446239810705904330080278),(1095,13893189767),(1096,466993),(1097,1974441),(1098,1950088878576943126),(1099,1085480221950541969),(1100,1288072927291637782),(1101,1135039612953886924),(1102,13208413754460270772294),(1103,188022327492663),(1104,129758144356491),(1105,136905438937190),(1106,71032878431571747085549762),(1107,1540294300586926102),(1108,132506923385005),(1109,1058466323049701515),(1110,8486322025257252274310),(1113,896312544523829383),(1114,1932092074401251350),(1115,9187564045425740382402),(1116,623991300635076552280743608345),(1117,71032730812578761746538634),(1118,579421832443623279607637344270),(1119,8670987639222433071242),(1120,8486322025807343861928),(1121,16175161517),(1122,14020102025498757586995),(1123,76171182131347190535807180),(1124,66195846802871445708161179),(1125,8929210537655118815371),(1126,1080965077316993168),(1127,69520097519281709098131498),(1128,9298240006267967594703),(1129,157786026164250),(1130,11812544665),(1131,16174743697),(1132,9187505471139035340972),(1133,133053122240658),(1134,8929066404872709161106),(1135,11342651537),(1136,125358218690702),(1137,8597218666330316988586),(1138,819740897712545817),(1139,127007486197961),(1140,1135039063264878779),(1141,1612398074985767010),(1142,7505115550093248009750285254524978),(1143,1094495119531794579),(1144,1135039612953886923),(1145,125357345972377),(1146,9298239976027773534337),(1147,132506990731433),(1148,139104396075184),(1149,1540364127829712963),(1150,14020088512500852465771),(1151,1049435480402305164),(1152,9187298300608306823336),(1153,1040428282691272873),(1154,102816552386614),(1156,1089973922818834545),(1157,1950085030084952078),(1158,873796744135131270),(1159,8929066404873044705419),(1160,7158124910807975280774),(1161,138554573168812),(1163,1058470171944542378),(1164,11437499272096421175334),(1165,1288072926284922897),(1166,1135039063265132714),(1167,1288055334098878481),(1168,1414162722278776874),(1169,1288061931168702478),(1170,11142090152090762821673),(1171,126458200121478),(1172,13651113095330943262770),(1173,129207784546474),(1174,1080977172750008378),(1175,113259361722383),(1176,576504186167099414),(1177,927843788289327131),(1178,1080966175620202523),(1179,1085496717980688557),(1180,8929273572105506881650),(1181,1040445325121503367),(1182,1080983767806246939),(1183,1026919682966675591),(1184,68915929865480813361356946),(1185,13208386729564038815782),(1186,8412526042313250930856),(1187,8929052892974449565810),(1188,132502963724459),(1189,101716571013289),(1190,4722884455656772526159),(1191,1035929631335964806),(1192,69518621698681124309262435),(1193,1089972826193207410),(1194,9298248963432396005392),(1195,7600878270131204579382),(1196,8486321992267675230262),(1197,1026923531257372819),(1198,1058470170803527855),(1199,1085496718114906287),(1200,16711549097),(1201,788223404620783751),(1202,1085496717980590253),(1203,1089967878390882418),(1204,1053944579802652841),(1205,12282306705),(1206,4908798740426169514289282929533042),(1207,109412398870107956040917039),(1208,133049564938353),(1209,16174678189),(1210,2351232),(1211,12282355881),(1212,932341341543014539),(1214,1085467577835462710),(1215,837769596718465051),(1216,819754100107386934),(1217,927841582420713487),(1218,129207314800782),(1219,8892384588107202551974),(1220,70370489188366),(1221,623996742093032377854448730280),(1222,139104396050608),(1223,1288072927291588630),(1224,7018560560291902968519433935601686),(1225,1116971880479072335),(1226,9298276032309361516649),(1227,1288079524898250777),(1228,8707921672960638042284),(1230,1026919682966675598),(1231,1035926882221416550),(1232,1116991675178483832),(1234,13355924648408021327914),(1235,74962292980016535538368664),(1236,125358755561629),(1237,68727262290027),(1239,1089984369185931377),(1240,1062978719843836079),(1241,124806650757288),(1243,9150404784419448447030),(1244,108203325485551235583762502),(1246,824254950485901447),(1247,13892935819),(1248,16175169705),(1250,16175128745),(1251,127005338452137),(1252,8671005662968670707912),(1253,1058472918575866025),(1254,11437499272096421175318),(1255,1022418831984132266),(1256,1053941280395296874),(1257,1026919682631098536),(1258,927840490828922958),(1259,8486430115490425069607),(1260,119857236893723),(1261,1089987120515678387),(1262,8486484121854260568154),(1263,8892141388229699272872),(1264,96768767647783),(1265,8929151952371149299727),(1266,117657945169943),(1267,8633913996085943459883),(1268,70729023428980979902242951),(1271,117659959230487),(1272,8486186851289478258711),(1273,1288079523153321998),(1274,1035926881885814886),(1275,70377133711467),(1276,1396163716999208998),(1279,11437247068317056942099),(1282,86447494243329625943932975),(1284,932341341542989959),(1285,222109000056931),(1287,1914089222441812010),(1289,1085496716705767594),(1290,132506923163821),(1291,8892366571509669814442),(1293,107214934474920),(1294,1558308699096408093),(1296,68916815309192502525001883),(1298,68916815340722098231640220),(1299,16980402344),(1303,981902378725490711),(1305,837769592356388891),(1306,13208332681419566997542),(1307,9298240005716868702286),(1308,810742502202245148),(1309,1080962878159519856),(1310,108203104088588605979025455),(1312,94909827478753528008081455),(1314,927843781712404495),(1316,1134986279256989775),(1317,139104396075177),(1318,981883686357368922),(1319,1139543212648358057),(1320,8855473044873370263623),(1321,1117012566838542363),(1323,16711491729),(1327,119858043002970),(1328,76473450479738993033724076),(1329,76473487400253686019449006),(1330,1135026965348057115),(1333,9298212957725321977899),(1334,12281905238),(1335,8043708259918338547727),(1337,981886983817609243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x852174c4810429 0x107a19ac4810172 0xfcc2fa44d7906e 0xd41fd44e98bfa) (w 0x3d434545018ce6 0x11ec12245478dca 0x73425784448a97 0x177644a84b28b77)) (q (w 0x2152310c0cf04a9 0x1db4230464b843e 0x199e25b874c8caf 0x49a398c2031205) (w 0x118623080e30eda 0x1d6e067879f0dad 0x12d438a86490e35 0x11c02e478d896e))) (q (q (w 0xc62023c0970132 0x1eb600580ff1062 0x1fbe105820f0a59 0x1d723fec0bd0e9d) (w 0x6043a4475d80ca 0x1c1a405c1ad03d2 0x9bc526475b8eb6 0x1cc19c427184e2)) (q (w 0x20de03287b8905f 0x79c429c1fd0c75 0x15f2115c22b0ef6 0x242c259457d8876) (w 0x1e9e16c87a68ef7 0x492026c04d0d71 0x25d43aa4855817e 0x21ce3e786928eab)))) (q (q (q (w 0x22560c1824113a5 0xf1a457c2050561 0x101c48183f50846 0xdba1e3c8f702d6) (w 0xafc1a344238186 0x38c42b48b1857a 0x195e32b87de920f 0x173c2fd806510a9)) (q (w 0x12e44d045cf8b5a 0xa9415485fb9476 0x242e1d7896b10ab 0x1b0a48ac2e90902) (w 0x266442348899112 0x1dc425782f50aa6 0x5144bb839f0746 0x12e40a483af0d62))) (q (q (w 0x183e1cf860e8aa7 0x25dc060806510f6 0x1b542438715025a 0x1aa43b985e7091a) (w 0x154c2e38149075e 0x245417484810b3e 0xd5405f84988aa7 0xba442a83ae8933)) (q (w 0x18fa2a9c4810aa6 0x24564d0887b896a 0x24523c6c78d0e39 0x1eac10583a90546) (w 0x114430686330b02 0x120424582e910e6 0x154c3b38553091a 0x1b64032877c85d3))))) (q (q (q (q (w 0x1d72319c5cb0bd6 0x121c531475d81c6 0x11441cf86528efb 0x154c17488730ca7) (w 0xaa415289d485d3 0x154e17485530ece 0x8544b5c4b50d8d 0xba42a986c90902)) (q (w 0x85414d83ae85d3 0x99a2a9c2e90902 0x194a43dc29510f6 0x21ec15289d502a2) (w 0xba410a8767052e 0x712174c4810aa6 0x1dc3d241c587ae 0x140e094850280ef))) (q (q (w 0x21ea2a9c4b51065 0x114443747a58536 0x20a622888289067 0x1562176c7cf05d9) (w 0x6440c445598596 0xe960a883a48313 0x47a03bc00300ed 0x3542e7411f817e)) (q (w 0x21be25a84aa8b9f 0xeba4bbc1ad03d1 0x12e43ea427784ee 0x156616785588fab) (w 0x35a08fc129023d 0x7343ed40d7835a 0x152e2a5846c8fb7 0xf0e1e182c308d9)))) (q (q (q (w 0x160222cc40d08b1 0x12d435a897b840e 0x173409788b89337 0xe0c2c085ed0426) (w 0x1b6c2c5899b0182 0x12d438086b50c16 0x122c1d082e90666 0x8541cf83af091a)) (q (w 0x172c09786329173 0x16042f587a10426 0x182438f848d0706 0x1bf4358858b0742) (w 0x22e43848a6d05b2 0x8541cf83af0916 0x1c8405c463385d2 0x1824071868e8e43))) (q (q (w 0x171a3d0c9350972 0x1b6a45cc5cb0972 0x47e2f6860b023e 0x17ac36c84990d1d) (w 0x1baa08fc11f096a 0x172a24cc6e9096a 0x7e24cdc5cd096a 0x26864cd88b90552)) (q (w 0x2684485857903f1 0xba403980670182 0x19c2e049a180be 0x26864d082149347) (w 0x14bc3be84b113a1 0xba410a87a5122a 0xac4138883b0ece 0x7e40e886330426)))))) (q (q (q (q (q (w 0x72c0e6884484e3 0xac413982710963 0x12d434842718426 0x12d430442738d1e) (w 0x89624c80eb044a 0x55a12bc257028d 0x76c11186d10d9a 0x132c47d8735114e)) (q (w 0x137426f876b0a76 0x49c0cb819b09b6 0x95c12c80b7023a 0x123424584870f1a) (w 0x12640fc82711342 0x7bc11f826f0472 0x9cc11289151076 0x854134876710f6))) (q (q (w 0x47c3c6411d8c66 0x268406a848d090e 0x1d9c43d849904e2 0x474319821504d2) (w 0xc0c0ce84ea823b 0x14bc53089d1023f 0x29344d98a390536 0x1d9c319811d054a)) (q (w 0xba413481f903a2 0xaac48a859c823b 0x47415181f9033a 0x8520abc2690ece) (w 0x7445308223922a 0x47415189b303f2 0x55a0fcc76704d2 0x14bc0fc89d101ea)))) (q (q (q (w 0x18cc08e82a3149a 0x88a0abc2690ece 0x47415181570536 0x17f208ec76704d2) (w 0x12e430241578256 0x242c39041f98c12 0x1a2c25c868e8447 0x47411182148473)) (q (w 0x181208ec48105d2 0x292210ac60b096e 0x202a111c0b9096e 0x19a212bc8bb06f2) (w 0x19f212cc5df017a 0x21da137c6b901ea 0x2302138c9d9060a 0x1ff42ed42e9834e))) (q (q (w 0x1b3607285f28c67 0x1ef2368c0bd10ad 0x8ec40c4721817a 0x1994319867c8e6b) (w 0x1cc36146338d72 0x2b606880ac8ecf 0x10b2068c20310a5 0x1b0a0e2c427038a)) (q (w 0x33c336420394a2 0x54c0ae84f28efb 0x214e08e801e908b 0xdac44f89570ef9) (w 0x724397477d86da 0x1cbe244801e8393 0x21de1d1814910d5 0x19ca43dc1fb0181))))) (q (q (q (q (w 0xb644dc48fb823a 0x255e4d189d49217 0xe9c2ff85f70ee1 0x1a1433d87709343) (w 0x26b64ec8a729347 0x26d62e2812b0c05 0xee106803b008d 0x16ca023c8d30241)) (q (w 0x33c26686650b42 0x16722d0c8570e9a 0x28cc33448d3833a 0xb7c0b083e89373) (w 0x229c3ce864682c3 0xafc21649bb86aa 0x17024e1c1ad0586 0x171c14b885b052a))) (q (q (w 0x1284252899b096e 0x2164201899a894b 0x115422b842f11c6 0x15ac06085c7040e) (w 0x141c0758195033a 0x128408e84a50b6a 0x3244ff44038606 0xc7c19284188193)) (q (w 0x5fc0bb83e4863f 0x1a241dc868682ff 0x12864ac866e864b 0x174a02bc05705a1) (w 0x14cc19c44a580be 0x13d627a81a28a0f 0xc5a2b5c7590c99 0x1f8a18bc43b0c36)))) (q (q (q (w 0xd4c4d2804505ba 0xce418f82f106b2 0xc0c40883b9075a 0x15242d2856f0a62) (w 0xabc1ea42f18e9a 0xc4c42f42af86aa 0xc7e1fb88ea8627 0x103a1a9c62f0685)) (q (w 0x1942e3435985f2 0x10ee194888e87ab 0xb8a298c53f06d9 0x182203fc00300fe) (w 0x1e741c742e390fe 0xfe4131873c8c37 0xf9c505462f8972 0x1e760ce87570e96))) (q (q (w 0x13941f384fb0779 0x7cc0fa84c10282 0xef60ce896f0f3a 0x22a422a84370365) (w 0x6ce509830b087a 0xc2e2de84030b59 0x2672201c2a70a5d 0x7a21bc977052a)) (q (w 0x6444a2479d88fe 0x114c158883b052e 0x79c0a9859a8323 0x21664a488e28fc7) (w 0x1dea3a8c0650ea1 0xd44408477b93c6 0x201c4e582c490bf 0x1e1c3ad488f81be))))))) (q (q (q (q (q (q (w 0x2f427e475b8f7a 0x19cc484875a9153 0x1d6e0fb8065023a 0x96c4a985d30bd1) (w 0x1c543f782970562 0x19408e86730eb6 0xa64303475b806a 0x228a475c12b0fdf)) (q (w 0x1374264825502ba 0x174c13288990e36 0x174e08e8673017a 0xbec01e818b0561) (w 0xa5c4a9403d81b6 0x174c2f4803d0317 0x1943ad86c511d6 0x85c32c85c90106))) (q (q (w 0x8b4053800b000a 0xa5c4b6403d814a 0xa5c4a3418b8316 0x138425280968ba7) (w 0x8340c782990bd2 0x474339825b0a5a 0xf40c585d3052e 0x85c053822d014a)) (q (w 0x12ca01ec11d11b6 0x1c6c14d871d096a 0x21f4162418b89c6 0x1d1a252c29712a6) (w 0x12942e444e18256 0x1fbc0c5865909c2 0x140427d87dc89c3 0x1c6c25a811d0ce6)))) (q (q (q (w 0xa4c0ca85c900ca 0x1c7432c84a50316 0xf427080dd0536 0x57404986d68317) (w 0x7bc23e870708fe 0x4ac08e86730be2 0x172403282990c0e 0x24e32c818b094a)) (q (w 0x17a408e87210ce5 0x7dc27e418b8126 0x1c54484818a894b 0x265c3f7418b806a) (w 0x47433984b309c6 0x138637380930bd2 0x1c744c289f70e1d 0x1c544b884e10536))) (q (q (w 0x62c03986c500be 0x2f4498418b8cb2 0xd42f4811d0ce6 0x13f632c86c50126) (w 0x14c203840d1391 0x13f44df84570fc2 0xf414982c5041e 0x19ca01ec4e10316)) (q (w 0x17a4094811d0da2 0x37414c86070126 0xa6c3c6403d807a 0x1ab4329403d807a) (w 0x1cc13840538f1a 0x14c3628035033a 0x14e346878d074e 0x14c387875f0d3d))))) (q (q (q (q (w 0x14e01e878d0cb2 0x14e02989710e29 0x1d3426680350e6d 0x1d52049c6e70d1a) (w 0x1b1401a842b00be 0x1a3432c86f90126 0x14e02986e7007a 0x11dc23a83fd0e79)) (q (w 0x18d438a84ab0952 0x21443c5871d0d56 0x1c6c132839f0f1a 0xf042f4811d0ce6) (w 0x163c3bd409380a6 0x7bc10980c3101e 0xe8441583010dae 0x143437b86ab073a))) (q (q (w 0x1a341cf878d0966 0x1c6c13286f90d5a 0x24c2f4811d0ce6 0xf402983330782) (w 0x1ab437c864f0cb2 0xa94296409380a6 0x1e3438384070552 0x7bc38a815d08ae)) (q (w 0x6743ab808f03ba 0x474339870f0966 0xfbc424408f80ca 0x132c0478729100e) (w 0x19409284df09c6 0x4743398659017a 0x1b1401a803d0d1a 0xef2047c0530126)))) (q (q (q (w 0x181c155871d1242 0x15bc3b580e301da 0x169442888570996 0x18d438a80bd12e2) (w 0x47433986f70d56 0x62e387819d006a 0x24e2203c39f0f19 0x62c3e088d70546)) (q (w 0x17c3038985054e 0x47433981251102 0x101c05e8975006a 0x19cc32c808f0b92) (w 0x14c01e868d023a 0x17a201ec0930d8a 0xf6029803d0782 0xe4a029c6ad0b01))) (q (q (w 0x15240778857013e 0x47446e408f8e9a 0x94a049c1ab0016 0x69444a418b84ca) (w 0x101e02f81228783 0x22021efc14507bd 0x31c4c84305860a 0x20ec296435786ae)) (q (w 0x137e1ed87dc881b 0x1e3437380350ff9 0x38c1e0868c89c3 0x10321e0c03d0df2) (w 0x7a41e08607054e 0x142c266850100be 0xac412d89f90b36 0xf401a815302d6)))))) (q (q (q (q (q (w 0x47433984df019e 0x79c0e1840c8783 0x1c52206c03d0782 0xdbc25c82d3078e) (w 0xd423e871b0f7a 0x137429d8673019e 0xf040f5805f0a02 0x103426f811d007a)) (q (w 0xf40ff82c48783 0x1e3448342c58782 0xd415182a50c0e 0x47433984df019e) (w 0xf040ff81fb0a5a 0xd6162868d007a 0x14e01e820700a5 0x1dc438e878d13ed))) (q (q (w 0x1c5438786ad0df2 0x21644c5405380a6 0x81c44d83230662 0x9943ea42c58596) (w 0x1c6c01a87070647 0xd412382c50e2a 0xb2c43585e9007a 0x20b437c86ad00a6)) (q (w 0x1be435680530596 0x181c4cb86e6858b 0x21ac2f483a7073e 0xb1437c86ad0596) (w 0xb1602984b309c6 0x1c541e0c2070f7d 0x1be4221871b0972 0xb143c6803d0d5a)))) (q (q (q (w 0xf0401e405380a6 0x21ac19185e8858b 0xb1438a882d0e36 0x1c1c35686f90596) (w 0x1f5438342c5806a 0x196c18042cb806a 0x1ab437c896712be 0x14c50a82c5048e)) (q (w 0xf21e0c03d040e 0xb2c38a83c10f6a 0x26ba165c49100a6 0x81c38a837f114a) (w 0x9942f488af0562 0xf435686f904b6 0xb2c1628053006a 0x1a3428186068597))) (q (q (w 0xe142f4829b0556 0x13842f443c18fe6 0x1a344168385073a 0x1ab437c8207111e) (w 0xb2c38d8053007a 0x23040d388d8878f 0xf401a86f90562 0x138c1e083c712c2)) (q (w 0x1c6c02982470966 0x1dc43c640358596 0x1ab437c82c5006a 0x3d4093403591f6) (w 0x14e2418034807b 0x1dc42f684710e7d 0x17ac2ec85e1006a 0xdf42f1837b090a))))) (q (q (q (q (w 0x69c2ac85e6834f 0x17842ec882b06fa 0x11c44d541a78912 0xb2e1ef8456858b) (w 0x16621e0c4850069 0x12dc3c243c78772 0x10364f0828487bf 0xef226fc47b0069)) (q (w 0x15bc10f8219043a 0x12cc2d284d109fe 0x16cc0338664843b 0x172c03386c6877b) (w 0x1b9425285bc89c3 0x13f612d89f8894b 0x14062f380c30ce1 0x180a281c4cd0245))) (q (q (w 0x14b609380e3074e 0x169a2acc7730bc9 0x1cc36084430ca6 0x7a2c7c6f10d4a) (w 0x3ac23f87970186 0x1c0c0ae862b0c06 0xe14371847d0bca 0x19bc324821f0c9e)) (q (w 0x1c3437886a5023a 0x27343c0852c8b33 0x474337858f017a 0x14b608e866f04ca) (w 0x57416c811104a5 0x7c06184830e06 0xd432987750d82 0x47433782650a5a)))) (q (q (q (w 0x29ac2ac86f10d4a 0x1a242cc8801096a 0x1c3437886a503a2 0xa5c14a89d08223) (w 0x1c4c25a871110b6 0x44638681110536 0x12dc2d384430e25 0x1a9437881110892)) (q (w 0x22f409485f48223 0x2632296c39f074e 0x1a429645598426 0xbe42eb85590b6a) (w 0x19f41d1877110d6 0x1a1433d82390ca6 0x1a142218111033a 0xa6c088819d0cf6))) (q (q (w 0x1ad425a86b08a5b 0x53c0a489148ab3 0x169e10787a48b1f 0x163c415832d08aa) (w 0xdf41d782970ab2 0x62415845c98a5a 0xa5c14a8915041e 0x73c0af45d3875e)) (q (w 0xd5445385410a72 0x30c0ae8551149a 0x25f442185d113ea 0x7bc08e864910b6) (w 0x73e25b80b882bf 0xb7c27c853b0381 0x574061878903b6 0x173437f870b00ca)))))))) (q (q (q (q (q (q (q (w 0x11f408e8677003e 0x20b42c5831d0dd6 0x8340e786b50bda 0x11140af88f50292) (w 0x4cc158884103de 0x47400f8111033e 0x17242e98381070a 0x14b42e9849f0a5a)) (q (w 0x83c3e5415f852a 0x7061d78297122a 0x171a0e7c96b0d91 0x19c218ec5cd096e) (w 0x111608e8677096e 0x127e285853f114d 0x58416f80230ac1 0x1f9c2da80630066))) (q (q (w 0x974130822111ae 0x127c129825504b6 0x67433c86830186 0xe142eb402382ba) (w 0x1a1432786810046 0x1a1c13986490cf6 0x11f4192879d033a 0x9cc25b868b0c92)) (q (w 0x14b40af89e714d6 0x8e088819d023a 0xce35a84b70d51 0x27bc031c0bd034d) (w 0x19c425c86748223 0xee4200415f823a 0x17b425a85ea82c3 0x1d2c3938a3c833b)))) (q (q (q (w 0x11fc1b4801e84bb 0x4741dc846507d2 0x9542ae84f70fd2 0x5743a584f90992) (w 0x19dc25a867484c3 0x127e25b85ec85bf 0x14b610a81290176 0x144a29cc12b0eb9)) (q (w 0xe1404a451385a6 0x15861d1803a812b 0x7e411c812b04e1 0x12dc38242719172) (w 0x25cc48a45c98e16 0xb7e08e82de8ba7 0x13243a588911231 0xa1428c85170996))) (q (q (w 0xc122f4c15d043e 0x20ec2e9430581c6 0x180e46a85f10ba7 0x1f4a303c11d134d) (w 0x192413d85e912e6 0x904011811d0c0e 0x9ec4b9852e8c0f 0x180c120860704e6)) (q (w 0x4443a846038562 0x17440ae812f023a 0x9ec4828a390b82 0xa5c14c811d04fa) (w 0x8c30182b1052a 0x9ec3e587a484f7 0x9ee30182970562 0x9f638584b50e11))))) (q (q (q (q (w 0x180e14b87a5138a 0x180c42d847d13e9 0x1602301c297052a 0x18d613d847d0d46) (w 0x174a32cc2691229 0x9ec31a827d138a 0x2354303870a84f7 0xa9c3b1863f138a)) (q (w 0xab22e9c2b11076 0x19640e0c1450382 0x216c258863e8c6b 0xac42e986350be2) (w 0x160213dc27b1076 0x12c641d897302a2 0x20ec158885b0381 0x181c34741c18962))) (q (q (w 0xac442d88d50e12 0x12c44e2827b096a 0x18020e0c1c10532 0x27d434382a30a72) (w 0x7040f7820b041e 0xa5413dc47d0046 0x1e54105820f13ea 0x704109811d08fa)) (q (w 0x197c29c85f28963 0x5744be82950546 0x84c0f787950962 0x47423e80230382) (w 0xb4c19e86648963 0xfa433482ff0606 0x19b4250864f083e 0x47433586630cde)))) (q (q (q (w 0xa5434445d38c92 0x29322ccc9d10b32 0x154414a89d5134a 0x19ec1c086428aa3) (w 0x17a60a786490bd2 0x18fc29784a30a41 0xb4c19e85510bd2 0x106c1f483f705fe)) (q (w 0x19241dc825d083e 0x13e42ae84f70ada 0x180c13d425d83ae 0x174c2cc825d0b86) (w 0x13dc27c856d0aba 0x112423e84b103ae 0x84c0f7820b041e 0x1c420ebc0230382))) (q (q (w 0x169a12ec713096a 0x9ee0eb81c10416 0x7a20fc3591065 0x107a251c035090a) (w 0x107e0eb81c1041e 0x196c24c82250759 0x13dc3cd85590b16 0x8c0f7806903b2)) (q (w 0x84c4cd820b0b1e 0x9ec139825d0382 0x1a620f840503ae 0x10ac112805f0a29) (w 0x1a40e7858b0cb6 0x9ec139841f080a 0x75c2ac858f04ba 0x1a60e081ef0416)))))) (q (q (q (q (q (w 0x14e42dc41c18ca6 0x19f42c081ef0426 0x8c0e085f90536 0x70603483a710e6) (w 0x87c4a1855b0509 0xa6c08f867a839f 0x1a435286990bee 0x47c52641d78382)) (q (w 0x27442978a39073e 0xa6c15582a9054a 0x1dc208fc1c100d2 0xe7c2dd81d708b2) (w 0xaac08f820f0292 0x4e41b1406980d2 0x12dc386411f823a 0x1a405c41c18e26))) (q (q (w 0x9dc43e88f48173 0x1b920ebc297052a 0x30c24f425d896e 0x9ee222811d0a02) (w 0x7643ca81f70f5d 0x3ac307436383ba 0x2560e58094880b 0x9820e5c51307d1)) (q (w 0x198c2214261843e 0x73a20fc11d0cd6 0x73e0ae82610896 0x1aa4352867b0d46) (w 0x1bba130c0690046 0x1bc437a8685039e 0x1a401182610886 0x137c23e841f0536)))) (q (q (q (w 0x5240a685fa839f 0x13f41584261829e 0x132c264874b03de 0x101414485190a2e) (w 0x7c14d82390046 0xe9c0fc811d090a 0x57c241861f02ba 0x107e01a8069039e)) (q (w 0x574067872f0c3d 0x8c08e81dd024e 0x116603481cf02be 0x17c039842b0b3d) (w 0x146c26584cd08b2 0x8c3d0828b0a32 0x107c11c821f04c2 0xa6c03481cf02be))) (q (q (w 0x11f42e441cf874e 0x1db4438428b82ba 0x24d434585e70f8a 0x17b41828690883f) (w 0xa5c10a841f096e 0x25842f888f5054e 0x11141d780231076 0xc1603481cf0382)) (q (w 0x17c039842b1111 0x73c0e080e30a2a 0x70618281ef00d2 0x22a420fc3850bd9) (w 0x1a440eb831d0256 0xebc01187010382 0x7bc03481cf088a 0xe142f34459860a))))) (q (q (q (q (w 0x75c18e812b1152 0x12dc37a81c10d16 0x11141d7802308b2 0xc140f78069039e) (w 0x116609688a88383 0x824242c2a311e9 0x107a24fc3af14ae 0x12dc24f831d08b2)) (q (w 0x7bc0e082150172 0x11141d78023060a 0x23d2011c069039e 0x1a60a78149029a) (w 0x2e634584b70d21 0xb0c01181d1117d 0x286a0e0c2bf001e 0xca0e7c85b052e))) (q (q (w 0xce0e081cf0536 0x1e5a0e0c25d0dd5 0x111410f80f50516 0x7060e084df04f6) (w 0x229444481d70445 0xcc034837d0702 0x70405c847d0046 0x70608e837d003e)) (q (w 0x73e0e080330885 0x5341eb829b1331 0x11f423d8807039e 0x70601181d10382) (w 0x193c0e7c39f00d1 0x22da0e0c0330382 0x8c0e08451093a 0x4b441b40338066)))) (q (q (q (w 0xebc109899b017a 0xb7c0ce883b03de 0x12e42f341c18066 0x70615281c083af) (w 0x156425c857d0d51 0xe22111c4130d62 0x9f4019881b0912 0x97601982df02ba)) (q (w 0xb7c10f829504e5 0xa2e227858084f7 0xfd424482f50711 0xe0606e80ae860b) (w 0x13641d0839b0c16 0xeac1a7850b0932 0x30c13d887504a2 0x20ac3e0801f1336))) (q (q (w 0x8c0a78223023a 0x1acc019819d05be 0xedc21080350dfe 0x10f4241828b060a) (w 0x88c25a826504ba 0x674011813102a6 0x57413e815b02aa 0xa9401981c105be)) (q (w 0xe6c1c08608883f 0x142c24c84d90742 0x21d412883ab069e 0x7c4cd80c304f6) (w 0x53c08e882b0f82 0x9ee37d86af05be 0xa54097865704e5 0x1f044cd82a30c12))))))) (q (q (q (q (q (q (w 0x92c1248033033a 0xc141db842104f6 0x67409881530446 0x57413e815b02aa) (w 0xa9420f81c105be 0xa2c011843d0066 0x14c01980230446 0x70416f815d04fa)) (q (w 0xa9412e82a50066 0xa941d7412f8382 0x2152097c033025e 0xa6c530419d8066) (w 0x70601181d11366 0x6740e0820b11f1 0x24520cec12f0046 0x4bc0ce83af1186))) (q (q (w 0x1602097c0330046 0x88c1d7812f041e 0x17aa0cec0330046 0x1bec05741d783ae) (w 0x56c1d8825104ca 0x136429f84c90262 0x146c28b80c30f2e 0xd440b801f043e)) (q (w 0x22e424184050912 0x8e40ba811d041a 0x7e40af81d70536 0x67452780330556) (w 0xdda057c023025e 0x57c158840504b6 0x120c00f80350186 0xa6c11c811d0912)))) (q (q (q (w 0xaac0fc815f03ae 0x6745278033015e 0xf92057c023025e 0x13943dc83bf0896) (w 0x65c41e84c100de 0x57401184130336 0x1c5c35786fb043e 0x1dac2ae82650512)) (q (w 0x4a426d84dd0b36 0x1e5c10c81351102 0x187c0ba815f02ba 0xa6c11c8405015e) (w 0xcc09782ab03f2 0xcc0af80bd033a 0x4bc0ce8a4b03ae 0xeba019c0230066))) (q (q (w 0x88c01982610ee6 0x20943b840af8046 0xcc0e8829b0706 0x1e92097c0230446) (w 0xdfc00f419d852e 0x15241c7835503af 0x15401a88170a36 0x474151883b044a)) (q (w 0x67413982df03a2 0x2bc3eb849911ee 0xcc09780230446 0x4bc05788f7122a) (w 0x163a02ac0af0d96 0x7e6435819d829a 0x88c0ce8055087a 0x4bc05780330046))))) (q (q (q (q (w 0x7e415281c080ab 0xe0c207854502c6 0x224c02a80230446 0xcc1c28033015e) (w 0xce039803c8047 0x279201ec0e300b5 0x16bc00f405580c6 0x174423f803501d6)) (q (w 0x28e43e9852f149a 0x25842f8839f08f6 0xa9415582a9023a 0x16e158825b0536) (w 0x7ac0ca805f04e1 0x21540c1894b0ac2 0xac414d82ab0552 0x3042578743073e))) (q (q (w 0x16e3fb805b0046 0x18e23f80cf003d 0x3ac40b87690485 0x293401a82ff003e) (w 0xe7c23d81c508fe 0x289c51c87d30a5e 0x16c10381ff10aa 0xaa401180c1023a)) (q (w 0x16e14d82a50556 0x7c4cf8409044d 0x274408e847f08fa 0x215423d803500b6) (w 0x8c060820703fe 0x205a057c2a50552 0x2bc2c184cf00b2 0x215423d8035043e)))) (q (q (q (w 0x81c0ff82ab1472 0xa9415480230182 0xd5407587c880b3 0x7c52689f5032a) (w 0x11fc0e7847d1202 0xaac51c8139023a 0xaa44a2805b13a2 0x30423d8035054a)) (q (w 0x11ec01a821f0046 0x2be02c896100b2 0x8c06089df10a9 0x25a2097c2a50552) (w 0x16c01180c10536 0x164057812f0562 0x47c221815e80b3 0x47402c866b0cc6))) (q (q (w 0x2be2c480c080b3 0xa94154852f0046 0x8e208fc29b00b2 0x14bc0ff811f0596) (w 0xa9414d805b00b2 0x16601180c10552 0x270202dc19108ad 0x81c2ac84570516)) (q (w 0x8c0608059075e 0x4be195833c823f 0x47c02c81cd1229 0x81c41d891505d6) (w 0x8c0608059075e 0x47450b411f823e 0x219401180c1040e 0x8c0608207023e)))))) (q (q (q (q (q (w 0x2e407187e28273 0xa9c14b82150a5a 0x17c412d827700aa 0x47c01180c10562) (w 0x57e02c8139088a 0x85405c80e30a79 0x23d422282a3052a 0x3040af81ff03f6)) (q (w 0xe141be89ef0046 0x47408f80590272 0x1640fd848482c7 0x3040af81ff0272) (w 0x11f408f41918046 0x70623d811e833b 0x2e402f803d1245 0x23d42228295108a))) (q (q (w 0x64410a812b03f6 0x58c2e48205063a 0x7fc02c81c1006a 0x67401180c102be) (w 0x70c46c403d8272 0x114c01e811f0562 0x4e601180c1040e 0xa5410a85910171)) (q (w 0x7c01e81950546 0x47c1c28725023a 0x70c13b40b980b2 0xf402c81390562) (w 0x7fc05c89d28273 0xdf403481fb007a 0x30409c8207023e 0x25d4011c0590046)))) (q (q (q (w 0x47402f88ac807b 0x143a684cd0246 0x16606e802307b6 0x4ac2f581c90b95) (w 0x1a630486fd0252 0x19d202cc0f700b2 0x122424586d907c6 0x3dc03480590e12)) (q (w 0x49202cc02301ba 0x8c3bb406980be 0x1bf44ad81e68173 0x20544bc80810a9a) (w 0x1b641bf85ea823f 0x17aa09cc0cf017a 0x1334034812d01b6 0x29409c82550a16))) (q (q (w 0x1ac41498217121a 0x54c03e85cb1296 0x2042a68059030a 0x59c33a8979102a) (w 0xf7202cc267023e 0x7b40f3807501a2 0x197414980590d8e 0x1e0c48d40698dfa)) (q (w 0x1d406787f480eb 0x172c14c86090256 0x54c0b981810f6e 0x116c02c86c700d2) (w 0xa4c10b82310cea 0x13843de40698006 0x99c30489630252 0x2f401180590532))))) (q (q (q (q (w 0x99a03ac6750bd6 0x1bf403a893f11aa 0x1a43ac82310cba 0x264a034c6b10526) (w 0x8ac38b89bd00f2 0x1b1c37e88db02da 0x1d6002806900b2 0x1c5c17880d10165)) (q (w 0x18e437d86af078e 0x8c2d2856f0dfa 0xa84436860880f3 0x8b436380790e3e) (w 0x1d342a480750a9a 0x16403480350e12 0xc6437440798046 0x1534055871100f2))) (q (q (w 0x1c7a03ac05900ea 0x26c421784af0956 0x201c1ca859300ea 0x1a4049802300d2) (w 0x8cc01a40698526 0x1ecc2c988c480eb 0x1e601183950f0a 0x24e011807303e1)) (q (w 0x142202dc20700b5 0x2ce09981350262 0x177206dc0ef06ad 0x8c325821f03aa) (w 0x4e60398692823f 0xd20afc4870069 0x1d6401a416388da 0x5b6233803482cf)))) (q (q (q (w 0x8da0b9c4690069 0x8c24d418188b6 0x6460118494830b 0xd20cec023092d) (w 0x11ac01a41c186be 0x73e01184aa8393 0x12a20f8c023094d 0x116c24741f98046)) (q (w 0x85622d82348417 0x201a111c0230f79 0x8c406422588b6 0x8ae011880e844f) (w 0xe52118c0230b2d 0x8c25942338046 0x8de01185a2846b 0x1d3211cc02310a1))) (q (q (w 0x8c2d242438046 0x97601188108493 0x215a130c0230efd 0x23bc01a42678046) (w 0x9ce22d88dc84e3 0x21a213bc45b121d 0x8c39d427b8046 0xa2e22d895484fb)) (q (w 0x105a150c0230f09 0x8c26842cb8046 0xbae011883485bf 0x24c2178c0230f0d) (w 0x8c2ce43058046 0xcae011835a863b 0x222a1abc45b11d9 0x8c3a7435b8046))))))))) (q (q (q (q (q (q (q (q (w 0xdde22d88ca86bf 0x1eca1c0c02309f5 0x8c1e2438f8046 0xeae0118792872b) (w 0xd92083c023020d 0xf0c01a436588b6 0xede011864a875f 0x10521e1c0230ff9)) (q (w 0x8c4a643c58046 0xf760118534878f 0x1b4a1f1c02309ad 0x8c4c444058046) (w 0xfae01183ea8813 0x1682207c54b0069 0x8c3a044158046 0x107e0118754882f))) (q (q (w 0x234a222c0230c65 0x15ac01a444b8046 0x114e22d89da806b 0x23a22cc02310bd) (w 0x8c226408f8046 0x8e011821c889b 0xf8a10ec4c9046d 0x116e24483c112a2)) (q (w 0xa2607582cb0511 0x283a165c21f044d 0x1b04233c2490772 0x277420d44698d7e) (w 0x1016124856f080a 0x1a1a20dc45d03e1 0x250a22ec68904fa 0x1c4093446b87f2)))) (q (q (q (w 0x21fc3ba867688db 0xdf4331866b0cea 0x120e21781f088f7 0x1216331866b0ee5) (w 0x90c29f88a713de 0xe7c23d8669003e 0x19ac331864e890f 0x90c29f88a70cd2)) (q (w 0x11ec401847b003e 0x123e43f867488f7 0x11ee243867708f6 0x229c243c53b046d) (w 0x125e2448852892b 0x12142ea83a711c9 0x50c1cb831c890b 0x21f448241438cbe))) (q (q (w 0x1eac45786410286 0x394435832d0752 0x1f5c3348235099e 0x175409585b30cd6) (w 0x121433185f30252 0x3644c080988287 0x21ac197814304ea 0x4a409585d50b66)) (q (w 0x2662f986630cd6 0x23ca06cc47b0781 0x50e04c866b0cc6 0x196c17d89810225) (w 0x44e04c86630cd6 0x1754089812d0b65 0x26604c82a30286 0x2fc39582990cbd))))) (q (q (q (q (w 0x90c26685d50132 0x17c4f782228227 0x44e089801e8287 0x9d604c89ef06bd) (w 0x26a41d081130cd1 0x44e331866b11e6 0x922196c3c113dd 0x194178432f8e72)) (q (w 0x12660678266872f 0x126e0a281a51181 0x17d208fc11f0811 0x177a24ec5fd055e) (w 0x127409485d71376 0x408e848500aa 0x17fa24ec39f0536 0x20aa24fc5e10252))) (q (q (w 0x12740d381290bee 0xaae15583a3093e 0x89c24a821f0d01 0xabc1bf80008747) (w 0x53436f829b0a5e 0xe7c43b8773029e 0x1276155811d090a 0x414d82af1345)) (q (w 0x121424e869906fe 0xaac1cf8383023a 0xd5430d88a68557 0xeec17e8462855f) (w 0xa1416f819705fb 0x5740ad84c30aaa 0x89c12a80f101da 0x133c286821f023e)))) (q (q (q (w 0xb7e11b857f046a 0x45616f81150655 0x27bc33586630fad 0x8fc10a42df8782) (w 0x8fe2388260842b 0x22d4121426186aa 0x12760728106890b 0xbb224fc4950dbd)) (q (w 0x10c41dc841905fe 0x114446386f50de2 0x8e41e2856d0d7a 0x30c24f839f0c7e) (w 0x7c33583850bc2 0x11f423f848113ea 0xb341e9814f09be 0xbb6167814d0292))) (q (q (w 0x18fc176887f0df9 0x127e0a7814d0292 0xbb41eb82cd1051 0x149c2ab82d6894f) (w 0xff43178439098e 0x129c37a87d50862 0x27d434d86270792 0x53c0a4814d00a6)) (q (w 0x8dc2ae815f0cd6 0x7e423a8477039e 0xbb437e82390f16 0x53c0a4814d0c7e) (w 0x21fc1e042d7893e 0xbb437e82d70d9e 0x53c0a681490c7e 0x8e43cd886c85af)))))) (q (q (q (q (q (w 0xe7c36f82cd1342 0x22721e4c6f105ae 0x12244fa83b90c6e 0xb3c0a68149029e) (w 0x8dc2ae82ed0dfa 0xf2435e84510dea 0xb3e16b839f0de2 0x53c167849d0c45)) (q (w 0xb344d0814d0292 0x53616b839f0dbe 0x654275829b0d09 0x5340e2842905fe) (w 0x26840a483d3029e 0xe7c36f83d7059a 0x85c0b1414985ae 0x191c075834f0542))) (q (q (w 0x8e43cd829b0d0a 0x26841cf86df0292 0xf6416683d305ae 0x526218846681d7) (w 0xe5a0a6c1bd0345 0xe84081414f83ee 0x3ac43580d48207 0x68e4d6826682c7)) (q (w 0x99a0e2c91f0b89 0x24bc20441f7926a 0x3ac4d442cd8182 0xb4607582d0859f) (w 0x20b216bc0eb1149 0x3ac43542ed81d6 0x460758010872f 0x1a006c0eb0019)))) (q (q (q (w 0x3ac1c3400781d6 0xf26075864e870f 0x18ea1e9c0eb11c1 0x3ac3b943d781d6) (w 0xff6075894087b3 0x1eaa21cc0eb127d 0x3ac4ad445181d6 0x11de075894488eb)) (q (w 0x23ca24ec0eb1339 0x3ac315449f81d6 0x12a60758a24894f 0x274a255c0eb1441) (w 0x3ac2d844b181d6 0xc2607583088967 0x20aa25ac0eb0b15 0x3ac32d44b781d6))) (q (q (w 0xe9607583a48973 0xcc2263c0eb12bd 0x3ac321433181d6 0x34607580d089a3) (w 0x1f5a215c0eb0855 0x3ac21b44d781d6 0x15e0758056886f 0x110a26dc0eb0ee9)) (q (w 0x30c0c540eb81d6 0xac40f7844c8317 0x65418e444384b6 0xdce1b98926889b) (w 0x1a5426ec0cf0909 0xae415a84dc89c3 0x1374244869489bb 0xace159897a89bb))))) (q (q (q (q (w 0x19140ae832f07d1 0x1a8415d82b50566 0x11fc1d842b389ba 0xad41e084e0865f) (w 0x93419743b18572 0x22741f484650d5e 0x8dc29d855d0afe 0x1a9c15c82bb056a)) (q (w 0x137435083b10566 0xacc24686608567 0x90c29f836a8567 0xae415a82b30d2a) (w 0x15e432e83a48567 0xba215ac1ad1016 0x10439a42b9828a 0x15c41fd825513f2))) (q (q (w 0xaee15984e30a1a 0xba635a82cf0145 0x1b54197c0cf0929 0xec61fc818486d7) (w 0x4c409b8a350c51 0xb5615982d487d3 0x94612887810241 0x3fc34580dd0655)) (q (w 0x1b5226ec11d0ce2 0x19c406e83c10932 0x2ea26ec4dd023a 0x4c26e84e189ae) (w 0x13840fb40f981f2 0x4c0fbc0cf0742 0x57c33883c10daa 0x59c212840e89bb)))) (q (q (q (w 0xe6c26e8013000a 0x109600580f90382 0x109420780530795 0x1374009800502ce) (w 0x854212c00b0382 0x15940b04215823a 0x11f426987050f5e 0x7e438b843508e6)) (q (w 0x28ec0ba887f039e 0x8cc2c986f30c62 0x1ce438687190182 0x208c21282970492) (w 0x2c42b4416181f2 0x21fc26687390802 0x1c141dc82430492 0x1814270805f02a6))) (q (q (w 0xa640f481e71206 0x28ec0ba81ff051a 0xa6c38c8161052e 0x8bc33880130c62) (w 0x208c3868215045a 0xacc21280ab01f2 0x6543b383808163 0xa6c06f87990182)) (q (w 0x12243828225052e 0xc641178671084a 0x3e4055800b0162 0x33c1114161842a) (w 0x4c060876709c2 0x10a44e5822483f3 0x111c146829903f2 0x8b421282971476))))))) (q (q (q (q (q (q (w 0xc641178671109e 0x2c407c80ab0016 0xa6c0b086d5042a 0x26143b340ab842a) (w 0x1204338838100be 0x193423e80c10e0a 0x3e40558293032a 0x9f412683708163)) (q (w 0xb4c19e820282c3 0x1b541a7846502c2 0x1fa417f88130736 0x90c11c83e30a7e) (w 0x19c423e87050772 0x1094058870d066a 0x3e40558293032a 0x58619a86708163))) (q (q (w 0x1094058887f0e2d 0x1c32058c29b0e32 0x7dc33841f98772 0x1b540588013023a) (w 0x80e2ba81e683ef 0x181210ac48d03ed 0x13342f38881059e 0xa82116c6710486)) (q (w 0x8b405680b5126a 0x4c10a8671043e 0x1094058868b01f2 0x2ae0fb835d0156) (w 0x1c12056c15d0315 0x61421183e100a6 0x1b5438b82650316 0x143429f82cf094e)))) (q (q (q (w 0x8cc11a82430b0a 0x127c2f340b18026 0x19c2058c0130162 0xdaa058c0b102be) (w 0x19c405586e506fe 0xb3a05ac0b1023a 0x129c38b40f98026 0x4c1d38719047e)) (q (w 0x2d42f3811d0ce2 0x2c407c86d506aa 0x99a058c0ab0dca 0x2d605580b1127a) (w 0x3e61bf82af0da9 0x2ea0fbc7670811 0x24f437280b501f2 0x1b5205ac0ab0162))) (q (q (w 0x2d4067805506fe 0x57c07cc161016b 0x85616985a882c3 0xcfc1c883370d85) (w 0x8c402f854905a6 0xe0c22884090486 0x1f6408e8671019e 0x2ac058893d0dca)) (q (w 0x15413340f981f2 0x2ec0b08671045b 0x2c4055893d01f2 0x3e615987e68163) (w 0x13120b0c2b30985 0xacc25d422f8566 0x93615984be847f 0x682150c2b307fd))))) (q (q (q (q (w 0xacc1f341a18566 0x4661598118866b 0x206219bc2b31079 0xacc011436b8566) (w 0x45615981148047 0x6da159c11d12f9 0x110406b41b793d2 0xee0a2803a81af)) (q (w 0xe52180c11d0601 0xb9403b43838502 0x12e02584bc80ef 0xc5400780770969) (w 0xe841ce816280ef 0x1dc1b9833c85cb 0xc441cd80030622 0x1ad41cb404b8096))) (q (q (w 0x1c2c24a805280ef 0x1bac3e087190faa 0x99416882f90742 0x2fc38f811d0cee) (w 0x28c36d85cd094e 0x1dc2f682e9025a 0x6f40d040778d6a 0x28e18189a50832)) (q (w 0x2fe21e88a10365 0x89c121845f0a61 0x30e13280c3082e 0x6861428045050d) (w 0x6ce36382650bb5 0xa1e158883b134d 0xa1a174c23f0981 0x161c2e04287840e)))) (q (q (q (w 0x1e8a188c2a3054e 0x188218ac3f508fa 0xdce10f8153043a 0x1fec0f5844f084d) (w 0xaf4163831507ea 0x4ec09f8373057e 0xc5630b861300a6 0x1fac12d88d70109)) (q (w 0x1d843b787cf08e2 0x109c21786b107ee 0x2121b9c13f057e 0x87c11585d911be) (w 0x104419e847d0d62 0x185c15f82bd058e 0xdcc4c3422b88fa 0x77c1fa847d0456))) (q (q (w 0xaf409f831503c6 0x6e20efc2470276 0x77c24b41b9917e 0x4ec15f813f0372) (w 0x77e24586628373 0x6e6029813b0372 0x6e40f1c291103d 0xa64295422b8276)) (q (w 0x33c0dc82af01ca 0x184c24487650c4a 0x6e6029822b0916 0x3041c081390181) (w 0x8ac1a083808457 0x147c15e81950c26 0x4ec15f80c10372 0x21cc09d422b823a)))))) (q (q (q (q (q (w 0xd0608e8662862b 0xdce06783c10ec9 0x814457894f03d5 0x8ac0dc8395823a) (w 0xc5409d80670b6e 0x40c40f43e180be 0x4ec0f1813b0207 0xb64283824283c7)) (q (w 0x1d940ca845a87cf 0x6e428f830307ce 0x270c2a783e1062a 0x78c312822b0276) (w 0x49c1db83728277 0x185c08e861301ea 0x189412184cd0276 0x4ee0ca83e103c6))) (q (q (w 0x87c13280bd04a1 0x1c416e83388373 0x8ae05e830483c7 0x262128c2130601) (w 0x130208ac11d022a 0x66c231823f07a2 0x66e099821f032e 0x1144107874506b1)) (q (w 0x16041bd837d09a2 0xf041be82e2847f 0xb2a16ec4db0c16 0x21cc11f42cb84ca) (w 0x1c8c358423f8666 0x51404a431586ce 0x90410282ad0602 0xb7204ac2cf115e)))) (q (q (q (w 0x51616781a70252 0x4ec248894b04fd 0x240078013062a 0x4744578241028a) (w 0xb3c09685b6828b 0x514156c0d5034e 0xb7619a8140828b 0x19ec1e080bd0595)) (q (w 0x2641678299062a 0x612165c1a7023a 0xfe412985050b0a 0x1824244860102ba) (w 0x47404c8129017a 0x51406082cb034e 0x2641be860904ca 0x69c1658129023a))) (q (q (w 0x84c44b84b6828b 0x4a42fb81450176 0x2ee15681a70596 0x182a0a2c24d0a51) (w 0xdfc05d418585c6 0x47c52284088177 0x7341048454823f 0x2d605a8524839b)) (q (w 0x82602f82f10181 0x952156c83905e1 0x88c286805f04d6 0x7413e426b846a) (w 0x87c12a401d8036 0x5ee0bd89248597 0x1b820d2c1a50181 0xad406042e3878a))))) (q (q (q (q (w 0x229c2a986ea856b 0x99a18ac5410b1a 0xd6608986690d9a 0xae2026c4950099) (w 0x3020fdc11d03f6 0x58427742b992ba 0x33c165436782ca 0xafc09d842c8597)) (q (w 0x7f424d43738026 0x19bc1e3866883fb 0x19a450e85f2876f 0x4c40ee43c78226) (w 0x44c2f943e18266 0x5a62b8816887ff 0x155a16fc0cf05bd 0x3021dfc3bf045e))) (q (q (w 0xcc343441183d2 0x3cc3ff40338dc2 0x106601186e2882f 0x33c211c3c110a5) (w 0x109e2d48846884b 0x95221ec0cf092d 0x101423444418506 0x111e0f280c0880b)) (q (w 0x302227c37f10a5 0x127c2fa41eb83d6 0xbde17b835288a3 0x7c61e883cf03e1) (w 0xda41a2805f024d 0xe2c1b8412785a6 0x1ffa1a9c2d907ce 0x18f21b4c34b0692)))) (q (q (q (w 0x4cc09b862d1106 0x273412d88ae86e3 0xe2e11b84c90706 0xe2c1e7c4950d01) (w 0x214c067888d0182 0x11ec12184cd0912 0x1a64167438b823a 0x14a1e1c3c307a3)) (q (w 0x4c41b3438b8716 0x135c0d9436782ee 0x13b40b28139060a 0x4c400d8177049a) (w 0x132402080ed0596 0x89c11b822304ce 0x175a00dc0cf043e 0x19ec0b2c4d70186))) (q (q (w 0x1224429801b0d1e 0x47423d838b07b6 0x5de1d0835a8037 0x24a00dc01b00a5) (w 0x197c08985f301c6 0xa242fc424d8cca 0x11f400d438b8d82 0xc4618885aa8037)) (q (w 0x2734076836704a9 0x2444294367843e 0x88c29f805f0f3e 0x6e21e801b0486) (w 0x88c048c05f0855 0x116e08e847a887b 0xffa00dc0530036 0x117e32f826701c6)))))))) (q (q (q (q (q (q (w 0x1c42239c35f0cd1 0x127c04d43b38766 0x27342868314892f 0x17f424f85df04ca) (w 0x1a64067821f0cae 0x6e41d389ac84cb 0x1ba413283d90bbe 0x194c13241b98d32)) (q (w 0xc561bf805484cb 0x1e2c3cd876b0715 0xe5c01783b28717 0x87c4e68103073a) (w 0x133c11b84c9019e 0x26405d8001046a 0x1a4224dc11d0036 0x1a3c345868911fa))) (q (q (w 0x8cc2c9839f0936 0x12ee169836e8937 0x4121853f019e 0x109c08e80990176) (w 0x126e060801b0936 0xb0c25ec39d00ad 0x297a24dc49b0e52 0xcac0c689ad01ea)) (q (w 0xb2c0a983f50562 0x8dc26489cd04b6 0x26405d8001019e 0x4520c6c11d0036) (w 0x132408ac2cb0262 0x26405d8001046e 0x12ea1fac11d0036 0xf3a25dc2430a7e)))) (q (q (q (w 0x47404c80cf07ea 0x126c00d80bb0002 0x6121fac47d0182 0xcac07183a10556) (w 0x1f1a155c11d0132 0x15cc2c984310886 0x1a241cf82330d22 0x19ec347868b097a)) (q (w 0xaae23e801b0556 0xb0c457849f0fc9 0x63412d89ad01ea 0x33c25d89cd0656) (w 0xaac11b84c907ea 0x6c04c80bb0002 0x26406783cf023a 0x6c05d8001023a))) (q (q (w 0x1f4215418d8556 0x127c095818480fb 0x1a643f285bd07b2 0xa8c2c381508557) (w 0x175a1fac2a7093e 0x16d4096812b08a2 0x1a6425344438cf6 0x55a228c9ad01ea)) (q (w 0x126e34c85bd094e 0x7643ab83bb0335 0x8d427f82370afe 0x74e0e982848337) (w 0x66c1dd823d08c5 0xa842ab81d30eae 0x2cc165815b02aa 0x13242bf84ff099e))))) (q (q (q (q (w 0x8d4113811701da 0xf6c10f811f046e 0x408e8099019e 0x5560c6801b0176) (w 0x26405d81650001 0x5540b2c67b023a 0x229c340419b8036 0x33c121853f0336)) (q (w 0x2ec000811d0132 0x66e0aa868f0036 0x47c25383c91359 0x33c0aa867b0336) (w 0x2ec000811d0132 0xfaa08fc18d0036 0x3c416583670042 0x33c11b832b0992))) (q (q (w 0x47404c80bb0002 0x8608f801b07b6 0x17d42c382a30805 0x4b6096812b0bae) (w 0x19ec0b283c90d1d 0x16d4457825b0746 0x47c0608021025a 0x408e8099019e)) (q (w 0xbf2010c01b0176 0xa840cb81610aae 0xbc0d0828501da 0x8dc2bf821f0656) (w 0x56c0988235099e 0xb2c10f80cf044e 0x2ec00082370992 0x80a017c11d0132)))) (q (q (q (w 0x54c01780c1040e 0x8d426484cf0596 0x87c05d8001046e 0xaba017c11d0132) (w 0x127c2fe40ed81ea 0x17c07687e508c2 0x33c2c082130856 0x26410f80bb0002)) (q (w 0xf6c01740ed823a 0x17d2010c0210036 0x135c2eb81290742 0xcbc04c402f8cf6) (w 0x840178681023a 0x6e00d80bb0002 0x8633d850f0885 0x299405986dd0831))) (q (q (w 0x33c08b80f50a8e 0x14a017c0bb0002 0x8c364401b8036 0x7dc4c783710d76) (w 0x90c26680cf005e 0x952011c0bb0002 0x133c11b84c9081a 0x195420440b3846a)) (q (w 0x411a84cf019e 0x47e08e80990176 0xbc011898f0d81 0x412184cd019e) (w 0x263c1da40238176 0x45404c402f935a 0x45608e80bb0002 0x4c60fa81f3066d)))))) (q (q (q (q (q (w 0x5561a388b31159 0x56e18289d704a9 0x46c0b2c25b0559 0x1ccc3e882551232) (w 0x1324060811d01ea 0x63610f801b046e 0x4c614181310e95 0x56c35f86bb0d86)) (q (w 0xc1402f806f130a 0x132407884250446 0x56e11a84ff046e 0x3d408e83c1145d) (w 0x9540378130832f 0x1f4436e81970446 0x3d407887330a8e 0x13fc11b84c9023a))) (q (q (w 0xefa078c01b046a 0x56c0784131826e 0x452078c01b023a 0xe0209bc0c1043a) (w 0x9b20adc15d0882 0x14441f2817f07f2 0x32410c83350262 0x18744eb825504a6)) (q (w 0x132408e81f70d7e 0x13344c782370aba 0x1024035806f0486 0x45c0ad40c9819e) (w 0x65e05d8001019e 0x2ca0cdc44d03d1 0x2ec00080cf040e 0x87c09b811d0132)))) (q (q (q (w 0xb82059c11d0132 0x33c06580c5028a 0x94c11d836a826f 0x1040ae806f04aa) (w 0x6ec0b084f48083 0x46c1c082f1008a 0x492022c0c50196 0x138c28681210082)) (q (w 0x33c22780548083 0x48608e865f0237 0x51634783230bad 0x26143c884a7093e) (w 0x19ec090822300be 0x90c266865f0d0e 0x11da0d0c01b023a 0x8140fd885d0482))) (q (q (w 0x3042da8395115e 0x88c182891b00be 0x13340d0867d0242 0x686345801b0486) (w 0x40c1e484b30415 0x11ea0ddc01b023a 0x68a0e9c11d0236 0xf444d641e987ea)) (q (w 0x74c13381f381ea 0x6e20fac1a10376 0x114413341b986be 0x6840fa88530372) (w 0x99a0dcc1d30376 0x6ec0e981b91372 0x46c13341b9823a 0xe5c0a189848377))))) (q (q (q (q (w 0x6c08e8103110e 0xb5a0fac1b90782 0x44c1ec81f78752 0x47408d89ef0cc6) (w 0x7d40f482038036 0x177a0f4c1b90782 0x151c3998a530646 0x117c10cc26706be)) (q (w 0x137c0fa820303d2 0x68400d811d0782 0x3c413341e98372 0x7a406081b90342) (w 0x64035832681e3 0x9ec26c809d021e 0x1e3c33383df083e 0x17cc33886110666))) (q (q (w 0x26e4196811d0226 0x104c08e811b0cd2 0x7a406081b90342 0x3c4239401983ea) (w 0x68408e81f50032 0x3c616f84228033 0x1b433a81311139 0x8dc20f83850aba)) (q (w 0x27bc16c80cd018e 0x19a433283c110a6 0x3c4212866d0ce2 0x684209811d03a6) (w 0x7b2063c01b0032 0x87c12a81530aea 0x8d426782370992 0x11ec066c22300be)))) (q (q (q (w 0x43e08e81770182 0xe8404683c50bf1 0x38c1e0885309ae 0x6c1218267099a) (w 0x214a046c10f0206 0x9bc34c82cf078a 0x99c1af89ad0e66 0x31c046810f8036)) (q (w 0x3c200cc1a10032 0x6cc1d840c7823a 0x3c636186bf0d8e 0x16d402e88ff0f81) (w 0x81c4b281af0742 0x8ac11180c100ce 0x197c2eb867d00aa 0x47408184bd09ae))) (q (q (w 0x6400d8225061a 0x47425b89ee80bb 0xc3402e808d09ae 0x40c25e801b044a) (w 0xf14211405d8032 0x6c343867d0263 0x1740638103097a 0x12f402e80c7011a)) (w 0x5d8206 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362001441),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,107212048482320),(12,131957167439904),(13,1892538),(14,517972787932028935),(15,14362787926),(16,132503633870881),(17,41875550224951558840994896020261691425),(22,8486322025257252348046),(23,5801308950768048768642700244426774),(25,708171223749483500168295079958),(26,581890458266250536891381235826),(28,6789163011584847675537),(29,918840987954151569),(30,287),(31,128103306305670),(32,1072090532207288853196399968278),(34,262474420308425731350481559575),(35,409872648215150614),(36,71636492556932600411832456),(37,14698537099),(38,103371644061222677013782550),(40,129207784136843),(41,1892466),(42,10200997911),(43,1058466322848514242),(44,9150517408498885935224),(45,16174768303),(46,129207314628640),(49,136901411921943),(52,74961887160650264221007992),(58,842266599142613106),(59,138552156323873),(60,563013181447299098),(61,118211392708743),(62,13892968593),(63,8486434621845811880075),(71,50032745381907),(72,1695759),(73,43433863675930),(74,76170259609473927150239889),(76,12214255649),(77,9150639022733872717976),(81,60149737269758787654810196241998233606),(84,14363025563),(85,131956093378672),(86,93696215596118192817561625),(87,16711491630),(88,16107331696),(89,132498869149729),(90,8855058725804159402039),(92,9596829718),(93,1761313),(95,1085496716705767610),(96,1425454),(97,544998782669348889),(100,326709291727438401977131000622407638794264),(102,6456878372194774941718),(104,1085466478256726191),(106,85772108693537),(107,1058470169796796589),(108,14429896758),(109,104584702257691367991533587),(111,9298240006267967332527),(117,16980582594),(118,72845824344549328352141345),(120,931005871798895170287752036407),(124,264949393471234821048244518918),(131,63228026216474),(132,86446682307337513307734038),(133,792726452680319022),(134,76171182131329593450250374),(135,8043708259919143895062),(136,100065759125527),(137,12215099446),(138,1396179110363258913),(140,1751930493898776586),(141,450583),(142,183),(143,792729745644331034),(144,12482723863),(145,157232310468622),(146,157232310435854),(147,10552469903119055642650),(150,837765741850927121),(151,130306021105862),(152,62679075643414),(155,23576710133417695477161994),(156,113262784274447),(157,94018043199622),(158,873796743799586950),(159,124804368777350),(160,14905419600110310195234),(161,963870386017132576),(162,74960263689511701464956983),(163,815243352043864208),(164,4612203994514123972650),(166,10994750418568285085706),(167,508963386433069073),(168,107214464712872),(170,69520872489714885332385934),(171,981870486713802769),(172,13208413748962376736809),(173,767553956373754371656273543182),(175,1499250),(176,1823976541990764550),(177,918840987081637921),(178,463902101391925262),(179,7158178972145177116786),(180,57494912166266088324436146942078353434),(182,15235440754),(184,70126220951337874474057905),(185,15235178610),(187,8080601748065757691926),(188,7302553858654636807934968194465862),(189,1360118426701742121),(191,1612345298024603689),(192,819754100241612915),(194,1135043456009134108),(196,1135039612953501865),(197,11437526309087280939033),(198,65893320141482271015624731),(200,206716307144808),(203,93695551315155562946371611),(205,792729751214579738),(206,1693419988130267192),(209,981886983817396246),(210,102815948431406),(211,14429650968),(215,1058470171944280203),(217,9150512885651294593079),(218,1053937981860438154),(219,8633913992795529773191),(221,3691249690),(224,120410684416114),(226,86446829827249105673650198),(228,14161436786),(229,108206498447123605403295782),(230,16174653585),(231,25502392428),(235,12215066710),(239,15503745078),(240,113812741644303),(241,1504258905692782599),(242,792729753094307879),(245,96768164479022),(248,25502392421),(249,981902928749486107),(251,623992812678218194299970404508),(252,8855491060922825105507),(253,129208052736173),(254,8892366574258851537069),(260,783704957156515888),(261,1117019165787865203),(264,136905372278929),(266,13893214279),(268,41210936217155579852237064955215740950),(273,2147663886),(274,15436898419),(276,16174686254),(278,83566574960666),(279,1841990940500246534),(280,5839044663),(281,413),(282,432),(283,420),(284,416),(287,16174997711),(289,428),(290,2031861),(292,424),(294,7600896327958208569376),(296,76171477306251973191991441),(299,71032730812578761746538665),(300,981884784526180375),(302,58829979664463),(304,37783396492986990186651673),(306,328068427373608963001617455461643982397472),(307,2147696662),(308,1974445),(309,579412159893152001696259637270),(311,981897980947316763),(312,986399381619105906),(313,6899902032168378056819),(314,7896026202248860622902),(315,6899902034917157068915),(318,517972787932479526),(323,1117025210954277016),(324,940939013525403961419945697309),(325,9297807598024261525520),(341,9150566924451259826209),(343,517963990765355030),(345,132503232192566),(346,1058448727105191982),(347,2028466290842674116885172300431366),(348,1058470170803527726),(349,8782565635006407006921444038983686),(354,563016481593237611),(356,1058472370632253645),(358,927837190413828118),(359,14429995165),(360,13691846850),(362,2028456387322359838346022978994186),(366,247603725626923168463912583183),(369,8486484108109022879766),(370,120409543540769),(371,113812943519879),(372,247603725516224686323537100806),(373,26391433527334),(374,16711778498),(376,463901001410535438),(379,76171477306278366437564558),(384,9298276008123595718808),(386,43433863675926),(387,111225787635561995961163824),(388,120410953343179),(389,65892213201735360400973840),(392,788216256116490256),(393,1058459725174530187),(394,14428856343),(395,9335137998015014060238),(396,8634062630277010899082),(397,579425459663930110096941596806),(398,3959767066),(399,1612416773058781282),(400,269902967976462551764787347462),(402,8634112156672665083962),(405,63225878470682),(406,100065759608855),(408,1085479673402884265),(410,1823983689890152463),(412,1504245711217672206),(416,1597494),(425,846782120068754462747490697230),(427,7505115550093174195750185911320626),(428,981884777949036566),(429,7600896313664087523350),(432,9150638968851158327395),(433,747788327763868571996120236046),(434,579422134970316159343226077299),(436,2292159900726768337504860469542918),(437,34456525915544701768908806),(438,188022327492630),(439,188022327394326),(441,1058470170333364358),(443,8080637785668265795699),(444,129207784038539),(448,463901001343385614),(449,8043708236829399711766),(451,136902889455769),(453,1032512722525215793708379258939),(454,190221619183690),(455,6107578394),(456,190221619118106),(457,1558295504352788506),(458,1035924131294593158),(459,13691797657),(466,810744151738220686),(468,138553096478876),(469,72544035498868367010684970),(470,1558304301049831450),(471,74962403881174953736159346),(473,9150638986442740015159),(474,927827295346475041),(475,70730204047590304023961654),(478,927841588460568591),(480,1761394),(481,65894389976046565910118425),(482,56630687948822),(483,12766128783789052846134),(484,16711901378),(485,15705358563),(487,8043618148895812960278),(489,13893124238),(490,1080943082922696719),(491,98968060395688),(492,16980131993),(494,50029926785038),(496,166029410197518),(497,58830449360938),(499,463918595677175822),(500,1612415116274950179),(501,5839044630),(505,190221619118139),(509,1288077325875019790),(510,7158147446950403104914),(511,12214255644),(512,891425031574052344718489354278),(514,579425459663894030720105799722),(515,157239759601690),(516,1745010702),(519,124258908258418),(520,96768432914478),(522,7600878292671192629274),(523,2028466291749516060052333485318150),(525,14020088509201847705651),(527,50031738748942),(530,7650861079),(531,128657491878086),(533,1695886),(539,129205167054990),(540,98967926202503),(541,13893214343),(542,13891797014),(543,1053956123936522411),(545,102264245534753),(546,65894058065325254806978592),(547,792727002435403815),(549,58827831894042),(552,1121516166465413147),(553,950359589014364275),(556,481935193746874447),(557,942134),(558,70730646787462470421659686),(563,517973337956999210),(564,70730646877534465519370282),(565,108203325485551235583762470),(566,1288072925882269703),(567,1134986279256711183),(570,102816216899731),(571,810744701695393960),(572,14631403707),(573,12214755382),(577,208923115102324),(578,47834259308566),(579,343),(583,1116992771535560758),(585,1058442681200550027),(586,63228026216470),(587,74962034874235885306003613),(588,47832447057946),(589,1121516163647094817),(590,98967926202510),(591,13020405913),(592,8634112154473641828406),(593,12214747222),(594,594277110627219172277757411350),(595,16711696541),(596,8043622688235273388188),(597,8043591158639566749851),(598,1080983767000760399),(600,98967590625448),(602,14698479810),(603,14430077122),(604,13423362205),(606,129207314800834),(611,132506923262127),(612,3449143),(613,3481903),(614,3514655),(615,3547451),(618,3514641),(619,14698430617),(623,2039922),(624,8855423550362076708897),(625,3547423),(627,11031603344631304355874),(628,12766128785990827458588),(632,1135039063265132746),(633,93469629595694),(639,3547439),(641,235847391854606),(646,3547447),(647,16174825617),(654,208915598876787),(655,1035908187906162790),(657,8389533803),(658,1080944184179867760),(665,3514703),(667,6641625096038930120737),(671,3514711),(673,209463072604186),(676,3514715),(679,1053922586415644778),(681,1693422187489157176),(686,3449191),(687,1085496717980852429),(694,3416427),(695,3481963),(696,1288077325875019802),(699,3800421135784605851662),(700,11745468558),(701,1135009373095297180),(703,3449203),(704,16174825648),(707,11745435801),(714,124806315090073),(736,810742502202146832),(743,86446092011554648097153052),(759,833262699429372046),(774,126458200187082),(799,1135006073687965820),(806,1058448728716075162),(808,1010267275345448851108805279782),(809,139104395845826),(814,102816485294234),(831,203417369329699),(859,104580127140965141401460814),(918,783720353071489158),(919,15503638614),(920,1085494515534741673),(921,1035947773545725979),(924,3481959),(931,1288055334098911249),(932,1058448728514674830),(937,1558308699096408090),(951,1134987379708313724),(956,86447346507247450219020379),(958,12618608887593540706386),(965,3416445),(967,100065826799670),(968,10552519497145680920598),(970,8486322008206566809616),(972,9298240006267967209642),(974,16711598166),(979,103367400792108542871592982),(980,7158178969948368552070),(982,8634062628076712738963),(984,837748700830187535),(989,1035930179346415643),(992,16175136913),(993,16174678121),(995,68727597850680),(998,118211392684167),(1000,8486484158686758821927),(1001,819754099772031030),(1002,66528037625912),(1005,138554371817676),(1007,1288061931168702486),(1008,8633918497494601515146),(1010,981868291314892833),(1014,8053899350),(1016,1630414672786972770),(1020,113810661818503),(1021,8633913992245169733770),(1026,13208332681418425950255),(1028,61661710828964941218791560),(1033,986406529451647123),(1034,96218677321870),(1037,132506990731465),(1038,673512227711312025688995889160),(1040,9298086821201158496334),(1043,208915598811243),(1047,1504245711217672239),(1048,1053958323832209555),(1049,138554640253160),(1053,1482928),(1055,136353804820632),(1061,819734300642893839),(1062,96218677125262),(1063,120410617782426),(1065,1753174),(1069,16712081577),(1070,792729753027223687),(1072,132506990739625),(1073,13356005721448725102666),(1075,932341891634348167),(1078,1558304301049831453),(1079,208915598876780),(1081,1597518),(1084,1612416766616059942),(1085,11879686190),(1087,8389599347),(1090,96768365830286),(1091,1035948325181448397),(1097,1974441),(1103,188022327492663),(1109,1058466323049701515),(1110,8486322025257252274310),(1111,12349464721),(1112,13893132430),(1117,71032730812578761746538634),(1120,8486322025807343861928),(1124,66195846802871445708161179),(1126,1080965077316993168),(1127,69520097519281709098131498),(1128,9298240006267967594703),(1130,11812544665),(1135,11342651537),(1137,8597218666330316988586),(1139,127007486197961),(1140,1135039063264878779),(1144,1135039612953886923),(1150,14020088512500852465771),(1157,886401642377635721902182555727),(1160,7158124910807975280774),(1161,138554573168812),(1163,1058470171944542378),(1165,1288072926284922897),(1166,1135039063265132714),(1169,1288061931168702478),(1172,13651113095330943262770),(1173,129207784546474),(1174,1080977172750008378),(1175,113259361722383),(1177,927843788289327131),(1179,1085496717980688557),(1181,1040445325121503367),(1189,101716571013289),(1195,7600869300870537412623),(1213,16174825647),(1215,837769596718465051),(1217,927841582420713487),(1218,129207314800782),(1221,623996742093032377854448730280),(1223,1288072927291588630),(1226,9298276032309361516649),(1232,16980181020),(1237,68727262290027),(1238,119859250954267),(1240,1062978719843836079),(1241,124806650757288),(1242,1053928084376207393),(1243,9150404784419448447030),(1244,981886985562406939),(1249,129205704024239),(1251,127005338452137),(1254,11437499272096421175318),(1255,1022418831984132266),(1258,927840490828922958),(1271,117659959230487),(1272,8486186851289478258711),(1273,1288079523153321998),(1274,1035926881885814886),(1276,1396163716999208998),(1282,86447494243329625943932975),(1284,932341341542989959),(1303,981902378725490711),(1307,9298240005716868702286),(1309,1080962878159519856),(1310,108203104088588605979025455),(1312,94909827478753528008081455),(1314,927843781712404495),(1318,981883686357368922),(1321,1117012566838542363),(1323,16711491729),(1330,1135026965348057115),(1335,8043708259918338547727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xccc43982cf0345 0x984532408d8242 0x26b425386530d1e 0x47432f833310e6) (w 0x214c1aa80470d02 0x157c1cb85d7011a 0x89400c833310e6 0x17434081210036)) (q (w 0xe5c02a845a808f 0x214a046c33310e6 0x11440f986e904ca 0x21cc08e80f51372) (w 0x23413340c78666 0x6402e8047018e 0x6400d82250abe 0x7bc104842a808f))) (q (q (w 0x4742538581050e 0x68c046c33310e6 0x474343865f0242 0x23439940c78036) (w 0x6c08e89ad1372 0x21cc05f8397045a 0x23600c805d0666 0x19a413a80470781)) (q (w 0x2fc1cb80c7011a 0x6408e833310e6 0x254429404780ba 0x246c3d3849f0b6a) (w 0x133429f80c10f22 0x1a041218121060a 0x89418b86870cfa 0x64023805d0036)))) (q (q (q (w 0x69c1e181a2811b 0x23402e831506fe 0x88c53780c0812b 0x214c06780cd04ce) (w 0x234023805d012a 0x26e403c8676812b 0x47404680950cd2 0x17400d8225062e)) (q (w 0xdca03cc019008e 0xcaa046c009001e 0x19ec34c866301ea 0x1e602e811d00f2) (w 0x1094020897b0181 0x25600d8687046a 0x6404a8425021d 0x25603c804700ba))) (q (q (w 0xf04429850f0829 0x1744dc80790032 0x6608e8095008e 0x64023c2c30119) (w 0x2ec1e780008033 0x63403e82aa80bb 0x33c02e80f508a2 0x47404c80bb0002)) (q (w 0x12f402e832b0032 0x26405d8001019e 0x82a02ec11d0032 0x6405d839d05da) (w 0x19f203cc01b023a 0x23634386810f4e 0x22bc07a84ad04dd 0x45412d80c10656))))) (q (q (q (q (w 0x143403c808d139a 0x17412182350a7e 0x2ec00080cf0036 0x17608e80190132) (w 0x6425e80ed0041 0x2cc243808c8043 0x6c02e802100f2 0x26405d8001019e)) (q (w 0x15a010c11d0032 0x62c3474057910e 0xe5c176815d0bae 0x1f428680c10592) (w 0x43438443046a 0x47400c80bb0132 0xf6406a405d8036 0x127c0ab4079874e))) (q (q (w 0x7da046c7e50b7a 0x17c0cd849d0546 0x1e404680f50812 0x26400080cf00fa) (w 0x1e605d8057023a 0xfcc09381970dc1 0x183417f836f06da 0x26405d8001019e)) (q (w 0x143403c80c1023a 0x8d4266853f0a92 0x17405d80570486 0x233a02bc01b0032) (w 0xf144a581950742 0x814078824108ee 0x406784d7115e 0x2ec11985850132)))) (q (q (q (w 0x35202ec01b023a 0x17417240798742 0x15c01081fb09be 0x1eea02ec01b0032) (w 0x3c41e2898f0742 0x406784d70792 0x161412184cd0132 0x6c08e80bb0466)) (q (w 0x23402e80c0811b 0x1e202ec0570032 0x6402e84d70a1e 0x1ccc3ea8a5280bb) (w 0xe54058805f0812 0x11dc42e894b0276 0x814249825b0482 0x2ec00080cf115e))) (q (q (w 0x17408e80190132 0x8426f801b03f6 0x25609685b480f3 0xa8c2c384b10f31) (w 0x16fc15b40b18b2a 0xe3c1f9806706a2 0xfa4177840908da 0x3c41c480f501b6)) (q (w 0x2ec00080cf0fca 0x90c2a4853f099a 0x8dc2ae82330b0a 0x2c61d380b08167) (w 0x654016814703d9 0x17c0cd849d063a 0x2cc05889ad0812 0x7ec26f8079012a)))))) (q (q (q (q (q (w 0x26405d8001019e 0x174010811d0032 0xca016c0570036 0x33c24f80f1078a) (w 0x8cc2c28243099a 0x10240648a448067 0x104c01789ad01a6 0x8404c8001019e)) (q (w 0x15c12184cd00ba 0x6c08e80190176 0xce25380328043 0x17404c80010042) (w 0x47400c80bb00ae 0xb406040218036 0x224c23b40218042 0x6c10381fb1076))) (q (q (w 0x65c340402d8042 0x1434399826f06a6 0x90c11a84090a7e 0x143c01680c1125e) (w 0x6c02b805d0042 0x26405d8001019e 0x66023811d0032 0x1fc2010c12b0c01)) (q (w 0xb4c0a083470866 0xdac192845d02fe 0x22bc2da806102c2 0x54c129825b0476) (w 0x284070805f0ff6 0x46c13582670446 0x157411a850d0096 0x1a0c11c856d046e)))) (q (q (q (w 0x197c00d86870c2a 0xb600c8689023a 0x8141ca8579036d 0x88c2da805f00af) (w 0xb433e811b1236 0x197c34583a10bea 0x6400d8243099a 0x17c1e9402d823a)) (q (w 0x18608d805d8446 0x221c3ef83970659 0x18423d83c10be6 0x47400d8243099a) (w 0x24ca030c3a1005a 0x99c06681090262 0x6c12184cd0236 0x1e603083a1005a))) (q (q (w 0x248c02f80570779 0xe8403080790be6 0x6c12184cd005a 0xc02016c11d0032) (w 0x58c26b83c9040a 0xb41ce83a1073e 0x17cc071844a805b 0x10f4090811b0cde)) (q (w 0x3041d0811d0032 0x2b42eb4057805a 0x17c52087bb02b6 0xb4c1a283a1024e) (w 0xe5c1768231113e 0x404c8887019e 0x14fc26680570176 0x8d4267850d0486))))) (q (q (q (q (w 0x30400d811d0032 0x46c0bb4057805a 0x93402b802d0182 0x15c01680c1023a) (w 0xb40608057011a 0xe2417c8832805b 0x135c11f83c9073e 0xc0202bc02d0032)) (q (w 0x25fc0914061840e 0x3041ad892f00aa 0xf241cf825100c2 0x90c266802d09ae) (w 0x15e1d0811d00ae 0x3541e4839f04a1 0xb426b83a100ae 0x1a1c0a2868a805b))) (q (q (w 0x127c167809a80af 0x640168061894e 0x1e3c06c89ee80f3 0x19bc33485f30512) (w 0x133c2c981210376 0x8d411982670a92 0x26b408e80190486 0x177a046c079005a)) (q (w 0xe4427483970252 0xb4c19f82ff0652 0x26b4204805f0462 0x404c80cf005a) (w 0x47405d82430a92 0x15a03cc079011a 0x127c25389ef0432 0x474089802d059e)))) (q (q (q (w 0x1ccc08f408d8036 0x3041e28057040a 0x127c253803301e2 0x8cc2c28079005a) (w 0x2ec00080cf0036 0xce08e8113011a 0xa8c51d834d13a9 0x34c15385870622)) (q (w 0x24bc0ad873280af 0x8d428680c1059a 0x15c25380b28163 0x33c019892d0162) (w 0x44c04680bb0002 0x1e400d802d023a 0x15e4d681ba8067 0xeb2046c02d0066))) (q (q (w 0x19a433282430a92 0x6408e808d0cde 0xb401989ad00f2 0x94c0e181e4811b) (w 0x22bc102825b0af6 0x3040118a448163 0x17c11a850d0162 0x26b400080cf0812)) (q (w 0x6408e80990176 0x9042f7827e8047 0xbc06088af040a 0x1e401180eb07b2) (w 0x102402f8243099a 0xcc4d68001019e 0x23404c80bb005a 0xaa44ab4023823a))))))) (q (q (q (q (q (q (w 0x1b22017c587054a 0x11ba058c6b90716 0xbc05880670616 0x3544da892d059a) (w 0x33c11c84090046 0x23405d80010132 0x6403c8033135a 0x9fa011c02d023a)) (q (w 0xac41d381890482 0x129c24f811d0426 0x88c1c187b0805f 0xd4c1374033888a) (w 0x2ec00081170e66 0x81c0cd809480f3 0x17c046c92f0182 0xcc3f280790812))) (q (q (w 0xbc03082430a7e 0x6c089849f00aa 0x8c016811d0032 0xce2878022805f) (w 0x109c215833b0c19 0xbc02b4061847e 0xef420f4057805a 0xcc02b865f0cd2)) (q (w 0xb40118061023a 0x232019c01b0032 0x33c204805f0a1e 0xcc05d80010132) (w 0x47400c801b00c2 0xb401789ad0046 0x1a641d085f68033 0x198a00dc0f501c6)))) (q (q (q (w 0x19ec00d811d0376 0x17c45840238032 0x2ec00080cf0812 0x6c08e86630046) (w 0x6ea011c0190cf6 0x16da016c67b0036 0x263c03380c1109a 0x3c00480130276)) (q (w 0x8c349402f80be 0x40678409005e 0x133400d802d0176 0x6433d86630486) (w 0x20844944019823a 0x179a00dc6bf0d8e 0x302011c0ad07f2 0x6b4060402d840a))) (q (q (w 0x15e04080c08067 0x20a030c16f0181 0x744396407983a2 0x20e0f380c08103) (w 0x302046c1d10369 0x7fc06040958356 0x21e0e88086815b 0x302058c16b0181)) (q (w 0x205406040b38402 0x31e0e88830817f 0x302064c1d11199 0x244406040cd915a) (w 0x36613b80c081a7 0x30206dc3fd0181 0x252c06040e18872 0x3ae45d80c081c7))))) (q (q (q (q (w 0x302076c7490181 0x11dc06040f588ea 0x42624e80c08207 0x302087c9cf0181) (w 0x282406041159192 0x46e0d780c0822f 0x30208fc1d10fc1 0x74421f412191c6)) (q (w 0x4b61d280c0824f 0x302098c64d0181 0x161c06040d781ae 0x51e26380c0828b) (w 0x3020a9c9b10181 0x7443d641579182 0x5ae39880c082b7 0x3020b7c93b0181))) (q (q (w 0x344060417784ae 0x62642e80c081a3 0x30201ac0350181 0x37c060407f80fe) (w 0x63621b80c081bf 0x3020cbc8670181 0x270c060406980d2 0x16602c80c08337)) (q (w 0x3020d0c7a90181 0xc4c06041a383fa 0x16e02d80c0834f 0x3020d5c3950181) (w 0x7ec06041ad938e 0x5560aa80c0835f 0x203ec07d0181 0x1f1c38840018176)))) (q (q (q (w 0x1a941e484d70766 0x57412a40c18e26 0x6de0fc8704836b 0xd0c169887911e1) (w 0x23c41a141b9868a 0x74626b89ee8377 0x136121853f0099 0x620e9c2810031)) (q (w 0x89406f81e58536 0x15c09f41e78032 0xc3c0aa82710572 0x57c00c803300fe) (w 0x6418782b9044a 0x7a614c801882ab 0x7b638481490e3d 0x1c2a0f9c0bb0415))) (q (q (w 0x42420841f5858a 0x36422983188213 0x7de00c865d0526 0x620fcc2950031) (w 0x6a400c41fb853a 0x6c60d880188353 0x62019c0330031 0x40400c416782ce)) (q (w 0x3fe07f80188203 0x6207ec0fd0031 0x3ec00c41fd851e 0x3de07b801881f7) (w 0x620ffc2930031 0x25400c41a5834a 0x80614b8018812b 0x62101c28d0031)))))) (q (q (q (q (q (w 0xa4400c4205853e 0x82623c8018840f 0x62063c0c70031 0x36400c407580ea) (w 0x3ae075801881b3 0x62076c0ed0031 0x22ac00c40f581ea 0x87647480188433)) (q (w 0x6208ac1150031 0x47c00c421f86ee 0x89e2548018823f 0x62098c1310031) (w 0x51c00c40d781ae 0x54e0a98018828f 0x620adc15b0031 0xae400c422b84e6))) (q (q (w 0x8c649b8018845b 0x620bbc1770031 0x1fc00c4035806a 0x37e06f801880ff) (w 0x620c6c18d0031 0x197400c406980d2 0x66e0cd8018847b 0x6202cc0590031)) (q (w 0x74c0a641a18342 0x68e0d18018829b 0x6202dc05b0031 0xad400c423f9026) (w 0x9060e982ba8033 0x112051c1d30145 0x74c020404583a6 0x2fe05f812c8083)))) (q (q (q (w 0x27404f84a108c9 0x8f4084409d818a 0x59c0e0840e813f 0x2cc0c440c58342) (w 0x95402f844682cf 0x143427180cf07f6 0x15c3e6820a8313 0xb9c44382d08383)) (q (w 0xd8438441d380ae 0x9461148114849b 0x65e02b87f9032d 0x95e33681490ced) (w 0x422130c1e90309 0x8f40ff813d00ae 0x5cc06f410980ea 0x2fe20380be84cb))) (q (q (w 0x3aa028c05101d5 0x5e2075c05101b2 0x46608c81370ac6 0x1ae20bcca3708d1) (w 0x79c26f426b85c6 0x486090845683cf 0x894075426d8452 0xd1418f81ba81d7)) (q (w 0x9be1fd879c8377 0xc0c1dc81e30145 0x82c184823e8147 0x15411141e38342) (w 0x164c28e83970cee 0x114c119884f073e 0x8f406681ff00be 0x7060e081e300d2))))) (q (q (q (q (w 0xcc0d0835d0631 0x244c059833083c7 0x35c0088085073e 0x8f400c892b02a6) (w 0x3640f181f70456 0x2ce0e082250416 0x35e09680e10215 0xcc1b283750631)) (q (w 0x140e080d90456 0x74c06240b38166 0x55408483cb0782 0x5b408d404b8096) (w 0x384041410b8432 0x8f408580350052 0x312014c0330032 0x7240ff4035812a))) (q (q (w 0x2cc01483cb006a 0xe6c027809e818b 0x1d40ff813d018a 0x2cc01483cb006a) (w 0x27e0fc80d6809f 0xc641a784870ef9 0x7c014804f0006 0xe059804b0782)) (q (w 0x37c014c0d10241 0x4c40a9823d095e 0xac2025c2250066 0x13e05681eb0306) (w 0x133409283dd04b1 0x17c02740b38486 0x61405688d50166 0x6940fc81e90962)))) (q (q (q (w 0x382027c00303ca 0x1542f940c583f2 0x262c0c381ea81a3 0x2cc06840e188ae) (w 0x34612184cd024a 0x38e0ab80e30561 0x153c29283070edd 0x38c0f780f50a3e)) (q (w 0x1fc0f282330ae6 0x3d63fc811681c7 0x4202bc0e300ae 0x21ec056822b047a) (w 0x237c06840e38822 0x8f40f480850022 0x17c10080d90456 0x1411540d981c6))) (q (q (w 0x13c034805701b2 0x13c13680030096 0x65c0a1831a8097 0x13e04a80330782) (w 0x17c03381ab0b59 0x88c13380e501e2 0x7c4f7826b06b2 0x8cc2c281e90782)) (q (w 0x12c405688d5009e 0xc02581a503f2 0x27c1e08142809f 0x12c405688d5009e) (w 0x13e0d2804b03f2 0xfec51780e507fd 0x133400f82230246 0x1a602f80578486)))))))) (q (q (q (q (q (q (q (w 0xf040f2822901c2 0xc01981a5009e 0xde4084404f8096 0x8141eb817302ee) (w 0x99400c81ff047a 0x12c02781ff0006 0x1fe03f81088033 0x19bc2f9886d0cc9)) (q (w 0x128a04fc6690226 0x152404f82350312 0x36c0ff82170486 0x7fc03f823d00ea) (w 0x12c02780030032 0x13c11e81ff0052 0x19bc12b86708007 0xa60eb80548033))) (q (q (w 0x5242e1404b8ae2 0x8a4070404f8b8a 0x90c266812300be 0x1d6103800280ab) (w 0x1fe11283990859 0x37412184cd017d 0x1d410281fb0006 0x19dc1628670817f)) (q (w 0x38633a80db8cde 0x133406e82670096 0x2fc03a807f0486 0x68c02a404b8006) (w 0x37403f80bf0096 0x332025c0750006 0x140c121405581ea 0x1fe06e805500be)))) (q (q (q (w 0x99a03ac0750006 0x3740b4809f0052 0x90c2a484cd0006 0xa6025807501d6) (w 0x374091805f0319 0xf0201ec03d0006 0x9c076404b8052 0x7441334025804a)) (q (w 0xa41e080dd004f 0x15c404f40298006 0x7c1218549099a 0xf4014804b013f) (w 0xe00180dd00ea 0x43c4d980ad0561 0x37c01981af03f2 0xa014c1e5028e))) (q (q (w 0x51406a403383e6 0x59c06a403d8962 0x7e401a84b1028a 0x35201ac20103d2) (w 0x7fc1eb81450076 0x7a40fc839d006a 0x5141c440358402 0x80401a83a9044e)) (q (w 0x2ec0fc81e503d2 0x59c25840358796 0xa025c1a50342 0xd60198029006a) (w 0x2a412281fd075d 0xc05d80290066 0xb42084003806a 0x7e405784b08053))))) (q (q (q (q (w 0xa019c003034a 0x1a402a40358792 0x364100800680ab 0xdf40fc80af00aa) (w 0x137c00180350066 0xce10380078006 0x1fa02ac26d03cd 0x27a034c0070066)) (q (w 0x15406e806908fe 0xc0038033006a 0x13410a83ea800f 0xf241c282ed13de) (w 0x1c05d80010006 0xe08e800309be 0x1c42003c05f03d5 0x17c279403383da))) (q (q (w 0xd612184cd0246 0xfec05880ad000d 0x7940fc80e10962 0x7c12184cd034a) (w 0x1e09880030912 0x6940f481f90079 0x35c06780b9007b 0x7940fc80e10096)) (q (w 0x684244801f034a 0x17aa025c0030262 0x4a42f285ed058a 0x12c40c2802d11aa) (w 0x4c40fc81e9007a 0x1c04c80b5034a 0x12c002809503ca 0x80c0ff800300a6)))) (q (q (q (w 0x8ac1008010800f 0x1c00181ad047a 0x1e02d800300a6 0x11541f6812f0fb5) (w 0xedc332403d88ae 0x9e24480268097 0x7a02ac4890005 0x1a034c05502d2)) (q (w 0x12640254075840e 0xc2025c055003e 0x133405b812300be 0x8b2018c24304ce) (w 0xc3c07f8101027e 0x3ec1d3810c80ab 0x7e4008407f81ee 0x69c0e38105035a))) (q (q (w 0x1541f883ef0106 0x1fc0f2891d02de 0x1c02ac00302de 0x794086407f80ea) (w 0x20e003810101fe 0x94279802b0061 0x374001808300c2 0xd2012c075000e)) (q (w 0x9402880dd07e2 0xc003807500fe 0x3740138002804b 0x126406d4027800e) (w 0x164244801f03ca 0x1d400380dd0006 0x374034402b804a 0x15242668027000e)))))) (q (q (q (q (q (w 0x96012802b0486 0x2140694027828e 0x9412880068057 0x7ec081403180ea) (w 0xc0b582050452 0xd4013803c806b 0x8a40018075004a 0x3740254025804a)) (q (w 0xc40128027000e 0x171c4d585cc804b 0x4ac03e828b136a 0x16402a81e9030a) (w 0x1c012807503ca 0x454016802a804f 0xa2015c0ff0202 0x41c20485bd00be))) (q (q (w 0x406e80cf0256 0x31401540298132 0x7a40c28029022a 0x9401381e500ea) (w 0xc029805b000e 0xc23e80030916 0x132c49783628007 0x1de437440078492)) (q (w 0x28141bf851d004b 0x13342c9820b00f6 0x7a408682430466 0xc11281b111a2) (w 0x804093402783ca 0x9e00180270053 0x234427883290411 0x70c046402b844a)))) (q (q (q (w 0xc013800b0056 0x12d4068402783ca 0x82c02f80bb06f6 0x83401b88d5012e) (w 0x4340f481a90962 0x79401380070362 0x1c0a015c003032a 0x1cc019838103ea)) (q (w 0xac00c81790756 0x9c0f281950006 0x2c04388848057 0x6a4008820d000a) (w 0x9c0158195000e 0x10c4202400b8006 0x1cc1c087030e16 0x640ad81790756))) (q (q (w 0xc013802b0016 0xc82005c1e5032a 0x19fc0e780e901ce 0x12941aa8753071a) (w 0xe1406a89ef0b9e 0x4340f48017140a 0xccc0d88413032a 0x90c2a484cd003e)) (q (w 0x8dc2bf82330b26 0x794468847f14ae 0x2c0d484b1044a 0xd541c640118006) (w 0xe1406a89ef094a 0x2041a182ff03d2 0x152452b8011000a 0x234423f801f0486))))) (q (q (q (q (w 0x7940ca8003044a 0x160d484b10016 0x12c40028a57000d 0x2c0ca80030352) (w 0xf54032804e800b 0xc0028028800f 0x56c10f83648023 0x107420282ff08fe)) (q (w 0xe04381870b0862 0x440bc83ab00e6 0x1400c82490ade 0xc0ca81e50016) (w 0x794112891c800b 0x82a008c0050017 0xc063884f096e 0x9e13c8038802f))) (q (q (w 0x26a014c0910165 0x61400b80290176 0x9c00881e503d2 0xf5c11580a5014e) (w 0x5e00281ff0402 0xa6384814f0b95 0x1c2c38989951479 0xa6014802b90fe)) (q (w 0x85c0708357002e 0x1ce400281e503fe 0x4411b857f0492 0x27cc2e340178006) (w 0x61401483d50dca 0x90c26681e901c2 0x92014c2490e72 0x9c07083570056)))) (q (q (q (w 0x56c10b80a5014e 0x80411581ff07ae 0x90c26681e503d2 0x8dc2bf82490e72) (w 0x8ac0ad8028804b 0x4400b802503ca 0x6d2008c0050006 0x11fc33b870b13de)) (q (w 0x71200bc0ab104e 0xe1c06a801713de 0x90c266884f08fe 0x8dc26482330b26) (w 0x75400340178006 0x7c1e3805704aa 0xe1423f80d513de 0x8dc26482430a92))) (q (q (w 0x85c52b8017140a 0x8ac0ff83d7018e 0x13340f281e90402 0x14008800b0486) (w 0x53c2e640058006 0x48a003c6770e16 0x532005c223008a 0x170a008c1bd09ce)) (q (w 0xfc02440178422 0x11543e0807b03d2 0x18fc36485cd11be 0x9e0c98048804b) (w 0x7a422b8455044e 0x6cc05e82528053 0x24bc4ea88df0bb6 0x17c215802b80e6))))))) (q (q (q (q (q (q (w 0x57411b84c90702 0x21bc2e540318006 0x9610780250052 0xac187842f044e) (w 0x7a402f807300ca 0x654005842d0852 0xc0ae80310266 0x90c26682310826)) (q (w 0x8dc26482330b26 0x224045881c8063 0x237c0ce85c307ee 0x7640ee89f10496) (w 0x161412184d50446 0xce12484cb0466 0x1afc2e189850051 0xc02f807300ca))) (q (q (w 0x10a2014c9f5041e 0xa401981950906 0x1c2438589f508e2 0xc11985930062) (w 0x642014c2250462 0x19d411985850f86 0xa41598677136e 0xa6002820b03ca)) (q (w 0x90c26683e10015 0x93a005c2490996 0x502018c21b04be 0x28f40b08159079a) (w 0x32c0cf81990772 0xf841c0800b013a 0x92439c84cb0446 0x13240ae80310afe)))) (q (q (q (w 0x1ce40dc4033846e 0x187416e40358492 0x3e423382eb037e 0x1aec1dc822102b2) (w 0x1cc01a86c10036 0xc4019805f00de 0x15fc26482490e72 0x6e001815d046e)) (q (w 0x5f40cf822f0ca1 0xbc41c0809d0196 0xf9411b857f0446 0xce124873902ba) (w 0xcc03287c10b95 0x93438883e507ee 0x11240ae801b0c72 0x6e00182490e72))) (q (q (w 0x67201bc24b0f8d 0x77407c826302fa 0x32c01b803103b6 0x8cc2c28223013a) (w 0x15fc26482490996 0x11c438186ed046e 0x1cc17b86be8063 0x1c24385803100be)) (q (w 0xba200dc0030036 0xf8c00e84350086 0x19da00ec38108ce 0x14014801b091e) (w 0x8442e6401b83ca 0x10bc20d40298c7e 0x5ec20588610802 0x7fc2b381950962))))) (q (q (q (q (w 0x9540508217066a 0x7c067857113f2 0x574248844908fe 0x8cc2c98243099a) (w 0x132412487390996 0x18c12a4031846e 0xc11b84c902ba 0x1940188028806f)) (q (w 0x4d400184130016 0x13341374029806e 0x19400b40318486 0xa44fa8031002f) (w 0x6c11881e50006 0xca014c225000a 0x132c1f0800b0772 0x57401a400b8492))) (q (q (w 0xce001805f0063 0x8ec0bf80f90039 0x99c12982550142 0x28f413e82f30232) (w 0x1b2435d861d0772 0x1cc03580330d82 0x11240ae800b00de 0x132412487390922)) (q (w 0x1fb2005c003046e 0x90c266849107f6 0x7344fa401d8016 0x7403280170b86) (w 0x79401480030016 0x2e23d80050036 0xac4109820f0b81 0x96c0b280650402)))) (q (q (q (w 0x264067815d04a6 0xc11b84c90002 0x1c2412d8552802f 0x27d4107885b0562) (w 0x5c0f282690e16 0x2c00282330b0a 0x11ac2f5400583f2 0x5e17981368017)) (q (w 0x21ba00dc15d05d5 0x10bc17f86e10a86 0x81c214842d122e 0x24c35f885b0e12) (w 0x37400189f50e16 0x8940fc8231000a 0x10bc01284aa803b 0x81c0f48429122e))) (q (q (w 0x15c4031801f0056 0x8940fc823102ba 0x8dc26482330b26 0x17c3a382670126) (w 0x7412184cd0246 0x7600280dd0006 0x1f040f4802708a9 0x1f4c15986650b66)) (q (w 0x1d1c091805f003a 0x8c400280dd0126 0x90c26681f9044a 0x81c48e401d8006) (w 0x794002801d044a 0x2f41bf85e2803b 0x13342b8801f04ce 0xa012c0dd0486)))))) (q (q (q (q (q (w 0x5c1f240278062 0x1ce431881b7100a 0x1792014c15d0492 0xa423f837f0016) (w 0x24c1248739004e 0x1ac02f8267017a 0x13342b8801f0246 0x940ae80dd0486)) (q (w 0x2e0018005003a 0x187451e801704f9 0x940ae800b0d82 0x99c04982490e72) (w 0x90c266812300d6 0xc00280dd003a 0x7540e5400b83ca 0x1574338801910c6))) (q (q (w 0x128411c856d046e 0x19dc02f866f0cda 0x199402f81e50376 0x128433680930246) (w 0x8dc271855d0016 0x1400e80dd046a 0x33c397400b8006 0x6600580178446)) (q (w 0x1ada00ec47d0015 0x30c2ed84d7093e 0x90c2a48489003e 0x1cc00e86c70016) (w 0x5a00cc0190006 0x11ec00580190122 0x135c2f6400b823a 0x147426b85ea802f)))) (q (q (q (w 0x7a40c28129002e 0x2c1198593073e 0xd2416a401788fa 0x7624a86ea8033) (w 0x984072851d0dd1 0x41c35c402583ca 0x79400e8025131e 0x90c11984cd0b26)) (q (w 0x404c80cf002e 0x5e23e80030016 0x135c1da80730811 0x404c80cf01fa) (w 0x1402680dd0006 0x404c80cf002e 0x17aa00bc11d0016 0x164c094807711fa))) (q (q (w 0x8cc06084e1030a 0x12f41ce81e909ae 0x2640f2801708fa 0x28f200ec00b023a) (w 0x4a42f185eb0046 0xf24060818509ae 0x8d411b850d0aba 0x89400288d101fa)) (q (w 0x4740f28099003a 0x5c00580010006 0x10240f08392803b 0x2932011c2430a92) (w 0x9e0fc80258402 0x16f40fc88df0049 0xb4c01140258bbe 0x941aa80e5090a))))) (q (q (q (q (w 0x26406781290256 0x11f41308001023a 0x2c00b81e5003a 0x126c52b80268047) (w 0x92013c0010ea6 0x43e886e90316 0x9c24a811d0132 0x33c06e840900ca)) (q (w 0x143408e8099000a 0x8c12182350a92 0x2c0008003003a 0x7e40068078803b) (w 0x8e00181630876 0x239c40d842102e1 0x47405d847d092e 0x12e417c82f50b02))) (q (q (w 0x9406e8004804b 0x8c24f87e5055e 0x143c067820f05ca 0x9a404c85810856) (w 0x400b801d023a 0x52c04640058016 0x2e08f822b0302 0xf0200bc00509bd)) (q (w 0x14029401d800a 0xc1402086be8047 0x27bc0018005046a 0x96011811d003a) (w 0x19942ea85770cd9 0x7400f80251306 0x7608e80030046 0x741e089ef00b9)))) (q (q (q (w 0x202200ec11d000a 0xec17d800d0a6e 0x2ec00b883f05a2 0x740f480d50402) (w 0x804113400d83f2 0x7a400688df03f2 0xc0038718802f 0x135c0064007823a)) (q (w 0x8601085c2803b 0x89a00bc01d002d 0x7e424f889304d2 0x1e52012c01d001a) (w 0x1bc067824100a6 0x7c02b80651096 0xdfc001801d046a 0x14006811d002e))) (q (q (w 0x1ac2188010800b 0x6c0f881cf07aa 0x3240f7817503b6 0x96c11d81350562) (w 0x840ae89f904aa 0x33c0118007093e 0x14343c580050132 0x9411a823909fe)) (q (w 0x5c1bf81e5003e 0xe006811d0006 0xb1c00140058012 0x261608002800f) (w 0xa006c2bd0005 0x4c001400f801e 0x4e15f80028023 0xa00bc6190005))))))))) (q (q (q (q (q (w 0x4409d401b8d3a 0xa00ec00f000a 0x4049401f843a 0x4c004839b01ba) (w 0x8406784088043 0x4c004839b01ba 0x1024266802e8043 0x122434b80cf0486)) (q (w 0xe6c06e848b0cc6 0x2400980030d26 0x1e00389a08013 0xc0c22c8019105d) (w 0x3cc003801f0d4a 0x102429980e501de 0x122434b80cf0486 0x6c00b86990a4a))) (q (q (w 0x14008800f0006 0x24349813903be 0x105c12e40078006 0xce41a5834905b6) (w 0x14cc06783030812 0x6600d80170486 0x19c208802d0029 0x198c34b801900be)) (q (w 0x66c24584890d4a 0x1a4c0048699000e 0x7400280030a4a 0xa003c011001e) (w 0x63c0a84009808e 0x80441d82b1012e 0x53c178801503de 0x21c1a080050006)))) (q (q (q (w 0x1c35185250272 0x44002800f0006 0xe7c29186b4802b 0x7e001819b0d4a) (w 0x1a5c111837f0221 0xc12380190002 0x23c05183c08033 0x90c29980010d2e)) (q (w 0x1a9418182390ada 0x1212011c0030336 0x8c06782d906d2 0x1a9400c806d00e2) (w 0x6c00f86990336 0x1a5a00bc003002e 0x1204358890b091a 0x157400b866302be))) (q (q (w 0x540cd86a5046e 0x1c35185250d26 0x1400780110006 0xf04246800a800b) (w 0x1a5c04980dd0012 0x4400786930002 0x841a040018006 0x1e00181390d26)) (q (w 0x14c4c780dd0455 0x1a8c2458663019e 0x1c34c830307ce 0x4e40008243099a) (w 0x4434980090d4a 0x1402d8003003a 0x68013067a 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h80 h94 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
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
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1214,Z2673,Z3955⟩,⟨Z345,Z1447,(R u127 (R u123 Z3051 123) 127),Z4055⟩,⟨Z664,Z1854,Z3559,Z4152⟩,⟨(R u82 Z997 82),(R u112 (R u108 Z2266 108) 112),Z3840,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z104 1),Z1251,Z2732,Z3995⟩,⟨(R u1 Z423 1),(R u94 Z1536 94),Z3177,Z4091⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1911 34),Z3620,(R (R u15 Z747 15) u31 31)⟩,⟨Z1044,(R u112 (R u110 Z2359 110) 112),Z3882,Z1044⟩⟩,⟨⟨(R u1 Z205 1),(R u94 (R u82 Z1325 82) 94),Z2788,Z4017⟩,⟨Z521,(R u98 (R u65 Z1694 65) 98),Z3323,Z4109⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2007 u104 104) u119 119),Z3724,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1103 82),Z2525,Z3911,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z305 15),Z1402,(R (R Z2933 u59 59) u61 61),Z4036⟩,⟨(R u15 Z620 15),Z1768,Z3465,Z4127⟩,⟨Z937,(R Z2111 u106 106),Z3792,Z937⟩,⟨Z1161,Z2604,Z3933,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1222 96),Z2690,Z3959⟩,⟨(R u40 Z369 40),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u127 (R u123 Z3061 123) 127),Z4060⟩,⟨(R Z668 u79 79),Z1880,Z3575,Z4156⟩,⟨(R u82 Z1007 82),(R u108 (R Z2273 u106 106) 108),Z3860,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1260,(R (R Z2748 u119 119) u125 125),Z4005⟩,⟨(R u65 Z450 65),(R u96 (R u94 Z1541 94) 96),(R (R (R Z3200 u30 30) u46 46) u61 61),Z4096⟩,⟨(R u15 Z778 15),(R u110 (R u98 Z1936 98) 110),Z3644,(R u15 Z778 15)⟩,⟨Z1058,(R u110 (R Z2380 u106 106) 110),Z3886,Z1058⟩⟩,⟨⟨(R u65 Z227 65),Z1343,Z2859,Z4022⟩,⟨Z528,(R u98 Z1731 98),Z3333,Z4113⟩,⟨(R u82 Z909 82),(R u40 Z2014 40),Z3739,(R u82 Z909 82)⟩,⟨(R u82 Z1115 82),Z2541,Z3915,(R u82 Z1115 82)⟩⟩,⟨⟨Z310,Z1414,(R u123 Z2953 123),Z4040⟩,⟨Z627,Z1789,Z3495,Z4131⟩,⟨Z949,Z2185,Z3800,Z949⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),Z3937,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2699,Z3983⟩,⟨(R Z400 u80 80),(R u94 Z1481 94),Z3071,Z4064⟩,⟨(R u110 (R u94 Z716 94) 110),Z1893,Z3586,Z4160⟩,⟨(R u82 Z1011 82),(R (R Z2300 u46 46) u61 61),Z3868,(R u82 Z1011 82)⟩⟩,⟨⟨Z139,Z1274,Z2755,Z4009⟩,⟨Z471,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 Z3235 63),Z4100⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),Z3684,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1069,(R u63 Z2399 63),Z3900,Z1069⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1364 u31 31) u59 59),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4027⟩,⟨Z542,(R (R u98 (R Z1745 u66 66) 98) u106 106),Z3341,Z4118⟩,⟨(R u82 (R Z916 u66 66) 82),Z2065,Z3765,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1129,(R u34 (R u18 Z2561 18) 34),Z3921,Z1129⟩⟩,⟨⟨(R u15 Z318 15),(R u96 Z1425 96),Z2966,Z4046⟩,⟨(R u15 Z632 15),(R u40 (R u34 Z1800 34) 40),Z3506,Z4144⟩,⟨Z964,(R Z2196 u59 59),Z3823,Z964⟩,⟨Z1185,(R u123 Z2635 123),Z3943,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1236,(R (R Z2721 u55 55) u61 61),Z3990⟩,⟨(R (R Z405 u80 80) u104 104),(R u96 (R u94 Z1529 94) 96),(R (R Z3094 u44 44) u59 59),Z4084⟩,⟨(R u15 Z728 15),Z1901,Z3594,Z4164⟩,⟨Z1027,(R u110 Z2311 110),Z3876,Z1027⟩⟩,⟨⟨Z184,Z1288,Z2768,Z4013⟩,⟨(R u15 Z513 15),(R u34 (R u1 Z1668 1) 34),(R u63 Z3269 63),Z4104⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u55 55),Z3718,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1075,Z2499,Z3906,Z1075⟩⟩,⟨⟨Z249,(R Z1388 u95 95),(R (R Z2911 u104 104) u128 128),Z4031⟩,⟨(R u108 Z611 108),Z1763,Z3456,Z4122⟩,⟨Z926,Z2083,Z3784,Z926⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),Z3927,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,(R u96 Z1437 96),(R Z3017 u106 106),Z4051⟩,⟨Z651,(R u108 (R u98 Z1839 98) 108),Z3539,Z4148⟩,⟨(R u18 Z974 18),(R u123 Z2210 123),Z3830,(R u18 Z974 18)⟩,⟨Z1198,Z2652,Z3949,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1215,Z2678,Z3956⟩,⟨(R Z347 u79 79),Z1464,(R u127 (R u123 Z3055 123) 127),Z4057⟩,⟨(R Z665 u79 79),Z1866,Z3560,Z4153⟩,⟨(R u82 Z998 82),(R u112 (R u108 Z2267 108) 112),Z3841,(R u82 Z998 82)⟩⟩,⟨⟨Z113,Z1254,Z2733,Z3996⟩,⟨(R u1 Z426 1),(R u96 (R u94 Z1538 94) 96),Z3188,Z4092⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1912 34),Z3632,(R (R u15 Z748 15) u31 31)⟩,⟨Z1048,(R u112 (R u110 Z2369 110) 112),Z3883,Z1048⟩⟩,⟨⟨(R u1 Z207 1),(R u94 (R u82 Z1331 82) 94),Z2793,Z4018⟩,⟨Z522,(R u98 (R u65 Z1695 65) 98),Z3325,Z4110⟩,⟨(R u82 Z902 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3733,(R u82 Z902 82)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2537,Z3912,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z306,Z1403,(R (R Z2934 u59 59) u61 61),Z4037⟩,⟨(R u15 Z621 15),Z1777,Z3467,Z4128⟩,⟨Z938,(R Z2112 u106 106),Z3793,Z938⟩,⟨Z1167,(R (R Z2615 u55 55) u59 59),Z3934,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1223 96),Z2691,Z3960⟩,⟨(R u40 Z372 40),(R (R Z1473 u31 31) u61 61),(R u127 (R u123 Z3062 123) 127),Z4061⟩,⟨Z671,Z1881,Z3578,Z4157⟩,⟨(R u82 Z1008 82),Z2294,Z3861,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1262,(R (R Z2750 u119 119) u125 125),Z4006⟩,⟨(R u65 Z452 65),(R u96 (R u94 Z1542 94) 96),(R (R (R Z3201 u30 30) u46 46) u61 61),Z4097⟩,⟨(R u15 Z779 15),(R u98 Z1937 98),Z3666,(R u15 Z779 15)⟩,⟨Z1063,(R u63 Z2394 63),Z3895,Z1063⟩⟩,⟨⟨(R u65 Z231 65),Z1349,Z2877,Z4023⟩,⟨(R u15 Z529 15),(R u98 Z1735 98),Z3335,Z4114⟩,⟨(R u82 Z910 82),(R u40 Z2017 40),Z3741,(R u82 Z910 82)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u34 (R u18 Z2551 18) 34),Z3916,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1415 u32 32),(R u123 Z2954 123),Z4043⟩,⟨Z628,Z1790,Z3496,Z4132⟩,⟨Z950,(R (R Z2191 u44 44) u59 59),Z3801,Z950⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 Z2622 123),Z3938,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1228 96),Z2700,Z3984⟩,⟨(R Z402 u104 104),(R (R Z1499 u95 95) u125 125),Z3086,Z4080⟩,⟨(R u110 (R u94 Z717 94) 110),Z1894,Z3589,Z4161⟩,⟨(R u82 Z1012 82),(R Z2302 u61 61),Z3873,(R u82 Z1012 82)⟩⟩,⟨⟨Z146,Z1280,Z2757,Z4010⟩,⟨Z472,Z1659,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4101⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,Z3686,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1070,(R u63 (R u15 Z2401 15) 63),Z3901,Z1070⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1366 u31 31) u59 59),(R (R Z2907 u119 119) u128 128),Z4028⟩,⟨Z565,Z1746,Z3349,Z4119⟩,⟨Z917,Z2070,Z3771,Z917⟩,⟨Z1130,(R u98 (R u82 Z2577 82) 98),Z3922,Z1130⟩⟩,⟨⟨(R u15 Z320 15),(R u96 Z1426 96),Z2972,Z4047⟩,⟨(R u15 Z633 15),(R u34 Z1802 34),Z3517,Z4145⟩,⟨Z967,(R u108 Z2198 108),Z3826,Z967⟩,⟨Z1186,(R u123 Z2640 123),Z3944,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,(R (R Z2722 u55 55) u61 61),Z3992⟩,⟨(R u1 Z417 1),(R u96 (R u94 Z1530 94) 96),(R (R Z3096 u44 44) u59 59),Z4088⟩,⟨(R u15 Z735 15),Z1903,Z3595,Z4165⟩,⟨Z1037,(R (R Z2328 u111 111) u125 125),Z3879,Z1037⟩⟩,⟨⟨Z186,(R u18 Z1290 18),Z2781,Z4014⟩,⟨(R u15 Z517 15),(R u34 (R u1 Z1669 1) 34),Z3317,Z4106⟩,⟨(R u82 (R u65 Z862 65) 82),Z1997,Z3719,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1077 18),Z2511,Z3907,(R u18 Z1077 18)⟩⟩,⟨⟨Z261,Z1394,Z2912,Z4032⟩,⟨(R Z612 u80 80),Z1764,Z3462,Z4123⟩,⟨Z934,Z2088,Z3786,Z934⟩,⟨(R (R Z1154 u31 31) u55 55),Z2594,Z3928,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z333,(R u96 Z1438 96),(R u127 (R u123 Z3045 123) 127),Z4052⟩,⟨Z652,(R u108 (R u98 Z1840 98) 108),Z3540,Z4149⟩,⟨(R u18 Z981 18),(R u112 (R u108 Z2254 108) 112),Z3833,(R u18 Z981 18)⟩,⟨(R u96 Z1210 96),Z2656,Z3950,(R u96 Z1210 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1216 96),Z2679,Z3957⟩,⟨(R Z348 u79 79),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u127 (R u123 Z3056 123) 127),Z4058⟩,⟨(R Z666 u79 79),Z1867,Z3572,Z4154⟩,⟨(R u82 Z999 82),(R u112 (R u108 Z2268 108) 112),Z3858,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z115 65),Z1256,Z2745,Z3998⟩,⟨(R u65 Z440 65),(R u96 (R u94 Z1539 94) 96),(R (R Z3198 u46 46) u61 61),Z4094⟩,⟨(R (R u15 Z749 15) u31 31),(R u40 (R u34 Z1917 34) 40),Z3637,(R (R u15 Z749 15) u31 31)⟩,⟨Z1051,(R u112 (R u110 Z2370 110) 112),Z3884,Z1051⟩⟩,⟨⟨(R u1 Z211 1),(R u94 (R u82 Z1332 82) 94),Z2804,Z4020⟩,⟨(R u15 Z524 15),(R u34 (R Z1729 u2 2) 34),Z3327,Z4111⟩,⟨(R u82 Z906 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3735,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),Z2538,Z3913,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1404,(R (R Z2938 u59 59) u61 61),Z4038⟩,⟨(R u15 Z622 15),Z1778,Z3488,Z4129⟩,⟨Z940,(R Z2114 u106 106),Z3794,Z940⟩,⟨(R Z1176 u95 95),(R (R Z2616 u55 55) u59 59),Z3935,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1225 96),Z2692,Z3981⟩,⟨Z374,(R u94 Z1478 94),(R u127 (R u123 Z3063 123) 127),Z4062⟩,⟨(R (R Z694 u30 30) u46 46),Z1886,Z3579,Z4158⟩,⟨(R u82 Z1009 82),(R (R Z2297 u46 46) u61 61),Z3864,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1267,(R (R Z2752 u119 119) u125 125),Z4007⟩,⟨Z455,(R u94 Z1551 94),(R u110 (R u94 Z3222 94) 110),Z4098⟩,⟨(R u15 Z782 15),(R u110 (R u98 Z1948 98) 110),Z3670,(R u15 Z782 15)⟩,⟨Z1064,(R u63 Z2396 63),Z3896,Z1064⟩⟩,⟨⟨(R u65 Z232 65),Z1355,(R Z2881 u55 55),Z4024⟩,⟨(R u15 Z530 15),(R u98 Z1737 98),Z3337,Z4116⟩,⟨(R u82 Z912 82),(R u40 Z2021 40),Z3756,(R u82 Z912 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u34 (R u18 Z2557 18) 34),Z3917,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u15 Z315 15),(R Z1420 u32 32),(R Z2963 u125 125),Z4044⟩,⟨(R u15 Z630 15),Z1796,Z3500,Z4141⟩,⟨Z960,(R (R Z2193 u44 44) u59 59),Z3803,Z960⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 Z2628 123),Z3939,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1231,Z2707,Z3985⟩,⟨(R (R Z403 u80 80) u104 104),(R u96 (R u94 Z1527 94) 96),(R (R Z3092 u44 44) u59 59),Z4081⟩,⟨(R u15 Z725 15),Z1898,Z3591,Z4162⟩,⟨Z1023,(R u110 Z2307 110),Z3874,Z1023⟩⟩,⟨⟨Z172,Z1283,Z2762,Z4011⟩,⟨Z486,(R u34 (R u1 Z1663 1) 34),(R u63 Z3265 63),Z4102⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z1959 40),Z3697,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1072,(R u63 (R u15 Z2402 15) 63),Z3902,Z1072⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4029⟩,⟨Z573,Z1751,Z3397,Z4120⟩,⟨Z922,Z2076,Z3773,Z922⟩,⟨Z1141,(R u98 (R u82 Z2583 82) 98),Z3923,Z1141⟩⟩,⟨⟨Z329,(R u96 Z1432 96),Z2977,Z4048⟩,⟨(R u15 Z634 15),(R u108 (R u98 Z1827 98) 108),Z3524,Z4146⟩,⟨Z970,(R u123 (R u108 Z2199 108) 123),Z3827,Z970⟩,⟨Z1189,(R Z2643 u119 119),Z3945,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1247,(R (R Z2724 u55 55) u61 61),Z3993⟩,⟨(R u1 Z420 1),(R u94 Z1533 94),(R u123 (R u108 Z3105 108) 123),Z4089⟩,⟨(R (R u15 Z745 15) u31 31),Z1905,Z3596,Z4166⟩,⟨Z1038,(R u112 (R u110 Z2357 110) 112),Z3880,Z1038⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1303 18),Z2782,Z4015⟩,⟨(R u15 Z518 15),(R u98 (R u65 Z1689 65) 98),Z3318,Z4107⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3721,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1083 18),Z2512,Z3908,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1397,Z2921,Z4033⟩,⟨Z618,Z1765,Z3463,Z4125⟩,⟨Z935,Z2103,Z3787,Z935⟩,⟨(R (R Z1155 u31 31) u55 55),Z2597,Z3929,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z336,(R u96 Z1439 96),(R u127 (R u123 Z3049 123) 127),Z4053⟩,⟨Z654,(R u98 Z1841 98),Z3542,Z4150⟩,⟨(R u18 Z983 18),(R u112 (R u108 Z2255 108) 112),Z3835,(R u18 Z983 18)⟩,⟨Z1212,Z2664,Z3951,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1217 96),Z2680,Z3958⟩,⟨(R Z352 u79 79),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u127 (R u123 Z3057 123) 127),Z4059⟩,⟨(R Z667 u79 79),Z1875,Z3574,Z4155⟩,⟨(R u82 Z1000 82),(R u108 Z2269 108),Z3859,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1259,(R (R Z2747 u119 119) u125 125),Z4002⟩,⟨(R u65 Z446 65),(R u96 (R u94 Z1540 94) 96),(R (R Z3199 u30 30) u61 61),Z4095⟩,⟨(R (R u15 Z750 15) u31 31),(R u40 (R u34 Z1918 34) 40),Z3639,(R (R u15 Z750 15) u31 31)⟩,⟨Z1053,(R u112 (R u110 Z2371 110) 112),Z3885,Z1053⟩⟩,⟨⟨(R u65 Z221 65),Z1341,Z2805,Z4021⟩,⟨(R u15 Z525 15),(R u98 Z1730 98),Z3328,Z4112⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3737,(R u82 Z907 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2539,Z3914,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u15 Z309 15),Z1410,(R u123 Z2952 123),Z4039⟩,⟨Z625,Z1779,Z3489,Z4130⟩,⟨Z948,Z2170,Z3799,Z948⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),Z3936,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1226 96),Z2697,Z3982⟩,⟨Z385,(R u94 Z1479 94),(R u123 Z3068 123),Z4063⟩,⟨(R (R Z695 u30 30) u46 46),Z1892,Z3582,Z4159⟩,⟨(R u82 Z1010 82),(R (R Z2299 u46 46) u61 61),Z3866,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1273,Z2753,Z4008⟩,⟨Z460,(R u96 (R u94 Z1643 94) 96),(R u110 (R u94 Z3223 94) 110),Z4099⟩,⟨Z788,(R u110 (R u98 Z1949 98) 110),Z3683,Z788⟩,⟨Z1065,(R u63 (R u15 Z2398 15) 63),Z3899,Z1065⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1363 u31 31) u59 59),Z2898,Z4026⟩,⟨(R u15 Z531 15),(R u98 Z1740 98),Z3339,Z4117⟩,⟨(R u82 Z914 82),Z2064,Z3763,(R u82 Z914 82)⟩,⟨(R u82 Z1121 82),(R u34 (R u18 Z2560 18) 34),Z3918,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u96 Z1421 96),Z2965,Z4045⟩,⟨(R u15 Z631 15),Z1799,Z3505,Z4142⟩,⟨Z962,(R (R Z2195 u44 44) u59 59),Z3806,Z962⟩,⟨Z1182,(R u123 Z2634 123),Z3942,Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1235,Z2710,Z3986⟩,⟨(R (R Z404 u80 80) u104 104),(R u96 (R u94 Z1528 94) 96),(R Z3093 u59 59),Z4082⟩,⟨(R u15 Z726 15),Z1900,Z3593,Z4163⟩,⟨Z1025,(R u110 Z2309 110),Z3875,Z1025⟩⟩,⟨⟨Z173,Z1285,Z2767,Z4012⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R u63 Z3266 63),Z4103⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,Z3716,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1074,Z2488,Z3905,Z1074⟩⟩,⟨⟨Z244,(R u123 Z1387 123),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4030⟩,⟨Z599,Z1754,Z3452,Z4121⟩,⟨Z924,Z2077,Z3774,Z924⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),Z3924,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R u96 Z1433 96),Z2978,Z4049⟩,⟨Z650,(R u98 Z1828 98),Z3538,Z4147⟩,⟨(R u18 Z972 18),(R u123 (R u108 Z2204 108) 123),Z3828,(R u18 Z972 18)⟩,⟨Z1192,Z2647,Z3948,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1248,(R (R Z2726 u55 55) u61 61),Z3994⟩,⟨(R u1 Z421 1),(R u94 Z1535 94),(R u123 (R u108 Z3107 108) 123),Z4090⟩,⟨(R u15 Z746 15),(R u40 (R u34 Z1906 34) 40),Z3613,Z4167⟩,⟨Z1039,(R u112 (R u110 Z2358 110) 112),Z3881,Z1039⟩⟩,⟨⟨(R Z191 u66 66),(R u94 (R u82 Z1319 82) 94),Z2783,Z4016⟩,⟨(R u15 Z519 15),(R u98 (R u65 Z1692 65) 98),Z3319,Z4108⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2006 u104 104) u111 111),Z3722,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1089 18),Z2513,Z3910,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1398,Z2922,Z4034⟩,⟨(R u15 Z619 15),Z1766,Z3464,Z4126⟩,⟨Z936,Z2109,Z3789,Z936⟩,⟨Z1158,Z2598,Z3930,Z1158⟩⟩,⟨⟨Z342,Z1444,(R u127 (R u123 Z3050 123) 127),Z4054⟩,⟨Z663,Z1852,Z3543,Z4151⟩,⟨(R u18 Z985 18),(R u112 (R u108 Z2256 108) 112),Z3837,(R u18 Z985 18)⟩,⟨(R u96 Z1213 96),Z2665,Z3954,(R u96 Z1213 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
