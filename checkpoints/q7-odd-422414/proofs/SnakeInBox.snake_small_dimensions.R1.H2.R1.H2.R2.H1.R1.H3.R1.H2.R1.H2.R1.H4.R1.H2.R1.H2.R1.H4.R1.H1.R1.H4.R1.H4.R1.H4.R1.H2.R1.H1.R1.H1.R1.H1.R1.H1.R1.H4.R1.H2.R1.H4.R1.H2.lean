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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279136309) (lf 132506789404873) (lf 196624)) (node (lf 3422740499) (lf 729161) (lf 68727597867061) (lf 14362001443)) (node (lf 1288081172219478030) (lf 102157552558725185994768402) (lf 3211543) (lf 1876035)) (node (lf 8633913991695816810658) (lf 68725718605909) (lf 3490135) (lf 138554572243056))) (node (node (lf 4765048839) (lf 102816283967642) (lf 129207851638955) (lf 16241278992)) (node (lf 1677910035) (lf 99740291179273090748661770) (lf 1761463) (lf 100067235512366)) (node (lf 1482921) (lf 7852499029) (lf 3326251) (lf 119860592590926)) (node (lf 1360113478899384334) (lf 6376087631) (lf 3457383) (lf 1360113478899384334))) (node (node (lf 5033385995) (lf 1859779) (lf 139104396091597) (lf 15435874328)) (node (lf 48932092846103) (lf 7315497035) (lf 14020102025498824900700) (lf 12214362166)) (node (lf 127005338443943) (lf 14564384979) (lf 3391803) (lf 136353804124246)) (node (lf 63225610018867) (lf 1876069) (lf 3441009) (lf 63225610018867))) (node (node (lf 43433863553039) (lf 47834057990151) (lf 64329148424243) (lf 15435874332)) (node (lf 6107389979) (lf 13893189774) (lf 3187075) (lf 117660227125306)) (node (lf 58827026571307) (lf 16711885001) (lf 3293515) (lf 16242221170)) (node (lf 3825639475) (lf 1612345848116068390) (lf 3187075) (lf 3825639475)))) (node (node (node (lf 1597575) (lf 66524279119897) (lf 132506789159081) (lf 11677319184)) (node (lf 5570453523) (lf 13490512009) (lf 9150688575524852891828) (lf 1876003)) (node (lf 1288081172219478030) (lf 120410819158163) (lf 3408159) (lf 15436636262)) (node (lf 3020251149) (lf 68725718605853) (lf 3473755) (lf 3020251149))) (node (node (lf 13355835527) (lf 16980074677) (lf 129207784521898) (lf 286744)) (node (lf 47832447000599) (lf 129207314784459) (lf 66528306077785) (lf 113261375242286)) (node (lf 1026919682631073954) (lf 14832836821) (lf 3506479) (lf 128656685744206)) (node (lf 11745444006) (lf 778319) (lf 3211625) (lf 11745444006))) (node (node (lf 13624270987) (lf 1679561) (lf 9298240007367613317292) (lf 16643981336)) (node (lf 1269787) (lf 14832738507) (lf 1711436585663037532) (lf 119858981978166)) (node (lf 8486322021408760414342) (lf 1777753) (lf 3522875) (lf 128657491050586)) (node (lf 63225610002451) (lf 958565) (lf 3391859) (lf 63225610002451))) (node (node (lf 5301723143) (lf 118211393167559) (lf 1666395090623021106) (lf 16643981340)) (node (lf 119857170497674) (lf 5302231057) (lf 3293443) (lf 126456320278586)) (node (lf 58827026554891) (lf 12765570287955625000986) (lf 3490127) (lf 16913309820)) (node (lf 2007221) (lf 15504007367) (lf 3416479) (lf 2007221)))) (node (node (node (lf 1335443) (lf 32439015923739) (lf 59930565173291) (lf 1597456)) (node (lf 14161240211) (lf 50033081294923) (lf 2040039) (lf 16107044899)) (node (lf 811043) (lf 8929188018558074372242) (lf 3522847) (lf 16107724912)) (node (lf 15906218155) (lf 14832853197) (lf 3514795) (lf 15906218155))) (node (node (lf 13745036271623) (lf 138550948823212) (lf 62129722712109) (lf 12482723864)) (node (lf 5838659591) (lf 129206509461643) (lf 13872496542763149099064) (lf 15369355310)) (node (lf 56628540153895) (lf 48934106587207) (lf 3359031) (lf 138552290541646)) (node (lf 26941189365777) (lf 63229100089443) (lf 3391851) (lf 26941189365777))) (node (node (lf 15944059559947) (lf 1876173) (lf 13577380161132188991536) (lf 11677319196)) (node (lf 6107144219) (lf 5302214727) (lf 139104597410012) (lf 128655075131446)) (node (lf 3825606697) (lf 48934106505241) (lf 3195205) (lf 138553095848026)) (node (lf 102816485367955) (lf 2007269) (lf 3342709) (lf 102816485367955))) (node (node (lf 95667109314694) (lf 118211393151111) (lf 16309313715) (lf 12214255651)) (node (lf 10478164980977407000588) (lf 7583932433) (lf 3482023) (lf 136351925076026)) (node (lf 90068884532266470469812234) (lf 121510733373595) (lf 3293521) (lf 136354877866086)) (node (lf 31339772698647) (lf 62129454243913) (lf 3359103) (lf 31339772698647)))) (node (node (node (lf 1543626759) (lf 1414162721943142426) (lf 1630361895557480490) (lf 1875984)) (node (lf 29139004497941) (lf 58829979639883) (lf 1990871) (lf 16643981347)) (node (lf 1859747) (lf 6241820755) (lf 3309861) (lf 16644595832)) (node (lf 26941189349391) (lf 16980353237) (lf 3342691) (lf 26941189349391))) (node (node (lf 2885787659) (lf 811075) (lf 139104396091627) (lf 14362001432)) (node (lf 117659959222418) (lf 8634058123378647646346) (lf 136905641238745) (lf 133052584837166)) (node (lf 56628540137479) (lf 12617996333166656897046) (lf 3506487) (lf 126458199326806)) (node (lf 62125695688721) (lf 133606435250403) (lf 3539307) (lf 62125695688721))) (node (node (lf 1140973579) (lf 47834058006599) (lf 1974504) (lf 13825064988)) (node (lf 3959644179) (lf 113813078204559) (lf 8658067569) (lf 138550679928886)) (node (lf 15637749927) (lf 14564384981) (lf 3211591) (lf 15705350250)) (node (lf 8929061901273753084066) (lf 57731273252903) (lf 3424633) (lf 8929061901273753084066))) (node (node (lf 10035244958226898321416) (lf 1646665) (lf 68727597867123) (lf 1597475)) (node (lf 6375563287) (lf 50033618231379) (lf 3424519) (lf 14362001475)) (node (lf 129205167055019) (lf 120960977617050) (lf 3359063) (lf 136355146301546)) (node (lf 1396146674501730326) (lf 66528037642281) (lf 3473791) (lf 1396146674501730326))))) (node (node (node (node (lf 1138823) (lf 31339772715033) (lf 132506789404841) (lf 229392)) (node (lf 5570224147) (lf 7047159881) (lf 112434676543674628493180980) (lf 14362632278)) (node (lf 157236471218198) (lf 102158438020455122562727954) (lf 3424537) (lf 1597541)) (node (lf 8633859947400709554314) (lf 51133398294557) (lf 3539287) (lf 136355683172466))) (node (node (lf 79187223900077411688054791) (lf 1532085) (lf 129758144512202) (lf 16643981328)) (node (lf 1677910023) (lf 99740291233316286277107722) (lf 1117025763931635894) (lf 102266258800686)) (node (lf 1876137) (lf 14564368595) (lf 3408175) (lf 13825253454)) (node (lf 1360112928808026126) (lf 778331) (lf 3506535) (lf 1360112928808026126))) (node (node (lf 80396297311661228071944203) (lf 11953940565911115726914) (lf 139104396091565) (lf 15704342552)) (node (lf 10330573011789929414664) (lf 761933) (lf 1711438235534524524) (lf 13087719478)) (node (lf 100617059360903) (lf 14564384967) (lf 3440955) (lf 138552827412566)) (node (lf 63225878454323) (lf 827491) (lf 3457393) (lf 63225878454323))) (node (node (lf 3154239499) (lf 56630151012359) (lf 1666395641519816786) (lf 15704342556)) (node (lf 120409073868947) (lf 13893157006) (lf 3195139) (lf 119859250413626)) (node (lf 58827831877675) (lf 1117012018962530504) (lf 3342667) (lf 16643981413)) (node (lf 7852171315) (lf 1612345298024710182) (lf 3219847) (lf 7852171315)))) (node (node (node (lf 1204363) (lf 66524279021593) (lf 9150666052579048063144) (lf 12214255632)) (node (lf 82814444134824463330082835) (lf 15638143177) (lf 9298262528114529304756) (lf 15435874339)) (node (lf 319523) (lf 120410953375891) (lf 3440927) (lf 15704342595)) (node (lf 7315234859) (lf 68725718556701) (lf 3490139) (lf 7315234859))) (node (node (lf 11208417415) (lf 16980074669) (lf 1941613) (lf 1335320)) (node (lf 3691175955) (lf 120410282221707) (lf 13872528070710125199448) (lf 117659421818926)) (node (lf 1368103) (lf 16443449557) (lf 3522863) (lf 131955220676686)) (node (lf 11745443982) (lf 1810649) (lf 3309929) (lf 11745443982))) (node (node (lf 11476885643) (lf 1745097) (lf 1974385) (lf 16912449560)) (node (lf 1946378259) (lf 15906480331) (lf 16980549869) (lf 12214640694)) (node (lf 1384489) (lf 66526426882133) (lf 3350935) (lf 131956025983066)) (node (lf 63225878437907) (lf 1876195) (lf 3424627) (lf 63225878437907))) (node (node (lf 5301985295) (lf 127007486189767) (lf 16443662563) (lf 16912449564)) (node (lf 119859250946194) (lf 7583948873) (lf 3326211) (lf 128655343566906)) (node (lf 58827831861259) (lf 12765570287955624935450) (lf 3178833) (lf 128658296356966)) (node (lf 1499191) (lf 1044962122311188646) (lf 3441021) (lf 1499191)))) (node (node (node (lf 1597587) (lf 172627285393450) (lf 1630362445917470794) (lf 13825064976)) (node (lf 14161436819) (lf 43435877294091) (lf 2040023) (lf 16107462768)) (node (lf 1368227) (lf 8929206032956583854226) (lf 3178789) (lf 16241279043)) (node (lf 1941677) (lf 16980353243) (lf 3162467) (lf 1941677))) (node (node (lf 22541666230281) (lf 581699) (lf 68726792478765) (lf 548888)) (node (lf 5838921751) (lf 129207314768011) (lf 13872528070709319761976) (lf 126455514972206)) (node (lf 30239724199943) (lf 48934106488855) (lf 3408183) (lf 119861129461846)) (node (lf 62125695688749) (lf 106993846205060452603936802) (lf 3441003) (lf 62125695688749))) (node (node (lf 24740957921293) (lf 1876181) (lf 16175169768) (lf 12214255644)) (node (lf 50029725442067) (lf 5302214671) (lf 1056863) (lf 131953610063926)) (node (lf 7046832169) (lf 66526426882073) (lf 3227973) (lf 15435874405)) (node (lf 102816619585683) (lf 1892455) (lf 3252619) (lf 102816619585683))) (node (node (lf 113259295359110) (lf 127007486173319) (lf 16309182643) (lf 12215148598)) (node (lf 1279072873654468628) (lf 7583899665) (lf 3514795) (lf 138550948364346)) (node (lf 102816082665643) (lf 120410684874907) (lf 3162451) (lf 138553901154406)) (node (lf 30239992635415) (lf 66527500755017) (lf 3383707) (lf 30239992635415)))) (node (node (node (lf 2617368583) (lf 12550824107) (lf 130307900334283) (lf 15435874320)) (node (lf 46731190542357) (lf 50033081278475) (lf 1990839) (lf 16644333688)) (node (lf 10773348927599370633250) (lf 5704933397) (lf 3326245) (lf 16912449603)) (node (lf 25841409253391) (lf 16980353229) (lf 3359079) (lf 25841409253391))) (node (node (lf 1812062219) (lf 1630403) (lf 132507057873101) (lf 14630469656)) (node (lf 117659959222406) (lf 1679437) (lf 136905574121688) (lf 136351119769646)) (node (lf 88859811084653856798556166) (lf 12617996333166656798742) (lf 3522871) (lf 128657222615126)) (node (lf 62125695672337) (lf 8634112179769926238370) (lf 3285391) (lf 62125695672337))) (node (node (lf 1140973575) (lf 56630151028807) (lf 16175169768) (lf 14362001436)) (node (lf 6107127827) (lf 13893189830) (lf 8658034801) (lf 12482797626)) (node (lf 127554691580040) (lf 14564384969) (lf 3342663) (lf 16107044965)) (node (lf 8929043885775664726162) (lf 56631493189671) (lf 3449251) (lf 8929043885775664726162))) (node (node (lf 1204243) (lf 598087) (lf 66528306159701) (lf 1597603)) (node (lf 6375563279) (lf 63228026216531) (lf 3391755) (lf 14362894422)) (node (lf 129204361715851) (lf 120960977551514) (lf 3408215) (lf 138554169589866)) (node (lf 1396146124410372118) (lf 108807456308923179341512744) (lf 3506559) (lf 1396146124410372118))))) (node (node (node (node (lf 1204359) (lf 66524279136297) (lf 136905372803273) (lf 286736)) (node (lf 3422773267) (lf 14564270279) (lf 139104664576213) (lf 14630469667)) (node (lf 157236471218190) (lf 120410953392339) (lf 3375389) (lf 1876163)) (node (lf 8633913990596238000266) (lf 68725718605901) (lf 3391835) (lf 138554706460786))) (node (node (lf 10134610055) (lf 1532077) (lf 129758144512170) (lf 16912449552)) (node (lf 3691192343) (lf 120410416455883) (lf 2039929) (lf 11677491246)) (node (lf 1876141) (lf 14832804051) (lf 3440943) (lf 15369617486)) (node (lf 96218744414351) (lf 6376054863) (lf 3539303) (lf 96218744414351))) (node (node (lf 10403045515) (lf 1646787) (lf 8855504637150434525356) (lf 16107044888)) (node (lf 10330573028832560988180) (lf 630797) (lf 1711438235534524508) (lf 113261912113206)) (node (lf 6715398561535624495238) (lf 14430134471) (lf 3473723) (lf 15369715802)) (node (lf 32439284424723) (lf 860261) (lf 3482023) (lf 32439284424723))) (node (node (lf 5301723147) (lf 56630687883271) (lf 1666395641519816754) (lf 16107044892)) (node (lf 120409073868939) (lf 113813011087502) (lf 3260675) (lf 12483076154)) (node (lf 32438747488267) (lf 1794139) (lf 3440975) (lf 16644874360)) (node (lf 7852204085) (lf 15638257863) (lf 3375485) (lf 7852204085)))) (node (node (node (lf 1335435) (lf 11511025036863824265240) (lf 9150634525732254580904) (lf 12482723856)) (node (lf 12013723795) (lf 1044953874296258696) (lf 9298276040562678857908) (lf 15436374118)) (node (lf 352291) (lf 133605361344659) (lf 3473695) (lf 15705071722)) (node (lf 7315267629) (lf 68725718491165) (lf 3539291) (lf 7315267629))) (node (node (lf 13356032135) (lf 2072757) (lf 68727060930667) (lf 11677319192)) (node (lf 5838659603) (lf 129207314800843) (lf 13872528070710125199416) (lf 119858445107246)) (node (lf 30239724216359) (lf 16443482325) (lf 3277107) (lf 133054732320846)) (node (lf 11745411214) (lf 1802456) (lf 3342697) (lf 11745411214))) (node (node (lf 13624369291) (lf 1876169) (lf 8657969257) (lf 286748)) (node (lf 1946378251) (lf 15906611405) (lf 16980549853) (lf 15369420854)) (node (lf 3825541159) (lf 48934106603545) (lf 3547567) (lf 133055537627226)) (node (lf 92484965266054652776169490) (lf 1908965) (lf 3473779) (lf 92484965266054652776169490))) (node (node (lf 113811198697611) (lf 113812943986823) (lf 16443662547) (lf 11677319203)) (node (lf 119859250946186) (lf 5302198289) (lf 3350935) (lf 131953878499386)) (node (lf 90067113590792198824411146) (lf 12765570287405265141786) (lf 3211601) (lf 131956831289446)) (node (lf 31339772796967) (lf 1908841) (lf 3473789) (lf 31339772796967)))) (node (node (node (lf 873787397950750854) (lf 172627285393434) (lf 1630362445917470762) (lf 14362001424)) (node (lf 7748434236364146507923) (lf 58829979623499) (lf 2039991) (lf 16241279011)) (node (lf 1400995) (lf 1744981) (lf 3195173) (lf 16241942642)) (node (lf 1433647) (lf 139103053766869) (lf 3260771) (lf 1433647))) (node (node (lf 40133852274697) (lf 614467) (lf 68727060930637) (lf 1597464)) (node (lf 84023517546404981246148614) (lf 8043708269824413548682) (lf 16712114393) (lf 128654538260526)) (node (lf 56628540203047) (lf 47834326425623) (lf 3424567) (lf 14362124374)) (node (lf 26941189333009) (lf 106994141352965631956762658) (lf 3457387) (lf 26941189333009))) (node (node (lf 42333143965709) (lf 1026937276964864194) (lf 16175169768) (lf 12482723868)) (node (lf 50029725442059) (lf 43435743043599) (lf 25636634718) (lf 133053121708086)) (node (lf 7046897705) (lf 66526426865689) (lf 3293509) (lf 15436914790)) (node (lf 133603213598867) (lf 57731273482311) (lf 3375481) (lf 133603213598867))) (node (node (lf 26939175837705) (lf 7896134315035445444742) (lf 1099011914909499570) (lf 12482723875)) (node (lf 1279072873654468620) (lf 1513271052682756168) (lf 3547567) (lf 13825065027)) (node (lf 129205167038635) (lf 120960977617098) (lf 3293523) (lf 131957099724906)) (node (lf 1396146674501828646) (lf 66527500754985) (lf 3408255) (lf 1396146674501828646)))) (node (node (node (lf 4764852231) (lf 12550824091) (lf 130307900334251) (lf 15704342544)) (node (lf 14228553877) (lf 58829979607051) (lf 1892567) (lf 16912449571)) (node (lf 1417379) (lf 6241853525) (lf 3211559) (lf 16913031292)) (node (lf 1360113478899417126) (lf 1135028616763703500) (lf 3408231) (lf 1360113478899417126))) (node (node (lf 5033287691) (lf 1663171) (lf 132507057873069) (lf 827416)) (node (lf 31337759301653) (lf 630859) (lf 2072701) (lf 138550143057966)) (node (lf 100617059377319) (lf 12617996332616565440534) (lf 3211577) (lf 131955757547606)) (node (lf 1466419) (lf 8929260084949279064226) (lf 3375473) (lf 1466419))) (node (node (lf 3154255887) (lf 56630687899719) (lf 1990771) (lf 14630469660)) (node (lf 3959644171) (lf 113813011087502) (lf 1729453183732744304) (lf 13087752250)) (node (lf 1400875) (lf 16711885015) (lf 3162443) (lf 16108003440)) (node (lf 8929061900174174208146) (lf 1612345848116297798) (lf 3473785) (lf 8929061900174174208146))) (node (node (lf 3422724115) (lf 5973286983) (lf 68727329415221) (lf 13825064995)) (node (lf 6375530511) (lf 50033618214931) (lf 3490065) (lf 14630469699)) (node (lf 129205167022219) (lf 120410617757850) (lf 3424599) (lf 133057014022256)) (node (lf 100617260679318) (lf 108807751488355205353373736) (lf 3539327) (lf 100617260679318))))) (node (node (node (node (lf 1335431) (lf 66524279136281) (lf 136905372803241) (lf 1335312)) (node (lf 5570256915) (lf 15638012103) (lf 139104664330421) (lf 14631067738)) (node (lf 157236471185422) (lf 133605361361107) (lf 3391773) (lf 15435874371)) (node (lf 3288703019) (lf 51133398229021) (lf 3440987) (lf 138555109113976))) (node (node (lf 11208351879) (lf 2072763) (lf 129758144315562) (lf 229400)) (node (lf 5838675991) (lf 129206509478091) (lf 70926621122665) (lf 13087653934)) (node (lf 1876149) (lf 16443416787) (lf 3457327) (lf 126457662455886)) (node (lf 96218677297294) (lf 778327) (lf 3178857) (lf 96218677297294))) (node (node (lf 11476787339) (lf 1679555) (lf 9298226494919463764140) (lf 16241279000)) (node (lf 10330573028832560988168) (lf 7315628109) (lf 1711438235534458972) (lf 117659958689846)) (node (lf 8486285992611741450374) (lf 972895731106496662) (lf 3506491) (lf 126458467762266)) (node (lf 63225878470707) (lf 893029) (lf 3359091) (lf 63225878470707))) (node (node (lf 3154239495) (lf 98530627489893313900199942) (lf 1666395641519685682) (lf 16241279004)) (node (lf 102264984453258) (lf 7583948877) (lf 3285391) (lf 15369453626)) (node (lf 58827831894059) (lf 12765570287955625001034) (lf 3457359) (lf 16912449637)) (node (lf 1482931) (lf 128108608413863) (lf 3391869) (lf 1482931)))) (node (node (node (lf 1597579) (lf 1531963) (lf 1925227) (lf 548880)) (node (lf 12013756563) (lf 1663051) (lf 2040051) (lf 15704809578)) (node (lf 417827) (lf 8929206034056162730178) (lf 3490079) (lf 16107044931)) (node (lf 1417387) (lf 14832853205) (lf 3318163) (lf 1417387))) (node (node (lf 1122313) (lf 2072749) (lf 62129722712141) (lf 12214255640)) (node (lf 3691175943) (lf 120410416439435) (lf 13872528070710125068344) (lf 11677769774)) (node (lf 56628003282983) (lf 1761367) (lf 3309875) (lf 136353267253326)) (node (lf 96218677297294) (lf 1859683) (lf 3359083) (lf 96218677297294))) (node (node (lf 13624500363) (lf 1745101) (lf 70926084153393) (lf 1335324)) (node (lf 3959660571) (lf 1695823) (lf 16980484317) (lf 126456051843126)) (node (lf 7046766631) (lf 66526426882121) (lf 3178821) (lf 136354072559706)) (node (lf 92487031319405306755432466) (lf 1941733) (lf 3506547) (lf 92487031319405306755432466))) (node (node (lf 113811198697607) (lf 127008023109831) (lf 16309313747) (lf 11678277678)) (node (lf 1279038238836817932) (lf 7583948817) (lf 3449251) (lf 133053390143546)) (node (lf 90068884478223274941366282) (lf 121510733439179) (lf 3244369) (lf 133056342933606)) (node (lf 31339772796951) (lf 66528037642343) (lf 3539325) (lf 31339772796951)))) (node (node (node (lf 1105927) (lf 172627285327898) (lf 1630362445917274154) (lf 14630469648)) (node (lf 15944596496403) (lf 58829040082955) (lf 1990887) (lf 16241680498)) (node (lf 1466531) (lf 5973385299) (lf 3260709) (lf 16643981379)) (node (lf 26941189349415) (lf 139103053766861) (lf 3309923) (lf 26941189349415))) (node (node (lf 11275411590) (lf 680003) (lf 68727060930605) (lf 13825064984)) (node (lf 100065692762246) (lf 8634004080183119200394) (lf 16712016089) (lf 131953073193006)) (node (lf 56628003266567) (lf 12617996333166656897094) (lf 3473719) (lf 15369683030)) (node (lf 62125695688745) (lf 106994141370980030466244642) (lf 3506539) (lf 62125695688745))) (node (node (lf 1171471) (lf 1630279) (lf 1974508) (lf 1597468)) (node (lf 50031738724379) (lf 12322848423038629232654) (lf 8658067577) (lf 136351656640566)) (node (lf 11342766217) (lf 66526426767385) (lf 3342661) (lf 15704342629)) (node (lf 6863008549520194945170) (lf 57731273482279) (lf 3408249) (lf 6863008549520194945170))) (node (node (lf 1140957193) (lf 8486466154191170060422) (lf 2007157) (lf 12483584058)) (node (lf 1812127759) (lf 1728595) (lf 3383707) (lf 13826023502)) (node (lf 102816082649227) (lf 990912328639266970) (lf 3342675) (lf 133056611369066)) (node (lf 1396146674501828630) (lf 66528037642313) (lf 3441023) (lf 1396146674501828630)))) (node (node (node (lf 4764917767) (lf 12550758555) (lf 130307900137643) (lf 16107044880)) (node (lf 1237015) (lf 99739700883462732043010058) (lf 1892535) (lf 16912769148)) (node (lf 1417385) (lf 7852466261) (lf 3309867) (lf 117661569302606)) (node (lf 1360113478899417102) (lf 6376087639) (lf 3424615) (lf 1360113478899417102))) (node (node (lf 2885902347) (lf 1728707) (lf 139104127639757) (lf 1875992)) (node (lf 31337759301641) (lf 6241755211) (lf 70926889558125) (lf 102266795671606)) (node (lf 96218610196615) (lf 119311441748167) (lf 3359035) (lf 133055269191766)) (node (lf 32439284441139) (lf 8929278099347788546210) (lf 3408241) (lf 32439284441139))) (node (node (lf 5301739535) (lf 56630687948871) (lf 64329148555315) (lf 1875996)) (node (lf 6107127819) (lf 113813011087502) (lf 3162371) (lf 113262180548666)) (node (lf 32438747504683) (lf 16711885013) (lf 3244363) (lf 16241279077)) (node (lf 1482805) (lf 1612345848116297766) (lf 3539321) (lf 1482805))) (node (node (lf 1812127763) (lf 7047028807) (lf 68727597867093) (lf 13825761358)) (node (lf 157231907782670) (lf 63228026183699) (lf 3424531) (lf 14631329882)) (node (lf 6862972516324592599178) (lf 1810525) (lf 3473751) (lf 136355548954736)) (node (lf 31339772813337) (lf 136905372803303) (lf 3309953) (lf 31339772813337))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e26119823907b9 0x1e2e085811107bd 0x166a3c6c05d033d 0x176c292459b8be6) (w 0x1e4602382e08f1f 0x1c23c9c0e10205 0x176c2ec4795808e 0x17642ed85c08f2f)) (q (w 0x1e661f784aa8b83 0x1e6e3a380e10dd1 0x1e7627b85f109a9 0x17c23cfc05705c1) (w 0x166c2ea45f18be6 0x1e861f7879907ba 0x146229fc5f30a7d 0x90c08d85550b1e))) (q (q (w 0x1e9627885a08f47 0x17430d47a787c6 0x17c62f885d48f53 0x1eb63cc87ab89aa) (w 0xdd23d7c5d50959 0x90421147b1855a 0x95c16d47b3847a 0x1ede13782da8f6b)) (q (w 0xdec3dcc04505c1 0x13d428847bb855e 0x13f62c884fc8f7b 0x6723dfc179035d) (w 0x9c17147c1826a 0x1f162fd84d48f87 0x14323e3c50f09e6 0xb8a3e4c5270b8a)))) (q (q (q (w 0x38408247cb84ae 0x1f3e0b3819e8f9b 0x1f4608b81d50029 0x1f4e14383e70819) (w 0x11423eac4810985 0xfbc3ebc4b30b82 0x109a3ecc4d7085a 0x4123edc1ab0092)) (q (w 0x10e422947dd8f92 0x196415686628fbf 0x1a0c00a47e18cba 0x13dc2f247e38df6) (w 0x159e2e2856689ef 0x14d22b4c5910ad1 0x1f960fc84ef89de 0x15023f3c4f30a8d))) (q (q (w 0x1fae28487e98bd2 0x523f3c7e70b15 0x52343c6ff0d0e 0x523f6c69f0e3a) (w 0x135233bc6dd0cee 0xe6412a45f78bee 0xa941bd47ef8736 0x13c429347f1872e)) (q (w 0x3b400580ea8fe7 0x3b61d3874281d7 0x39a3fac3a70e3d 0x1fd23fbc00f0026) (w 0x8fc1ba47f58752 0x17cc29847f9847a 0x7e427985388a63 0xf4426847fb8a1e))))) (q (q (q (q (w 0x176c2be47fd879e 0xcec3ffc50b0afb 0x200e2f985789003 0x13bc28548058baa) (w 0x1b0c3398014900f 0x20262e285f88ce7 0x684293c4d50a4e 0x14ae27a852a9017)) (q (w 0x15f42b2480d8342 0x203e1cb82548acb 0x143a408c5e90bcd 0x2004080481389e6) (w 0x6842798528902b 0x139c29644f38a1e 0x4a2273c517039e 0x90a28bc7370d06))) (q (q (w 0x1a7c09446838a9e 0x13b428d469f8ed2 0xabc1bd44ed8236 0x205e0bc81a88a37) (w 0x854299c7e90a65 0x17a42c2481983f6 0xb8a2bdc57b1037 0x9a4171481d84de)) (q (w 0x1cf41ff8738903f 0x208e3d2857e9043 0x191229ac78f0a69 0x1aaa3c7c64b09b2) (w 0x1240384825874e 0x9da413c2e305b6 0xe9c39b48298476 0x20b640081069057)))) (q (q (q (w 0xea4354482f8d56 0xe9c1d187329063 0x20d615783749067 0x1d3a41bc3a70df5) (w 0xfbc1f048398746 0x20f61d4872e9077 0x5241fc3a70e81 0x52420c66f0d4e)) (q (w 0x41a33fc6f70cfe 0x51a421c1a10f92 0x56422c41478226 0x211e09e81ac908b) (w 0x212637480cf0cc1 0x143c2fdc5910bf5 0x212e3e381068a1f 0x170a426c28b08b1))) (q (q (w 0x17cc2d744f189e2 0xb8a2e1c5d50b5f 0xfb422c484f84e6 0x214e0b3821690a3) (w 0x172a42ac2f7068d 0x215e2a185cb8bb6 0xb8a42cc5f30b8d 0x8f416d427184e2)) (q (w 0x16bc2f2485b8476 0xdf242fc41310bb 0x171a1a2c2db068a 0x119426284f789ee) (w 0x12ca2e3c4d3038e 0x115c39e48618baa 0x111a431c42b085a 0x12643b74865879e)))))) (q (q (q (q (q (w 0x125c39f4867893a 0x219e43388698e72 0x60a435c8110bad 0x178426f486d831e) (w 0x46c000851310df 0x21ce0b0816910e3 0x172243ac5e50989 0x10ac22945c98bd2)) (q (w 0x1dc424e874090ef 0x1244249873890f3 0x101c22c487990f2 0x21f6147841290f7) (w 0x21fe24784930e7d 0x21fc3c184990e81 0x1b1c24d873e9103 0x128424c86d49107))) (q (q (w 0x137c00048839106 0xabc17044df89c2 0x81c0e3888089c3 0xb8a442c1f903f6) (w 0x11e42334887805a 0x84c29981fa9113 0x81c3f2488b838e 0x15042f485228fcb)) (q (w 0x47c09082308a83 0x1bc40b386ba911b 0x217642e8418911f 0x68a448c1c70431) (w 0x13d42a44893826a 0x152623c84c489eb 0xef244ac13507c5 0x10a244bc1190796)))) (q (q (q (w 0x130a025c04b009a 0xab41a248998856 0x11c0248428868b 0x21861f788609137) (w 0x109244ec3ef0965 0x11dc268489f8872 0x228e29981f49143 0x229624a84930d8d)) (q (w 0xef2453c1c708d1 0xef2454c491091e 0x203a455c49b093e 0xc2c1be480f872a) (w 0x9a416d48ad81c6 0x228621588a0915f 0x84a458c0e306f1 0x17142da48b38a66))) (q (q (w 0x85245bc545116b 0x59c20b48b9838e 0x105c45b82169177 0x16c62f485b0917b) (w 0x22de10b88b70829 0x106245fc26b05c5 0xec444048c18762 0x13d410948c390f2)) (q (w 0x8f411f837c918b 0x15ce2f08572918f 0x1cc22aec5e10ab9 0xe4c1d648c988f2) (w 0x2336156837c9197 0xa26144828702b5 0x2272467c3530965 0x10b426348d189a6))))) (q (q (q (q (w 0x235619183ac91a7 0x235e19183250759 0x9522cfc5db0b3d 0xe441ba48d98722) (w 0xd641ad825491b7 0x237e1b0825491bb 0xde2470c8dd068d 0x2382471c2210126)) (q (w 0xeb2470c2c906de 0xe3c46c48e591ba 0x203640685de91b3 0x131a473c1bd0441) (w 0x105a42fc4d310be 0x23ae2f688e9916a 0x203609a880d11a1 0x18ae31a862b0029))) (q (q (w 0x90c000886f0a9d 0x6fc0e2887090df 0x13340f4848c91db 0x23be19584d0891b) (w 0x23c635483a50d55 0x23ce355839f0d59 0xeea144c28904ed 0xab416d43bb8796)) (q (w 0x1acc12f86a911eb 0x182a47bc2570772 0x23ee35088f980ba 0xde2273c4e70235) (w 0x39a47ec37d0592 0x40a10ec08f043a 0x142247fc3a7014e 0x17c425749018bd2)))) (q (q (q (w 0x241623c890389aa 0xd9c483c81b0be9 0x12741de490989aa 0xa6c43743bd8932) (w 0x1fac10b42918522 0x242e06788ff0537 0xde41ba804d056d 0x7dc4038106921b)) (q (w 0x111e1668446921f 0x104a210c4210441 0x24042c24911885a 0x3841b587931203) (w 0x424169836a9227 0x15342f485110b0a 0xb4e1d185fd0bea 0x144617e82f910dd))) (q (q (w 0xdaa46fc35f11bd 0x245e14c891581a2 0xd9c2da85c50b11 0x40a2dac2990832) (w 0x1343dc45c5819e 0x13542878104809b 0x118c2c885ce8a1f 0x152c2b145cf8b16)) (q (w 0x1ee600082a109d6 0x7da48cc7c70205 0x10e435e4807900e 0x247602f884a9237) (w 0x136c26b891b0d6d 0xb7e02b82de9237 0x247e19c87ff020d 0x2cc400c8010205))))))) (q (q (q (q (q (q (w 0x13542fd85809243 0x1e4a491c33b0bf7 0x17d426a49258f8e 0x24a62f385e9124f) (w 0x17a42fa492b8982 0x155c12145e78bce 0x248e05989228aaf 0x168626a88090b41)) (q (w 0x202635b83ef07ba 0x1a9c24c827705b5 0x24be2c88580925b 0x179e26a85e7098d) (w 0xeb2498c9230d41 0x248a499c32b065a 0xe84498493584be 0x1aa424c86ab04be))) (q (q (w 0x126c35986ad125a 0x24de27a85fc9263 0x135249cc4d50432 0xe8405980d105a6) (w 0xb4e1d6837f0ca2 0x126c35089310692 0x24b435484990d56 0xe3c1ba492d8d5a)) (q (w 0xeb2496c92d1263 0x24d4354493b8656 0x14ee2a6853a926b 0x153626a81f70bfa) (w 0x18b449ec0a9040e 0x1aac24d86a1127f 0x1264479848f0d76 0x24cc4a0c475037a)))) (q (q (q (w 0x179a4a1c92d0836 0xd241d6494586fe 0x25144a4c923128f 0x11d24a2c8f10d56) (w 0xe542428379011e 0x5412f89450d7a 0x250c15682b30d52 0x126c24c86a10d56)) (q (w 0x1a9c337892d0836 0xb6a1cac6b30856 0x24d4337c2e10052 0x1aac24d86a10d66) (w 0x24b624c88f3072a 0xd2433782d30d51 0x1aac24d86a1125a 0xb4e24c86ad072a))) (q (q (w 0xe562ec85db0b0d 0x24cc169841b1281 0x24fa2c3c93105a7 0x11d447885d9837a) (w 0xb4c2c3841b055a 0x1a8435586bb1266 0x125c24d8499091e 0x246c24786ba85a7)) (q (w 0x19bc13b42d385a6 0xd741d6427785b6 0x1aa412f89488b0f 0x1a8435588f304ee) (w 0x1acc24d849906ea 0x1adc26c82cd0596 0x95421f86bd0876 0x125c35886a705a6))))) (q (q (q (q (w 0x24b6059810285a7 0x1822498c2cd0759 0x17842a7493585de 0x11fc1db82430b26) (w 0x1e641ee854f85d6 0x17cc2c885d50b46 0xfbc19b85790b02 0xfbc1ee457984be)) (q (w 0x15e617385788b03 0x90a2d1c57d0671 0x251c2bc45538aa6 0x9dc35e86a911e2) (w 0x1a94165843f059a 0x103c35386af0cda 0x1aec48d86ab0d66 0x81c31645798d6e))) (q (q (w 0x235c12a45f38d42 0x1a9c358857911af 0x125c16982f708ba 0xce22bcc48f0932) (w 0x10ec46b493f8166 0x1a9c35882d30af2 0x954153827685a7 0xaa615488da8af3)) (q (w 0x90a46dc0e106d5 0xe8c26a45558aaa 0x25042f884b29283 0x17e426a45f1840e) (w 0xf8c0a783fc8bf3 0x16442c5414f87ba 0x1646072837c8b17 0x7da49bc93709a9)))) (q (q (q (w 0x1eb435b49418166 0x202640486b29287 0x1ada4a1c9430d65 0x13c15a494588ae) (w 0x8524a4c4250846 0xe3c3d84937926e 0x20224a6c8f31297 0xd944a4894f875e)) (q (w 0x1aa412f824f0d4e 0x97c49049518d66 0xe3c1bc89470192 0x126c35089510d5a) (w 0x1aa4169848f0d76 0x115c35984990d56 0xd4c316495185a6 0x17c431649538d56))) (q (q (w 0x1adc1f786a112a6 0x241c1b445f18d66 0x126c2f8490789aa 0x115c24786bb0932) (w 0xb4c4a8894b0d5a 0xb244a784228be3 0x1acc354825f128e 0x250c2a788089297)) (q (w 0x97c357866d0d4a 0x13422a7c6b70d66 0x252c2a7494f8fde 0x115c35482bb081e) (w 0x11742bc894f0d7a 0x1aec24c86ab05a6 0x1a9c2f88255091e 0x25342bc45f18d62)))))) (q (q (q (q (q (w 0x253635386b111e2 0x9542bc894b0f59 0x1a9c35886b71266 0x123c35d86ab0d66) (w 0x12644a685f108ee 0x17c6169845705a6 0x1aec2f884db1289 0x17c624b82d3091e)) (q (w 0x17a42c280d106d1 0x18222c2c4d50bea 0x24ce08285f580be 0x3444a2c05f0209) (w 0x225e12088969297 0x7721ddc1190775 0x44c0a241dd822e 0x12261e88488828b))) (q (q (w 0xefa245c3d10915 0x8ec13a43bf8232 0x76e08b81da84eb 0x5fa189c23f0625) (w 0x4540c0417f822a 0x61608a81848303 0xad20c1c1150305 0x8fc18742b5847a)) (q (w 0xc4611f8310861f 0x1f4a0a4c1130291 0x45c0ec47d3879a 0x75e08b81d683b3) (w 0x111215cc23d0571 0x8f415b4445879e 0x102e1e6840a856f 0x1032224c3cf0891)))) (q (q (q (w 0x464454440d879a 0x22ae08c88aa9153 0xef2246c32d0919 0x4340b743bd8232) (w 0x1e6626d879882df 0x120a1fdc3c507f5 0x8d415144838792 0xa8611a82a08547)) (q (w 0x5c214fc235053d 0xf141fe4171821a 0x73e08781ce87fb 0xc0a0e6c10f0399) (w 0x8dc1804303846e 0x5b6086816c8603 0x99a09dc10b0275 0x4441da42678466))) (q (q (w 0xece08883b2876b 0x1e4a1dbc111076d 0x136c3d047938746 0xa2611d82888f43) (w 0x21ca3dcc2350f71 0x8d41484873821a 0x238611e88e08523 0x21b2288c2370a21)) (q (w 0x2094417486d822a 0x13a62748000905f 0x2275c4eb0001 0x139400044e389c6) (w 0x8e27c80228003 0x22a021c4fb0085 0x144c08d408b89fe 0x13e628a811a89cb))))) (q (q (q (q (w 0x90a08dc5190235 0x17f426a42438aa2 0x13762ff84dc89ab 0x10a27dc5e90a0d) (w 0x176c28140438bd2 0x8e2ed802289ff 0x164a045c5db0115 0x178c27145038bc2)) (q (w 0x13e62f184f889c7 0x154a121c5e30485 0x16ec2ca45078ba6 0x62dd80008a27) (w 0x15c228ac58f0ac1 0x163c2ba45198b1e 0x13a62c784e88aa3 0x14822a9c58f0aa9))) (q (q (w 0x152c27545218a96 0x44e089801489d7 0x5208cc1190029 0x45c00a4115822a) (w 0x47608e8014822f 0x522a5c68d0029 0x1a4c00a45558d2e 0x15c632780148ac3)) (q (w 0x522bac69b0029 0x181c00a458f8d1e 0x1e0038128802b 0x4a2006c00d0251) (w 0x19ec09440118022 0xed611c83b48253 0xeda1d9c2390765 0xf0c1da43b78472)))) (q (q (q (w 0xece1e183b2876b 0xeea1dbc3c3076d 0xf2c1df45938482 0x16560ac87d2877f) (w 0x22aa2ddc2411151 0xf4424645d38482 0xef612083bc891b 0x4a208cc2410231)) (q (w 0x1c242a541298e0a 0x155638a85548a97 0x15c22b0c7110ac1 0x1c642ba45718cae) (w 0x163e386858e8aeb 0x24b200ac6110029 0xe8c48945db874e 0x178e1d389228bc3))) (q (q (w 0x235a2f4c82307b9 0x17f62f886b10d4e 0xdb419e80f705ad 0x17e440d857d0ace) (w 0x153a2ffc9270bee 0x135c1648457128e 0x108c35e88f10d52 0x253c35585790d76)) (q (w 0x11b424c848f08de 0x1a9c2fe824f0576 0xb4c207845d0d62 0x852169c4970be2) (w 0x103422c454f8fd2 0x17f6432811f0be3 0x35c10a460788ae 0x3400381168c9f)))))))) (q (q (q (q (q (q (q (w 0x1a361d186ac8cf7 0x14ba347c2991211 0x21b411045518aa2 0x1a5e00580910d27) (w 0x14ba34dc79d10e9 0x204c47f470589d2 0xce2411c7c50fa7 0x2cc402c4af100a)) (q (w 0xce2436c6a10be6 0x17ee2fd8875814e 0x11d2454c2a504ed 0xc9419685d98bb2) (w 0x1aac24d86a10776 0x1ac412a848f0d76 0xb4c24c88f30d4e 0xeb419185d89157))) (q (q (w 0x1a841dd88ab1276 0x123c35d86ab0936 0x23cc35386b104aa 0x14222ecc2d30932) (w 0x23fc0de854f8a9e 0xeb4191862d08ea 0x89c351865101ae 0x135c35e87ef090a)) (q (w 0xb4c1dd86ad0bb2 0x123c35d84990d56 0x176635386b104aa 0x6f40fb87d30a71) (w 0xcac31684750152 0x1aac1dd83ad0be6 0xb4c24786bb0932 0xe3c18383790192)))) (q (q (q (w 0x176435386b104aa 0xb5a2ecc49b0d42 0xec28845658aca 0xdac1b3813905d6) (w 0x159c2c583e105ae 0x17dc2fc87c50b3e 0x1aa41f7829904be 0xb2422b82770d6e)) (q (w 0x1abc353837f059a 0x126c35086b30cda 0xaec24786bb0d56 0x1ab424c88f30bb2) (w 0x176a169c2d30d6a 0xd8c1d646a381a2 0x93c24782d30fa7 0x115a169c4990bb2))) (q (q (w 0x1af435b88ab8882 0x123c35d84d709b6 0xe443e948d78bb2 0x176412788d705a6) (w 0xae2169c499091e 0xb8c16d85d98092 0x235e0c984448fa7 0x41c05880ad09d5)) (q (w 0x242614782e091e3 0x244e130825910dd 0xb4a491c389122d 0x29c48e492d892e) (w 0x11c0c1491d8c12 0x15de27585769277 0x3400880071081 0x253e1038902929b))))) (q (q (q (q (w 0x23fa4a8c0570209 0x18b4328895381a2 0x179e21685e692ab 0x168a4abc6b50d6e) (w 0xde22d1c50b06a6 0x1e624acc0c905ee 0xbec1a98369072a 0x1a840528918872b)) (q (w 0x3441ca86ab0942 0x1af423c86510c5a 0x1ab41bf86b70746 0xe6449686b9071e) (w 0x1acc35386b104aa 0xda42bd8338872b 0x15ee17d8353014e 0x115c4adc42b1255))) (q (q (w 0x24b435c847906fe 0x1ac412a83990d7a 0xe8c35d83950d4e 0x1ac412a838f0d5a) (w 0xd4c43643958d4e 0x127c35582fb0c5a 0x11e41c786ad093a 0x1ae435d83990d7a)) (q (w 0x1a9c3588255125a 0x1274479486d872a 0x2016054880492bb 0xe3c1ca895d10d9) (w 0xe5635386b104aa 0x161635582fb0b09 0x1ab4328837f0926 0x1a9c3588255071e)))) (q (q (q (w 0x21b61ca892d0d72 0xe3c436849311e5 0xe5435386b104aa 0x23fc4808368872b) (w 0xb8a436c62d01a2 0xae402480031052 0x193c230836891e7 0x10f422b495d898a)) (q (w 0x258623084c492bf 0xcda4b1c3950759 0x2c416a8291069e 0x204c48c8105015a) (w 0x206c1b687c5125e 0x1ffc0804965924e 0x259e0c884488203 0x168a4b4c4230852))) (q (q (w 0x18b417d8955014e 0x25ae01381128b47 0x118a402c2071009 0x29c48f496d88ee) (w 0x17c287496f86a6 0x104c45a857e8a1f 0xa6412f83b1066e 0x168c355497185f6)) (q (w 0x1ac412a896306b2 0x24b435c86bb0d4e 0x1e642e1891092e7 0x20522e1c4790762) (w 0x210240ac25f00be 0xdce1b9804d0cde 0x17cc0fb8461095d 0x13bc3cb849f0d42)))))) (q (q (q (q (q (w 0x20544b7850b0d66 0xd4c053805f11fe 0x17c4b744618c5a 0x127c35045f38c5a) (w 0x11e44a1894f1083 0xde40648822929f 0x32423086089047 0x18b2230c3790d52)) (q (w 0xd6419186ab1046 0x9544b986ad12c6 0x25ce1ca86a70d62 0x25cc1d683591049) (w 0xe5435386b104aa 0xb0616087b8872b 0x25ce21b84350f45 0x21b24bac2fb0d55))) (q (q (w 0x212a4bbc6510712 0xd7c4b14979814e 0x1a9c3588255072a 0x235e46b84d0872b) (w 0x25a24b1c28f06e9 0x35c4ae4969855a 0xe241b4495d8712 0x252c304497b81a2)) (q (w 0xda24a5c4d50f7a 0x249c4b2881b0706 0x7a4244496581a2 0x252e4a5865092fb) (w 0x13422e7c5cf06cd 0x1ac44a6497d92fa 0x156e275855a929b 0x25f4477c32911dd)))) (q (q (q (w 0x260621684c092ff 0x114a43bc3ed10ed 0x8b44a64983850e 0xce40f78840930b) (w 0xb2c15b41ef88ce 0x118c04483009083 0x165c1d9498788ca 0x249c40885488767)) (q (w 0x260623c89809313 0x76a235c46b0849 0x2636110898b83ce 0xc424c7c28b0fbd) (w 0x1aaa4c8c37b0122 0x118616786bb08c2 0x1aec23c837f0d35 0x1aec2f986088d37))) (q (q (w 0x1a6c23082f70d56 0x1aea230c6bd0d72 0x1aac23086ad0b46 0x2c414844618d72) (w 0x1a6e12f83368523 0x97c31683530bc5 0x126c35084970d66 0x118623086ab0d76)) (q (w 0x18b40f782f71045 0xeb41a48943120a 0x11e42fb85cb0afa 0x18b41a9894e83df) (w 0x24c34b48238d7a 0x253e1ad83ac8d2f 0x119a4c9c40108b1 0x1a824cac37905ee))))) (q (q (q (q (w 0x17c42580a50942 0x1186230862d0c12 0x24ca4cbc28f06f5 0xdec3e280c91026) (w 0x93c230897d0596 0x2666220897c9267 0xe54499894b0d59 0x252e15b837a9267)) (q (w 0x2434188800b0122 0x1aac48e862c9337 0x24ce499891d929e 0x1f7c4a48401112d) (w 0x162c48b44018872 0x1ab4328837f0f8a 0x252623089330726 0x10044a7c9350d6d))) (q (q (w 0xe6c1c989490d6a 0x1ac435389330fde 0x24b2499c461059e 0xdaa48ec933123a) (w 0xbe417e89190522 0x249c40d896501a2 0x9e435d866d0d5e 0xe4c356865106fe)) (q (w 0x1184499892d123a 0xa4424c86aa8523 0x124435942919266 0x10a4166896685f3) (w 0x10ec22944618846 0x1abe21d84228cdb 0xdd248ec4930d55 0x17d442549339322)))) (q (q (q (w 0x124c35086ab0166 0x118a148c291092a 0xf822fac5f70b96 0x7a4245494987da) (w 0x92c127839483d3 0x259e44b842292cb 0x24724c8c37f0759 0xbec34d499d85f6)) (q (w 0x18b417d85fa8d37 0x40a2fdc35d0d56 0xb2c1ba499f814a 0xa9c16d49a1859a) (w 0x1ed614787b49347 0x25a4230824f1265 0x1ec41918932934b 0xb6c1428276934f))) (q (q (w 0x26ae15289329353 0xf724d6c19102fd 0x1edc12b86b30762 0x93c4d549af85b6) (w 0x41406688f09363 0x269615689a491e3 0x12ea4a8c0c912a1 0x10fc4be496d92da)) (q (w 0x1e4421449b384aa 0xb6a158c2b10f23 0xa9c35749b584d6 0xdce04883728d5f) (w 0x26124dbc2430ab1 0x4c41ef4985845e 0x2cc08343f587ea 0x26ee12b83dc9373))))))) (q (q (q (q (q (q (w 0xdf24dec05705c5 0x114a4dfc30d01c6 0x101422c49c18596 0x9524e2c2551387) (w 0x23be21c898f11de 0x9bc3db85d905c5 0x271e05987928bb3 0x17f24e4c2690fa5)) (q (w 0x79c0eb45fd8596 0x17f62fe845683af 0x8824e5c40308a9 0x10e422b41d583aa) (w 0x1eae3d584b2939b 0x26624e7c52d0399 0xdcc1ba4999849e 0xb8a1b9c2a50fe2))) (q (q (w 0xbec19c47f184da 0x9bc4ba836c93a3 0x25d617082e3051e 0x21de1ee88770825) (w 0x250a4e9c9790d55 0xbec48f49d588f2 0x95c417491f814e 0xa9435582db014e)) (q (w 0x1ac435388df06ba 0x1e7443049d78692 0x94189834690c3 0x27661348827000a) (w 0x9bc35d845713a9 0xd2414886a906ba 0x1aec24e894293ab 0xb6c16584569287)))) (q (q (q (w 0x276c4ad89d493b7 0x237435d84791286 0x1ac414886a906ba 0x1af435683890d4e) (w 0x21b24a1c3490ca2 0x256e355886d85f6 0x1af435683891286 0x124c35d49438ca2)) (q (w 0x204421186b51302 0x1ab41c486b7124e 0x225c49886510d7a 0xe7416487b708ba) (w 0x1aa44b28943075a 0x11744b349d58522 0x259e14886a90f6e 0x259c35a85a1135d))) (q (q (w 0x24c44ea845307da 0x250c1d6839d0592 0x168614886a912ca 0x256a3f3c7e7042d) (w 0x194435683890b42 0x1f1c4a845a18d7a 0xb6c170833f06ee 0x1aa446e8391054a)) (q (w 0xdde35386b10522 0x237c3e3c8230d75 0x1aac35386b10722 0x275a411c5a106ee) (w 0xa9431682e100ae 0x1aa44a8c8df1287 0x256e35386b10522 0x208c4ad81ef0d75))))) (q (q (q (q (w 0x1af42d083770d56 0x208e426839483df 0x208c124894306c5 0x1aa44b2837703de) (w 0x212a0f7c5a10522 0x238402b8377813e 0x1aa413482e305b6 0xe441ca86b10522)) (q (w 0x225c4d289569047 0xeb4411837f08ba 0x16840f782910d52 0x12443e349438d7a) (w 0xeb441186ab1286 0x27123e3c5a103de 0x11624a1c6b10d4e 0xab416d895b850e))) (q (q (w 0x118c19884aa92cf 0x167c2e5879707ba 0x1acc1f683b10bee 0x259c35a899308b2) (w 0x1aac4a186bb08f2 0xe441ca87c71046 0x25942d081ef075a 0x7be35e82910d52)) (q (w 0x18b4171805713a5 0xeb4198c35b050a 0xa443548965073a 0x7bc35c892d0492) (w 0xa4419886a88b43 0xcc60f786b9125a 0xcc41d688230b41 0x208e24786b88f8f)))) (q (q (q (w 0x23dc404494383de 0x92424b8969075e 0x7bc35c85a1125a 0x1f1c35582910d52) (w 0x1af44ab89430d76 0xcc619883ad06fe 0x15c3de89b90d41 0xa1c17184d50936)) (q (w 0x1f1c355833108b2 0x1aa40f786b9125a 0xe4449941ef8522 0x17ea198c8df06ba) (w 0x1fbc4d945a18692 0x18b41a4891e8bf7 0xb8c02b835b0d56 0x17ec14886a9050a))) (q (q (w 0x7bc35386b112ca 0x20223e3c6b90b42 0x25d412b86b30762 0x15c14886a905c6) (w 0x1ef432880d1020a 0x1aec3e2858b09aa 0x1ab43e386b50b42 0x22ac46f45a18d72)) (q (w 0x1f1e0f786a70d62 0x1ac41ca87ef1331 0x1f1e3e381ef0d4e 0x924142898f0fa5) (w 0x1aa42d087c71013 0x24522d0c1ef0522 0xb6c14787c50b16 0x1fbc1bf86ad04d2)))))) (q (q (q (q (q (w 0x1ac42d083ad0ca2 0x7bc14886a90d4e 0x1ae41bf86ad0b0a 0x16162d083ad0ca2) (w 0x1ef424d86a30d41 0x1aac32886ad09aa 0x274a2c2c5850932 0xb8c02b862d11ba)) (q (w 0xeb41b98395050a 0x1ac40f785850726 0x7be14886a90d4e 0xa4622c84071309) (w 0x10ec35589710d69 0x1a9c1a488df06ba 0x1aec26c86b70d62 0xda21cac42b09ae))) (q (q (w 0x2514284881b133a 0xdfc328860901a2 0x1ae422b8395075a 0xffc20286b305a6) (w 0x1aec26c86b70d52 0x1ab422c81ef09ae 0x7bc35e84d90d6e 0xeac21f84d085a7)) (q (w 0x1aa21cac8df0972 0x29448744b9926a 0x12e625c86b68b0b 0x97c34d83b10bd1) (w 0xffc1ca86b30d6a 0x1aac35c845307da 0x237c1ae892d0882 0x1ac4353834906c2)))) (q (q (q (w 0xeb44e187ee872b 0x1ab435886a7072a 0x22ac46e43958d52 0x1ae42d186ab07ff) (w 0x1ac4353828b125a 0x115a2d0c4590d76 0x206c48b86b51236 0x182406889450a12)) (q (w 0x16841d6837f0ca2 0x1aa435683950d76 0xb4e25c82d303de 0x25da1cac4f5042d) (w 0x1ae41ae86ab05f6 0x135c35d8361125a 0x194225cc6ad03de 0x1ab42d0c91d10da))) (q (q (w 0xeb41bf84d70d76 0x208c0f786bd0972 0x7bc35e84d70d76 0x142c2be88748973) (w 0x18b435c82fb12aa 0xd841ae892d0d56 0x23722f4c3490d5a 0x1ae42d186ab1332)) (q (w 0x1ab435886a7125a 0x1aec26d86b70972 0x20243f781ef0bd2 0x17a435d84db0d6e) (w 0xb4c0f786b10d4e 0x168435c45e98972 0xeb4247837f0d5a 0x276417145a18bd2))))) (q (q (q (q (w 0x1ae42d186ab04d2 0xeb43f783990d5a 0x1a9c25c86b10bd2 0x12e616985a10d76) (w 0x15f41b587b50675 0x29c284850b1036 0x1264355835312aa 0x1aec31680d10972)) (q (w 0xeb41bf86510b42 0xb4e16985e90d5a 0x10e412a83231219 0x97c17c44b98882) (w 0x182402f80a7105e 0x1aec1ae86ab0c5a 0x253a17cc34909ae 0x1aa417c86bd0522))) (q (q (w 0x12e44bf429183de 0xe4c35886a7125a 0x1aac17b85f28973 0x9241ad898f121a) (w 0x136c35b86090972 0xe4c35382910d76 0x7bc35482f90d7a 0x1a9c4a8429185a6)) (q (w 0xbe614882d30d62 0x142018829104d 0x261411380e708b2 0x954191883506f2) (w 0x1a9c1c9837311ba 0x1af435b884d0d62 0xbe435d84d709b6 0xa4616981ef0522)))) (q (q (q (w 0x1aec26c89c30d6d 0x9540f786bd09ae 0xeb41c9838f0722 0xa4416986b10d4e) (w 0xa4606b836883df 0xb4e36282ef0c15 0x88217cc2ef0d89 0xee4214437382f2)) (q (w 0xfdc1fc89728973 0x36c06f84e887f3 0x168e0f382208b43 0x1b34008800d0ce5) (w 0x242c32945e9800e 0x194601e87b88be7 0xdd2353c2ad134d 0x20b2354c37b0122))) (q (q (w 0xc8c1bc46ad814e 0x11d425143298652 0x159434d43bb8776 0xb2c15a456584be) (w 0x17a234dc429084a 0x5640a445e98d9a 0x1ee60a081a88d63 0x1f1e11282230bd1)) (q (w 0x202606883a30209 0x122623683270911 0x17f2407c80f06f1 0x65c20a4823909a) (w 0x1e9445a845107be 0x17b4416c4d309e2 0x2360468116905f 0x2632436c7970959))))))))) (q (q (q (q (q (q (q (q (w 0x44c0d7487582ee 0x150410b48f7822a 0x228e4518214921f 0x15060cf85410425) (w 0x245621489ad0845 0x4d4449853503f5 0x246e12b83e28a6b 0x21c248ec2ad0851)) (q (w 0x118a097c137025e 0x6e4306492d8762 0x7ec0ae88e6926b 0x8cc4db826691cf) (w 0x253e2e484669287 0x7d24a8c52b0339 0x114c3ae4955838e 0x259643584ac92af))) (q (q (w 0x25d623c89718a92 0x11220f4c4cd03d1 0xc941bd44cd8326 0x26162c889778622) (w 0xb8a4c7c86b0985 0xbd24cec459050e 0x233a4d6c2430ada 0xa1c41448cf89a6)) (q (w 0x26ce21684c2935f 0x20a20eec1e703b9 0x14c43849b7850a 0xec4232405380a2) (w 0x1094165842893a7 0x1ac02e861293ab 0x20c641881ee93af 0x212a293c5270345)))) (q (q (q (w 0x4d440549d980d6 0x1b7c06786589017 0x1bb4067866493bb 0x10f621e842493bf) (w 0x1cac3b6825f05ad 0x2754266842493c3 0x231646284d4899b 0x5b60b684e90a3d)) (q (w 0x1d8400680070aa9 0x34003867693c7 0x44c0d449e58dce 0x4a40068007022a) (w 0x6a4022896a93cf 0x444f2496b8356 0x279e00889e693cb 0x21b62f583ef10d9))) (q (q (w 0x13424f4c19108ad 0x110c22b49eb8326 0x13b42cc83b48887 0xdf447e82b6876b) (w 0x27b6464872c856f 0x18824f7c4790eed 0x1d324f8c62508f2 0x97c36249f388f2)) (q (w 0x27de1d886ce93eb 0x10a234dc1790d35 0x125c1dd49f982f2 0x924125839c93f7) (w 0x9401581ac873b 0x27f626c84c28057 0x27fe0d680470309 0x1e8a500c3ef08a1))))) (q (q (q (q (w 0xa641b54a0384ba 0x281e1ce83ac940b 0x120a402c3531009 0xcc3d144838ba2) (w 0x1e9c2fc4033806a 0xd4c31840358762 0xd4c35545d18de2 0x18b424a84a10d76)) (q (w 0x128431c47a38d42 0x64c22b47a78c5e 0x282e14c877a9413 0x6a2506c4f70985) (w 0x5ec3ed4a0f808e 0x283e50781ac8fb7 0xb82508c1590359 0x88215cc2490572))) (q (q (w 0x14842b14a13834a 0x158e03586c48a43 0xefa50ac0a70c5d 0xf2c2dd43bf8482) (w 0x174e1e585d28b77 0x7a21dec3cb0779 0xf3c22341e9865a 0x111e1d188da865b)) (q (w 0x152233dc0110cf5 0x1364469454989ae 0x236e1d3893e91a7 0x245a49fc39f13a1) (w 0xe8c4bd49178742 0x25161d4894492f7 0x1f32491c3a11245 0xe9c4dc47cd8746)))) (q (q (q (w 0x27463fc890c9373 0x5b21cfc39f0af5 0x136c3d6416d821a 0x1eb626b89048af7) (w 0x22a22dac3a10b69 0xe9c4b748a98492 0xf1e1e38972920b 0xfe2122c2450801)) (q (w 0xe8c48f43f9878a 0x4be085812e8803 0x2052356c3a70d59 0x1fe44cd4815874a) (w 0xcc61af8330923f 0x2ea2ffc3a90bfd 0xad205cc0b9000a 0x2ee2118425009e))) (q (q (w 0x260233dc1290cf5 0x2c43a496f89b6 0xe861d0868e90eb 0x1592122c2490489) (w 0x64422243a5874a 0x1a3e37389e48acb 0x39e001800501cd 0xb824b9c3b107bd)) (q (w 0xf9c3584981855a 0x8b44f343e7805a 0x27960c881849337 0x279250bc41f009e) (w 0x281a4f2c1a9141e 0x9244324a1991ea 0x287609581ac9437 0x16641db4a1f80ae)))))) (q (q (q (q (q (w 0xe9614c83a49443 0x288e1e683cf08a9 0x2896398825f0ee5 0x940fe849b03b9) (w 0x286c20641dd800a 0xae615c88289437 0x188a513c04f05c1 0xfbc3c34a2985de)) (q (w 0x13c0bf4a2b8ee6 0x11220bfc4250846 0x1e0a516c42513aa 0x23da517c76f07de) (w 0x442ba48f78022 0x28c63b28007001a 0x28ce39f84790e85 0x19ba51ac2990831))) (q (q (w 0xd0c16d4a37855a 0x28ee19684569473 0x28f6112822313cd 0xe7a51fc40908b1) (w 0x11e43b4439f8712 0x278a520c7650ec2 0x442ba87ed08f2 0x15d65208007001a)) (q (w 0x290e31082ef0e59 0xbcc2a94a458efa 0x291e0bc842485e7 0x1c00680110231) (w 0x11e43be4a498796 0x237c1d64a4b8f02 0x1b5a527c2a5149b 0x294e36a8a5188f2)))) (q (q (q (w 0x1602527c23d149d 0x8ec16d4a558762 0xfbc25649a99352 0x33406584ea94af) (w 0x10402880f494b3 0x1646159859094b7 0x116252ec353127d 0xdf250dc4571436)) (q (w 0x11c5134a5f851e 0x262626b8988808f 0x1162530c9910989 0x38c4b54a638806) (w 0x23d411d827692d7 0x5e43dc4a65855a 0xfbc41784c294cf 0x20be21684d908f2))) (q (q (w 0x7a60f483ab0975 0x1192534c1c703ed 0xe9c31c4a0d941a 0xe9c24e863894d7) (w 0x57442e854894db 0x11e42e386310442 0x2343d384930c92 0x23841b882af004a)) (q (w 0xdfc16d82e3051e 0xec419783930c96 0x29b432084990c8e 0x29ac13488f50c86) (w 0x18d431f838f04aa 0xe8c31d485d8722 0x18da42ec85d11c3 0x217642e8a6d8752))))) (q (q (q (q (w 0x18fc00680110c55 0x163a315c63f000e 0x1d64008800d000e 0x44003811494df) (w 0x1c9c09a86c494e3 0x29d6067865c94e7 0x285253bc1050f9a 0xcd42344a158166)) (q (w 0x13bc2e583e303f6 0x84c2a285430f4a 0x6a44a68167026a 0x152c44f8a6f0762) (w 0x4a45248113022a 0x89c117868f038e 0x288c003489f845a 0x3253cc22f045a))) (q (q (w 0x123c4f1889f1446 0x17a424985170922 0x29e4117822d092a 0x227c5118010913f) (w 0x227e43d822d045e 0x1ba437183a50dc1 0x22f21d2c6eb0dde 0xec43a348bd82ce)) (q (w 0x29d60708a7494f3 0x6a253dca2313cd 0x29fe0958a7d82ba 0x18e2030c0610e59) (w 0x1b42540c0b3014a 0x6aa541c6bf02ce 0x2a160018027030a 0x1b82543c0d10ca9)))) (q (q (q (w 0x1b1a544c631014e 0x2a2e540862f014e 0x2a3609a80a50c81 0x152a547c00d0029) (w 0x1d540068011000e 0x278e00889e29523 0x29402e81351085 0x2a4e318860d0dd2)) (q (w 0x1dc24a8c95109a9 0x7e254ac6d7026a 0x33c4cf4a978166 0x1fc0e281fa9533) (w 0x2a76480897a9537 0xdaa195c32b06c5 0x4fc0d647e78fce 0x2a7e02e8104827f))) (q (q (w 0x1bec16d895b04a9 0xacc2144aa18e6e 0x11e424083b48567 0x81410084ec876b) (w 0x111e14784469547 0x22c2552c2f708c5 0x15c4844aa7861a 0x2aa645a84149213)) (q (w 0x137a555c2ad0d51 0x33c32d40dd81ba 0xe561ca84d4955b 0x1bec13b824b1541) (w 0x9c35884589543 0x20ca557c1a90356 0x24da558c7f5055a 0x2ace399883301c2))))))) (q (q (q (q (q (q (w 0x27fe0a089ff0f71 0x4ac10b85331109 0x22160d581ad02ba 0x13bc10b8a7f03f1) (w 0x3fc284850b0fd2 0x18e4545888500ae 0x29fe37086c7155a 0x220455ac2070c71)) (q (w 0x29fe22e86c714fe 0x26ae12783911355 0x3fa0d3c12b034d 0x18e4545888500ae) (w 0x2ab410a85471026 0x1b8439f86c7038e 0x1fac084488594fe 0x237c25d4a7f842e))) (q (q (w 0x2ae605784de956f 0x115a55dca8b03ed 0x125c39c4abd899e 0x2b0601386b0957f) (w 0xfbc25688a108a1 0x28fe51f82549143 0x24dc2e480c91329 0x6aa4cacab3124e)) (q (w 0x4ac0fa4ab380ae 0x2b161c988329587 0x2792563c1c7126d 0x136c52b4845908a) (w 0x2b2e3f488b89593 0x1162566c22f0a2d 0x2452410c73d1042 0x2b3e15687918f22)))) (q (q (q (w 0xf7c1f1827f07f9 0x71454d893687fb 0xfd254dc4d50a76 0x13a42728597076e) (w 0x22cc0fa459789be 0x2b4610288709167 0x165a569c13510cd 0x6fc1088109015e)) (q (w 0x2bc1008ad08423 0x2a6c10881fb03ea 0x14ec3e28813026a 0x5942fb859f09aa) (w 0x7d2108c86702be 0x26522cbc205025a 0x26560e3898906fe 0x1e4206ec0d901b9))) (q (q (w 0x1b1c44987390772 0x2ac42a287f30d56 0x135c3f489270fea 0x1e7c44287430e82) (w 0x1fa449387f51562 0xee63a1874109ae 0x130c1da81b10c29 0x68c0968863116e)) (q (w 0x1a0439a8893033e 0x17942a287f309ae 0x18521dac2170a7e 0x1cec1da879180ba) (w 0x1aac36382170772 0x1d043708aad110a 0x1be410843b58e86 0x59c22e86810e6a))))) (q (q (q (q (w 0x846363879109ae 0x7ea1dcc0ab1571 0x6e430a479f8336 0xf7c2cd85bd1402) (w 0x4d4550873d07de 0x1ce445483af0856 0x2ac425c8429084e 0x1cec10887f51066)) (q (w 0x135c1da815d02ce 0x1aac36386fb0e82 0x84637088850e86 0xed60d181351041) (w 0x594099812d11d9 0x123c108482182be 0x1ec4431873a8423 0x152426182f706fe))) (q (q (w 0x14fc2e585e508ce 0x135c0e382130a86 0x28cc46287f51066 0x1cfc0e3874309ae) (w 0x15143f983b490c7 0x2ab410c87910d8e 0x15021dac6c7038e 0xed430a805d0372)) (q (w 0x1cfc0e388630e82 0x265439f43b58d8e 0x1506519874309ae 0x10a421583af1419) (w 0x28cc2a08ab1084e 0x1cfc0e3874309ae 0x218e55689368a83 0x71c556854f0209)))) (q (q (q (w 0x1aac36387910e7e 0x2ac42dd84289127 0x1cec2a087411126 0x8441da815d02ce) (w 0x221435586c70dc2 0xed60b388c48423 0x23b42758a2107e9 0x1f7c39e4541838a)) (q (w 0x22de55682169127 0x224e1f683ef1125 0xf7a462c01f07c2 0x2a8c2cc83b71126) (w 0x57c2a088c503f2 0x1be439d88b702ca 0x150609a86810e6a 0x21c24cac167116d))) (q (q (w 0x5940af8201118a 0x84c2cb81f503f6 0x4d434087350df2 0x165c0e385408b2f) (w 0x14ec2cf89950e76 0x13542fb8a9b0fd2 0x2b322cbc135124e 0x18c27448c5845a)) (q (w 0x1a0437c899580ce 0x148c3f488b6941b 0x85c07b81f8916f 0x249c26a87e90a76) (w 0x6dc506811a9443 0x6744e6873d0366 0x1a0439a88b70346 0x219a0d9c1c5037e)))))) (q (q (q (q (q (w 0x22822cbc6c70b2e 0x1502450c5bd0baa 0x71c298853f0b36 0x14c456288a08a63) (w 0x14fe39d89cd0e7a 0x1cfc39c8ab10971 0x13b418f84828973 0x17540db88d1095a)) (q (w 0x12e444985310a7e 0x57c2cb89cd0e7a 0x1cec56981b302ba 0x6fc25e86810e6a) (w 0x7e20d9c6c7038e 0x3ec07e82170a66 0x59c45b81a31442 0x4d40e3886881f7))) (q (q (w 0x3ee36381b301f6 0x59c45b87910345 0x3f409a8abe81fb 0x136c39e89cd0e76) (w 0x1b1c0e3873f01f6 0x3f602e80fe81f7 0x1b8455a80fb0e81 0x84444286ab0d8e)) (q (w 0x2b4c45940fb8e82 0x228a0d9c45d0d8e 0x218c55684b9026a 0x273439e84db08ba) (w 0x6cc0ae81670e76 0x1b843638ab50d8e 0x1d0410888850d56 0x13bc55d41b381f6)))) (q (q (q (w 0x1cfc55688b90a86 0x2ad43a041b78d8e 0x3ec0d981b70423 0x3ee24786c70dc2) (w 0x204c54580fd0c29 0x2ab436388b90a8e 0x1aac37080fb0e7e 0x6140d440fb910a)) (q (w 0x6ce09e80fd941e 0xb720dbc49501f5 0x16c420c42dd851e 0xff2241c3b1124e) (w 0x102412a44b98b5a 0x14ce14c88ba8a63 0x1f3a29fc909082d 0x19aa2a0c167121e))) (q (q (w 0x22222cbc66708f2 0x1c140e747cf85f6 0x41c3e481a28e0b 0x218e03781ac8f93) (w 0x21a62f484070da5 0x221611982370679 0x1c1608780850e09 0x222605988070bb5)) (q (w 0x212a449c06d0355 0x17430148a180ba 0x22ce11181289147 0x168245bc2fb12f5) (w 0x5d421e48bb80ce 0x10f6035810682eb 0x2426094800d14e1 0x243e008800d01d1))))) (q (q (q (q (w 0x21024f1c76113c5 0x1d2a027c04f083e 0x882420c66501a2 0x2022487c909121e) (w 0x33c48c4a0d8f7a 0x27644ee89189443 0xf241e284aa94e3 0x1ccc05986c89537)) (q (w 0x2ae606d886e9543 0x3a255fc8131011 0x243a074c003000a 0x44547490f8cf6) (w 0x38435f4a8f800e 0x223e4478778959b 0x1caa05ac5010169 0x15c2280c729085a))) (q (q (w 0x15c600680070022 0x3400380110ac1 0x11a442b821895a3 0x37c14e836c8433) (w 0x2b4e09a897290af 0x1de2506ca0d0b19 0x295e3b5877514ae 0x19a456ac0cf10a5)) (q (w 0x59c3ba4ad78de2 0x24d43764ad98dda 0x25160678944926b 0x5fa565cacb0a11) (w 0x33c3014adb879e 0x2ab43704add8c1a 0x8661d88218955b 0x1a1a56fc2270dd9)))) (q (q (q (w 0x2b86008800d000e 0x2b42571c4391395 0x97c3b64ad18eba 0x1d3c07086f095cb) (w 0x2b863a28ae095cf 0x1832547c619151d 0x1743004ae980ba 0x1852575c10511fe)) (q (w 0x254c3354a9f953e 0x1cc2576c64b0e86 0x28cc26245018a02 0x2812577c7430e82) (w 0x2452502c1051202 0x10e40bf4af1855a 0x2bce24f822f112e 0x198256bcad70ef1))) (q (q (w 0x1dea57ac5970f32 0x1d0257bc6f302ce 0x2a7a57cc4a1092a 0x3443714afb955a) (w 0x51a57fc65515fb 0x292c4e9402d805a 0x27ba525c77d0eea 0x11e44d949ef885a)) (q (w 0x1db43b9876f0ed6 0x17143c9865c9603 0x2c1608a84289607 0x15c23eec7dd033d) (w 0x14cc32c45718cbe 0x1882299c65d0cc6 0x7ac50a406180c2 0x215e1d18856942b)))))))) (q (q (q (q (q (q (q (w 0x772123c2471151 0x136c50041dd804e 0x208608788209153 0x23b2490c3a71241) (w 0xea44ec48ed821e 0x20be1d8882e93b3 0x23c2287c3a90a1d 0x27b43cc48f1874e)) (q (w 0x1db24f6c72b0e4e 0x252a500c77f1496 0xadc1888325049e 0x252e454874a864b) (w 0x152a0c8c1911211 0xe344c44a4b8762 0x192a478c8f10aae 0x27c423c805d12f2))) (q (q (w 0x25e602e8978960f 0x1902584c6030c4e 0x191a585c61b12f2 0x1d02586c62112f2) (w 0x25e6311864912f2 0x44ca80b11095 0x7840e6852d0a5e 0x17d42328237021e)) (q (w 0x5c2297c5f70b96 0x68c0d0851f0362 0x29c07b84e90c02 0xf541eb833b0162) (w 0x14bc08882390762 0x334067849f1616 0x12ac5848aeb0196 0x1fcc3de857d1206)))) (q (q (q (w 0x13542fb8b070baa 0x2c60f5879d0bf2 0x1dcc330839f0c81 0x2c321cfc8490e8e) (w 0x204c47840b18162 0x18cc1a7834b0f8a 0x180402e86290c7a 0x189c323864b06a6)) (q (w 0x21c2058c0b106a6 0x1e454f81b1019a 0x2fc27e881300a6 0x82410580a30142) (w 0x1a043d6884b0f8a 0x185402e86f90e6a 0x155c1c68aee80f3 0xd541ab8a9f14b2))) (q (q (w 0x1e405188130bca 0x17442587c50f3a 0x1be432d873f0c2a 0x18e43a186810e6a) (w 0x1e624d89790162 0x28e31183530c01 0x1e2058c3530c95 0x22843064079844e)) (q (w 0x2bac58480cf1512 0x1e43e2881315f6 0x29c2e24079892a 0x2b640dc861c817f) (w 0x1744370434b82ce 0xe364ae874a869f 0xf563d587ad1455 0x199a1ebcaed0ea1))))) (q (q (q (q (w 0x13f6323873f12a6 0x19ac297c05d1011 0x199a438c6250ea2 0x2286310874d0a5e) (w 0x23c611282231461 0x2576112822313c5 0x25e63e2881314ed 0x1be23fbc7f7118d)) (q (w 0xd4c3214885910a 0x17043cc4a9f8e76 0xddc0fe45c19152 0x1e62575c21b06ef) (w 0x11e4216898f931e 0x1ad435e86b30f46 0x1ace35c86b70d76 0x234a080c0d10201))) (q (q (w 0x1df43bb842d11d6 0x15c57546b58f0a 0x1acc09e88470352 0x1e40f5849f0462) (w 0x205a359c11f0242 0x8c40f786bb827a 0x1acc08f812100f2 0x10b423c85c08d67)) (q (w 0x600089ce8b83 0xf563d583d5145d 0x1af639c83530c81 0xf5c23c84fd0e99) (w 0x1ba41a985c087af 0x1b8437986ef0dda 0x23fa27ec6eb0c62 0x28cc32585c1819e)))) (q (q (q (w 0x1e8e454857b085a 0x15ec3d189ef0ef5 0x1e8e57a8b011152 0x22a421680b10e85) (w 0x2c63d18a9f0d7a 0x1cf432289df11fd 0x17542f288130162 0x13f43ce87c50b7a)) (q (w 0x19a40538a208163 0x97c4d286de89fb 0x200c49f833b0dc6 0xd4c23c87990baa) (w 0x1bbc37686e91512 0x1bc431886e10de6 0x26944f646bd912e 0x175440982ef07ae))) (q (q (w 0x15ec3ce87c513e2 0x26941cf47a3912e 0x186c28787270e72 0x225c3d1876f1092) (w 0x20444d2838c873f 0x142439587e91036 0x199405388ff102a 0x1cf430f864513be)) (q (w 0xe7c3b6877d0f02 0x1524325438d912e 0xd4c577439f8c8e 0x17941d6837f073e) (w 0x1af41c683490f3a 0x1d0427e8648871b 0x28b21c6c6bd071a 0x2a421cfc22502f2)))))) (q (q (q (q (q (w 0x130c2f587970f32 0x2b44315842d06a6 0x29bc28b85750d3e 0x263a27ec223044a) (w 0x1ba421685d108f2 0x1b8437986ef0dda 0x2fc10645d18dd6 0x7940dd84f90a7a)) (q (w 0x2bd40a88a3313e2 0x17541ea857b1536 0x1e2c3e288130f3a 0x8362fb859f07de) (w 0x17141d883330b01 0xf561a986270c8e 0xf5451989b30e85 0x1e742f2820d153e))) (q (q (w 0x1f1440985f70b3e 0x191405f8664841b 0x204c580820d0e7a 0x17443ce87c50bca) (w 0x1bc2058c4fd0162 0x192405388f11442 0x2c605887410cd2 0x88c112839f1299)) (q (w 0x127c44b80b1071a 0x2c603c81eb0d66 0xa2403985fd05b5 0x102410d81fd0056) (w 0x211c22c81a9141e 0x28f424f86bb027a 0x26bc22c402b9446 0x77403982db041b)))) (q (q (q (w 0x6a40d68a0f083e 0x23d44268a06871b 0xf5622c8595081a 0x179440983d70985) (w 0x165a1ebc79d0f8a 0x27cc26384c30712 0x1aa42aa44fd8986 0x131c261837f08f2)) (q (w 0x17c356453d9252 0x18943258731144a 0x242c37845558e86 0x16563a086690c92) (w 0x15521ebc53d07ad 0x14f63a1864b06a6 0x5ec20f859507ae 0x10ac03c81ef02ba))) (q (q (w 0x6ac44d807287af 0xe340a183d507ae 0x225c22b81931436 0x7bc015849f111a) (w 0x7ba058c0790162 0x126c058407980f2 0x190405f86608163 0x286a1c6c7390dd2)) (q (w 0x3f21eac88d1412 0x844a140fd82b2 0x6e430d402187be 0xfbc54843d78eda) (w 0x107e5688575095a 0x155623f838b0981 0xbce08d82f105e5 0x1dda2cac0cf0429))))) (q (q (q (q (w 0x165e33386ef15aa 0x1b8c32a852f0c19 0x2c625080b08a5f 0x1e22e8c94b0e9d) (w 0x89c05840798942 0x1af61cc83ac8d67 0x18aa3c5c15d0425 0x23142b8868f017e)) (q (w 0x156c13340bf845a 0x4060808a5c8ab7 0xdda3ccca891095 0x5743cc8213037a) (w 0x4f442381a900ae 0x135440984f5017e 0x1e4359822f0f8a 0x28b203cc4a10162))) (q (q (w 0xae417140b1822a 0x1b7c4928720817f 0x5ee0bd82b28573 0x1cb2159c06d09c1) (w 0x95c3e9437784be 0x43c08884688d67 0xcec1bb876e8f33 0x22ac12a4377927e)) (q (w 0x200e4ed87d28f47 0x230240ac7f91609 0xe9c39d48c5851e 0x24a615288de91d7) (w 0x250e1d183a90e41 0x23ac02e81b90a81 0x150632d80cf0e7a 0x252e1d386e10c2a)))) (q (q (q (w 0x20943708aad1179 0x19bc14784570856 0xe9c37086150a82 0x2bc43fa882511d6) (w 0x15062e987f50006 0x15040a1c14310c5 0x253611385418fea 0x2244c385510399)) (q (w 0x274c4b781e10632 0x17342f684ad08c6 0x28cc216882d0bba 0xec41f7894d01da) (w 0xe9c44187390e7a 0x20fc1b281eb09a6 0x23ac2a0820f092a 0x736412849f0936))) (q (q (w 0x10241118225000d 0x734113860708b2 0x91c2a084951056 0x203a0e6c7f5093e) (w 0x87c11484890496 0x20ac56284d112fa 0x1fd40a181cc8913 0x1c920a1c7f5146e)) (q (w 0xea439341cd8752 0x15461d4872a8a83 0x50e41984a10285 0x1d422e6c3a30e8d) (w 0xe8c3a245dd8746 0xf2c0928ada8bdb 0x50e2508142901f 0x1cc233fc3a90cfd))))))) (q (q (q (q (q (q (w 0xe8c343482d8752 0x25361d1874a9107 0x1f8a4c3c5c30e7d 0xe9c39c498f874e) (w 0x273e1d3873c9367 0x252e41282271295 0x3b41d3882f0e7d 0x23ac24d88251296)) (q (w 0x26cc4e78495107e 0x252e1178444905f 0x121c11781b30021 0x12544a584d112fa) (w 0x8842b28488890f 0x26ac41b80e303a6 0x121c24a88330fea 0x1fd44d5882b158a))) (q (q (w 0x50c4c788330936 0x17944fe4487905e 0xec421689110b5e 0x95c2cd85808913) (w 0xdfc4b782db0bca 0x12222b2c3b10d52 0x1cfc5198565051e 0x20fc24380ed074e)) (q (w 0x126c3fa88eb092a 0x263c4e789b31066 0x2b1435444878286 0x263c24382ad134a) (w 0x20cc24d88970286 0x3944c244878fea 0x25dc1be45658016 0x2c157804d105f)))) (q (q (q (w 0x1fd4243849b1066 0x252e1d1874c890f 0x25de4a685cd0b86 0x121a4c2c3a30e91) (w 0xe8c30b44878942 0x102c01b828c93b7 0x102e1d4872c806f 0x24b24f6c3a90e51)) (q (w 0x13de26984c109ee 0x170c3d0c7b50f41 0x1d843ac8a410762 0x3c00988828f6b) (w 0x25340dc89da9107 0xe4c0c9897e93b7 0x27bc353844493df 0x1a9e4d5839312fe))) (q (q (w 0x93e12782cb1265 0xabc026849b105d 0x20be4198143131e 0x8b44f9c1b313cd) (w 0x27bc4db8827044e 0xeb446f88ef0936 0x20ac41b81430726 0x23be4198487048e)) (q (w 0x237c4d48ab11045 0x20cc123882b106e 0x954038899c93fb 0x20dc4fe83ad071e) (w 0x50c4158833048e 0x121c477882f0016 0x23bc01583d4905f 0xae4178487092a))))) (q (q (q (q (w 0x50c015820d11e9 0xdd2015c833090e 0x181a0a1c2db067e 0x200c1348457059a) (w 0xae250802a841b 0x121e4d482ad1045 0xdea015c02b0fe9 0xaa072c2ab01ca)) (q (w 0x24a2015c49f0942 0xc2c45842ab847a 0x3c009867e9047 0x20be1d486de8cff) (w 0x273c0dc83a70c29 0x24a61d386e091df 0xea601583a90d89 0xdd233fc0090cfd))) (q (q (w 0x216449682f70bfa 0x20b423c84af0baa 0xd6c1a484d31332 0x81c0e6867f11ba) (w 0x161c41e83ad14da 0x102c4f683a90fea 0x81c536492d8a82 0x258c2e149a98752)) (q (w 0x24b41a483410aa2 0x124c41e840b075a 0x27b43fa849d0a82 0x25fc1a089a08b87) (w 0x20b41d6849311ba 0x1fd433f81cd0b86 0x23741a082a88b87 0x170c1a0c3ad0553)))) (q (q (q (w 0x7363fa81cd0cfe 0x170e11e82a511b9 0x1d9233fc1431446 0x1d543ae87690f6a) (w 0x50c24e83490b86 0x19fe0e6867f0b0e 0x19fc3fe85c30285 0xcfc3d84143839a)) (q (w 0xeb40e6814311ea 0xac1d386c68287 0x11e426984c2867f 0x1d5621584568cff) (w 0x12ac2eb88110cfe 0x219a3dac4d308f2 0xf4c1f687b5074e 0x3b41a489fd08b2))) (q (q (w 0x204433f86468f6b 0x11443eb85bf040e 0x20941f588ef07da 0x213c139806f004e) (w 0x10b41df833f09a6 0x261a2dfc8eb139e 0x16fc4d9867f874e 0xd244c787b5139e)) (q (w 0x26ac3fc88df107e 0x50c47580ed1056 0xdd414781cd106a 0x1ed61d380fa8b7f) (w 0x22c42df47d78056 0x1a5a2dfc1430fae 0x24c1f582e31426 0x246142828b0122)))))) (q (q (q (q (q (w 0x26cc243867f139d 0x24cc1b1828f0122 0x1f5c2df83230622 0x1fe446f883f0692) (w 0x3b441581cd1356 0x2460a188eb077e 0x16fe0e68ab1134d 0x100c003822901cd)) (q (w 0x213c139802707d6 0x27bc1df802b0946 0x237c2df80910d4e 0x50c41589ab0ff2) (w 0x1ed2114c379039a 0xac114898f1162 0x8a60e681430f76 0x8a4191884d06c5))) (q (q (w 0x237c2df80910d4e 0x50c4d5882b0ff2 0x1b3a048c3ad039a 0x1b6436a8a530912) (w 0x50e01586d30da2 0x15920e6c3a71465 0xe9c43f4229855e 0xac1d186c884e7)) (q (w 0x204444c8456874f 0x238410384af0bae 0xe9c26983ad0692 0x2444a5883908f2) (w 0x250c3d089768913 0x17341d8894d08f2 0x122424e89471296 0x2444c288391066)))) (q (q (q (w 0x8f415388dc8913 0x17b44198a39095f 0xe8c37145bf9286 0x12242df83ac8747) (w 0x2382244c0910bba 0x12222dfc3a7040e 0x122604888330b0e 0x19fe1ff823b1005)) (q (w 0xb6c1478a7d0831 0x4ac09a82570d1a 0x166c2d783df0b02 0x253446883ef0baa) (w 0x12742e683b10cfe 0x20cc1d683490b7e 0xe9c4a1894b0bda 0x24441c89850912))) (q (q (w 0x1a9e00488828cff 0x24441985870cfd 0xd641ad85fa8cff 0x1a9c33f8587075a) (w 0x24441985ed0912 0x29aa244c4990123 0x263a33fc33f040e 0x1fd43dd86a90cde)) (q (w 0x2a9c50a80fa8f43 0x1bc095898f03f2 0x105c0ae81ab0352 0x1754412853b0b5e) (w 0x1f6446888ef0bbe 0x19fc14789cf085a 0x1eec3d089b3090e 0x1fd4048802b092e))))) (q (q (q (q (w 0x3b441f88eb067e 0x1f661d683490912 0x1fe43fe884d0f45 0xeea3d1c7d9075a) (w 0xc1c2428329043a 0x23bc406421d892e 0x1ed2242c9cf067e 0x2094037898f154e)) (q (w 0x1fd4048802b090a 0xa14171867f00ae 0x91c10e82550f46 0xd2424b87bb1366) (w 0x1ff43fc802b075a 0x20fc3fa87d90122 0xaac3d0421d8912 0x161c41587f5075a))) (q (q (w 0x2ac43d0421d843a 0x20ca10ec21d0912 0x24610e80910932 0x26a410ec4931079) (w 0x20443aa84c08557 0x11641f684ad0bae 0x1216048837f09a6 0x21b44b74489905a)) (q (w 0x12742a084890aa2 0x20b41bf84d308f2 0x87404889ed0726 0x1212244c2ab0816) (w 0x2144256448588f2 0x1e8626085eb0f2e 0x2441c984851059 0x4d44eb81a2890b)))) (q (q (q (w 0x3e444847a38752 0x20c40bc882f14d2 0x10ac212815d0f46 0x14ec27a88110982) (w 0x12b42ef85d70a56 0x1504242855107de 0x134c23c83bd093a 0x20b41d4840b06fe)) (q (w 0x24415584890726 0x28f41ea40f9843a 0x1024012821d80e2 0xdbc1578459068e) (w 0x9a445788f505c6 0x288c25280910726 0x95411d88f48557 0xe4c51182ab0c0e))) (q (q (w 0x1294048838f0722 0x50e25281428557 0xa3c0a1820710b9 0xe3c12a826905b6) (w 0xe441c98969093a 0x81c31f43a9877a 0x216c1d486cd07ab 0xac24e83ab0556)) (q (w 0x952155c0f90122 0xd741ad87650e32 0x1164204821c8753 0x10b442f421d8726) (w 0x9410e877f0817 0xdbc15788c3068e 0xb6c1718779051e 0x1e1c12a826911ea)))))))))) (q (q (q (w 0x124c24e885b0eca 0xe4c1bf82ab0752 0xcbc048838f0722 0xeac04842ab81f2) (w 0x288c10e80908753 0xe3c1c88a2304aa 0x1274249885b0122 0xd1c171802511ea)) (q (w 0xabc1d4826906de 0xe445118255115e 0x3e442d8091071e 0x107c435896e843b) (w 0x1da43b087650eb2 0x49c09181250eba 0xec4216876c883f 0x1e5c52b8419082e))) (w 0x11e42f285eb0b5e 0x6a40ae86b50a92 0x242c4d302ae 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(16,487301631484064890391735115939970007236679),(17,127242025229758921382625287),(21,1499231),(22,1035937327380496551),(25,16617053857904990317674203731435069449),(26,38689869460746878073749542),(27,614090803521200656040561279110),(33,126033247002113479417102347),(35,13892935819),(37,129207784136843),(38,13892804747),(39,130305953980587),(41,16616688715103144019930474951534026758),(48,1089984367172116495),(60,136351723815006),(69,127242468005662085500534803),(70,873796744135131270),(72,1802335),(81,136345415245840),(88,5111761502371808633840335143911558),(90,118477903405421912725274630),(92,14362787991),(93,8707921672962785788108),(95,579425459663930110096941596806),(110,14351864159359312551942),(114,990912328303599755),(115,12483518599),(116,14631002247),(117,14631256219),(118,138552827412575),(124,1089991520776994911),(125,117660227911766),(126,8634125667475574325417),(128,2454456316664002218955157125906446),(137,873790146729820294),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,14905419600110310195234),(142,873793445264703622),(148,107214464712872),(151,2089335797133173826439968242941962),(157,10847144907794660253702),(159,96218609991815),(161,5111766455643418359886446177370166),(162,819750800968704134),(163,1035923583082487942),(164,1035927981128999046),(167,7302553858654636807934968194465862),(182,163425616307353245215308726278),(183,10994736874783114616842),(184,10994736881380184383498),(186,1085496717980688557),(189,1058470171944280203),(191,8707921672960638042284),(192,1053944579064430763),(193,1053937981860438154),(194,1053944578930204810),(200,1067478468093370536),(211,96218677100583),(217,8633913996643820470441),(219,136903560478806),(230,9298249001915302977631),(231,11289920815357093109778),(234,1094477525197996179),(235,102266796662930),(236,1089973376620331187),(237,1089971177462849682),(238,102266863476871),(244,136905439903965),(247,11677712430),(262,5111781311226121239408386097471695),(264,1117010361103884343),(268,284758551601710761349782781978),(270,1090003615673409631),(276,8929210537655454359691),(289,14499591248083033849922),(290,76473487400253688167121097),(291,1035948325181448397),(295,8929291605748087439565),(307,12027664488512367419398),(312,118211392684167),(313,16711041119),(314,963883583378350214),(315,8486466158039662133442),(324,8486466153639400751238),(328,104575551798932480008347677),(333,157783878352922),(335,12175256455500821782538),(336,12175328513094859710474),(337,12175328519691929477130),(340,8670996655769617359042),(341,1089991520776085561),(344,129207784562827),(345,120410416210059),(346,981897982156300426),(347,8634062630277010899082),(348,65894058065295564100714518),(352,269902967976462551764787347462),(361,113261912399926),(366,113812742193227),(367,113813011087375),(377,2292159898610373250297334113517585),(380,927841586380193809),(384,12470404365078758055954),(385,12470512453668838203410),(391,1089990970954121427),(392,1089988771796639890),(393,1089990970819895442),(402,599233709255209296722970951818),(404,120411087610010),(405,1117027412326662344),(406,1135037413930541228),(408,75264561522083467676434626),(415,14362075190),(416,8670996656319507390658),(418,1058466323385409690),(421,72544183090806216125177899),(423,1117010367815032890),(441,1058448728716075162),(443,6937183316948720518830955654995990),(454,10552573555736385994846),(458,576512433309696026),(462,138553297944777),(463,9298240006267967332527),(464,4722848418613416312911),(465,119859250454586),(466,40213893525859272070707472436092682254),(467,14630510646),(468,1777759),(473,222108463186019),(474,4722848419710780194863),(475,194621209395299),(476,14351864157160289263626),(477,5030641767175432444328564204421298),(478,1859799),(479,16242262243),(483,2535581007851665260734022372622370),(490,125902202019895),(491,1080990361251618863),(499,128106460790951),(506,13208413748962376736809),(508,2535600816102142132265419658395682),(509,13282160193960348811304),(510,891425031574052344718489354278),(511,9335137994166119358658),(512,4243161012903637884942),(517,37783101309056862642733130),(518,1117020816129196200),(527,41875712504042078808148172431845720120),(528,8670992143371883397274),(542,1288081175776452630),(545,16980517037),(546,1080994218401956012),(547,1558357077675171899),(548,1135039063399170220),(560,9298240006267967611082),(565,1103515515208163498),(577,38689869460746878073782314),(578,1544941102932606370550400239777911936573843882595840507960),(579,623996742093014357411377103055),(581,1135041812513849524),(582,16645005533),(599,8670996654669971448011),(604,1010267275345448851108805279782),(614,1135039063265132714),(618,28992077918),(622,1819525176280154224),(623,14351864145614343323654),(624,120410415939723),(625,14499438098204019736582),(626,14315123789751604543522),(627,2312442300355490579888528234397714),(628,14942159955973048975366),(629,15089733908562725388294),(630,15089887040847405711394),(631,3449143),(632,3481969),(633,1292559484488826894),(634,3547451),(635,2535588437306175303799484397092946),(636,14499591230488700059682),(637,3416349),(638,940910601112730717332664426604),(639,3449113),(640,9298240005716868702286),(641,3187043),(643,14647165200672710262850),(647,70374045990929),(648,2028466291749516060052333485178886),(649,3285347),(650,3318091),(651,963869287847886934),(652,3318097),(653,990912328437547147),(656,2711851),(659,4722789847075960176654),(661,3547439),(663,1288149352678113327),(664,72846377841457033391915177),(665,896339318646770991871876784156),(666,31131869222130632009891854),(669,3547447),(670,9298194958725478842489),(671,13356375013869389955087),(676,1711436585998639196),(677,1035908187906162790),(678,4722789852024635015190),(679,157783878418458),(681,14942313105852063088706),(682,114852675792889122365546525),(683,15052993570294320398402),(685,1744480366323456663760408087183366),(686,3187019),(688,1080944184179867760),(689,927841582420713487),(690,8929210537655118815371),(691,3481935),(692,3514703),(696,98967590600732),(697,3187027),(698,76171477310752275358351477),(699,12507189738243388162054),(700,581901340111435754874072531138),(701,4464634545523806421080),(702,3449175),(704,13208413754460270772294),(706,3468240117676453863438),(707,16711909591),(709,3514715),(711,1053922586415644778),(712,1058466323049701515),(713,15705358563),(714,172627285393437),(715,11585645278054765707311),(717,3383655),(719,3449191),(720,14942272563556993163270),(721,102816485294234),(727,3383659),(728,3416427),(730,32342381650910976496230442),(733,2040035),(735,119854888378425),(736,1288077326143430681),(737,8412701705241391390923),(738,1288081174434127894),(739,309520072913306434920503533623),(740,3416435),(741,3449203),(742,126458467762271),(743,287236849347507371761057022026),(744,911198831170274988814479605808),(745,1859767),(748,8634116677871190270156),(749,157236001693722),(750,138553095848031),(752,414381198463688726),(753,576509136654090295),(755,4722929494952654913628),(756,819754099772031030),(758,15369715807),(760,1117025214175707304),(761,6715006688437075263513),(762,4722888963654916227154),(763,28186771550),(764,28455207006),(765,626472622208501129054197973186),(766,76171477306278366437531848),(767,38688983926947801589170246),(771,76171477306278366437540040),(789,98967590600728),(807,1414180314733232157),(808,262466865186225991416331493382),(822,132506923630797),(823,13893189767),(825,819735405792378934),(827,837749804301860922),(829,1026919683100868776),(831,117655865122873),(833,14315123807345938333762),(835,981864992377716826),(838,119858445148206),(839,837768498281513018),(841,8633918497494601515146),(843,1053958323832209555),(845,71032730812578761746538634),(847,1135006073687965820),(849,1288079527045947421),(851,14631329887),(852,120960977551507),(854,396364600662237198),(855,1085496717980852429),(856,1049465169229701254),(857,1053962173465329735),(858,623994928667409403985955209258),(861,1058448729051619497),(862,16980312277),(898,282270278373146871828672757766),(938,1974381),(964,196819561537603),(965,172634801659954),(966,1360113478899417105),(967,138554572283928),(968,117653515919375),(969,157236270161942),(970,95668988403846),(971,3449209),(972,203417369329699),(973,1035947773545725979),(974,27717009502),(975,93693780387187691868045327),(976,596725789174011978396191129656),(978,3481959),(979,5771804696),(980,126450682683407),(981,4722911475605470642232),(982,4612231017210527285304),(983,15200693644017212915768),(984,1058466873409683663),(985,15839617219),(987,127008023109834),(988,127005338452137),(990,3547423),(991,1058448728514674830),(992,11142297321521979711530),(993,113812742398087),(994,28723642462),(995,102816552386614),(996,3468199578132176617486),(997,13892698183),(998,157236270161934),(999,111830250545370408986271794),(1000,8965991420966902775942),(1001,1053962173465329862),(1002,14020102025499160444981),(1003,14362820703),(1005,129758144094347),(1006,3468204084480851525646),(1007,139104396075240),(1008,914289004512919580),(1009,963850593868234838),(1010,15532703475857474396182),(1011,28413151371721600143802394),(1012,3416379),(1013,2580767),(1014,1134987379708313724),(1015,1139536064882999490),(1016,113812943519879),(1017,3481903),(1018,14362984543),(1019,14698438842),(1020,14765744323),(1021,1292563883072208918),(1022,16980418780),(1023,2810143),(1024,3468384250458057949206),(1025,1085496167688167622),(1026,316949224343168704206558650393),(1027,1292563883072307222),(1028,157236269916174),(1029,38689426680315922522431502),(1031,129207985717422),(1032,3416445),(1033,3514655),(1034,581900130890490747562029564038),(1035,129205167055014),(1036,2176963526167573512214),(1037,3416411),(1038,127008023109774),(1039,118211393167502),(1040,247607957310063223079140941863),(1041,990912328974688403),(1042,117659421892654),(1043,113812742455430),(1044,1035945575462789254),(1045,15369683039),(1049,14631485535),(1051,14362894431),(1052,136354072559711),(1053,13208413754460270542886),(1055,136353804124255),(1056,131956025983003),(1057,3468204084480583057422),(1058,8892398125295034818729),(1059,100617059377294),(1060,126456320278555),(1061,70375052591118),(1062,16175014089),(1064,1974377),(1065,1414189110826229786),(1066,972895730300797011),(1067,1558304301049856011),(1068,3383667),(1069,1695939),(1070,14831837208),(1071,37782916841616125547216970),(1072,38690090848697360352739384),(1073,113811198886023),(1074,1135037413930401964),(1075,7651246166),(1076,75264229273503114548084790),(1079,2028448957264014187361744988487686),(1080,1288168046523809839),(1081,2170465435547780508135207559380998),(1082,8929066404873044705419),(1083,896376796195283413657660768326),(1084,8053899350),(1085,16712081577),(1086,1630414672786972770),(1087,16711041110),(1088,8053997654),(1090,1540348726613663766),(1091,113810661818503),(1092,391843957598208026),(1093,4243016879570600378390),(1094,16912957609),(1095,9150639005139001606187),(1097,113811198918795),(1098,13208332681418425950255),(1099,16242229475),(1100,1711498159119638644),(1101,129207784038539),(1102,113643749955255696299327544),(1103,16980582641),(1104,1288162548965589039),(1105,3154345999),(1106,16710811702),(1107,13651108582383788974135),(1108,13577348635934797389872),(1109,16980517069),(1110,986406529451647123),(1111,118211393175753),(1112,990912328639144083),(1113,107214934474920),(1114,3481963),(1115,12765709912188457246749),(1116,1414193508872806426),(1117,122407096840666035289022479),(1118,3984978645767281827866),(1119,127007486189710),(1120,13355960682153647882282),(1121,65977879126102),(1122,13356357003319171670058),(1123,14698438810),(1124,9298086821201158496334),(1125,16980336856),(1126,1058466323049865370),(1127,113643491624267574021652505),(1129,1711436585461702748),(1130,14765695187),(1131,9335151511563212128460),(1132,1026942225773822146),(1133,1540279456911474743),(1134,1026940026482163906),(1135,1121521666105114818),(1137,8117553783566343815315),(1138,1026941675749605570),(1139,93698650796001910482845718),(1140,1914089222441615402),(1141,128657222615135),(1142,2028404386284037923462673126735878),(1143,1080981564688834607),(1144,136351992578168),(1145,579425459663930110101102878920),(1146,129207314800838),(1147,4624869764775942602002249773301894),(1148,100059182391311),(1149,100067235512335),(1150,120410617782426),(1151,157236001456153),(1152,2842911),(1153,4722911482202540408888),(1154,544983389170769934),(1155,4722789871818260496410),(1156,1026919682631098536),(1157,391845605993062425),(1158,70730278001252019864174786),(1159,8412697185146740506792),(1160,13356005721448725102666),(1161,16617114724944771795730637837180223498),(1162,8670987639222433071242),(1163,12765628834750780792861),(1164,70375052623894),(1165,1612398074918617126),(1166,1058470171944542378),(1167,599233709292125307270466224332),(1168,396364600662482970),(1169,12765709907790410670109),(1170,576512435457318934),(1171,27918336094),(1172,117660227199034),(1173,4722929496601989464156),(1175,3514711),(1176,15906570445),(1178,1080966169043017775),(1179,576512433309761562),(1180,4722789853673566847002),(1181,1053937981860438159),(1182,38690090763120168722120729),(1183,12618090910408166268950),(1184,1396163716999209010),(1185,14631419999),(1186,1288072928096919569),(1187,1802329),(1188,1612416766616059942),(1189,133055537627231),(1190,131956025983071),(1191,1878064824006098994),(1192,4722789847626051567654),(1193,1288079527045734425),(1194,11437499272096421175334),(1195,129757943210096),(1196,120960976576539),(1197,16174883015),(1198,133053457694834),(1199,16175161517),(1200,114852675792885822756905011),(1202,14056995511447220715576),(1203,1085496717511090377),(1204,76171182131347190535807180),(1205,8080547705428576125083),(1206,111834825837855774541103186),(1207,114852565094406983399596124),(1208,316950433453554854159270510648),(1209,13208386729564038815782),(1210,38690238458685344789004344),(1212,981855093819662350),(1213,1558314196654506013),(1214,9335169527061367455956),(1215,9335169527061367455961),(1216,129207314800782),(1217,132506990485703),(1218,128657491050591),(1220,563016481593081948),(1221,133053122240658),(1222,8929066404872709161106),(1223,963850593868234847),(1224,1769565),(1225,16175128777),(1226,14942159963120948363279),(1227,120960977158219),(1228,9335169527061703000269),(1229,1139536061795762344),(1230,132505044328590),(1231,1288081174165667865),(1233,129206509478086),(1234,623994928667413969166757707983),(1238,33853612676369613555564610),(1239,1049465171377447046),(1240,8929215044004330725581),(1241,126458199326815),(1242,127007486197961),(1243,1035947225669755014),(1244,157236001693710),(1245,1612398074985767010),(1246,13893156879),(1247,1094495119531794579),(1248,132506722083019),(1249,16712081609),(1250,9187564041576107311298),(1251,1288079527045980215),(1252,8634058129426230116553),(1253,132506990731433),(1254,16980517099),(1255,131955757547615),(1256,8634067138824709456076),(1257,13651113095330943262770),(1258,129207784546474),(1259,13824811023),(1260,70374046162966),(1261,1080983763712090159),(1262,113262180548635),(1263,131953878499355),(1264,6774919088359350094984720541106190),(1265,1089970077414260850),(1266,1067481767030939814),(1267,1026919682832433320),(1268,16174653611),(1269,139104597278893),(1271,9335169527060226580653),(1272,1135040155125456912),(1273,70730573000523566361731244),(1274,7600878270131204579382),(1275,8486321992267675230262),(1276,1058470170803527855),(1277,5030641769895663112414069523923122),(1279,8634116660276319584425),(1280,7505115550093248009750285254524978),(1281,140212952286151590811827214222322659819554),(1282,32342234076958386618056718),(1283,138553096601801),(1284,1974445),(1285,9298212923638247186507),(1286,190771374563342),(1287,11745411211),(1288,128104850071694),(1291,130305752514731),(1292,9298217477823195062470),(1293,76171477306278366437277864),(1294,11745214503),(1295,11744370703),(1297,1974501),(1298,9298194954321929101383),(1299,113810930253963),(1300,136347495833679),(1301,9298276032309361516649),(1302,9298240006267967209642),(1304,1116991675178483832),(1305,9298249001915302977622),(1306,13355924648408021327914),(1307,129207314800775),(1309,1135039612953796780),(1310,125356876357800),(1311,8892357580804968693929),(1313,133054732320881),(1314,133057014775922),(1315,1062978719843836079),(1316,124806650757288),(1317,69518621698681124309262435),(1318,1121521666306441410),(1319,9187505490383374770379),(1320,9150404784419448447030),(1322,108203325485551235583762502),(1324,15089733908563463725062),(1325,10478165006266375741451),(1327,120410617364555),(1328,1711486614247546996),(1329,16175128745),(1330,8671005662968670707912),(1331,1058472918575866025),(1332,11437499272096421175318),(1335,1053941280395296874),(1336,7600896298274078973974),(1337,8486430115490425069607),(1338,14630215707),(1339,1288149346504105998),(1340,8486484121854260568154),(1341,1085466477988249768),(1343,3468253621326899757070),(1344,14361747479),(1345,8633913996085943459883),(1346,8633913992245572591751),(1347,102260688764955),(1348,117660226895895),(1349,14362787863),(1350,1035858154019414039),(1351,98967590600720),(1352,1035926881885814886),(1353,69520097240006852000219183),(1354,9150620988537844391975),(1355,1396163716999208998),(1356,10551960980966120595481),(1358,1292601818639646749),(1360,981902378725490711),(1361,123617129618052973334986786),(1362,1666447868389384290),(1364,1914089222441812010),(1365,1058466873409659027),(1367,1085493966248730794),(1369,11745443855),(1370,963836846482595895),(1371,9187577554575086420162),(1372,16617195854582279560451134473835200518),(1373,11437945196079495962674),(1374,16980517085),(1375,235851351302158),(1376,1049465169229701263),(1377,1396207697464320050),(1379,4722884448507799199770),(1380,13872496542763753201720),(1381,1292596318933803034),(1382,837769592356388891),(1383,8670987648569691291822),(1384,1080962878159519856),(1385,108203104088588605979025455),(1387,11585672299652529979439),(1388,8855491099955487432747),(1390,12482469904),(1391,139104327958586),(1392,981883686357368922),(1393,1139543212648358057),(1394,8855473044873370263623),(1395,1117012566838542363),(1396,102258474082319),(1400,71032730817082911062605962),(1401,76473487400253686019449006),(1403,9298212957725321977899),(1404,12281905238),(1406,981886977240703003),(1407,119859250151451),(1409,1288149346504106006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a40ae89750d69 0x121414683ed02b2 0x4e42ad448589a6 0x3fc0fc8581019a) (w 0x16cc3de853b0b3e 0x88411840ff8b72 0xec407f841902ba 0x1c6c3b987810cd6)) (q (w 0x12143c2877b0d3a 0x1c401b8121023e 0x9e4048839306fe 0xac05b807b00ae) (w 0xe4c20f8255059e 0xe3c1c884d306fe 0x27c0488371051e 0x216c1718025011a))) (q (q (w 0xcbc0a182db055e 0xb6c1b78347051e 0x107c1c7825504d2 0xe4c15583bd12d2) (w 0x216c10e84d306fe 0xea407c8493093a 0x102a01bc0910722 0x1dc43bf87790762)) (q (w 0xa3c01b87830f0e 0x107c12a826905b6 0x127442d821d12d2 0x3e415583bd0926) (w 0xe441c9837f09a6 0xde24c8091071e 0x6f4561408d8cfe 0x1f5c1f6822107d6)))) (q (q (q (w 0x105c0ae808d095a 0x17ac29d85af0f2e 0x10b426085ef0bca 0x264c1478371139e) (w 0x23d416d83bf11d6 0x20fc25181cd04d6 0xcfc1bf802b09a6 0x9543fa839301da)) (q (w 0x2441c783911056 0x271205bc037106e 0x2441c880b7071e 0x3e601b882b106e) (w 0xa3c0f6891b05b5 0x16bc42c891108ca 0x134c26085e50b36 0x217a07fc42d0762))) (q (q (w 0x263a0a1c2db051e 0xa3c337837d01c6 0xbdc11485af1222 0x130427b89290bca) (w 0xcfc1bf84d30b8e 0x12444d982730762 0x1fd44d288eb085a 0x3e44e780b70b76)) (q (w 0x2441c9803701da 0x95414384ba839b 0xe4441b88df071e 0x11dc01b882b0122) (w 0x2aea0e6c0b7039a 0x7340a1421d837a 0x269447583b1085a 0x12444d980f9139e))))) (q (q (q (q (w 0xdfc05b82730b76 0x2443fa839301da 0x23bc45440b7806e 0x4d441d859b0b7a) (w 0x9b44c782b3104a 0x9543fa833f04ae 0x2441c783911056 0xdc4e789b3106e)) (q (w 0xdfc26984c681f3 0xdc048839301da 0x11dc10e84748287 0x17ac29d8797095a) (w 0xcfc01584d30bde 0xdc41f808d016e 0x7343aa8142839b 0xa1c16d836f07da))) (q (q (w 0xe44415825508b2 0xdc3fa8837071e 0x2dc24b85930122 0x7360e688d28287) (w 0x164c1bf80f9061a 0x2dc24b89b307de 0x50c4e7842d107e 0xe4c01b80ed11d6)) (q (w 0xdbc0e640f98122 0x273c1f780f905b6 0xdfc47585930286 0x1fd4048839301da) (w 0x2dc24b89b3107e 0x259c12a40ed806e 0x244076838f0722 0xdc41587f5106e)))) (q (q (q (w 0x3ec467885c81f3 0x1342ea898f137e 0x11bc1ee837d0b36 0x273c4b483ef075e) (w 0x23d4337825701f2 0x125c4d980ed055a 0xe44015883f011a 0xdc3fa80910726)) (q (w 0xae05b848f016e 0x8343db82c90bb1 0xac4a188330122 0x200c13487ee806f) (w 0x17b44a18091006e 0xde01588330d4e 0x11e44b780ff12c9 0x250c048837f09a6))) (q (q (w 0x1361f7802b074e 0x17743f7839b1391 0x250c4198091009a 0xac4c286a70bda) (w 0x252c41c8037129a 0xac419849d0b9a 0x10ac23c87a0806f 0x134c3f784570bba)) (q (w 0x17b42df809106fe 0x242026c02b0d4e 0x2734046c02b073a 0x136015894b009a) (w 0x177423c85bf12e1 0x2441bf84d30fde 0x25341f786a70bda 0x89c1d140b78056)))))) (q (q (q (q (q (w 0xac1d3813512aa 0x27c42a40ed8a76 0x20cc0e38a6908ce 0x109207cc02b074e) (w 0x50e0bc80ff899e 0x3b434680f90746 0x177c2ea853b10b2 0xac4a584d3095a)) (q (w 0x68207cc09107de 0x73629b87f313b6 0x150c27780a514d1 0x217407f815d0426) (w 0xe9c0e3808d0122 0xdc02680b70b7e 0x173441c894b077a 0xe8c0158833093a))) (q (q (w 0x7340fa40ff8056 0x3b42d283df08be 0x3b601583a7026a 0x3fc07681430d19) (w 0x16fc02b808d01f2 0x2dc1ad826905c6 0xef44a589430122 0xdc026894d07de)) (q (w 0x20e4419849d0b9a 0xac41984990056 0xae01588330926 0x18da01bc2d30da5) (w 0x474058404d86a6 0x264019408d8232 0x6aa019c0c5018e 0xf3c211409182ee)))) (q (q (q (w 0x10e405d40998796 0x2de015879c8163 0x2ee26d84d70f01 0x3b626b84d90efd) (w 0x2494425805f0c2d 0x3e601582b90056 0x1f9a07fc05f0c49 0x179a08ec02b01ae)) (q (w 0x149a0a1c02b09b2 0x7e20e6c02b026a 0x1e1a106c2050262 0x1fec08140bb8176) (w 0x136c395421d8056 0x136c3ba42298e5e 0x136c3a5426b8ef2 0x136c3b642738e9e))) (q (q (w 0x136c51442ab8ee2 0xae622189e68567 0x2ea169ca0d12f5 0x3444cf40bb81da) (w 0xac32486690dae 0x195454e852e81db 0x196219fc6e30de6 0x1ac0e6436f92f6)) (q (w 0x186c09a860a86e3 0xe8e0158a04873b 0x1b4a1d3c1770229 0x1b4a1d4c76d026a) (w 0x17da1b8c76d06e2 0x1fec21e440b8056 0xac483441f8056 0x40e01581028887))))) (q (q (q (q (w 0xcda083c02b020d 0xac08243378056 0x4260158108820b 0xda21b5c02b06d5) (w 0xac1b343698056 0xcee015833a86cf 0xce219ec02b0679 0xac1b643398056)) (q (w 0xb5e01582d686db 0x210a233c02b1095 0xac3d644858056 0x130601585c48913) (w 0x24f2269c02b0a99 0xac48144f78056 0x135601584d48a4f 0x1f12297c02b124d))) (q (q (w 0xac2fc45378056 0x150e01585ce8a83 0x24e22a6c02b1009 0xac48c45518056) (w 0x7be01581ee8ab7 0xa422cdc02b13c1 0xac01a42918056 0x16be01585f4806b)) (q (w 0x267a2bdc02b0af5 0xac49545b38056 0x16fe0158a768b73 0x26222e2c02b1525) (w 0xac49b45c78056 0x173e0158a988b9b 0x29fa1dac02b0769 0xac24145d78056)))) (q (q (q (w 0x176601589508907 0xe522eec02b1015 0xac2c243958056 0x177e0158ac68b0b) (w 0x21822f3c02b0fb9 0xac3e445eb8056 0x17be01589788bdb 0xe322fac02b1605)) (q (w 0xac3d5438d8056 0x17e60158a708bef 0x1e2337c02b1109 0xac1bb40798056) (w 0x406015810086ef 0x249233fc02b1001 0xac21e468d8056 0x10f655f85368057))) (q (q (w 0x115c13b82cb11e5 0x1ad609a84848d4f 0x344351890106d5 0xdfc46c86670e9a) (w 0x1d5614787150ec2 0x1e7646f84b71381 0x9dc3ce87550759 0x220424886d51386)) (q (w 0x1d8425284950926 0x29c33f47558e2a 0x1e76248876e8cff 0x53c3ce47a184be) (w 0x12942258923076e 0x167c39687850ebe 0xdd44e188d88f47 0x16a428187a30e9a))))))) (q (q (q (q (q (q (w 0xbdc17482430d06 0x1e8416b833d051e 0x1c543b08351069a 0x188402f87130ebe) (w 0x191c05387550e5a 0x1ab2281c57d113e 0x206c2b385030f42 0x41c284850b0a1a)) (q (w 0x188402f8647014e 0x199c43f87550e5a 0x1d56497833a8a07 0x140a3d0c5c50d7d) (w 0x1ffc19e4503891e 0x1fdc0c988b28f47 0x7a446c840708ae 0x140c22e83ad1386))) (q (q (w 0x1fe412788de8f57 0x1eac25b83ab08a6 0x114e249850308ba 0x114a25bc0270291) (w 0x242c33044539446 0xda23d5c6410dd2 0x6aa3d6c5091036 0xdba3dac1a91582)) (q (w 0x1c7c398872105f6 0x193c3f5880886df 0x193e399865b0dc2 0xcfe37182fb067d) (w 0x1fa445c84950d91 0x197431d85c10a12 0x1706229850314ea 0x1b860818793150d)))) (q (q (q (w 0x289412f897b0cc1 0xdbe17d832f06de 0xb6c1bf828f06cd 0xd2412b836f075a) (w 0x206c2be893f067a 0x124437085090a16 0x140c229889f05f6 0x114c2e086e286df)) (q (w 0xdbc24a8a8a8b83 0x124c0db832f0b82 0x1a8c17d8a9c836f 0x288c43d890e86df) (w 0x114e0db84530446 0x67c2948813020d 0x6dc11284528b83 0x2b4426c869e88a7))) (q (q (w 0x9c24881488d47 0xb4a0a4c1ab0352 0x1d2c332873d05f6 0x17244b642d389b2) (w 0x10041d885090692 0x1dcc3bd82fb1012 0x1d44335864b0e86 0x5642488897145a)) (q (w 0x15c16981a90292 0x238c4c642d38356 0x5640f487f912d6 0x6a422982d30292) (w 0x1cf2169c225044e 0x1d2c33286d306de 0x78c501436f89b2 0xcf41c383210862))))) (q (q (q (q (w 0xda420a846308d2 0x16c42e4857d0762 0x142428587731036 0x3444a9814b0922) (w 0x1e043bd869f05f6 0x1d44335864b0e86 0x88c34e871b0ece 0x280a190ca8b06de)) (q (w 0x10bc21881e3063e 0x118c234833d0672 0x16c42e4857d082a 0x78e1d885090a16) (w 0x1cc40f48a4f05c1 0x1da402b805f1422 0xbdc52f8418863f 0x41c28481e30b62))) (q (q (w 0x1dcc0a583b1063e 0x1d0c3c0877b0d3e 0x1a7438d87670c4a 0x2a941be41e38922) (w 0x106420a828f097e 0xff218fc5b10b92 0x29640d685ad0256 0x41c47f805700b6)) (q (w 0xec418f85090b3a 0x187c39e876d0296 0x1c3c56887750c8a 0x78c26c86910cca) (w 0x88c10f83210922 0x5740bc8173044e 0x2a2c22984a505a6 0x1364113878483c7)))) (q (q (q (w 0x114c0f1877d05a7 0xc7e113874283c7 0x78a190c05f020d 0x17408341e3891e) (w 0x10be067810486df 0x21ba25fc05d0b81 0x6722cec319010e 0x1ef426a419d829a)) (q (w 0x7e234ec1090b83 0x20840d0471f9042 0x1ede05b85e48ed3 0x1e321cac15d0729) (w 0x994437478d8372 0x27404a435186a2 0xbec2214095861e 0xc3e3d18108813b))) (q (q (w 0xdb2298c5310fbd 0x5ac28847bb85f6 0xec43bc47c586da 0xb2616482b48f93) (w 0x36006800711ed 0x6040c2806d144d 0x60c49d8a268303 0x6162dd84248307)) (q (w 0xd423ebc28f0f75 0xcf406980d5070e 0x15f41b68367127e 0xbec284850b1036) (w 0x1f660d781ee86a3 0x1f7623a85d313f5 0x26623efc393123d 0x1ecc38647e78736)))))) (q (q (q (q (q (w 0x3c00980148feb 0x1fee02e8104802b 0x1b8a1b4c2fb06d1 0xf722fac5f50dc2) (w 0xce2370c3b704ba 0x5ba371c353014e 0xcf20b7c2a10a42 0x1edc26142a1925e)) (q (w 0x1ede4a7852e8a43 0xe041b688571571 0x98412c881b070a 0xa642ff852f0742) (w 0x4f4507807284b3 0xf0c2d747ff908e 0x44420c43c38792 0x8cc12c43c9821a))) (q (q (w 0xf2417d85ff0786 0x96614c852f0b62 0xdb408482d50679 0xf0e06885b285ab) (w 0x15021e4c7910209 0x4fc0f745ff91d2 0x88c11285169003 0x202e45a8540900b)) (q (w 0x203621684d90a41 0x12de0d584b70351 0x1364412ca8b08cd 0x3ec18f86ab0f22) (w 0x76e04981da8d57 0x2442415c22701f5 0x130c1bf845f132e 0x32418f842d11a6)))) (q (q (q (w 0xf0c2d981fb0e66 0x179431c8a8b0cb6 0x2dc27788b51026 0x1b1c20585410a6e) (w 0xc7a416c73b01f6 0xc7e41680fb09b2 0x33402d81ff0e09 0x16cc23381f903f6)) (q (w 0x13bc40986151516 0x136431c840b0a6e 0x1be411387430cb6 0xc7c07d820f0d8e) (w 0x15c4048732863f 0x6ac4b5865b0f7a 0xfbc1b983df0b4a 0x28b44408471075e))) (q (q (w 0x117424b82270e72 0xc7c11281790896 0x169607d86fb0d56 0x20145168a67112d) (w 0x16941128179044e 0x3ec355844b063e 0x3ec40b86aa863f 0x202a2d2c31f0256)) (q (w 0x3ec113874309b2 0x57446184148c73 0x89c3a1842d0352 0xc7c09585a50e76) (w 0x3ec3558639094a 0x22a40dd82f2863f 0x120424b87390c2a 0x179426185551466))))) (q (q (q (q (w 0x1d042a080b709e2 0x52c26c842d063e 0x89c40287430cb6 0x1a0439a85a50e76) (w 0x4120ddc0fb0df2 0x264c3f742f38192 0xfb405b87ae863f 0x2ad43a184d708b2)) (q (w 0x20ac0dd873d0d8e 0x169643d88048aab 0x1cf407d85550e82 0x169407d45558376) (w 0x11e43a081bb0e7a 0x1cfc41587430aaa 0x149e10385268aab 0x1cf2290c4d70a41))) (q (q (w 0x93a2d2c1bb08b2 0x1d0231cc865065a 0x17fa355c4d708a6 0x2bc52c45ff8532) (w 0x14b2399c105020e 0x2040e783b70a26 0x4d40fa81f907be 0x1cf42038210839f)) (q (w 0x73a108c6c70376 0x13bc2cf84ad0902 0x1b1c108840b0f2e 0x1aac2aa845d041e) (w 0x1d041f6882b0e86 0x100c39c80fb080e 0x13920e7c1bb0e7a 0xee40d884110faa)))) (q (q (q (w 0x3340d081a3020e 0xf7c1e486150f22 0x179429587bd0f4a 0x73c05b84d50a82) (w 0x196c3a08739026a 0x20140a584070806 0x1b1c37c86810e6a 0x1cf441587430d56)) (q (w 0x73e1f680fb0376 0x201450880571049 0x1cf441587430d56 0x3ec0e781ef0376) (w 0x6ee2e0810481f7 0x1b6207dc0fb0b49 0x1b4a0e7c6d3139a 0x84636b84db08ae))) (q (q (w 0x35c45e884503dd 0x1b4435f86530532 0x23741b143c98856 0x24341d68323109a) (w 0x1b141e486c90ff2 0x17a40e782270d9a 0x1b4c220822d045e 0x1b6410884cf09b6)) (q (w 0x22f21e4c6d709ae 0xa3c19486a10192 0x9dc12a86a713ca 0x213446e8a6302b2) (w 0xf241d6885b08b2 0x8442158441099e 0x1afc2f481cf0da2 0x1b64113822d045e)))))))) (q (q (q (q (q (q (q (w 0x1b3426d84d70da6 0xd0c40141cf8dae 0x182c4a286528423 0xa7e15e829e8793) (w 0x1b5c26d889d0d9d 0x144e14d81048823 0xefe24b83bf07d5 0xa363f783ab0519)) (q (w 0xeae12f87550a6d 0xd4c1c988410cfd 0x242a296c77f0176 0x78c0d586ed02ba) (w 0x9a439e852d092a 0x14b612b86450cca 0x78c54585e10dd9 0x2ec3a584950926))) (q (q (w 0xdfc29687ef11b2 0x14b6147875d0e22 0x2104152832904a9 0x15563ae87110192) (w 0x155433f83430e79 0x14b41d68349050a 0x1cac17082e304ae 0x191402e805f0d6e)) (q (w 0x8a296c0570c3e 0x99426f45558062 0x1d2c420836a8b4b 0x11d22f0c37f0726) (w 0x11dc26883bb0836 0xf6414784b10bc2 0x13bc39581f905b6 0x97c0de881b0f2e)))) (q (q (q (w 0x1614284850b04ae 0x81c4dc82f70d5a 0x2a2c3b6890506a6 0x126c24b873d0da6) (w 0x1dfc32287110932 0x16140e38ade8777 0xab422243d9840e 0x25fc39589ef0596)) (q (w 0xe4c12f8375075a 0xd4c3a582f70d5a 0x128439e8101120a 0xf64369877d0efe) (w 0x19943bf80bb0efa 0x128439e42cb8a5a 0xf6436982cb014e 0xeec3be877f0c8a))) (q (q (w 0x2b7a165c52d0176 0x127c369820714d2 0x29c083850b09de 0xb2c3b6849d0e7a) (w 0x191429683bb0efa 0x277a165c0bb0efe 0xc6407843bb844e 0x3d433243198136)) (q (w 0xa0413d86ac87b3 0x1c4415d8a4c8503 0x1dc18c441b8eba 0x26c1a680c30672) (w 0x29c140841b0aa6 0x13742f085870e7a 0x187c3ad870f0f02 0xb2c25286450cca))))) (q (q (q (q (w 0x13fc284881b09f6 0x14b4082850b0afa 0x29c1a680c28837 0x1116249873c8187) (w 0x26c07880770186 0x199430f80778716 0x13fc28484fb0c8a 0x3c629681050a16)) (q (w 0x166a258c4450595 0xbd416784b10922 0x1d6c38782430ada 0x14b4082850d0ace) (w 0x3c6165841b01e2 0xdfc46c836b0e95 0x9e4140873d0b0e 0x142440d875d0e22))) (q (q (w 0xb141ec441b820a 0x13ec20d80f10586 0x191429681050a12 0x13bc47340f18596) (w 0x26e409a850b0bda 0x1cf4545876d0d6e 0x124c24886d303c6 0xb0e4ef80c9092a)) (q (w 0x141c018809b0185 0x26e2b5856f09be 0xb2c29682c301e1 0xb2c29682c28187) (w 0xc409c802281e3 0x16a41d8814e8047 0xd3417d82430546 0x1cf4053867f061e)))) (q (q (q (w 0xb44247877d0926 0x187c3ad870f05da 0xaf416584a50c8a 0x414285859f0186) (w 0xc63b6852d01e2 0x26c26e82fd12f5 0x111414082f50a32 0x1a443878031053e)) (q (w 0x1914332861f0eb6 0x30c15e82cb094a 0x142c27f85091036 0x124429680f1020a) (w 0x1dc28340318596 0x19943ad870f05da 0x142c27f850909f6 0x111203bc52d020a))) (q (q (w 0x15ac03b82f50502 0x157c28a855d09ba 0xb2c25286450c3e 0x14b407880c3057a) (w 0x26e24982ca80ef 0x26b418c834d0671 0x26c39e80a70502 0xaf4322875b0e1e)) (q (w 0x15f428484fb0186 0x14b407881050a16 0x199403b803100a2 0xdfc52d40518c3e) (w 0x13ec33f8349075a 0xb4422281050a12 0x3c4165864500a2 0x1dc01880c30a5a)))))) (q (q (q (q (q (w 0x1e2018c61f0cca 0xb2c03c4051892a 0x202c20c4077892a 0x30e49086d48137) (w 0x1bb2078c9b90da9 0xde209cc74b01c2 0x90e247846d091a 0xa060c984cf0659)) (q (w 0x154214fc3331075 0x81c31142bd838e 0x1fac2ca42c38c02 0x14da162c1c70b9e) (w 0x6e42ee42d189b2 0x207439f42f580ba 0x140c3c143198166 0x136426b877d0667))) (q (q (w 0x38c34b82b687b3 0x1742f3441b8016 0x11b60bc81aa888b 0x121218cc3190edd) (w 0x1e8c4dc448d80ba 0x10e43fa44b18166 0x1bcc217866a8a2b 0x14b605381068a33)) (q (w 0x157602b85c1085d 0x1bda2b5c5c10f99 0x10741df456d90b6 0x50420187b907d6) (w 0xf9c22c43bf9396 0x196c02e852c883b 0x28c2296c6030c4e 0x8b41178ad109b6)))) (q (q (q (w 0x7bc447878c8adf 0x24543eb85d08b0f 0x6e4158842b15e2 0xac60f7858702fe) (w 0x6a402b815d0bad 0x1fcc158813d108e 0x1424286881b09e2 0x1e0c15580a711fe)) (q (w 0x126c24f85d315f2 0x188c3248669019e 0xac608f84db0de2 0x15c0ae83bb0bad) (w 0xeee09e88470352 0xa3c1358ad91181 0x16c41c983750f62 0x100428482f704e6))) (q (q (w 0x7bc02e8107120a 0x1df437680a70776 0xd4c24f82ab0936 0x2ec32284a10e7a) (w 0x8a4158861f0efe 0xf7a158c051092a 0x15bc05d4375889a 0xac624a82b100a2)) (q (w 0x28c41ddc4d70d3d 0x13c6217852c889b 0x161e0d085291026 0xb60a3802d0f85) (w 0x28e02e80a30f21 0x17c20a3c54f0b7d 0x20a2136c2e304da 0x9b6171826d133a))))) (q (q (q (q (w 0xa44db8a071051 0x51e53a81468053 0x193c0a3833f0ddd 0x51c0de81fc828f) (w 0x7bc0148827004a 0x1e12012c057005a 0x13c4544402987b2 0x2bdc462402d820e)) (q (w 0x135c16d87730ef6 0x2b3c22c8ad7050e 0xb428487e90b62 0x9424383ad11b2) (w 0xa402b8a2303de 0x174c028856d04da 0x128424d8495093e 0x1112012c88d0562))) (q (q (w 0x126c5794051819e 0x39c1448826828f 0x1034353832902b2 0x110424f88dd04aa) (w 0x1fbc1d6845908ae 0x39e0a38a23113e 0x232c0fec95b0fa5 0x15b40738249109a)) (q (w 0x961588025028e 0x1fa44ee88530e51 0x1b7c32c842f0a12 0x51c01281ef13ae) (w 0x135c39740e78562 0x1254136c079028f 0x9601280e70e62 0x279c42381dd0ffd)))) (q (q (q (w 0x9b4398822f045a 0xac40128a23036e 0x6de117899a81cf 0x484446843913e5) (w 0xa1c50c41dd9446 0x116424a840d109a 0xa1c24a8a1a850f 0x115c0c981dd036e)) (q (w 0x9451180e7093e 0x89c05d40258562 0x9424a807901cf 0x88c1dd88f0836f) (w 0x1d3c147835083bb 0x299413b8107062a 0x29c204805d04aa 0x188c32486690ee2))) (q (q (w 0x1d8c34c87170e32 0x135c35586af08b2 0x127c24a807904da 0xa1e0db8a230942) (w 0x10242008a650ea1 0x1d0c22c805d06a6 0x1e1c39886250c96 0x128424f81dd050e)) (q (w 0x125403c8025036e 0x125403c82270052 0x225c0f78025044a 0x18e43534287893e) (w 0x1c64144c4a10812 0x9b426b845908ae 0x6dc24f849500f2 0x1164144845684db))))))) (q (q (q (q (q (q (w 0x1134136871d0e62 0x6dc24f849500f2 0xa1c1118227036f 0x6da136c025044a) (w 0x89c11181dd0d76 0x1e4012822504da 0x26c2012c49b092a 0xe4c47241b7872e)) (q (w 0x6461e7819084db 0x93a143c3971331 0x47c0d9424f859a 0xa26107834a8367) (w 0x9da0eec22703b9 0x48c298427790b6 0x36094800c8563 0x1672080c0a70201))) (q (q (w 0x135c27e4129846e 0xc5626d85ea859b 0x4fa121c24308e9 0x90423a413f80de) (w 0x23543ef43298fba 0x1294143839313a2 0x1ff41368025059e 0x129414383930ff2)) (q (w 0xd2e14d842e867f 0x12841a8c4d70a79 0x2ec1408456872f 0xd42140c0790726) (w 0x128424f8025059e 0xa8a1a8c0790726 0x159c2af82d714b6 0x1424286850709f6)))) (q (q (q (w 0x1ab408382e9069a 0x1924311805f014e 0x2be446c825f04f2 0x1c643b186690ee2) (w 0x127c1a887650e2e 0x941bf8281081e 0x251c356428186ca 0x2be4151c05f04be)) (q (w 0xa0432486230ee2 0xe5a174c025093e 0x9416782e9093e 0xacc16542e980f2) (w 0x19a406786f08567 0x187a1a6c9df09b6 0x921a8c62309b6 0xeee03c83978566))) (q (q (w 0x1d021ecc9cd05d1 0x188c3b8826d0546 0x1ff419f82870c92 0xeec1ec849f0ff2) (w 0x126c012828105d2 0x19ac080874284db 0x1d42140c7870c96 0x154a143c74f09ae)) (q (w 0x188a151c3870706 0x22da174c62509ae 0x126c28480291036 0x135c33487411012) (w 0x17c250826d050e 0xcfe012807905d2 0xcfc140849b0051 0xa1c174805f0942))))) (q (q (q (q (w 0xa06136802500f2 0xd4c053849f06ed 0xb3c24d873f0c8e 0x2024285857d004a) (w 0xe0e24d8666867f 0xe0c19f849b0e99 0x2734159433f84da 0xcfa159c281004a)) (q (w 0x404315433f8942 0xe0e28b8ae10ae2 0x1cec32181010e91 0x29d4299821702ce) (w 0xd244bf83a50856 0x2af422e82cf075a 0xb428487e90b62 0x7bc24f826d004a))) (q (q (w 0xcfc14082270366 0xe0a080c4a10566 0x8bc08084a1045a 0xb2c19f828104da) (w 0x174c058410189b6 0xa0401282cf0fce 0xbb415141b384da 0x6ca151c0d10746)) (q (w 0x137415187790936 0x188c3a783970896 0x40438b87630cd2 0xa0425e826d004a) (w 0x8b415c410180f2 0x186403c8351108e 0x15c035805f0c12 0x9601282810202)))) (q (q (q (w 0x1e637884d70de5 0x1992080c4f30211 0x2bf20d9c66909b6 0x136c378426d94ea) (w 0x125401242818dda 0x19ac26c8664804b 0x1ac06781008547 0x1a6c44d846c8203)) (q (w 0xae621d84568567 0xb2e31d80a50d91 0xbb653a829b0b7d 0x17b219fc2070e9d) (w 0x2c0394383814a 0x3443294387800a 0xe8e5058750872f 0x119a1d2c0a50ab5))) (q (q (w 0x78438243bb814a 0x2c21ecc1fb03f2 0x29420f40b18572 0x107e035872a8803) (w 0x64621181910851 0x1b3a21ccae50e55 0x4d43ec44418166 0x9407d44458256)) (q (w 0x236c4fa8440890f 0x3ea220c339066e 0xbec2a644dd893a 0x13ce01286d489e3) (w 0xb2227ec25f14a9 0x195c3f742c98092 0x29d457f45078cbe 0x14ce3d681028a63)))))) (q (q (q (q (q (w 0xa8a29ecacd0d91 0x19b446e455f88a6 0x8601083dc8b2b 0x189c10380250ca5) (w 0x90411e84288b37 0x12442bc459d82f2 0x268a1afc35f06c2 0xf7a1a1c8dd0686)) (q (w 0x1ba20aac155029a 0x1b422bcc6eb0762 0x173c33345bf93ee 0x9ee13d85808b83) (w 0x5c22e8c56905ad 0x1f441b941718a3e 0x174e45a88768a3f 0xdb22f0c3ed1375))) (q (q (w 0xb822f3c2fb01c2 0x1f3c31245eb8bfa 0x187a2f8c6170c46 0x1b4048460980ba) (w 0x26442e3866880db 0x19a42cd84890692 0x4c414f85f68123 0x14ec1f78205041a)) (q (w 0x19a2098c4db09aa 0x1e4a106c4d70a06 0x124c07d429f814a 0x18664f487b48b37) (w 0x44608681110829 0x312315c2070801 0xc62019c0330636 0x12fa062c4670bba)))) (q (q (q (w 0xb4c0624319814a 0x6e402e80250daa 0x1c431086b91486 0xcca038c0050016) (w 0x1b543238585040e 0x188402e81bd004a 0x1c635c80710efa 0x1614062c05d0c41)) (q (w 0x262a18dc0250daa 0x1e0a038c02500e2 0x7ec10381350f3a 0x16cc28584ef03ee) (w 0xcce01286d5014a 0x2942d98207100d 0x941dd86d48c73 0x6e425f43bb8c8e))) (q (q (w 0x1df416983ba8c9f 0x1ef41e1866685a7 0x191c01286d509aa 0x31416943bb8e9a) (w 0x2944ec40c58d72 0x1cb432380250daa 0x102453242d38d72 0x116434983450806)) (q (w 0x8844ae82d3008e 0x11e1dd80c500e2 0x191c01283a50da9 0xa2023c0470192) (w 0x10a023c047044e 0x27344768777053a 0x20840cf80530362 0x8743f98133025a))))) (q (q (q (q (w 0x142428681c5037e 0x199c18d805d014a 0x81c31088a101c2 0x1d7c38986950c8e) (w 0x1d3437780250daa 0x1ae428187830052 0x1742c34071808e 0x4d424986210372)) (q (w 0x9436a84910ede 0x6e40528100818b 0x40601286d50c42 0x1ae402380c50ddd) (w 0x1c43be84db0f06 0x1d3402e856a80e3 0x11c03886ef0c42 0x208419940718d72))) (q (q (w 0x1d7c38981010f1a 0x33c31080250daa 0x199c217850d0fe6 0x142062c2cf00c2) (w 0x10bc28687f30ed2 0xd4c01986e28203 0x124402187830526 0x1dbc43388ed00a6)) (q (w 0x4d4099819703da 0x142405280cf0d2a 0x10bc285857d09fe 0x6c40da81bf038a) (w 0x65e389875f0202 0x18ac3c183fd0f39 0x16642d683b7032e 0x4040da81b109da)))) (q (q (q (w 0x1a542078333037e 0x9436a875f0e26 0x10bc285859f019e 0x14243f480c50b2e) (w 0x18840308667085e 0x1bbc35c82cf0c8e 0x8b44f14061808e 0xa43b78403045e)) (q (w 0x68c3be813508b2 0x1ddc26a81670f1a 0x31602e80250daa 0x2b3c44b83e911e9) (w 0x14343de87f3018a 0x1ae4052805d020e 0x11c37780250daa 0x11e03880610e5a))) (q (q (w 0x150423388b50a7d 0x191c023862080c3 0xae052802a808f 0x36c2ad808306d9) (w 0x191a038c5370b16 0x81c0fc40c58786 0x11c1ca81aa832f 0x1bbc0148667019e)) (q (w 0x1bbc33380290aba 0x6b420e82e2837f 0xe402a816e838b 0x3d410b836b0312) (w 0xe627d87e91036 0x278c51e822f037d 0x41207ac0470ec2 0x47c07e416f80ae))))))))) (q (q (q (q (q (q (q (q (w 0x1b542e0864681fb 0xb520c4c29b004a 0xf620f6c2fd015a 0xec02d81ad0256) (w 0x11c389846700ae 0xb8a149c40b09de 0x219a14dc1ad07ce 0x8b40df42d387a6)) (q (w 0x11c3b08a3d01ea 0xb56023814101eb 0x136c12b83bf0ef9 0x191c1a984670676) (w 0x1b5405984910f06 0x15c078850b0afa 0x9402382d5035a 0x1e0a078c0f505a6))) (q (q (w 0x3d602384db03c6 0xb4e2ad80cf0525 0x140c206822701f9 0x188405282d30052) (w 0x116407886670c8e 0x204c06242d5808e 0x199c3c2874d05a2 0x1d841d687ef11b2)) (q (w 0x31616a877d0e2a 0x1bba168c02905a5 0xbf62ad80cf044e 0x206c12e82650f89) (w 0x14240618189051e 0x1d342fa826d04ee 0x291415d81b70dde 0xd7446f873f01ea)))) (q (q (q (w 0xb4417e84db0f06 0x191c3108667014a 0x1c543b0875f0d2a 0x1ddc0f580f10ede) (w 0x3141a482d50efa 0x199c05282d28187 0x1442062c6470c42 0x9a402b873f0046)) (q (w 0xa5416d82e104ae 0xdac396828f053a 0x142c299881b122e 0x2941e180d10a12) (w 0x1dbc3af86950c42 0xdda011c27901e2 0xd6c142873f0fa6 0x142c1d6857d0692))) (q (q (w 0xd9401183c306fe 0x294333877701e2 0x128a011c2490c8e 0xe4c1d6835b06c2) (w 0x7ac07880230e9a 0x8e06180c50052 0x225c023839f037d 0x8c11380c381e2)) (q (w 0x10a4223874c81eb 0xeb40ae837f0726 0x136c3c188df0312 0x33c284881b074a) (w 0x1bbc32386670b9e 0x1d843be80c301ea 0x8c07888970e2a 0x28fc25b40f58492))))) (q (q (q (q (w 0x6fc0bc824b0492 0x1c543b080f5139a 0x11c01181eb01e2 0x6de103831481eb) (w 0x191c33385cf0ddd 0x112c01180c3044e 0x30e26d84d50f7a 0x83c05282930b65)) (q (w 0x1ef40df86470c42 0x1df44e6802909aa 0x2932061c0230186 0x199a0dfc7ef13aa) (w 0x5e43778189019e 0x31401481bf02ba 0x8c07a80c30f06 0x225c02387150ec2))) (q (q (w 0x149a011c4f301e2 0xdfc2a440298692 0x1b8c06482f706f2 0x17943de892f0206) (w 0x1b2405b84d50a6e 0xd0a014c0250052 0x11e31b863f0c6a 0x11ec3d2827b0041)) (q (w 0x136c1f7857b0a82 0xaec1a4832f0c7a 0x192431f863511ba 0x1482010c02306ba) (w 0x115c325842b08f2 0x1912061c6491156 0x8c1d880c30042 0x23741ae86410932)))) (q (q (q (w 0x1274321863f0c6a 0x30e24b80228043 0x15ea010c0470041 0x8c2fd864b08f2) (w 0x126432486350c7e 0x19041ac835b0692 0xae4322404786ba 0x18fc31a88dd008e)) (q (w 0x11e44064047893a 0x3c6113864a818b 0x19141a4857b08f2 0x1264011835d0c92) (w 0x105207ac49d0c82 0x155c276843102c6 0x11ec45a858104b6 0x15042cf81e502aa))) (q (q (w 0x18c420585f70af6 0x126401183b101ea 0x18a432284db07de 0xaec1a4863d0c66) (w 0x190c31f863511ba 0x12743208021008e 0x1162010c35d0c92 0xffc010404781fa)) (q (w 0x116a07ac63f0c6a 0x179425583ed1132 0x841a480b70baa 0x192407a864b09ae) (w 0x1264011402186ba 0x840dfc4790313 0xd7432480f50c96 0x3d60df86488043)))))) (q (q (q (q (q (w 0x179407a802114c1 0x192432584d7016e 0x162c48b40f58926 0x260c21584130b6e) (w 0x19041d8862706fe 0x91432182990046 0x18ec31b84990fde 0x18fc01083ad0726)) (q (w 0x11120dfc0f50c6a 0x5743d283df070e 0x16d41d08589094e 0xbdc18983670a86) (w 0x79614c80230762 0x16343de83210c01 0x7941a3809f122e 0x18dc1228643037e))) (q (q (w 0x18ec3f7837f0c82 0xeb431384990726 0x3d431a863f0042 0xcbc3d384930c92) (w 0x9a44e68802837f 0xeb43f78393037e 0x8431a863f01ea 0x127401080f50d7a)) (q (w 0x3c44c8896e81eb 0x8432180b70bca 0x192424c802309b6 0x18b2078c0f50c8a) (w 0x3c4113839f05ea 0x18bc24e83bd0c82 0x191432484db004a 0x3c6249860101ea)))) (q (q (q (w 0x207a0dfc4d90b99 0x192c21787ef00ae 0x71c26a81bf0f7a 0x124c32484db0c7e) (w 0x33c1d680250c5e 0x8407886310c4e 0x62407a86450c6a 0x8428786368043)) (q (w 0x136c3138601019e 0x3c431884930c92 0x8a010c0f50c8a 0x25643db41bf891e) (w 0x1b120f2c1c7057a 0x185a122c60b00be 0xeb2124c74b0c9e 0x59c028424b896a))) (q (q (w 0x194c30586d10d7e 0x33c574425b83de 0x119c451855b08ce 0x9e602e861c84db) (w 0x33c103871f0c71 0x3742a7810884f7 0x66c0af810d09ca 0x1d5c4108133025a)) (q (w 0x83c54181670e16 0x1dd206ec02503de 0x13bc13d428588a6 0x198c2e780a50a16) (w 0x1c2c3ab80250da2 0x1bac142888f0c86 0x114c3bc427b832a 0x9ec113877b09ae))))) (q (q (q (q (w 0x7fc06e427b8eea 0x29408084850b0a 0x198c30e828904f2 0x9436881950c86) (w 0x89c375870b0eae 0x9ec22584d90ef6 0x1c7426b871881bb 0x49c091844c84f3)) (q (w 0x51e0a3873084f7 0xa1631284d90c3d 0x4cc0e481c110e5 0xa260fc81f7025a) (w 0x9436c84d90da5 0xa5626c80308527 0x3c654580a501e1 0x1e043b981b90d69))) (q (q (w 0xa5614a829d80ba 0xc426c84910539 0x89c149828501e2 0x136c36b4031804a) (w 0x39a14ec0250da6 0x12442e240318062 0xc45418281126a 0xc606e8167004a)) (q (w 0x4d401184970dd1 0x142c27781f90512 0x223c02e8207020e 0x1b6c22986310c1a) (w 0x3740b381950dca 0x135c3b940e78062 0x114c0ee8a63152a 0x7e409a8227044a)))) (q (q (q (w 0x13bc0738031004a 0xa2602e81070a16 0x1541c5825d0aa5 0x220407780f3061e) (w 0x139c03e80cb0112 0x298c54a877103f6 0x9422e82231462 0x13bc28484fb02ce)) (q (w 0x89402e81070a16 0x43408d803101ce 0x19a43c380dd02c2 0x1f61d883fc80ab) (w 0x2260128a950ee2 0x8c0448a6303b9 0x142c2cf844b00aa 0x894103805d020e))) (q (q (w 0x13b42d6803101ce 0x80c06e816103fe 0x39c113810d0512 0x1c6a02ac03108a6) (w 0x114c38b84d7044e 0x89c3b340898062 0x114c3b140f389ae 0x224018805501e6)) (q (w 0x114c018405581ce 0x192c26b86488113 0x154044822701e7 0x114c174405581ce) (w 0xc40738055044e 0x9422981ce80ab 0x22407880548113 0x29431880250062))))))) (q (q (q (q (q (q (w 0x59c018808900aa 0xcd407d403181ba 0xec423483e30926 0x167c29185c9004a) (w 0x1f0429284ef03f6 0xb8c4eb4055826a 0x135c36b40dd80ae 0x29401040e78db2)) (q (w 0x25040fb80fb0407 0x1740cf852509de 0x161432241f7804a 0x7de0fb805d0372) (w 0x941e482270d7d 0x1742c280e684bb 0xa2601282e901e6 0x114c14981f70509))) (q (q (w 0x95c16e41f78512 0x2940108a8a8573 0xb4617682808577 0xaac05981351031) (w 0xa74140834d01f6 0x7642478499092e 0x79c0de8025044e 0x12fc29a83d685a7)) (q (w 0x1244545828500ba 0x2ec0de80250926 0x1db2169c2d30526 0xb4a16ac77309b2) (w 0xb7622982d38062 0xb4c0f38a090899 0x2a542f642ed85ba 0xba4052820700ba)))) (q (q (q (w 0x940fb80f30112 0x39e01280e683ef 0x298c0de803103ed 0x7de16e82d305da) (w 0x1eaa16ec39306f1 0x3ec54582ed8a6a 0x298c0128499039e 0x288c33d889f037a)) (q (w 0x9411381d90062 0x79c0fb822f05a6 0x3ec161888885eb 0xbd402e8499039e) (w 0x23c04982dd0a62 0x89c44f81d703b2 0x6f401282d303ee 0x834335408f83ce))) (q (q (w 0x4d402e838283af 0x114c07980e705d2 0x1dc2106c03103ef 0x298c169c77309ae) (w 0x776229822503ba 0x17406780a50bad 0x135c079866905eb 0x1e417480e70062)) (q (w 0xbf610681dd08a6 0x39c07982f50cd5 0x174067834a85eb 0xbf417a8078861f) (w 0x8340ee845305d2 0x135c3bc41dd8062 0x126407d420d8ef6 0xe4c0fe42f58046))))) (q (q (q (q (w 0x7f60ee839b0fde 0x2942f6831f14e5 0x18dc01286c513ae 0x15b401881fd0ada) (w 0x10a0feca2303ba 0xcc4768075052e 0x241436f89dd018e 0x1bd407d822706a6)) (q (w 0x161432c867d0e46 0x142c27f8509040e 0x9436280a5020e 0x6d40998a73093a) (w 0x29425f85ed0362 0x1ca431b861313ae 0xc4012872f0d8a 0xffa019c1dd113e))) (q (q (w 0x209a021c3ad0ffa 0x128c201800707ca 0xc8c19489eb045a 0xa2c02183630656) (w 0x1ff422c8033075a 0x654012856d03fa 0x1e0ee889f011e 0xfaa019cacb0205)) (q (w 0xc3c5474043828a 0x8bc11685710d1e 0x1d60ee8031044e 0x204c07a802b04b9) (w 0x68c2f685291516 0x84016408f804a 0x71c061402b8056 0x175c10988490267)))) (q (q (q (w 0x51424e86e8828b 0x31a07ac0f5014a 0xd3c0ad8207005e 0x51420186f10c62) (w 0x3d407d8a8b0f56 0x142428587e909fe 0x227c01281350056 0x1ac04780890256)) (q (w 0x7740038031044e 0x227c0e7400780ea 0xe4c3fc402b804a 0x6e4113825a805f) (w 0x65401286d30c16 0x13643764075800e 0x204c1518519085e 0x68c2f6852901e2))) (q (q (w 0x1c1498031004a 0xe740dc83a88113 0x94047c1a3033e 0xd42063c0070062) (w 0x3c60038031061e 0xf8a07ac05d0509 0x71c02a41458572 0x15601287a10f52)) (q (w 0x1542278ad30c35 0x1244063860900ba 0x84c2a287f30f4a 0x89c0038031038e) (w 0x156247802300ea 0x183449a83190c61 0x1d411380070062 0x198c187861c80eb)))))) (q (q (q (q (q (w 0xc6018807500aa 0x6cc11380f10501 0xb52018c0070062 0x3d404481350922) (w 0x1c01880bb0526 0x48c09286a2800f 0x13643794031824e 0x38445c40558dda)) (q (w 0xe4c26840758fd2 0xc61e883cf0062 0x1fa406781010429 0x26e411385090c62) (w 0x1e3c07d805d0372 0x8430086270c8a 0x9431786330c7a 0x29414a408988a6))) (q (q (w 0x24d43d040c7850a 0x8f452640f1804a 0x57421f84cf0852 0x203c11782ed02fe) (w 0x124c54580fb032a 0x71c00385bb004a 0x89c078848f0046 0x114c2488089018e)) (q (w 0x2b2c2fa40f593ae 0x8c07a8acf14ea 0x124c2478a8b0b76 0x3c40038195004a) (w 0x124404480c7044e 0x2b3c17c40c788a6 0x182c0038195112e 0xbfc04540f1804a)))) (q (q (q (w 0x33c05081cb012e 0x25e0e182148117 0x4bc078808b0d91 0x57c36586c107a6) (w 0x68435f805102ca 0x65447d860b0372 0x1b3a028c023004a 0x8c04b80510922)) (q (w 0x14343f487f3091e 0x10bc06785090a16 0x194c47d82270d7e 0x9406386d30526) (w 0x1460448453032a 0xb4a044c0a50919 0x8c1db83df092e 0xfb41118079038e))) (q (q (w 0x1d8c276859908b2 0x167c0fd81f9040e 0x17b4285810d09de 0x29408381b50362) (w 0x3cc174808900ba 0x1c20780bb01ce 0x1912045c1df00a2 0x8b404540c789b6)) (q (w 0x136c28a87108117 0x3c6207871904f2 0x88c03c81c70511 0x125c01180f3040e) (w 0x144073813505a6 0x406111807881eb 0x3d611680f50115 0x39c33482c50201))))) (q (q (q (q (w 0x14411680f501e6 0x39c09a82d30186 0x22e11680510116 0x1c4e680510add) (w 0x2ec4af844c81eb 0x144003808b01ea 0x14422b80ba8117 0x128c1bf834081eb)) (q (w 0x10a422e84c9056a 0xebc1db845f0096 0x16b444683fd0442 0x5740de84ed0b32) (w 0x1e1c3b186990362 0x2242f681fb03fe 0xb4c09a84010c56 0x48c078840f004a))) (q (q (w 0x10ac045844b0296 0x1c05d80f50876 0x167c27785091022 0x39c05281070a16) (w 0x298c167805101e6 0x14404580bb05d2 0x209c47a80e881e3 0xf840de82570442)) (q (w 0x4d4446815d03f6 0x298c1f682d303ee 0x51c277859f08b2 0x17408380f10a16) (w 0x3cc0738195014a 0x1c05d808b05d2 0x31c32440e980a2 0xb41a68aca818f)))) (q (q (q (w 0x127424b802300ba 0xd4414e82270502 0x22c0748ae300a2 0x1f943bf402d800e) (w 0x29408381b90a16 0x4d41a8805d0112 0xb4028829d0556 0x14407489cd018e)) (q (w 0x49413d4007800e 0x271c03a8508805b 0x1d61018a8080a3 0xb42044c5bb0845) (w 0x15c11383990562 0x8b411789e70b76 0x1ecc1cd80990846 0xe4c00381ef099e))) (q (q (w 0x89c4e682d08117 0x25204cc39300ae 0x3ac08a83990172 0xe4c164806f0926) (w 0x22c04c848f03b2 0x1f6c113822d004a 0x1c0f784cf0f66 0xa6c0f4408b82ba)) (q (w 0x123c00381ef004a 0x7bc26787db056a 0x22204ac39b000e 0xe4c04a4089899e) (w 0x1422044c08b0112 0x35c14f805f0072 0xa041a88273018e 0x27340e782d10366)))))))) (q (q (q (q (q (q (w 0x940ae80890726 0x1c1bf840f044e 0xb2416c828c8073 0x29240ac81570726) (w 0x6ac21384250796 0x1ecc116822f0352 0xe400381ef099e 0x22623584d08073)) (q (w 0xa3c17b836d04e5 0xebc2148475123a 0x8a404484cb06ea 0x874103877f05de) (w 0x57415581a90256 0x85410b8497037a 0x1fa440d859f0046 0x33c284850b1596))) (q (q (w 0x73c1a880a50b9e 0x89c14081b3004a 0x7bc01c89cd018e 0xd7c1d64089800e) (w 0x151c40989b88117 0x7bc0d4815d0426 0x9424980fb000e 0x123c01181c700ae)) (q (w 0x8f455b40958112 0x6144ea84290996 0x279c04a81a502b2 0x8bc01c87fd045a) (w 0x2242dd800703de 0xbbc04586de812b 0x22e36e86ed0c1a 0x1ff444f8227012a)))) (q (q (q (w 0x25604484930072 0x27540ac84cb156d 0x144c0ae81a9030a 0x25436186bf019e) (w 0x8b44f38227004a 0x7bc11780390ffa 0x15c04485bb000e 0xdec17787e0812b)) (q (w 0x144565865d0192 0x180c32a8a8b020e 0x89c04a86530cca 0x3ec01c889f081e) (w 0x123c01180250926 0x3ea028c0570112 0x9404ac4930166 0x264445808a8133))) (q (q (w 0x6b409581ab02ba 0x123c011822700a2 0x7bc01c87fd0926 0xe6044889f000e) (w 0xe435f85f30c5d 0x3ec02881ab02ba 0x22411380250926 0x86201cc00703de)) (q (w 0x2a440ae82fb01ae 0x12440a480fb15c2 0x227c01284930062 0x279c01c8a6f0ae2) (w 0x123c011822d045e 0x8c0e3800703de 0x29d440c4031891e 0x13444f2824f0256))))) (q (q (q (q (w 0x89c00381ef11ae 0x92c01181c70072 0x3f40f484930132 0x227c01c8227091e) (w 0xc600381ef0062 0x6a44498a850225 0x8bc00381ef0302 0x15ba028c039044e)) (q (w 0x8bc00381ef14f6 0x9942aa4089845a 0x874103876311da 0x3ec337812b00ae) (w 0x58c24c81a90356 0x85c10a815d02d6 0x142428587e90afa 0xd4403a80cf0206))) (q (q (w 0x6cc13582ab018e 0xe424b814b004a 0x1c0f780310112 0x22401c8227008e) (w 0x22e00381ef0062 0x89c003804703dd 0x22601880890072 0x6cc03a80cf0065)) (q (w 0x22c01180310112 0xac452829c8063 0x16941f140338062 0x16fc04b812b09ca) (w 0x14401181a900f6 0x1b3c17786c5091e 0x142c3dc87e90b3e 0x5740b581630a12)))) (q (q (q (w 0xcc317890b11fe 0x1b4c14e860b019e 0x17a4329814b0056 0x1b0436586c30da2) (w 0x7bc01280310ce2 0xe4116822f000e 0x4ac1d883748057 0x60424781a90046)) (q (w 0x1bac37482ef0dbe 0x7bc30686ed0072 0xac44f822f000e 0xc6285859f044e) (w 0xac347803913fd 0x7bc113822d045e 0x6040d54033800e 0xc844dc86df00ae))) (q (q (w 0x183401980390062 0x8bc00381ef00ea 0x89c012802b0d7e 0xa02018c0250b36) (w 0xac3478031008e 0x8bc11682270072 0x2234015c00703de 0xac22c80ba8063)) (q (w 0x81c12f88c28067 0x3cc0fc83df07c2 0x1d4285859f09de 0x83416983ed01ce) (w 0x7bc01287b502f2 0xcc2018031000e 0xdea01cc02b0176 0x28d4147828711b2)))))) (q (q (q (w 0xac01682790832 0xa1c196837a805b 0xb5c147829908ae 0x47c01c802d07b6) (w 0x14342b385090b62 0x284402b82d30812 0x5e4106821f02ba 0x9405d84030f6a)) (q (w 0xc400381ef0066 0x844498402d8056 0xcb435482770073 0x115c08a85fd0c0e) (w 0x5e40168147027e 0x100c0ac87b5141e 0x9401880330812 0x7bc01580bb04f2))) (w 0x16c11f000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1056815),(6,8412526041763293757582),(8,1026919682631073939),(10,13087326224),(16,1761304),(17,1982578),(18,183),(20,36057905843616694573881031557210382358),(21,2072705),(22,157796562968705),(23,16980336835),(26,4722884455657577693222),(27,131955221250102),(28,72846525442434520105738445),(33,574474002033319326498206056582),(37,129207784136843),(38,927808049665204302),(39,130305953980587),(41,16616688715103144019930474951534026758),(42,1135039059976003642),(48,7637528566648866684950),(54,113812004266123),(56,70374851690515),(58,450583),(59,16107626608),(60,1135043458022514746),(62,7302553858654747528935655724089382),(70,76171182131329593450250374),(71,91282754853987856282894350),(72,136347831394332),(74,136901411921943),(75,1414193508872790042),(77,576519582752784426),(78,4722884447410435317786),(81,1117010361305128975),(88,9335137998015014060238),(90,118477903405421912725274630),(91,3383424),(93,138555110064257),(95,579425459663930110096941596806),(97,1892466),(98,563016481593237611),(110,13287940111),(114,990912328303599755),(115,138555109154870),(118,1288165845084602459),(124,8043708259923774627862),(125,14362787926),(127,138546787246095),(129,19193348118),(130,19193348110),(131,19193315342),(132,157231907782670),(136,199018853261347),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,14905419600110310195234),(142,3394610777814538207261),(148,2028471242300489109506482273075206),(152,108203325476538537428312105),(153,126997552881715),(156,1080983769819512859),(157,10847144907794660253702),(159,113811198910599),(161,68727060914268),(162,108206498447123605403295782),(163,1135043459364692046),(167,7302553858654636807934968194465862),(170,1612345298024603689),(182,163425616307353245215308726278),(183,19194306586),(184,14905446625006609326090),(186,1085496717980688557),(189,1058470171944280203),(192,1053956124741828779),(193,1053956123936522411),(196,1761394),(200,1058470170803470504),(203,11437526291493953937430),(206,11142090152090762821673),(211,96218677100583),(219,4464621029226359218201),(221,8590147598),(223,2039922),(226,1085481321865011342),(230,4722830383870988599310),(234,1094477525197996179),(235,1135039605906489372),(236,1089973376620331187),(237,1089987120515678387),(241,9187442421844166434945),(242,544759810697080185555228483626),(244,136905439903965),(246,856757880895007686586643202067),(247,1425454),(289,8966135553749245378714),(290,113261911916559),(291,1035948325181448397),(292,8855418989580529254422),(300,38690238431659348105814095),(307,12027664488512367419398),(310,102263171702806),(312,118211392684167),(314,963883583378350214),(315,1035945575932575944),(328,12765561280206010277917),(329,138554572283958),(333,1049452524846047374),(336,1932092074401251350),(340,8670996655769617359042),(345,8670987648019868377263),(347,8634062630277010899082),(349,12214263831),(350,4722884429266077171738),(352,269902967976462551764787347462),(353,136343267500048),(354,517946396431851545),(357,119858981978135),(358,114857251112393886191788140),(363,1504245711217672206),(366,139102919475354),(367,113813011087375),(372,138555109154832),(377,19194404878),(378,12214747222),(384,12470404365078758055954),(385,12470512453668838203410),(392,1089988771796639890),(394,544997684231733304),(400,157235464552465),(402,599233709255209296722970951818),(408,75264561522083467676434626),(411,1540279456911474758),(412,1540279456911474710),(414,1540278906820018198),(415,9150566894760553275417),(435,1558296054712647754),(436,12765664863547799822362),(439,157233317068817),(440,594280738806801738289658585130),(441,1058448728716075162),(454,1288155951627976806),(459,100061665476635),(463,9298240006267967332527),(464,4722848418613416312911),(465,9298212975317508284491),(467,7158178969948368552070),(468,8855473083357954695207),(469,4722830402015615115286),(473,222108463186019),(474,576519580135342127),(476,14351864157160289263626),(481,1288079524898250777),(483,2535581007851665260734022372622370),(484,1288129554288173110),(490,125902202019895),(506,13208413748962376736809),(508,2535600816102142132265419658395682),(509,13282160193960348811304),(510,891425031574052344718489354278),(517,3440768),(520,931005871429744064899861381174),(525,8634062628076712738963),(527,1080977167783157775),(528,8670992143371883397274),(535,157234122432526),(540,8855473096552094556231),(542,70374851321870),(544,103371644007166285533864018),(545,576511335945879578),(548,1135039063399170220),(550,9298276004824792498305),(553,2040049),(560,9298240006267967611082),(563,8590114830),(566,129205167054990),(577,4722884455657577725994),(579,1753174),(580,563016481593032760),(581,1135041812513849524),(599,8670996654669971448011),(600,391858252256043022),(603,1035927981598785704),(604,1010267275345448851108805279782),(608,157234122432534),(614,1135039063265132714),(617,576491542320398358),(618,3539072),(622,15503638614),(623,14351864145614343323654),(624,120410415939723),(625,14499438098204019736582),(626,14315123789751604543522),(628,14942159955973048975366),(629,15089733908562725388294),(631,3449143),(632,316949224343263281998092230681),(634,3547451),(635,4722911466257004249113),(636,14499591230488700059682),(638,886401642377635721902182555727),(640,9298240005716868702286),(643,139103053611036),(648,2028466291749516060052333485178886),(651,963869287847886934),(653,990912328437547147),(655,601709890642776143012215996550),(661,3547439),(662,157244524453916),(663,3408000),(664,14631256091),(667,3506304),(669,3547447),(670,981886985562406939),(672,3473536),(676,1711436585998639196),(677,1035908187906162790),(678,38690090862199362336251929),(680,576493191252230170),(685,8590147606),(687,138555176263708),(688,1080944184179867760),(689,927841582420713487),(690,8929210537655118815371),(691,3481935),(692,3514703),(693,70374851567630),(694,1597518),(697,3187027),(698,76171477310752275358351477),(699,12507189738243388162054),(700,8634112156672665083962),(701,544999334170386520),(702,3449175),(704,13208413754460270772294),(709,3514715),(711,1053922586415644778),(712,1058466323049701515),(713,15705358563),(714,72846451646456523705213122),(717,16711598166),(718,129205704024239),(719,3449191),(720,14942272563556993163270),(721,102816485294234),(727,576524531696156754),(728,3416427),(732,576529479565672540),(735,8634112154473641828406),(737,8412701705241391390923),(739,68727597850716),(740,3416435),(741,3449203),(742,70372704010266),(743,1288061932712206361),(744,1932087675817869326),(745,1052357241145241328294950420550),(747,265735469504053262),(748,576487143736950822),(749,157236001693722),(750,4722830383871055749134),(751,576523978181894170),(752,1612416773058781282),(753,576509136654090295),(755,12765664862997775466555),(757,623996742093032377856529334414),(759,119855357845518),(760,916151800548384033569820262416),(762,157244794028054),(764,927843786410024982),(767,4722852930459380867114),(772,131948911910927),(780,8892380108697233645741),(808,262466865186225991416331493382),(823,188030850195478),(825,819735405792378934),(827,837749804301860922),(829,1026919683100868776),(833,14315123807345938333762),(835,981864992377716826),(838,70374851567638),(841,8633918497494601515146),(843,1053958323832209555),(845,71032730812578761746538634),(846,70370489188366),(847,1135006073687965820),(852,120960977551507),(856,1049465169229701254),(857,1053962173465329735),(880,886472062269703259057531052105),(881,1540297598853333017),(898,282270278373146871828672757766),(921,123623216890473809235386382),(964,196819561537603),(965,172634801659954),(966,1360149213027319825),(967,138554572283928),(970,95668988403846),(971,3449209),(972,203417369329699),(973,1035947773545725979),(975,93693780387187691868045327),(978,3481959),(980,126450682683407),(984,1058466873409683663),(986,1049465169229766826),(987,576524531696025650),(988,127005338452137),(989,12765664862997775466522),(990,3547423),(991,1058448728514674830),(995,102816552386614),(996,9150638968851158327395),(997,13892698183),(1000,8965991420966902775942),(1009,963850593868234838),(1012,3416379),(1014,1134987379708313724),(1016,113812943519879),(1017,3481903),(1019,14698438842),(1020,14765744323),(1021,157233317101585),(1022,16980418780),(1024,92918263111726),(1025,1085496167688167622),(1031,129207985717422),(1032,3416445),(1033,3514655),(1034,581900130890490747562029564038),(1037,3416411),(1038,127008023109774),(1041,990912328974688403),(1053,13208413754460270542886),(1056,131956025983003),(1064,1974377),(1073,113811198886023),(1074,1135037413930401964),(1076,75264229273503114548084790),(1080,1288168046523809839),(1081,2170465435547780508135207559380998),(1082,8929066404873044705419),(1084,8053899350),(1085,16712081577),(1086,1630414672786972770),(1091,113810661818503),(1098,13208332681418425950255),(1099,16242229475),(1101,129207784038539),(1107,13651108582383788974135),(1110,986406529451647123),(1111,118211393175753),(1112,990912328639144083),(1114,3481963),(1115,12765709912188457246749),(1117,122407096840666035289022479),(1119,127007486189710),(1123,14698438810),(1124,9298086821201158496334),(1125,16980336856),(1126,1058466323049865370),(1129,1711436585461702748),(1132,1026942225773822146),(1134,1026940026482163906),(1135,1121521666105114818),(1144,136351992578168),(1146,129207314800838),(1148,100059182391311),(1149,100067235512335),(1150,120410617782426),(1156,1026919682631098536),(1160,13356005721448725102666),(1161,16617114724944771795730637837180223498),(1163,12765628834750780792861),(1166,1058470171944542378),(1167,599233709292125307270466224332),(1169,12765709907790410670109),(1175,3514711),(1176,15906570445),(1183,12618090910408166268950),(1188,1612416766616059942),(1195,129757943210096),(1197,16174883015),(1200,114852675792885822756905011),(1204,76171182131347190535807180),(1207,114852565094406983399596124),(1209,13208386729564038815782),(1214,9335169527061367455956),(1216,129207314800782),(1222,8929066404872709161106),(1225,16175128777),(1226,14942159963120948363279),(1230,132505044328590),(1234,623994928667413969166757707983),(1239,1049465171377447046),(1242,127007486197961),(1244,157236001693710),(1246,13893156879),(1247,1094495119531794579),(1251,1288079527045980215),(1257,13651113095330943262770),(1259,13824811023),(1260,70374046162966),(1262,113262180548635),(1263,131953878499355),(1272,1135040155125456912),(1276,1058470170803527855),(1280,7505115550093248009750285254524978),(1288,128104850071694),(1291,130305752514731),(1293,76171477306278366437277864),(1294,11745214503),(1295,11744370703),(1297,1974501),(1301,9298276032309361516649),(1302,9298240006267967209642),(1306,13355924648408021327914),(1307,129207314800775),(1309,1135039612953796780),(1310,125356876357800),(1315,1062978719843836079),(1317,69518621698681124309262435),(1320,9150404784419448447030),(1329,16175128745),(1331,1058472918575866025),(1340,8486484121854260568154),(1345,8633913996085943459883),(1349,14362787863),(1350,1035858154019414039),(1352,1035926881885814886),(1355,1396163716999208998),(1360,981902378725490711),(1361,123617129618052973334986786),(1364,1914089222441812010),(1365,1058466873409659027),(1367,1085493966248730794),(1369,11745443855),(1380,13872496542763753201720),(1384,1080962878159519856),(1385,108203104088588605979025455),(1390,12482469904),(1395,1117012566838542363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c02b8075020d 0x2ec073802508b2 0xb400381ef0056 0xba403a83208063) (w 0xc40a3802d01ce 0x7140a3402d8056 0x2ec012805700be 0xc600381ef0056)) (q (w 0xb401581930899 0x33c0e381d68067 0x1fa405d85d70426 0xba401881070a12) (w 0x11e01580e700ea 0x6a4095813303f5 0x1e4023815d096e 0x1c0f780250446))) (q (q (w 0x41c28584ef005a 0x39c03a82e90062 0x2ec22b80330056 0x124c0f1402d8056) (w 0x48408f80318462 0x1c0f78025096e 0xb4248802b005a 0x15416280228067)) (q (w 0xa4c0168223091e 0x157c3c780310056 0xb400381ef004a 0x114c0158033031e) (w 0x2acc0824007805a 0x32400385371026 0xb602b81068057 0xb2018c0a50c91)))) (q (q (q (w 0xc40fd85391026 0xac0958221037a 0x6a409e86d70356 0x754011402b91e2) (w 0x110c2f28960805b 0xc600380b70b9a 0xce003806b0375 0x1c17d84790b5d)) (q (w 0xe1421a85b8808f 0x36c0f64051800e 0x1e603586f680ab 0x8a03dc49b0045) (w 0x1174245408988ea 0x2663e880228117 0x8a052c46f0045 0x1c25940b988e2))) (q (q (w 0x31e00384aa8177 0x8a06dc0070959 0x117418840e7860e 0x3ae186802281d3) (w 0x131a078c4730045 0x1c22840f3800e 0x3f600384c281eb 0x128a080c0070989)) (q (w 0x11740ec411388ba 0x4860038466823f 0x134a097c45d112d 0x1c27b4133800e) (w 0x51e00385e2827b 0x2da0a4c45d12f9 0x1c26a40b7800e 0x566003840a82af))))) (q (q (q (q (w 0x14da0adc0070a5d 0x1c2a0415f800e 0x59600383a082c7 0x15420b5c0070a99) (w 0x1c2ad417f800e 0x63e22e891e830b 0xcc20c9c9bf0045 0x11744d2419f88ba)) (q (w 0x6c622e898c834b 0xd20d9c45d10e9 0x1c2d74035800e 0x6ee22e89f0836b) (w 0x7a20e1c45d0ae9 0x1c2e641cb88ba 0x75600383b4839f 0x17620ebc0070905))) (q (q (w 0x1c2ee41d9800e 0x77e00389d883bb 0xb320f1c0070bbd 0x1c2f741e988ba) (w 0x7de22e8a0083db 0x1a320fec0070bf1 0x11742b241ff800e 0x73600381cc8407)) (q (w 0xdc207cc00701f1 0x1c04e420d800e 0x84622e8324813b 0xeaa109c0070579) (w 0x1c12c4215800e 0x866003843c842f 0x17fa04dc0070135 0x1c34e421d800e)))) (q (q (q (w 0x8b600387b68453 0x15aa117c2430045 0x1c2784231800e 0x8e28f80228487) (w 0x1820edc45d03b5 0x1c0384061800e 0xa6003802880e3 0x9b20f2c00703c9)) (q (w 0x292c04d4007800e 0x2aa2125c49d0312 0x1ca4127c1630762 0x29e420a42598e4e) (w 0x8760b188b5043a 0x1ba212dc45f01f9 0x25ca12ec6eb006a 0x171c36c426587de))) (q (q (w 0xdfc1ae86d7044e 0x31422c86d284d7 0x9b61f686d90da2 0x1154139c42b01f9) (w 0x4bc53387c684f3 0xfb41368279073e 0x2dc2ea85e5018e 0xd2411386d914a2)) (q (w 0x19ca136c35d0dae 0x864364882301ca 0x32c00040e591f6 0x16fc3fd8465019a) (w 0x1b4c06383ed0b2a 0x8242ea88130b96 0x2dc0af81590af6 0x89c36c8a510912)))))) (q (q (q (q (q (w 0x84072860b002e 0x1b34360867111ba 0x83c32983490d86 0x1b5c13681ef04d6) (w 0x624e86cf0926 0x1b442df815d0135 0xb8414782a70356 0x10bc02b88fb103a)) (q (w 0x57c40983c90d8a 0x194c36186cd11ba 0x612000c0010d7e 0x454540cb9516) (w 0x89c26086be81cb 0x394329815f1026 0xde406481848413 0x237c1c8833905ee))) (q (q (w 0x24fc36486cd0d86 0x3ec1a4815f125e 0x9ae0008a8b0002 0x1b5c52880290c5d) (w 0x24bc072893f04d6 0xd2410486d902be 0x562000c00101f6 0x39649f80298afa)) (q (w 0x482104c49d090d 0x2a2a135c0571516 0x624545426d893a 0x9ee3d2816284f3) (w 0x612140c05d03b9 0x79c08f42858166 0x5ae23c816a823f 0x57a0f3c5cb02b1)))) (q (q (q (w 0xe241b442878542 0xf441e684ba8513 0xa36068809c8517 0x1ff2072c0e50e89) (w 0xa3c13b42938726 0x1d6421683b10826 0x1c9451189690eba 0x1a7c0ad82150b62)) (q (w 0x18fc05480e50526 0x3ec366828b0692 0x124424984951522 0x9341e58127037e) (w 0x39612881250246 0x1a7c07285c70ec9 0xdfc09381250246 0xa561a9863e8517))) (q (q (w 0x2a8c1e385990dc1 0x10b41fc8131086e 0xf04511875d062a 0x30c54887010d12) (w 0x1b340938123024a 0x3cc0ac859f00f6 0xdfc080847f0902 0x3943b2815b1022)) (q (w 0x1a7c0728765052a 0xa2c0938123024a 0x1cdc2e381888263 0x1a7c07287650262) (w 0xdfc09381250246 0x1d94121863e8263 0x3143ac424381ca 0x1a7c1e581a50517))))) (q (q (q (q (w 0x49409181270896 0x5740f286e6834b 0x6940c78425148e 0x9441e582430e8a) (w 0x4c43b283cf04a6 0x49409181270386 0x1d620c7c0e5065e 0x1b9c40781e502ce)) (q (w 0x9d4021416783de 0x87c1bc80e9000a 0x59c145842512d2 0x94c128824d0796) (w 0x112c34f83cf079a 0x494091812703d6 0x1d141c4865e8087 0x44c0c785490086))) (q (q (w 0x4c434f8765065e 0x204407281c303d6 0x494091812702b6 0x2a441ea8ac88087) (w 0x1e5c0218737093a 0x48c09381c302b2 0x10e0728765024a 0x3a607282950ec9)) (q (w 0x1d9407483d50629 0x62454880fb01ca 0x48c0f580430186 0x1b32021c127024a) (w 0xf344ab8043004a 0x206c48b4043879e 0xdfc126850702b6 0x10c14987450ffa)))) (q (q (q (w 0x1acc2c040e98eb2 0x49c24e8a910762 0x1d9412881250246 0x1d740ac859f01ca) (w 0x1d6407487251446 0x145a072c0430526 0x48c09380e5051a 0xdfc1268507024a)) (q (w 0x10c14987450ffa 0x47411386e681cb 0x644212828f02ba 0x48c1e5812701ca) (w 0xdfc1e7824d0a0e 0x10c14987450ffa 0x73c0de808881cb 0x1b9c14880d705ee))) (q (q (w 0x3940ad881b044e 0x141c149837f0e8a 0x9341e580430ffa 0x10b4127404387a2) (w 0x35e0dc82808113 0x5642be87cb0679 0x3a6298818481cb 0x187208ec9bd0241)) (q (w 0x277c0c2412386de 0x49e0218254824b 0x42098c04311bd 0x10c0cf40118086) (w 0x63e021867a82cf 0x24220c8c0431479 0x10c154419f8086 0x6e602185c2834b))))))) (q (q (q (q (q (q (w 0x23620e1c043095d 0x10c00641cf8086 0x10e0548196801b 0xc5c04385770605) (w 0x1a412f8215050e 0x21e09081850076 0x1be4054c0b3050d 0x8dc11c88a6832f)) (q (w 0x8dc11980a883cb 0x2a424e86f88153 0x7960f381e48153 0x260436d89c70df9) (w 0x8cc25880570f7e 0x14ec54b812b046e 0x2cc33785830f7a 0x17c30742158df2))) (q (q (w 0x19bc2bf856705ae 0x1be411a82330166 0x7940c482150dea 0x1b6c0bc8aae83cb) (w 0x79605481eb03ca 0x1a9409a827b07c5 0x8e411981e5042b 0x1ed20f2c0a90e0e)) (q (w 0x11640bc80a903d6 0x1c1c11c8233042a 0x124c13b42438152 0x116425b8a17080a) (w 0x81c38b887b08ae 0x79405481eb0c66 0x19ba0f2c6f50486 0x287c16b42438926)))) (q (q (q (w 0x58c2cf856707c6 0x8e411a823302b2 0x854054870703ca 0x2a438382390466) (w 0x58c2cf85d283cb 0x8e411a823302b2 0x79438580a90e0e 0x8cc0c4819683cb)) (q (w 0x7cc1214197846e 0x16041f184690e2e 0x5642be859f0b96 0x1c3c11b82390466) (w 0x65e383819703ca 0x65a0f2c1e708d1 0x1ec36040a98152 0x128436041978152))) (q (q (w 0x127c36041e78152 0x12a43c442158152 0x564497859f066e 0x125438b815f036a) (w 0x85438381e70df2 0x1b0411b82390466 0x412054c1970152 0x3ea0cbc06501be)) (q (w 0x51e12b826f028e 0x40a0dac81d01f5 0x79e05481071176 0xfcc1ee827d018d) (w 0x13e0278148842b 0x244a05dc3ef0175 0x3240f141498152 0x9436980e30dda))))) (q (q (q (q (w 0x624142873c81c7 0x38c01286d30192 0x496059812481c7 0x1ec36981890e7a) (w 0x264210822e83c7 0xdf40f18013000a 0x8ce00580e301d6 0x8cc11780c30b25)) (q (w 0x78c00980050132 0x78e00580e301d6 0x1f208fc025023e 0x13e43b683a90b52) (w 0x1dfc219847d0922 0x52c2e380f30202 0x17943ad869115a2 0x1dd43c081ef016e))) (q (q (w 0x78c11281630f4a 0x16b203ec0e3119a 0x204c3d283fd0e66 0xec40af81630b8e) (w 0x199402b812b0eda 0x86c0d581a90f72 0x1f41128ad10296 0xdfc34882270f02)) (q (w 0x7440e986d31162 0x38c4668775023e 0x1f605481e30126 0x7bc0ae841f0399) (w 0x894113839f145a 0x78c24e876d025e 0x1f415b81d30da6 0x47c07180930016)))) (q (q (q (w 0x107c05981208203 0x299c097414b83de 0x112410d814b084a 0x7440f1822515a2) (w 0xadc0e986d311fa 0x1f407180930016 0x89c080873d023e 0x260420f407d823e)) (q (w 0x125436981cd00ae 0xdcc24881ef0eda 0x38c03e822102ba 0xd40f9833c8203) (w 0x95c16d8438823f 0x1cf417b8469023e 0x172414788ad06fa 0x57c0ad809b125e))) (q (q (w 0x1b4c248876d0762 0x78c080877500ee 0x38c03e822102ba 0xbdc05980e48203) (w 0x792072c30b0e7a 0x1b4c24f876d0762 0x26043ba82f701ca 0x22fc3b640e583c6)) (q (w 0x1bb4110815d03ae 0x39401286d3038e 0xc2414782a5024e 0x15c4c087750126) (w 0xb840f180e30026 0x1dc369409380ae 0x2cc049812081cb 0xc2c39e80250da6)))))) (q (q (q (q (q (w 0x71c0ea86ec8127 0x78c0f780250da6 0x38c04988cd0eea 0x2acc217411f8dda) (w 0x57c0bf881302ba 0x277c33286ed038e 0x47e072811f03c6 0xdfc08085c70efd)) (q (w 0x1e040f180931162 0x832049c11f044e 0x1274250822102ba 0x406049872b01c6) (w 0x40439e80b301c9 0x406049872b03be 0x4040f78373056d 0x2e07180930016))) (q (q (w 0x204c39583210c3d 0x1dc36980b302be 0x24c005830b0e7a 0xec43ba400b80fa) (w 0x9409286d280ef 0x1f6250873d0016 0x204c32285cf0cc9 0x1bb403e86d302be)) (q (w 0x21040c2400b8016 0x1f607280750016 0x21ca049c0750309 0x2a427440e38152) (w 0x40605484ea81cb 0x137a08fc0a90d05 0x2a427141258152 0x5fe05485a08297)))) (q (q (q (w 0x14a0b6c0a902d9 0x2a44ca40538152 0x74e05483b883a3 0x21a0eac0a90e09) (w 0x943e340878152 0x75e0128a8a8153 0x3e20efc4bd03d1 0x11427040f9841e)) (q (w 0x15c0eb8120808b 0x146c0e788af09c2 0x11602282af001e 0x4640228aab1029) (w 0x5b20f1c6a9008a 0xa6451a84130316 0x62e014833882db 0x18da0f2c1ff0e9d))) (q (q (w 0x13920f4c72f040e 0xab40f14207824a 0x4f431a4233946e 0x19dc2488719038e) (w 0x1b0a09ec209022a 0x45409e8235893e 0x8de113813d8186 0x4f411cc21f118d)) (q (w 0x5ac31a413d822a 0x124438c868705f6 0x8dc3f6849d0fc6 0x4f408a849f0ce6) (w 0x1e40f7413d8186 0x7320b5c1ef039a 0x574339816b05be 0x7bc09e854b0476))))) (q (q (q (q (w 0x5ae0128115047a 0x1b0a11bc56d0229 0x6243f14243804a 0x17c308424d8166) (w 0x94e11b811504a3 0x45411c87f70229 0x97c2e8815e8473 0x1f8c0ae824a84ab)) (q (w 0x4f42a5829904aa 0x16742c78253046e 0x8e4343816b022a 0x424109824c822b) (w 0x19dc012867301c2 0x1a1c0af8813022a 0x3860ae82530472 0x426034826305ad))) (q (q (w 0x24205ac14b0169 0x45625285c70712 0x3f209ec1d10235 0x52c2ac416b88ee) (w 0x246048866a8427 0x7ea0a3c14705c5 0x48429d8057143a 0x18640c0423782ae)) (q (w 0xd20c0c4590f6a 0x26a00ec01b003a 0x7ea020c03f0082 0x5440ce4239838e) (w 0x5ce0b981ee82a3 0x29e1a980a703c9 0x67634280870e8d 0x6120f2c46d03dd)))) (q (q (q (w 0x7ba125c6c9072e 0x2cc11c424d93f2 0x8f407084288473 0x22dc32942538026) (w 0x42c0d142638d92 0x6ac0f74275821a 0x9de06f85108357 0x73a104c0b30411)) (q (w 0x87412c427b936a 0x69e0d381ee843b 0x179c05682bf0ca1 0x7ba04ec019013a) (w 0x26742f540ad835a 0x9e603d827884fb 0xa0617582e70a21 0x52c28e89d70275))) (q (q (w 0x8e4085801b029a 0x614277803b01b2 0x71c09981590242 0x17c306401b8166) (w 0x1b7c05980d98242 0xf4c24e84870036 0x42e122842e8037 0x4ce0af86531026)) (q (w 0x30c012801b0d7e 0x6c137811c8037 0x1bc40218630823b 0x8dc0d681c70256) (w 0x56409084ef00ae 0x4ee104811d090e 0x48402b80a3028d 0x82408e801b004a)))))))) (q (q (q (q (q (q (q (w 0x6e248813b03de 0x194a051c02504d9 0x204c35f80a30982 0x30c012801b02be) (w 0x61406786528037 0x13439740a38d7e 0x6c0128180809b 0x2ac1098266823b)) (q (w 0x75209dc0b3015e 0x19c0fd81f903c2 0x5c201dc03b026a 0x77401f818701ca) (w 0x2ac05780f7039a 0x51e02b81c4807f 0x14ec081803b020d 0x1d435f403b8f7a))) (q (q (w 0x26042fa4103804a 0x204c081812100ae 0xc84306414b82be 0x52c36f8103029b) (w 0x25a20a5c15f1026 0xab421188cb1262 0x59c0d2811282e3 0x9415687f702e2)) (q (w 0x47a0b3c01b025e 0x5c61ab835505e2 0x82c05e805301dd 0x16409281710822) (w 0x18bc07680a10c16 0x27404b84870926 0x204c2c584f50032 0x55c0f685050baa)))) (q (q (q (w 0x14f432980b702be 0x1b2c33886d30d92 0xb3c0a5840f00ea 0x3a40b3801b004a) (w 0x23ec0f6401982ce 0x9ac4c04053804a 0x16600c8189004a 0x2b9c31d80a7036d)) (q (w 0x6140ff81390f36 0x1640eb80a3090e 0x6c0128189037e 0x194a00cc0190296) (w 0x9403a80598216 0x640af88130296 0x4ac3c581ae812f 0x56427781c703f6))) (q (q (w 0x48402b815709ea 0x6140f780cf0ca6 0x21a04ec02503fa 0x121c1c686590c9a) (w 0x61440980cf0312 0x2741b2801b02be 0x6404b80f9010f 0x13405d40198296)) (q (w 0x1cac393872f03d2 0x8cc4ad81ce809b 0x1d406c409791ea 0x1fdc04b86bf0dbe) (w 0x4ca04ec019004a 0x274043802500ea 0x21e00c87f7012e 0x9402981470461))))) (q (q (q (q (w 0x9404380750596 0x14c40c280190296 0x14c40494053810e 0xe240184093810e) (w 0x1b2429e86530db2 0x2c4012814b0126 0x14c043801b025e 0x3c12940198032)) (q (w 0x6413c40318012 0x24c35f86c903fe 0xc200cc087004a 0x10c443e40318482) (w 0x55412b811b05ca 0x3940ea857904ba 0x7e40f0860d00b6 0x33402b81ad0256))) (q (q (w 0x8dc0c28121010a 0x167c0ab853b00ea 0x1b940ad85b102b2 0x1afc00d86e90cea) (w 0x14e00c86eb004a 0x14c36f80750299 0x204c35f86ed0caa 0x10a029c02502be)) (q (w 0x6b424386690256 0x15c3138189037e 0x8dc09084c1038e 0x14ec0af881300ea) (w 0x99436b404382ae 0x6240d6812b0926 0x13042178a8b00ae 0x1b3c36886d30ca6)))) (q (q (q (w 0x167c0af88130086 0x9400c801b02b2 0x1e34305401b80a6 0x1c03a86d31506) (w 0x9400c81570a56 0x47200dc01b03de 0x23ec21740198032 0x1c08180750ca6)) (q (w 0x640af881303de 0x2b72003c0250036 0x204c0c289dd0642 0x16435f401982be) (w 0x57c409801900ea 0x7e2003c025000e 0x39c1bc40198586 0x1cbc46489d28037))) (q (q (w 0x5e40f740438e4e 0x16603781ee80a7 0x7ba02dc1950f29 0x5dc0f7406f8352) (w 0x24e0a081ee810f 0x7ba04bc1950d2d 0x1a6c0f7409d8366 0x28e50881ee8143)) (q (w 0x7ba053c19103dd 0x65434940b182f6 0x2f63da81ee8177 0x7ba067c1950305) (w 0xdcc0f7400d801a 0x39e52381ee81b3 0x7ba074c1950835 0x4fc0f740ef8f72)))))) (q (q (q (q (q (w 0x40e15981ee81f3 0x7ba011c02303dd 0xe7c0f7406d80da 0x47643181ee8217) (w 0x7ba015c02b03dd 0xe9c0f741338b3a 0x28dc23081e28273 0x4d40fd413f855a)) (q (w 0x1de03b876c8283 0xb8c12b894908b1 0x52e190861c828f 0x6c20a6c20f000d) (w 0x1a0b3c00705e6 0x4bc0858171844e 0x16408c4177800e 0xab40d58193049a))) (q (q (w 0x4bc003805300da 0x46600382ad049a 0x88404e81db056d 0x1a0bcc0070b46) (w 0x5f4003417b8446 0x14e029800682fb 0x1a04cc099000d 0x5cc00341818442)) (q (w 0x21e043800682e7 0x1a0c1c225000d 0x8ac00341878436 0x64e10f80068323) (w 0x1a04bc097000d 0xb400341959162 0x2a60548006805b 0x1a04ec09d000d)))) (q (q (q (w 0x164400340a18142 0x29e0538006834b 0x1a0d4c203000d 0x36400340bb8176) (w 0x39e073800681b3 0x1a074c0e9000d 0x6c400341ad9046 0x5d60ba8006835f)) (q (w 0x1a081c103000d 0x1b400340238046 0x42e085800680db 0x1a0d8c1e5000d) (w 0x168c003402b8056 0x4ce09980068367 0x1a09cc139000d 0x5340b64007915a))) (q (q (w 0xfe0a6803e82db 0x11a201dc14d0075 0x2ac04080830b7e 0x264075822e8103) (w 0x15c0d340838272 0x1ef405989b903f6 0x9c408940998a76 0x294423140ab80b2)) (q (w 0x49a075c5bf0db2 0x49e02c87f1048e 0x4720a6c7c90ee1 0x1b6208ec059110e) (w 0x6aa0d3c6cf0112 0xb40c0811700b2 0x5be0b781aa836f 0x282025c04b0141))))) (q (q (q (q (w 0x53a025c04b013a 0x2860e9813b0b4e 0x9620a7c07102d9 0x67439041c58a02) (w 0x5de0bb81be833b 0x12a05ec0bd08b1 0x21ec053404b825e 0xb8c2f08458838f)) (q (w 0x7564dc859a83a7 0x1dec1d183b1029d 0x65c0b188b50ee6 0x5b20a7c1570f7a) (w 0x42614c83b10212 0xd1c02b809f0241 0x6e40e7826905c6 0x44c1858007035a))) (q (q (w 0x1d409040078272 0xdfc2a486d9013f 0x2dc1bc82dd0bca 0x6ac0c0805703b6) (w 0x2ac003802b0366 0x4e418582b6800f 0x1cc0d8402b80a6 0x44c04e802b02f2)) (q (w 0x13c1bd402b800e 0x2004006404f8726 0x3402b809e801b 0x13c075817302f6) (w 0x5642e582f7060a 0x6bc0298211056e 0xac0028007013a 0x187c0628624800f)))) (q (q (q (w 0x1d4190814b0c46 0x6e1c7801a8057 0x164c0c481270105 0x6c0228119036e) (w 0x69405280b08037 0x8c013806e809f 0x8e02981b1009e 0x602013c0870105)) (q (w 0x164c013804f81e2 0x6aa039c0070046 0x45c039837d0092 0x164c013802d0302) (w 0x1102013c0070046 0xeb40af8349125e 0xb615b82f70726 0x9c0b9817b0019))) (q (q (w 0x204c4dc8036801b 0x28ec1d6404982be 0xa422083490092 0xadc17b800d00ae) (w 0x9c001802d02e6 0x6c0c480fb0046 0xc15b804f000e 0x1c00d8023004e)) (q (w 0xeb40e181128007 0x2f40854007899e 0x12c21480e7000e 0x7e2003c12f00a6) (w 0x3603a83c3067e 0x34367883b0dad 0xb8c05682570256 0x41c10c82ca801b))))))) (q (q (q (q (q (q (w 0x3200dc15f1026 0x44c010801b00ae 0x14ec0af88130122 0x360b187a502ae) (w 0x1d1c3a880890e91 0x4e4006807c8043 0x3608e800302e2 0x115c4d7803910c9)) (q (w 0x9f4401805908b2 0x5cc0018007001a 0x4540a7400d82e2 0x24410c806901da) (w 0x574010815f1026 0x1d43294023800e 0x11640518a1a804f 0x86010874a8053))) (q (q (w 0x1c011802b0da5 0x5740e2815f1026 0x6c0134023800e 0x15c0af8813020e) (w 0x3401180290037 0xc003817302e2 0x3600d81aa800f 0x2fa003c003000e)) (q (w 0x14c0c4811d04d6 0x17c301401b810e 0x4840c280d1009a 0x3ec545819d0496) (w 0x6c05b85d50312 0x2a8200dc003000e 0x48408289b9072e 0x8e0af881301f6)))) (q (q (q (w 0x6240b8802900ae 0xc02981730036 0x226c0db401b800e 0x6c40c080b90206) (w 0x9e003801b0006 0x1b12014c06d036d 0x1b4432986d91246 0x26417a402b8d92)) (q (w 0x57c2c5802b02ae 0x5c40148181037a 0x1c00d8003004e 0x1b440d386d28007) (w 0x1874044861a800f 0x9e07f861f0037 0x5ba014c1930005 0xc064815f1026))) (q (q (w 0x31436940038052 0xa636b86d10db2 0xc02980bd02ed 0x22c19381948057) (w 0x28c25d81390396 0x5c4053817b01f2 0x91c098812100ae 0x9a016c49303ae)) (q (w 0x71403a81210642 0x204c0b881c7000e 0xc0ae802d02be 0x1ac40e540278056) (w 0x140ed837900de 0x9c0d781b30302 0x22433140278006 0x2104068866b0cc2))))) (q (q (q (q (w 0x840038075030a 0xc0ae8171038e 0x6fc0158027001a 0x124c065400d8006) (w 0x9400680c90006 0x3602b80ac8007 0x32010c5f10c29 0xa40cf89b90126)) (q (w 0x204c0b9817102f6 0xc24e80fb02be 0x60400180c301b2 0x60c008400d830e) (w 0xc07781b3035e 0x6cc0c7400d801a 0x3406140118322 0x298c053400d8006))) (q (q (w 0x602006c00d0006 0x64c00640118022 0x3407780a6801b 0x1244001849f0006) (w 0x275c04740038006 0x1d3a006c1630fe6 0xb2c124402781da 0x21c401385490712)) (q (w 0x57c05b88130bca 0xc097813f0122 0x33a013c17102ba 0xc013802b8306) (w 0x9e001815d001a 0x3cc06a80d30581 0xe2414483670f32 0x2a2c296824905f6)))) (q (q (q (w 0x574046801710e2 0x3ec167817d081e 0x17940af858b1026 0x124c0ac85cb016e) (w 0x9c0978171027e 0xe241b340178006 0x2a2c296824905f6 0x16c170828f10e2)) (q (w 0x204c2c58017000a 0x4fc24980fb02be 0x5c40ae8003025e 0x574001800d004e) (w 0x182402e801a800b 0xc002802a801b 0x3a40d48210802f 0x105c10e828f0926))) (q (q (w 0x7343b58773085a 0x5c0e2820d00d6 0x140038163116a 0xc0ae8171004e) (w 0x5c409784cc800b 0x1d2200dc005002f 0x188a013c0c5022a 0x2b4a015c77101ae)) (q (w 0xb63b9877b1456 0x9c2e3837f0329 0xa40fb802b005a 0x6bc0c08097037a) (w 0x58c3d2800502e2 0xc00d81590b96 0x1dcc54581408037 0x2c46984930db2)))))) (q (q (q (q (q (w 0x2c54581228017 0x204c0ca837f0926 0x13bc05b85e502be 0x32005c00302b2) (w 0x98c01181fb0336 0x162c2498a8b01f6 0x21c40ac84ef02be 0x60404b81bd0016)) (q (w 0x57c4098171035e 0xc002801b002e 0x48401f8104800b 0x13bc03a80188017) (w 0x4d40e6805d02b2 0x77c311400d8006 0xab400bc42b0c4a 0x10a4212805d13ae))) (q (q (w 0x34086815d0016 0x57c409840f0006 0x68a006c0b70bca 0x58c3f98121151a) (w 0x6e3d480028033 0x574013c2730849 0x1dcc23c801b0032 0x2dc2f2800d0ee2)) (q (w 0x194a006c12f0006 0x31c06080b5019a 0x214403f867101b6 0x68c05b85d5026e) (w 0x1b5c1978121020a 0x57c40986d914a2 0x57447c81630fe6 0x294405b85e5004e)))) (q (q (q (w 0xc00686cf0db2 0x14089812f02e2 0x204c13a800a801b 0x2e0b187f302be) (w 0x660e0820103e9 0x3941fa83c50235 0x5a40b083b115a6 0x7340058081015e)) (q (w 0x1e943f9812104ea 0x4d400c85cb02c6 0x51a00dc15909de 0x4f2013c1630f4a) (w 0x93c0ec818d0cfa 0xec40e483f501c6 0x9c39480430e46 0x6c02b806700d6))) (q (q (w 0x13bc0b187a50032 0xc09a81590b96 0x5a408084b88037 0x73404080af02a6) (w 0x5642e5812103ba 0x58c3d2813507be 0xac02e86228057 0x6c34c814d0ef2)) (q (w 0xc0200dc0030896 0x169c2d5857302fe 0x8b418b828307f6 0x7c40f9848901b6) (w 0x11e405b85d5025a 0x54c06d402d815e 0x6840d180e3040a 0x204057802d0032))))) (q (q (q (q (w 0x204c09089b9020a 0x1fcc05b85d502be 0x5642e584ef02c6 0x11e43b587530d16) (w 0x1ac13e87268033 0x1dc43b9801900ae 0x6622580030036 0x74219803d040d)) (q (w 0x6e0e6824f0136 0x171c07e82c70251 0x4dc00f8034803b 0x4840828041003a) (w 0x8542f2815f1026 0x2dc2ea81630f4a 0x15c13e8562803b 0x1b5c52886d1003a))) (q (q (w 0x1b3c07586d90b7e 0x172c00c86710d96 0x14001800d02b2 0x10ac12d400d82e2) (w 0x544203845507fa 0x6042d5815d033e 0x7ec04281bd03a2 0x3ec05985db152e)) (q (w 0x4d4252844b0926 0x2dc2f2815f1026 0x13bc0b187a50fe6 0x2540fd401982b2) (w 0xc0ac84ef026a 0x17400c8624803b 0x43c001840f0016 0x204c0ea4019803a)))) (q (q (q (w 0xc00c87a902be 0x14006817502e2 0xec40154019825e 0x58c3f982750016) (w 0x7609a80268017 0x6a00fc00300ae 0x2140f0815501c6 0x2840c281f903f6)) (q (w 0xec4569803504fe 0x1ca439887230cfa 0x19c0358063003e 0x129422581350016) (w 0x56427781630f4a 0x26e443c400b8006 0x2c0af8813094a 0x64001800b0f52))) (q (q (w 0x2e002800d02e2 0x115425d842b02d5 0x60c36c844b10d2 0x2c05b85e50002) (w 0x5ec0028171001a 0x2e13f813a800b 0x64c212891d002d 0x1794097809513ae)) (q (w 0x4143fd8185016e 0x324001815f1026 0x3243fd860b000a 0xc0af8813000a) (w 0x1fec30d400d82e2 0x324001815f1026 0x6600e8002802f 0x2b4c01a83f10275))))))))) (q (q (q (q (q (w 0x6e09a861d0c0a 0x1dc44a800b07bd 0x4d40b187a50d22 0x58c3d280190036) (w 0x15c0c287fb0066 0x57c409810500c6 0x1400680170192 0x2c01a40198006)) (q (w 0x64394867d15a6 0x58c3d28017026a 0x41403181850066 0x324006815f1026) (w 0x512005c003000a 0x1b4c00389110336 0x56c2d881590b3e 0x15c36886cf0b7e))) (q (q (w 0x15c0b881d30db2 0x1b3c01981050d8a 0x1ef42cf800b0b7e 0x34064815702b2) (w 0x6d2002c003000a 0x1e0ab87bd0bb6 0x2e09080b309b9 0x275c001400d800a)) (q (w 0x174312400d801a 0x204c24e80fb1372 0xeca00bc00302be 0x181430b804703ce) (w 0x260424e80fb0c46 0x57c003881301ee 0x17402b801707a6 0xc0b8800d0016)))) (q (q (q (w 0x660028491081e 0x10b407a819900c1 0x105a00dc0b70b7a 0x2ec14781bd0f3e) (w 0x15c001804505c2 0x56c2d881570a76 0x4941c0811e803b 0x7244b783f700a2)) (q (w 0x8431181bb0c2e 0x10b41e28111003a 0x179403380630036 0x16c40ac85cb016e) (w 0x187424880c902b6 0x15c00380f700ba 0x5c0058019093a 0xc0028171001a))) (q (q (w 0x14001800b0c12 0xf9406e8120800f 0x127407d80b308b2 0x1e0038003000a) (w 0x1401b8a630151 0x1b8c36b400b800e 0x1ec4248862f05ee 0x24bc13182ad04f6)) (q (w 0x127407d815f0b16 0x1c36c80050016 0x1244014400b82e2 0x1c00281710016) (w 0xeb40e782628017 0x2c0af858b1326 0x436c849d01f6 0x940028171000e))))) (q (q (q (q (w 0x55a002c0c30003 0x1e00080030076 0xaec00387a90241 0x1601280050006) (w 0x62454588f90241 0x940008003000a 0x2001c0090003 0x8ec0004005847e)) (q (w 0x260078000800f 0x2005c0130001 0x19e4000400d847a 0x4e3818000801f) (w 0x24001800b01c1 0x2cc1288228802f 0x127c361849d0df6 0x437b837d0192))) (q (q (w 0x8a00cc005001a 0x1e411a81eb093a 0x62a00dc0010032 0x52413b8165063a) (w 0x37c17582e704c2 0x2cc14c822905ae 0x24bc40980550ad2 0x4c007815f0b16)) (q (w 0x7402b81aa803b 0x127438686c30df6 0x1bfc00d8133093e 0x42b086f70032) (w 0x2c00480170006 0x6e01880008033 0xc00080d70029 0x6438485610486)))) (q (q (q (w 0x2c00180090002 0x1c741bf8142803b 0x4cc386802f0ff2 0x4240c4401f8002) (w 0x57c2b486fb00e2 0x1c3414c815b0b62 0xa1a010c0010266 0x84059825f0502)) (q (w 0x1bfc04f806500d2 0x40078013003e 0x13f425086fa801f 0x1b0c03d84950e32) (w 0x1c340ac859f001e 0x158437b801d0266 0x2c00080190e12 0x622004c0030012))) (q (q (w 0x57c40984a102ce 0x400b800b0df6 0x1bdc02f80148017 0x2c001c0030002) (w 0x14179837c8017 0x3240084005801a 0x30c10b87bb0e3a 0xa6412a870914c6)) (q (w 0x204c2c580050dfe 0x1c34001800b02be 0x5c37b80090036 0x1c00682db0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h80 h94 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u80 Z1644 80) 94) 96)
  have u88 := (R u96 (R u94 (R u80 Z1646 80) 94) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1398,Z2679,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u1 Z420 1),(R u40 (R u34 Z1810 34) 40),Z2978,Z3995⟩,⟨(R (R u15 Z746 15) u16 16),Z2086,Z3424,Z4088⟩,⟨Z1071,Z2335,Z3722,Z4164⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1499 u95 95) u125 125),Z2745,(R Z3915 u72 72)⟩,⟨(R u15 Z513 15),Z1875,(R u127 (R u123 Z3063 123) 127),Z4017⟩,⟨(R u82 Z907 82),(R u34 Z2134 34),Z3525,Z4104⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 Z2396 63),Z3789,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 (R u65 Z1695 65) 98),Z2793,(R Z3934 u76 76)⟩,⟨Z575,(R u34 Z1911 34),(R Z3198 u61 61),Z4036⟩,⟨Z950,(R u123 Z2199 123),Z3591,Z4122⟩,⟨Z1239,Z2541,Z3828,Z1239⟩⟩,⟨⟨Z310,Z1764,Z2922,(R Z3955 u78 78)⟩,⟨(R u15 Z634 15),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3318,Z4054⟩,⟨Z1027,(R u112 Z2266 112),Z3668,Z4148⟩,⟨(R u18 Z1290 18),(R (R Z2619 u55 55) u59 59),Z3866,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1410,Z2692,(R Z3900 u72 72)⟩,⟨(R u1 Z426 1),(R u98 Z1829 98),Z3015,Z4002⟩,⟨(R (R u15 Z750 15) u31 31),Z2097,Z3462,Z4092⟩,⟨(R u18 Z1082 18),Z2339,Z3738,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u94 Z1533 94),(R (R Z2752 u119 119) u125 125),(R Z3920 u76 76)⟩,⟨Z522,Z1886,Z3085,Z4022⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2154 98),Z3542,Z4109⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u63 (R u15 Z2402 15) 63),Z3794,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z2805,(R Z3938 u76 76)⟩,⟨Z618,(R u98 Z1936 98),(R (R Z3202 u30 30) u61 61),Z4040⟩,⟨Z967,Z2223,Z3596,Z4128⟩,⟨Z1251,(R u34 (R u18 Z2561 18) 34),Z3835,Z1251⟩⟩,⟨⟨(R u15 Z318 15),Z1777,(R (R Z2938 u59 59) u61 61),(R Z3959 u78 78)⟩,⟨(R (R Z666 u78 78) u79 79),(R u40 Z2015 40),Z3325,Z4059⟩,⟨Z1039,(R Z2299 u61 61),Z3686,Z4152⟩,⟨(R u94 (R u82 Z1332 82) 94),(R u123 Z2634 123),Z3875,(R u94 (R u82 Z1332 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1464,Z2707,(R Z3905 u72 72)⟩,⟨(R u65 Z450 65),Z1854,(R u127 (R u123 Z3049 123) 127),Z4009⟩,⟨(R u18 (R u1 Z840 1) 18),Z2114,Z3467,Z4096⟩,⟨(R u82 Z1109 82),(R u112 Z2357 112),Z3763,(R u82 Z1109 82)⟩⟩,⟨⟨Z146,(R u94 (R Z1551 u78 78) 94),Z2757,(R Z3924 u76 76)⟩,⟨(R u15 Z530 15),Z1894,(R Z3095 u59 59),Z4027⟩,⟨Z926,Z2172,Z3572,Z4113⟩,⟨Z1185,Z2499,Z3803,Z1185⟩⟩,⟨⟨Z249,(R u98 Z1740 98),(R Z2881 u55 55),(R Z3943 u78 78)⟩,⟨(R u15 Z622 15),(R u40 Z1959 40),(R (R Z3224 u125 125) u128 128),Z4045⟩,⟨(R u18 Z981 18),Z2232,Z3633,Z4132⟩,⟨Z1267,(R u98 (R u82 Z2587 82) 98),Z3849,Z1267⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1790,(R u123 Z2953 123),Z3983⟩,⟨(R Z693 u16 16),(R u40 Z2027 40),Z3335,Z4063⟩,⟨Z1048,Z2311,Z3694,Z4156⟩,⟨Z1349,Z2653,Z3880,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1473 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),(R Z3911 u72 72)⟩,⟨Z471,Z1866,(R u127 (R u123 Z3056 123) 127),Z4013⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3495,Z4100⟩,⟨Z1132,(R u112 Z2367 112),Z3774,Z1132⟩⟩,⟨⟨(R u1 Z200 1),(R u34 (R u1 Z1669 1) 34),Z2781,(R Z3929 u76 76)⟩,⟨(R (R Z561 u76 76) u79 79),Z1903,Z3111,Z4031⟩,⟨Z937,(R Z2193 u59 59),Z3578,Z4118⟩,⟨Z1192,Z2525,Z3809,Z1192⟩⟩,⟨⟨(R u15 Z302 15),Z1751,(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),(R Z3949 u78 78)⟩,⟨(R u15 Z630 15),Z1997,(R u63 Z3266 63),Z4049⟩,⟨(R u82 Z1000 82),(R u112 Z2250 112),Z3644,Z4144⟩,⟨Z1283,Z2604,Z3860,Z1283⟩⟩,⟨⟨(R Z374 u16 16),Z1799,Z2966,Z3990⟩,⟨(R u15 Z737 15),Z2065,Z3343,Z4081⟩,⟨Z1064,(R (R Z2325 u111 111) u125 125),Z3716,Z4160⟩,⟨(R (R Z1366 u31 31) u59 59),Z2665,Z3884,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1402,Z2680,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u1 Z421 1),(R u34 Z1813 34),Z2990,Z3996⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2089,Z3434,Z4089⟩,⟨Z1072,Z2336,Z3724,Z4165⟩⟩,⟨⟨Z113,(R u96 (R u94 Z1527 94) 96),(R (R Z2747 u119 119) u125 125),(R Z3916 u72 72)⟩,⟨(R u15 Z517 15),Z1877,(R u123 Z3068 123),Z4018⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z3538,Z4106⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 (R u15 Z2398 15) 63),Z3791,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z218,(R u34 (R Z1729 u2 2) 34),Z2794,(R Z3935 u76 76)⟩,⟨(R Z587 u16 16),(R u40 (R u34 Z1916 34) 40),(R (R Z3199 u30 30) u61 61),Z4037⟩,⟨Z960,(R u123 Z2204 123),Z3593,Z4123⟩,⟨Z1242,(R u34 (R u18 Z2551 18) 34),Z3829,Z1242⟩⟩,⟨⟨(R u15 Z314 15),Z1765,(R (R Z2933 u59 59) u61 61),(R Z3956 u78 78)⟩,⟨Z663,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3319,Z4055⟩,⟨Z1032,(R Z2273 u76 76),Z3670,Z4149⟩,⟨(R u18 Z1297 18),(R (R Z2620 u55 55) u59 59),Z3868,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1414,Z2695,(R Z3901 u72 72)⟩,⟨Z429,(R u98 Z1839 98),Z3016,Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),Z2103,Z3463,Z4093⟩,⟨(R u18 Z1083 18),Z2348,Z3739,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u94 Z1535 94),Z2753,(R Z3921 u76 76)⟩,⟨(R u15 Z524 15),Z1887,(R Z3092 u59 59),Z4023⟩,⟨Z917,(R u98 Z2157 98),Z3543,Z4110⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u112 (R u80 Z2474 80) 112),Z3799,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),Z2859,(R Z3939 u76 76)⟩,⟨(R u15 Z619 15),(R u98 Z1937 98),(R u94 Z3221 94),Z4042⟩,⟨Z970,Z2226,Z3613,Z4129⟩,⟨Z1254,(R u98 (R u82 Z2577 82) 98),Z3837,Z1254⟩⟩,⟨⟨(R u15 Z320 15),Z1778,(R u123 Z2940 123),(R Z3960 u78 78)⟩,⟨(R (R Z667 u78 78) u79 79),(R u40 Z2017 40),Z3327,Z4060⟩,⟨Z1043,(R Z2300 u61 61),Z3689,Z4153⟩,⟨Z1341,(R Z2643 u119 119),Z3876,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2721 u55 55) u61 61),(R Z3906 u72 72)⟩,⟨(R u65 Z452 65),Z1856,(R u127 (R u123 Z3050 123) 127),Z4010⟩,⟨(R u82 (R u65 Z859 65) 82),Z2115,Z3488,Z4097⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u112 Z2358 112),Z3765,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z158,(R u34 (R u1 Z1663 1) 34),Z2762,(R Z3926 u76 76)⟩,⟨(R u15 Z531 15),Z1898,(R Z3096 u59 59),Z4028⟩,⟨Z934,Z2179,Z3574,Z4114⟩,⟨Z1186,Z2511,Z3805,Z1186⟩⟩,⟨⟨Z261,(R u98 Z1742 98),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3944 u78 78)⟩,⟨Z625,(R u40 Z1962 40),(R u63 Z3235 63),Z4046⟩,⟨(R u18 Z983 18),Z2233,Z3635,Z4141⟩,⟨Z1273,Z2594,Z3854,Z1273⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1791,(R u123 Z2954 123),Z3984⟩,⟨(R (R Z694 u16 16) u30 30),(R u40 Z2030 40),Z3337,Z4064⟩,⟨Z1051,Z2320,Z3697,Z4157⟩,⟨Z1355,Z2655,Z3881,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 Z1478 94),Z2732,(R Z3912 u72 72)⟩,⟨Z472,Z1867,(R u127 (R u123 Z3057 123) 127),Z4014⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2126 34),Z3496,Z4101⟩,⟨Z1141,(R u112 Z2369 112),Z3784,Z1141⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R u65 Z1689 65) 98),Z2782,(R Z3930 u76 76)⟩,⟨(R (R Z563 u76 76) u79 79),Z1905,(R (R Z3123 u92 92) u128 128),Z4032⟩,⟨Z940,(R Z2195 u59 59),Z3579,Z4119⟩,⟨Z1198,Z2537,Z3823,Z1198⟩⟩,⟨⟨(R u15 Z305 15),Z1752,(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z3950 u78 78)⟩,⟨(R u15 Z631 15),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 Z3269 63),Z4051⟩,⟨(R (R Z1021 u88 88) u92 92),(R u112 Z2254 112),Z3651,Z4145⟩,⟨Z1285,Z2610,Z3861,Z1285⟩⟩,⟨⟨Z406,(R u40 (R u34 Z1800 34) 40),Z2968,Z3992⟩,⟨(R u15 Z739 15),Z2076,Z3363,Z4082⟩,⟨Z1065,(R (R Z2326 u111 111) u125 125),Z3718,Z4161⟩,⟨(R (R Z1367 u31 31) u59 59),Z2670,Z3885,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1403,Z2690,(R Z3898 u72 72)⟩,⟨(R u1 Z423 1),(R u98 Z1827 98),Z2997,Z3997⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z2091,Z3451,Z4090⟩,⟨Z1074,Z2337,Z3735,Z4166⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u94 Z1528 94) 96),(R (R Z2748 u119 119) u125 125),(R Z3917 u72 72)⟩,⟨(R u15 Z518 15),Z1880,Z3071,Z4020⟩,⟨(R u82 Z912 82),(R u98 Z2148 98),Z3539,Z4107⟩,⟨Z1167,(R u63 Z2399 63),Z3792,Z1167⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1730 98),Z2802,(R Z3936 u76 76)⟩,⟨(R Z588 u16 16),(R u40 (R u34 Z1918 34) 40),(R (R Z3200 u30 30) u61 61),Z4038⟩,⟨Z964,(R u123 Z2210 123),Z3594,Z4126⟩,⟨Z1247,(R u34 (R u18 Z2557 18) 34),Z3830,Z1247⟩⟩,⟨⟨(R u15 Z315 15),Z1766,(R (R Z2934 u59 59) u61 61),(R Z3957 u78 78)⟩,⟨Z664,(R (R Z2010 u111 111) u119 119),Z3323,Z4057⟩,⟨Z1037,Z2276,Z3683,Z4150⟩,⟨(R u18 Z1303 18),(R u123 Z2628 123),Z3873,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1415 u32 32),Z2697,(R Z3902 u72 72)⟩,⟨(R u65 Z446 65),(R Z1850 u104 104),Z3017,Z4006⟩,⟨(R u18 (R u1 Z836 1) 18),Z2109,Z3464,Z4094⟩,⟨(R u18 Z1089 18),Z2349,Z3741,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u94 Z1539 94) 96),Z2755,(R Z3922 u76 76)⟩,⟨(R u15 Z525 15),Z1892,(R Z3093 u59 59),Z4024⟩,⟨Z922,(R u98 Z2160 98),Z3559,Z4111⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3800,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1737 98),(R u40 Z2876 40),(R Z3941 u78 78)⟩,⟨(R u15 Z620 15),(R u98 Z1948 98),(R u94 Z3222 94),Z4043⟩,⟨(R u18 Z972 18),Z2227,Z3620,Z4130⟩,⟨Z1256,(R u98 (R u82 Z2583 82) 98),Z3839,Z1256⟩⟩,⟨⟨Z342,Z1779,(R u123 Z2941 123),Z3981⟩,⟨(R (R Z668 u78 78) u79 79),(R u40 Z2018 40),Z3328,Z4061⟩,⟨Z1044,(R Z2302 u61 61),Z3690,Z4154⟩,⟨Z1343,Z2647,Z3877,Z1343⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2722 u55 55) u61 61),(R Z3907 u72 72)⟩,⟨Z455,Z1860,(R u127 (R u123 Z3051 123) 127),Z4011⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,Z3489,Z4098⟩,⟨Z1129,Z2361,Z3771,Z1129⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1666 1) 34),Z2767,(R Z3927 u76 76)⟩,⟨Z536,Z1900,(R u123 Z3100 123),Z4029⟩,⟨Z935,Z2185,Z3575,Z4116⟩,⟨Z1188,Z2512,Z3806,Z1188⟩⟩,⟨⟨Z262,(R u98 (R Z1745 u66 66) 98),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3945 u78 78)⟩,⟨Z627,Z1971,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4047⟩,⟨(R u18 Z985 18),Z2239,Z3639,Z4142⟩,⟨Z1280,Z2597,Z3858,Z1280⟩⟩,⟨⟨Z365,Z1794,(R Z2963 u125 125),Z3985⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u40 Z2032 40) u48 48),Z3339,Z4079⟩,⟨Z1058,(R (R Z2323 u111 111) u125 125),Z3704,Z4158⟩,⟨(R (R Z1363 u31 31) u59 59),Z2656,Z3882,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u94 Z1479 94),Z2733,(R Z3913 u72 72)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1872,(R u127 (R u123 Z3061 123) 127),Z4015⟩,⟨(R u82 Z902 82),(R u34 Z2128 34),Z3500,Z4102⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2380 u78 78),Z3786,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 (R u65 Z1692 65) 98),Z2783,(R Z3932 u76 76)⟩,⟨Z568,(R u40 (R u34 Z1906 34) 40),Z3177,Z4033⟩,⟨Z948,(R Z2196 u59 59),Z3582,Z4120⟩,⟨Z1235,Z2538,Z3826,Z1235⟩⟩,⟨⟨(R u15 Z308 15),Z1754,Z2912,(R Z3951 u78 78)⟩,⟨(R u15 Z632 15),(R (R Z2006 u104 104) u111 111),(R (R Z3290 u32 32) u48 48),Z4052⟩,⟨Z1023,(R u112 Z2255 112),Z3661,Z4146⟩,⟨Z1286,(R (R Z2615 u55 55) u59 59),Z3862,Z1286⟩⟩,⟨⟨(R u1 Z414 1),(R u34 Z1801 34),Z2972,Z3993⟩,⟨(R u15 Z742 15),Z2077,Z3397,Z4083⟩,⟨Z1069,(R (R Z2328 u111 111) u125 125),Z3719,Z4162⟩,⟨(R (R Z1388 u92 92) u95 95),Z2673,Z3886,(R (R Z1388 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1404,Z2691,(R Z3899 u72 72)⟩,⟨(R u1 Z424 1),(R u98 Z1828 98),Z3010,Z3998⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z2096,Z3452,Z4091⟩,⟨(R u18 Z1077 18),Z2338,Z3737,Z4167⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u94 Z1530 94) 96),(R (R Z2750 u119 119) u125 125),(R (R Z3918 u76 76) u78 78)⟩,⟨(R u15 Z519 15),Z1881,Z3082,Z4021⟩,⟨(R u82 Z914 82),(R u98 Z2151 98),Z3540,Z4108⟩,⟨(R (R Z1176 u88 88) u95 95),(R u63 (R u15 Z2401 15) 63),Z3793,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1731 98),Z2804,(R Z3937 u76 76)⟩,⟨(R Z590 u16 16),(R u34 Z1922 34),(R (R Z3201 u30 30) u61 61),Z4039⟩,⟨Z966,(R Z2218 u111 111),Z3595,Z4127⟩,⟨Z1248,(R u34 (R u18 Z2560 18) 34),Z3833,Z1248⟩⟩,⟨⟨(R u15 Z317 15),Z1768,(R (R Z2935 u59 59) u61 61),(R Z3958 u78 78)⟩,⟨(R (R Z665 u78 78) u79 79),(R u40 Z2014 40),Z3324,Z4058⟩,⟨Z1038,(R Z2297 u61 61),Z3684,Z4151⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2630,Z3874,(R u94 (R u82 Z1319 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1447,Z2700,(R Z3904 u72 72)⟩,⟨(R u65 Z449 65),Z1852,(R u127 (R u123 Z3045 123) 127),Z4008⟩,⟨(R u18 (R u1 Z838 1) 18),Z2111,Z3465,Z4095⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u112 Z2356 112),Z3756,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z141,(R u96 (R u94 Z1541 94) 96),Z2756,(R Z3923 u76 76)⟩,⟨(R u15 Z529 15),Z1893,(R Z3094 u59 59),Z4026⟩,⟨Z924,Z2170,Z3560,Z4112⟩,⟨(R (R Z1181 u95 95) u119 119),Z2488,Z3801,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1739 98),Z2877,(R Z3942 u78 78)⟩,⟨(R u15 Z621 15),Z1958,(R u94 Z3223 94),Z4044⟩,⟨(R u18 Z974 18),Z2231,Z3632,Z4131⟩,⟨Z1260,(R u98 (R u82 Z2586 82) 98),Z3840,Z1260⟩⟩,⟨⟨Z345,Z1789,(R u123 Z2952 123),Z3982⟩,⟨(R (R Z692 u16 16) u30 30),(R u40 Z2021 40),Z3333,Z4062⟩,⟨Z1046,Z2307,Z3691,Z4155⟩,⟨Z1344,Z2652,Z3879,Z1344⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R Z3908 u72 72)⟩,⟨Z460,Z1862,(R u127 (R u123 Z3055 123) 127),Z4012⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2119 34),Z3493,Z4099⟩,⟨Z1130,Z2363,Z3773,Z1130⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 (R u1 Z1668 1) 34),Z2768,(R Z3928 u76 76)⟩,⟨(R (R Z559 u76 76) u79 79),Z1901,(R u123 Z3105 123),Z4030⟩,⟨Z936,(R Z2191 u59 59),Z3577,Z4117⟩,⟨Z1189,Z2513,Z3808,Z1189⟩⟩,⟨⟨Z300,Z1746,(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),(R Z3948 u78 78)⟩,⟨Z628,(R Z1984 u55 55),(R u63 Z3265 63),Z4048⟩,⟨(R u82 Z999 82),Z2243,Z3641,Z4143⟩,⟨Z1282,Z2598,Z3859,Z1282⟩⟩,⟨⟨(R u40 Z366 40),Z1796,Z2965,Z3986⟩,⟨(R u15 Z735 15),Z2064,Z3341,Z4080⟩,⟨Z1063,(R Z2324 u111 111),Z3706,Z4159⟩,⟨(R (R Z1364 u31 31) u59 59),Z2664,Z3883,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u94 Z1481 94),Z2736,(R Z3914 u72 72)⟩,⟨Z512,Z1874,(R u127 (R u123 Z3062 123) 127),Z4016⟩,⟨(R u82 Z906 82),(R u34 Z2131 34),Z3524,Z4103⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2394 63),Z3787,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R u65 Z1694 65) 98),Z2787,(R Z3933 u76 76)⟩,⟨Z573,(R u34 Z1910 34),Z3188,Z4034⟩,⟨Z949,Z2198,Z3589,Z4121⟩,⟨Z1236,Z2539,Z3827,Z1236⟩⟩,⟨⟨(R u15 Z309 15),Z1763,Z2921,(R Z3954 u78 78)⟩,⟨(R u15 Z633 15),(R (R Z2007 u104 104) u119 119),Z3317,Z4053⟩,⟨Z1025,(R u112 Z2261 112),Z3665,Z4147⟩,⟨Z1288,(R (R Z2616 u55 55) u59 59),Z3864,Z1288⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1802 34),Z2977,Z3994⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z2083,Z3405,Z4084⟩,⟨Z1070,Z2329,Z3721,Z4163⟩,⟨Z1397,Z2678,Z3891,Z1397⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
