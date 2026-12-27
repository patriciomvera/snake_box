import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (lf 35736342732817) (lf 811075) (lf 1941733)) (node (node (lf 112710479126669) (lf 95668115193886) (lf 112710479126669) (lf 112710479126669)) (lf 11879653513) (lf 1053955576194228362) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 15704342595) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 63227623530515) (lf 3522833)) (node (lf 119309428007061) (lf 3825623063) (lf 119311374647496) (lf 3211591))) (node (node (node (lf 2617368583) (lf 86871082516496) (lf 2617368583) (lf 2617368583)) (lf 106113677893777) (lf 5839052807) (lf 132506789159081)) (node (node (lf 43432789794823) (lf 12885426211) (lf 43432789794823) (lf 43432789794823)) (lf 102816082665643) (lf 15906611405) (lf 2007157)) (node (node (lf 12013723795) (lf 14630559834) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 1744981) (lf 3178785)) (node (lf 32437673615371) (lf 35737953542169) (lf 14765744330) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 86871619387416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384611) (lf 7047028745) (lf 129758144315562)) (node (node (lf 113811198697611) (lf 105564793733166) (lf 113811198697611) (lf 113811198697611)) (lf 4094009387) (lf 114363102478534) (lf 206715971371064)) (node (lf 2080579607) (lf 1466419) (lf 9003002018649834406036) (lf 3211569)) (node (lf 120957017759884) (lf 1414162721943142426) (lf 14832738461) (lf 3162467))) (node (node (node (lf 5033287691) (lf 10469269532) (lf 5033287691) (lf 5033287691)) (lf 319495) (lf 50033081278475) (lf 8855504637150434525356)) (node (node (lf 82209907429028706310520840) (lf 15369453626) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 25841409253391) (lf 101553901283135817486237712) (lf 3293443)) (node (lf 118208171532435) (lf 1482805) (lf 972895731106496662) (lf 3277117)) (node (lf 87971601760398) (lf 35738221944865) (lf 1585318752055656528) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 2214797329) (lf 1679561) (lf 196819561496646)) (node (node (lf 1171471) (lf 113260301500446) (lf 1171471) (lf 1171471)) (lf 8560118009301034123400) (lf 7315497035) (lf 1666395641519816786)) (node (node (lf 1204243) (lf 119860592590926) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 102157552558725185994768402) (lf 3293463)) (node (lf 7969822186296669536392) (lf 170428060811302) (lf 51133398278219) (lf 3342667))) (node (node (node (lf 4765048839) (lf 102264245534736) (lf 4765048839) (lf 4765048839)) (lf 864779649745649808) (lf 118210990497927) (lf 59930564976683)) (node (node (lf 81605370723237347941498886) (lf 14362001443) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 129205167038635) (lf 44535523139655) (lf 16443662549)) (node (node (lf 15944596496403) (lf 133055537627226) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607919) (lf 6241853525) (lf 3309861)) (node (lf 50031738707979) (lf 106115288604825) (lf 6241869909) (lf 3539287))) (node (node (node (lf 110511187370119) (lf 102264782405656) (lf 110511187370119) (lf 110511187370119)) (lf 1482921) (lf 13490512009) (lf 62129722712109)) (node (node (lf 113811198828687) (lf 119858445107246) (lf 113811198828687) (lf 113811198828687)) (lf 7315267629) (lf 113813011087502) (lf 1999084)) (node (lf 47830836371475) (lf 63225475784723) (lf 47834326425623) (lf 3359031)) (node (lf 18144022454295) (lf 12550815914) (lf 778319) (lf 3424615))) (node (node (node (lf 9597722763) (lf 105563585773596) (lf 9597722763) (lf 9597722763)) (lf 1384489) (lf 99740291233316286277107722) (lf 62129454063665)) (node (node (lf 79724190736521) (lf 12885450816) (lf 79724190736521) (lf 79724190736521)) (lf 1360112928808026126) (lf 114912858284177) (lf 3449251)) (node (lf 963857191810515078) (lf 4094107701) (lf 5973401673) (lf 3440961)) (node (lf 18144022470673) (lf 1441187618913386528) (lf 1585317652275527712) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 1876181) (lf 1908841)) (node (node (lf 25839664226311) (lf 15369224222) (lf 25839664226311) (lf 25839664226311)) (lf 58827831877675) (lf 7315628109) (lf 16443662563)) (node (node (lf 3422740499) (lf 131955220676686) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 118211795902611) (lf 3244315)) (node (lf 17044376608779) (lf 1515577) (lf 12765570287955625001034) (lf 3490127))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 1646665) (lf 1630362445917274154)) (node (node (lf 87420906365063) (lf 1876131) (lf 87420906365063) (lf 87420906365063)) (lf 129205167022219) (lf 12322848423588720623686) (lf 1990871)) (node (node (lf 117108257235091) (lf 16108003440) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833297) (lf 7852433429) (lf 3309867)) (node (lf 51131384569883) (lf 1531963) (lf 6241755165) (lf 3244381))) (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 1876149) (lf 15638143177) (lf 16175177963)) (node (node (lf 7600842271574581174406) (lf 131953073193006) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906218155) (lf 7583965263) (lf 16376496348)) (node (lf 5838725143) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3506487)) (node (lf 10551960966121102983190) (lf 33539064504349) (lf 6376087583) (lf 3359083))) (node (node (node (lf 13624270987) (lf 119857237147676) (lf 13624270987) (lf 13624270987)) (lf 7046832169) (lf 120410282221707) (lf 1657386792259289136)) (node (node (lf 97317584773263) (lf 12885729344) (lf 97317584773263) (lf 97317584773263)) (lf 96768768688294) (lf 1080978823360118984) (lf 3383707)) (node (lf 48932092911641) (lf 12416622771) (lf 5973401625) (lf 3547567)) (node (lf 35736342749209) (lf 12953518256) (lf 128658163130530) (lf 3391859)))) (node (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (lf 106113677910169) (lf 5839069255) (lf 860233)) (node (node (lf 25840603750411) (lf 11677319203) (lf 25840603750411) (lf 25840603750411)) (lf 58827831861259) (lf 13758980237) (lf 16309313747)) (node (node (lf 5570453523) (lf 15369683030) (lf 5570453523) (lf 5570453523)) (lf 91882494649641645356941328) (lf 133605361344659) (lf 3440927)) (node (lf 32437539397643) (lf 4362543129) (lf 121510733439179) (lf 3277139))) (node (node (node (lf 13355835527) (lf 128652524994576) (lf 13355835527) (lf 13355835527)) (lf 1466531) (lf 5973352521) (lf 130307900137643)) (node (node (lf 113810124972175) (lf 16107462768) (lf 113810124972175) (lf 113810124972175)) (lf 8633913990596238000266) (lf 114912858300615) (lf 7852466233)) (node (node (lf 954862087250813074) (lf 133056611369066) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607889) (lf 14832836821) (lf 3457327)) (node (lf 121506572181645) (lf 32439015923739) (lf 14832853197) (lf 3473761))) (node (node (node (lf 1006739467) (lf 128653061865496) (lf 1006739467) (lf 1006739467)) (lf 335911) (lf 1663051) (lf 15906726061)) (node (node (lf 44532435656719) (lf 113262180548666) (lf 44532435656719) (lf 44532435656719)) (lf 1062946280693907596) (lf 5436448785) (lf 3195139)) (node (lf 118207768879251) (lf 133603213598867) (lf 14430134471) (lf 3506491)) (node (lf 87971601760398) (lf 11658617006051033448476) (lf 6241853521) (lf 3178861))) (node (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (lf 12416524455) (lf 129206509461643) (lf 132506990739632)) (node (node (lf 114908697043081) (lf 133053792796736) (lf 114908697043081) (lf 114908697043081)) (lf 1450033) (lf 1080978823225868432) (lf 3211535)) (node (lf 101715094462613) (lf 16443187381) (lf 5973286937) (lf 3260741)) (node (lf 4362346527) (lf 106115221553312) (lf 893029) (lf 3342709))))) (node (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (lf 2214830097) (lf 630857) (lf 2007269)) (node (node (lf 112711552966797) (lf 102265185058846) (lf 112711552966797) (lf 112711552966797)) (lf 15637815465) (lf 1053962173263995018) (lf 64329148555315)) (node (node (lf 7674638256168252850316) (lf 16107044931) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 63228026216531) (lf 3178773)) (node (lf 6789122479188201341064) (lf 3825524759) (lf 119311374549144) (lf 3342663))) (node (node (node (lf 4764852231) (lf 9663963152) (lf 4764852231) (lf 4764852231)) (lf 106113677861009) (lf 98530627489893313900199942) (lf 131957033566376)) (node (node (lf 43433863536647) (lf 12886237248) (lf 43433863536647) (lf 43433863536647)) (lf 96218878664843) (lf 15906480269) (lf 7852679253)) (node (node (lf 14161207443) (lf 15369715802) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 5973385299) (lf 3178789)) (node (lf 50029859659787) (lf 35737953443865) (lf 120960977617098) (lf 3424599))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 14027399367) (lf 129207784521898)) (node (node (lf 96217938911367) (lf 11677491246) (lf 96217938911367) (lf 96217938911367)) (lf 7315234859) (lf 936862535504150670) (lf 206715166064696)) (node (lf 47830836387863) (lf 3959857203) (lf 1761367) (lf 3162419)) (node (lf 120956816359564) (lf 12550815914) (lf 995415378645057692) (lf 3309923))) (node (node (node (lf 2885902347) (lf 10940022812) (lf 2885902347) (lf 2885902347)) (lf 96218610196615) (lf 58829174300683) (lf 1974385)) (node (node (lf 82209907429036952849072140) (lf 128655343566906) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360113478899417126) (lf 132505178595533) (lf 3326211)) (node (lf 118208171532423) (lf 3825639475) (lf 1777753) (lf 3309885)) (node (lf 10671538318) (lf 35737953509409) (lf 1585318752055656480) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 4362346521) (lf 1745097) (lf 196819561496614)) (node (node (lf 17043571204107) (lf 117658348077086) (lf 17043571204107) (lf 17043571204107)) (lf 1400875) (lf 5167996941) (lf 1666395641519816754)) (node (node (lf 1812111379) (lf 13825253454) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 3375385)) (node (lf 7969822190145161576584) (lf 170428060811286) (lf 51133398278171) (lf 3359055))) (node (node (node (lf 79187223900077411688054791) (lf 105562780467216) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 864779649611399312) (lf 118211393151111) (lf 58830516477995)) (node (node (lf 87420906365067) (lf 14362632278) (lf 87420906365067) (lf 87420906365067)) (lf 102816082649227) (lf 44535523139599) (lf 16443662517)) (node (node (lf 46732801187861) (lf 15704342629) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849681) (lf 7852466261) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 105565532881064) (lf 6241869901) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 1876137) (lf 14564335817) (lf 59930564993069)) (node (node (lf 6420178585566483398790) (lf 11677769774) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315365933) (lf 1712209) (lf 1999068)) (node (lf 5838659603) (lf 3959840787) (lf 12617996333166656897094) (lf 3408183)) (node (lf 18144022454287) (lf 35738222026805) (lf 778271) (lf 3457383))) (node (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (lf 3288670247) (lf 120410416455883) (lf 1657386792527921232)) (node (node (lf 97316511015053) (lf 113262583201856) (lf 97316511015053) (lf 97316511015053)) (lf 97318524510351) (lf 132505178595473) (lf 3482023)) (node (lf 1253401) (lf 7852204085) (lf 729175) (lf 3473729)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 1859683) (lf 3506545)))) (node (node (node (node (lf 89070240874630) (lf 3408255) (lf 89070240874630) (lf 89070240874630)) (lf 88521357631633) (lf 125358554317000) (lf 925801)) (node (node (lf 25840603766799) (lf 128653464518686) (lf 25840603766799) (lf 25840603766799)) (lf 32438747488267) (lf 14027432139) (lf 16443662547)) (node (node (lf 5570224147) (lf 133054732320846) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 133605361361107) (lf 3490077)) (node (lf 32437673631771) (lf 4362543157) (lf 12765570287955625000986) (lf 3539279))) (node (node (node (lf 13355786375) (lf 119856431841296) (lf 13355786375) (lf 13355786375)) (lf 811043) (lf 5436416071) (lf 1630361895557480490)) (node (node (lf 96216999387271) (lf 15704342563) (lf 96216999387271) (lf 96216999387271)) (lf 6862972516324592599178) (lf 12322848423588720623630) (lf 1982678)) (node (node (lf 117108525670547) (lf 16241279077) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 14832804051) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 33539064487979) (lf 12839352759550854397980) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 119856968712216) (lf 900812294115631238) (lf 900812294115631238)) (lf 1026919682631073954) (lf 14564270217) (lf 132507057873101)) (node (node (lf 7600842271574514024582) (lf 133052584837166) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11879686285) (lf 5436465169) (lf 3129438)) (node (lf 5838659591) (lf 102816485367955) (lf 14564384979) (lf 3522871)) (node (lf 10551960966121102983182) (lf 33539064438813) (lf 6376054863) (lf 3391851))) (node (node (node (lf 13624500363) (lf 10469810204) (lf 13624500363) (lf 13624500363)) (lf 7046897705) (lf 129206375243915) (lf 13577312604388730732592)) (node (node (lf 114909770817679) (lf 15369502784) (lf 114909770817679) (lf 114909770817679)) (lf 96768768688270) (lf 941365585509941392) (lf 3522823)) (node (lf 84628054252200188107210772) (lf 12148170901) (lf 729173) (lf 3178821)) (node (lf 2214846489) (lf 12953518240) (lf 133056209641634) (lf 3424627)))) (node (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 106113677910161) (lf 5839118407) (lf 860201)) (node (node (lf 43432789794827) (lf 11678277678) (lf 43432789794827) (lf 43432789794827)) (lf 90067113590792198824411146) (lf 14832771277) (lf 16309313715)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 981902380739747986) (lf 3473695)) (node (lf 50031738724379) (lf 532537) (lf 120960977617098) (lf 3293523))) (node (node (node (lf 11208417415) (lf 131951059927056) (lf 11208417415) (lf 11208417415)) (lf 1859747) (lf 7047094345) (lf 129207851638955)) (node (node (lf 113811198713999) (lf 16241279011) (lf 113811198713999) (lf 113811198713999)) (lf 8633913991695749628042) (lf 114912858300559) (lf 7047159865)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 7084346957107568115856) (lf 16443449557) (lf 3506479)) (node (lf 87971467526284) (lf 1414163272303001642) (lf 121510733389981) (lf 3490145))) (node (node (node (lf 2885787659) (lf 131951596797976) (lf 2885787659) (lf 2885787659)) (lf 3154436103) (lf 50033081294923) (lf 16175177933)) (node (node (lf 44533509398543) (lf 117660227125306) (lf 44533509398543) (lf 44533509398543)) (lf 1433647) (lf 7583965257) (lf 3227907)) (node (lf 87421443301511) (lf 1089973376486105250) (lf 118211661586583) (lf 3522875)) (node (lf 87971601760398) (lf 11658630518499183001628) (lf 6241853473) (lf 3244397))) (node (node (node (lf 95118293049483) (lf 133051376877596) (lf 95118293049483) (lf 95118293049483)) (lf 11342766217) (lf 129207314768011) (lf 132506990543024)) (node (node (lf 114910844690577) (lf 13825065027) (lf 114910844690577) (lf 114910844690577)) (lf 35737416622125) (lf 1728595) (lf 3244303)) (node (lf 119307280507029) (lf 16443154581) (lf 729113) (lf 3293509)) (node (lf 18143888220177) (lf 581699) (lf 958565) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506553) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4362346525) (lf 696397) (lf 7047241767)) (node (node (lf 918828891648401546) (lf 105563719991326) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416524425) (lf 5436448843) (lf 64329148424243)) (node (node (lf 7674638256168252850312) (lf 16241279043) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 50033618214931) (lf 3277077)) (node (lf 7969714099905612644488) (lf 3422871575) (lf 119311240331416) (lf 3162443))) (node (node (node (lf 2617434119) (lf 10939924496) (lf 2617434119) (lf 2617434119)) (lf 725166411895472272) (lf 118211393167559) (lf 128108407095464)) (node (node (lf 43433863667727) (lf 13825064995) (lf 43433863667727) (lf 43433863667727)) (lf 129204361732267) (lf 8707854109071898132620) (lf 7852679221)) (node (node (lf 14161436819) (lf 128657491050586) (lf 14161436819) (lf 14161436819)) (lf 132503030849705) (lf 6241820755) (lf 3195173)) (node (lf 50031738740763) (lf 4362543129) (lf 14698561738) (lf 3473751))) (node (node (node (lf 9740205152083657170950) (lf 10939990040) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1482915) (lf 14564270279) (lf 1941613)) (node (node (lf 113810124955783) (lf 113261375242286) (lf 113810124955783) (lf 113810124955783)) (lf 4094042157) (lf 114363102478478) (lf 16443613405)) (node (lf 5838675991) (lf 7717953587) (lf 48934106587159) (lf 3277107)) (node (lf 990879889489035404) (lf 1532082) (lf 778331) (lf 3342691))) (node (node (node (lf 5033385995) (lf 95667980976156) (lf 5033385995) (lf 5033385995)) (lf 95668787273890) (lf 58829979607051) (lf 62129722695761)) (node (node (lf 82209907429036952849072136) (lf 131953878499386) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899417102) (lf 114912858316945) (lf 3350935)) (node (lf 711652314142883974) (lf 4094074931) (lf 5973401685) (lf 3350935)) (node (lf 1318945) (lf 1441187618913452080) (lf 1585318752055590944) (lf 3441009)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (lf 4362346513) (lf 1745101) (lf 196819561267238)) (node (node (lf 25839664226315) (lf 119857371365406) (lf 25839664226315) (lf 25839664226315)) (lf 32438747504683) (lf 6241787981) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 15369617486) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 102158438020455122562727954) (lf 3490073)) (node (lf 7969822190145161560200) (lf 170428060712982) (lf 51133398212635) (lf 3440975))) (node (node (node (lf 9597689991) (lf 9664225296) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 113263121064070) (lf 1630362445917470794)) (node (node (lf 96216999387275) (lf 14630469667) (lf 96216999387275) (lf 96216999387275)) (lf 129205167055019) (lf 44535523106831) (lf 16443416757)) (node (node (lf 10182981059645553156114) (lf 15705350250) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 106114751766673) (lf 7852499029) (lf 3162411)) (node (lf 1286173) (lf 105565532881048) (lf 6241869853) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 1482925) (lf 15638077641) (lf 13429720636300764741676)) (node (node (lf 7600842263877932630150) (lf 15369355310) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7315234829) (lf 5436465229) (lf 1933532)) (node (lf 2080563207) (lf 7718002739) (lf 12617996333166656897046) (lf 3424567)) (node (lf 18144022421519) (lf 35738222026797) (lf 6376087639) (lf 3506535))) (node (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (lf 3825541159) (lf 129206509478091) (lf 1657386792527921200)) (node (node (lf 114908697059469) (lf 117660629778496) (lf 114908697059469) (lf 114908697059469)) (lf 96218744414351) (lf 132505178579089) (lf 3514795)) (node (lf 48929945346057) (lf 7852236853) (lf 5973401625) (lf 3506497)) (node (lf 2214846493) (lf 106115288670369) (lf 7718396003) (lf 3539313)))) (node (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 106113677910173) (lf 1630279) (lf 7584161865)) (node (node (lf 43432789811215) (lf 131951999451166) (lf 43432789811215) (lf 43432789811215)) (lf 58827831894059) (lf 14832738507) (lf 16443662515)) (node (node (lf 3422773267) (lf 119861129461846) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 133605361377491) (lf 3359007)) (node (lf 50029859676187) (lf 466997) (lf 12765570287955624935450) (lf 3211601))) (node (node (node (lf 10134610055) (lf 9664503824) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 5973286983) (lf 130307900334283)) (node (node (lf 113809185431687) (lf 15704809578) (lf 113809185431687) (lf 113809185431687)) (lf 8633913991695816810658) (lf 12322848423588720590862) (lf 7852597337)) (node (node (lf 99516339658901) (lf 16242221170) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 16443416787) (lf 3408175)) (node (lf 85837127663781805736230924) (lf 33539064487963) (lf 14832853205) (lf 3375457))) (node (node (node (lf 900812294652502150) (lf 10201374744) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 15638012041) (lf 132507057873069)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 62127843434513) (lf 3162371)) (node (lf 84023517438318590189256710) (lf 133603213615283) (lf 14564384967) (lf 3359035)) (node (lf 10551960966121102950414) (lf 35738221977629) (lf 6376054815) (lf 3441003))) (node (node (node (lf 909820592747806859) (lf 15369207836) (lf 909820592747806859) (lf 909820592747806859)) (lf 7046766601) (lf 129207314800843) (lf 132507057660081)) (node (node (lf 114910844559503) (lf 128655746220096) (lf 114910844559503) (lf 114910844559503)) (lf 96768768655502) (lf 1080978823360118928) (lf 3326217)) (node (lf 84628054252200188107210760) (lf 16443154611) (lf 5973385241) (lf 3195205)) (node (lf 35736342749201) (lf 12953452704) (lf 827491) (lf 3178869)))) (node (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 88521223381137) (lf 47834057990151) (lf 7584161865)) (node (node (lf 43433863536651) (lf 12482723875) (lf 43433863536651) (lf 43433863536651)) (lf 90068884478223274941366282) (lf 15906513101) (lf 16309182643)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 97318524526737) (lf 1089988771796639890) (lf 3490079)) (node (lf 32437673615379) (lf 466985) (lf 120960977617098) (lf 3342675))) (node (node (node (lf 13355901063) (lf 133050571571216) (lf 13355901063) (lf 13355901063)) (lf 434221) (lf 5436416009) (lf 129758144512202)) (node (node (lf 96217938911371) (lf 16241680498) (lf 96217938911371) (lf 96217938911371)) (lf 1417261) (lf 114912858267791) (lf 206715971502168)) (node (lf 1237015) (lf 8855301943827497320616) (lf 16443482325) (lf 3522863)) (node (lf 990879889489035404) (lf 1414163272303001626) (lf 14832853149) (lf 3514795))) (node (node (node (lf 1812062219) (lf 133051108442136) (lf 1812062219) (lf 1812062219)) (lf 385063) (lf 58829174317131) (lf 16175177901)) (node (node (lf 44533509398537) (lf 119859250413626) (lf 44533509398537) (lf 44533509398537)) (lf 26941189349391) (lf 5436416017) (lf 3260675)) (node (lf 118208171548823) (lf 1089970077883973778) (lf 14430134423) (lf 3178813)) (node (lf 10738720918) (lf 1581121) (lf 6241787937) (lf 3309933))) (node (node (node (lf 112710479093899) (lf 10603487262) (lf 112710479093899) (lf 112710479093899)) (lf 15637749927) (lf 1053962173398221003) (lf 132506722107568)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189365777) (lf 50033618231379) (lf 3375377)) (node (lf 101715094462601) (lf 1098979476296319124) (lf 119311441764505) (lf 3342661)) (node (lf 35736342732825) (lf 614467) (lf 1876195) (lf 3375481))))) (node (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (lf 35736342700049) (lf 11953940565911115726914) (lf 7047012391)) (node (node (lf 918828892453707914) (lf 10603749406) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637881001) (lf 6241755211) (lf 63228563054643)) (node (node (lf 7674638256168252833928) (lf 117661569302606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 63228026183699) (lf 3162391)) (node (lf 7969822190145161576596) (lf 1396146674166186006) (lf 1794139) (lf 3244363))) (node (node (node (lf 4764917767) (lf 95667175669776) (lf 4764917767) (lf 4764917767)) (lf 864779649745649816) (lf 113812943986823) (lf 1925227)) (node (node (lf 81605370651179753903570950) (lf 13825761358) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 102815948431499) (lf 1695823) (lf 13724904574675183108148)) (node (node (lf 945853788350218387) (lf 131956025983066) (lf 945853788350218387) (lf 945853788350218387)) (lf 106114751783057) (lf 7852433491) (lf 3260709)) (node (lf 50031738707987) (lf 106115288703129) (lf 1810525) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 95667712540696) (lf 84122371432583) (lf 84122371432583)) (lf 1417385) (lf 15638012103) (lf 62129722712141)) (node (node (lf 113811198697607) (lf 117659421818926) (lf 113811198697607) (lf 113811198697607)) (lf 3288702989) (lf 114363102445710) (lf 16376496348)) (node (lf 2080563219) (lf 63225878454323) (lf 48934106488855) (lf 3309875)) (node (lf 1302559) (lf 1532074) (lf 778327) (lf 3359079))) (node (node (node (lf 5033517067) (lf 102265050841116) (lf 5033517067) (lf 5033517067)) (lf 92370185240710) (lf 99740291179273090748661770) (lf 62129722695729)) (node (node (lf 82209907429036952849055752) (lf 133053390143546) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1360113478899384334) (lf 132505178595529) (lf 3416479)) (node (lf 963853893275631750) (lf 7852171315) (lf 5973401685) (lf 3375425)) (node (lf 18144022470681) (lf 1441187618913452064) (lf 1585318751787155488) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (lf 87045020344130017658339344) (lf 1876173) (lf 196819158614054)) (node (node (lf 17043571204103) (lf 10604027934) (lf 17043571204103) (lf 17043571204103)) (lf 58827026571307) (lf 7315529805) (lf 1666395090623021106)) (node (node (lf 1812127763) (lf 128656685744206) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 120410953392339) (lf 3522841)) (node (lf 17044376608787) (lf 170427658059798) (lf 50033349713947) (lf 3457359))) (node (node (node (lf 10134560903) (lf 113259361976336) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 117661167575174) (lf 1630362445917470762)) (node (node (lf 113809185431691) (lf 14631067738) (lf 113809185431691) (lf 113809185431691)) (lf 129204361715851) (lf 43435743043599) (lf 1103514964915290292)) (node (node (lf 86321931657363) (lf 16107044965) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 6241820693) (lf 3260715)) (node (lf 33537319477275) (lf 101716906541208) (lf 6241820701) (lf 3490139))) (node (node (node (lf 110512261177481) (lf 113259898847256) (lf 110512261177481) (lf 110512261177481)) (lf 1876141) (lf 14027399305) (lf 13429734148748914294828)) (node (node (lf 7600842271574581174410) (lf 128654538260526) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879686315) (lf 5436465225) (lf 16376496348)) (node (lf 47830836371463) (lf 7717937171) (lf 12617996333166656798742) (lf 3473719)) (node (lf 17044242358287) (lf 35738222026781) (lf 6376087631) (lf 3539303))) (node (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (lf 3825606697) (lf 129207314784459) (lf 1657386792527724592)) (node (node (lf 88520417992841) (lf 119859653066816) (lf 88520417992841) (lf 88520417992841)) (lf 792729753094504590) (lf 132505178546321) (lf 3547567)) (node (lf 48932092846103) (lf 7852171285) (lf 5973401673) (lf 3522881)) (node (lf 18144022437905) (lf 106115221553312) (lf 106994141370980030466244642) (lf 3359091)))) (node (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (lf 88521357598865) (lf 5302198343) (lf 7584161833)) (node (node (lf 43433863553039) (lf 133051511095326) (lf 43433863553039) (lf 43433863553039)) (lf 58827026554891) (lf 15906480331) (lf 134706483585203)) (node (node (lf 5570256915) (lf 14362124374) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 120410953375891) (lf 3408159)) (node (lf 32437539397651) (lf 4362543145) (lf 12765570287405265141786) (lf 3162451))) (node (node (node (lf 11208351879) (lf 15369109520) (lf 11208351879) (lf 11208351879)) (lf 1400995) (lf 7047028807) (lf 130307900334251)) (node (node (lf 96217938927759) (lf 16107044899) (lf 96217938927759) (lf 96217938927759)) (lf 8633859947400709554314) (lf 12322848423038629232654) (lf 7852597305)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 14295916693) (lf 3440943)) (node (lf 121506840682645) (lf 33539064422427) (lf 121510733455517) (lf 3440993))) (node (node (node (lf 1138699) (lf 15369175064) (lf 1138699) (lf 1138699)) (lf 3154452519) (lf 8560262142083443769480) (lf 15906726093)) (node (node (lf 26940249612303) (lf 12482797626) (lf 26940249612303) (lf 26940249612303)) (lf 15906218125) (lf 7583965261) (lf 3187075)) (node (lf 87421443301523) (lf 133602810945683) (lf 119311441649815) (lf 3391803)) (node (lf 10551960965571011592206) (lf 35738221912093) (lf 6375989279) (lf 3457387))) (node (node (node (lf 9887797121270329483274) (lf 128653330300956) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879653543) (lf 120410416439435) (lf 132506990739664)) (node (node (lf 97316510998665) (lf 131954281152576) (lf 97316510998665) (lf 97316510998665)) (lf 96218677297294) (lf 1080978823360086160) (lf 3178765)) (node (lf 84122774184073) (lf 12416622741) (lf 729161) (lf 3227973)) (node (lf 2214846481) (lf 106115221553312) (lf 860261) (lf 3309941)))) (node (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 106113677893785) (lf 5302181895) (lf 7584161833)) (node (node (lf 25840603750407) (lf 12483584058) (lf 25840603750407) (lf 25840603750407)) (lf 90068884532266470469812234) (lf 14027432077) (lf 1099011914909499570)) (node (node (lf 14161191059) (lf 133055269191766) (lf 14161191059) (lf 14161191059)) (lf 132503030849709) (lf 1089990970819895442) (lf 3522847)) (node (lf 50029859659795) (lf 466969) (lf 14765744338) (lf 3359063))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 10773348927599370633250) (lf 7047159881) (lf 129758144512170)) (node (node (lf 113810124955787) (lf 102266258800686) (lf 113810124955787) (lf 113810124955787)) (lf 3288703019) (lf 113813078204559) (lf 206715971502136)) (node (lf 1677910035) (lf 8855234388183685070992) (lf 14832803989) (lf 3178801)) (node (lf 120957017759892) (lf 1414163272302936090) (lf 14832803997) (lf 3539297))) (node (node (node (lf 2885804043) (lf 86871887822876) (lf 2885804043) (lf 2885804043)) (lf 3154436103) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 82208726765350394861289480) (lf 12483076154) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 26941189316623) (lf 7583965201) (lf 3285391)) (node (lf 118207768879239) (lf 1089973376418857106) (lf 14430036119) (lf 3244349)) (node (lf 10738720910) (lf 35738222010417) (lf 5973352481) (lf 3342701))) (node (node (node (lf 95118293082253) (lf 10940039198) (lf 95118293082253) (lf 95118293082253)) (lf 12416589993) (lf 981897982156300426) (lf 1085497268139327664)) (node (node (lf 7674566190327676371080) (lf 14630469699) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688749) (lf 63228026200147) (lf 3490065)) (node (lf 119307280490633) (lf 3825623079) (lf 119311441666201) (lf 3162439)) (node (lf 2214830105) (lf 680003) (lf 1908965) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230249ec5f90c99 0x20aa49fc30b062a 0x24fe49f88270612 0x13444a0c5c90961) (w 0x8b4119860a9287 0x251e2258412928b 0x13124a4c4cb0989 0x1f1a4a5c4c90886)) (q (w 0x204438a494d9022 0x253e40087368e2b 0x216a4a8c8110ecd 0x6940e849538af6) (w 0x255e03780ca92ab 0x2ec4acc4e50989 0x1dbe377876e92b7 0x1bb43b6495d87d6))) (q (q (w 0x1ffa4afc71d07d6 0x258e3b489619002 0x1f924b2c3eb0d7e 0x201a4b3c7ff1002) (w 0x25a638f86c10dde 0x1cca4b5c57f0825 0x25be3fe896d9022 0x25c63ff88010f6d)) (q (w 0x25d636089738bce 0x25de0fc85cb0bcd 0x1ed24bcc6130d79 0x25f60ea897b8e2a) (w 0x25fe378880f0da5 0x1ed24c0c8110ff9 0x204440749839022 0x261e36987b5130b)))) (q (q (q (w 0x25343fe49898bce 0x263640887549317 0x263e44a84df1041 0x8fc3bd87b30e51) (w 0x1bac3e54991880e 0x1ff24cac60f1327 0x265e3698985930a 0x26043a4499992f2)) (q (w 0x266e23a859a9303 0x131c4cec493128d 0x268640887e2933f 0x13a420949a3901e) (w 0x25c436044e589ca 0x12ec2278040934b 0x26a6377871e934f 0x19343bb87fb0fb5))) (q (q (w 0x1ef437f464d880e 0x26ae15682f68dff 0xf1a4d6c25d05c5 0x25b43f149af8516) (w 0x26ce18483ea9363 0x26d649385ad10f1 0x206a4dbc8190da5 0x1c7c4dcc6d30dde)) (q (w 0x1ce43f4871a8e3f 0x26f61e788789377 0x26fe44082ad1105 0xbd24e0c15b03c1) (w 0x171c48a49c38192 0x6940e949c58b8a 0x267e4cf84c8938f 0x27262e285cb1119))))) (q (q (q (q (w 0x179c4e5c6bb0ce1 0x1d9c3da87e307d6 0x8e41ac8012939b 0x1d0e4048742939f) (w 0x18924e8c39b0711 0x26843e349d3888e 0x138c20947c78cd6 0x7524eac443085a)) (q (w 0x1b224ebc1f30282 0x26343b349d985a2 0x2776328867693b7 0x94a4efc6510c79) (w 0x5740ee49e1874e 0x279644088c713c7 0x4a4f3c0c903bd 0x27ae05e89e99156))) (q (q (w 0x1db44f6c7bd0f75 0x1e3a4f8c5e513df 0x1ef43c8478f8fd2 0x1d324f9c73b0f23) (w 0x25ec2f249f58dd2 0x27e62e6888c93ef 0x1ed43d5c8110f55 0x27f6376875893f7)) (q (w 0x1eba3abc80d0ead 0x22bc00949fd93fa 0x28064f189c493ff 0x4a4f8c9f107d1) (w 0x227c0094a039146 0x281e28b8012940b 0x1d4a40ac8150da5 0xb541fa49b99372)))) (q (q (q (w 0xea44f04a098d9a 0x16e423585a093c3 0x25ae2be896a9417 0x2422506c9ef07d1) (w 0x2422507c8c90192 0x1ce2508c9ff017e 0x1dac1738a138dd6 0x241c05f8012942b)) (q (w 0x285e2e485c71156 0x77c0ee815702ba 0x281c2d24a198432 0x286e2e388ec940f) (w 0x171c48380c9118d 0x22c64588012943b 0x1d2250fc5c51245 0x288e3b38a219022))) (q (q (w 0x1bb43a84a25871a 0x1b1a513c71d071a 0x1e8a514c6010c06 0x28ae38c87a39002) (w 0x1c623cfc8110f3d 0x1bbc3f64a2d93ea 0x1fa440b4a2f8ce2 0x1ce636987391463)) (q (w 0x1bbc39e4a3385ce 0x28de3d1878c946b 0x23b251cc31b07e9 0x16e42094a3b8736) (w 0x1bb6376871c947b 0xbca38ec0bf03bd 0x1b7c3a24a3f8192 0x94a36fc72706a2)))))) (q (q (q (q (q (w 0x101a3a2c9191156 0x8e41e14a418ee6 0x180c3644a43846e 0x290c4f08a458c02) (w 0x8fc372872a9487 0x1cae23b85a08dcb 0x772523c0bd03bd 0x25b43da4a4982ae)) (q (w 0x171c46d4a4b85ce 0x293e05f8a02949b 0x294605f80bd1189 0x1902527ca4f11d5) (w 0x3240f14a53855a 0x295e19483f094ab 0x1e2a52cca1507d1 0x29763da8a5b9022))) (q (q (w 0x131a52fc80d0f59 0x1f243064a61884a 0x29963c7871a94c7 0x1e92531c6e914c5) (w 0x253c3a64a679326 0x29a619783f4929f 0x131c26080710195 0x27e64fc888a94d7)) (q (w 0x27e42ea85d11229 0x29b623b859a93f3 0x1b4c1f48951101d 0x29be309860c92a3) (w 0x257c0ea4a71912a 0x29ce44d801292bf 0x222a53ac8a70025 0x224a53bc5c70b96)))) (q (q (q (w 0x29ee44b8a798bda 0x172c4484a7d8b96 0x2a062e5887e94ff 0x2a0e17389bb03a9) (w 0x18924eac9d50cf9 0x2a1633d8679089a 0x75240cc7bd1031 0x114433e4a878e3e)) (q (w 0x1bac3f34a898896 0x2a362b588c69517 0x2a3e205840d09f1 0xeb41d7827f07e9) (w 0x259c36143ad86f2 0x9341d749678cd6 0xc1c1f54a91848e 0xc1c50a83ea9527))) (q (q (w 0x2a5e27d8560952b 0x3f254cc8010fe5 0x1fba54dc06b00de 0x191433c48119022) (w 0x2a7e21584c6953b 0x574550c21103b9 0x169424a84809547 0x2a9e0648aa58b3e)) (q (w 0x1322554c2db141e 0x2224555c5a50ab2 0x2ab62e585c91392 0x2e412e8a951065) (w 0x171448488ef141e 0x2a52557c0890b92 0x25ac2b04ab184ba 0x5642d2846b097e))))) (q (q (q (q (w 0x8344104ab38a2e 0xd341e48882956b 0x18cc345828b0682 0x1ff437887d10fde) (w 0x2acc420857b0d82 0x222422c84770026 0x172c35888970b92 0x2ae621584c8956f)) (q (w 0x2aee32286771129 0x1b0a55ec28708ad 0x5840094abf8ffa 0x78c23b8ac182c6) (w 0x132c2634ac38b4a 0x20f43588830958b 0x2b261b883c4958f 0x2b0e0f1855d1585))) (q (q (w 0x2a52565c9db0779 0xf2446d4a95841a 0xe2414582950682 0x2b36399874905d2) (w 0xba4567c94f0711 0x1b52568c34d052a 0x143918ad39012 0xa3c14b8ad5847e)) (q (w 0x2b5e35186c0852f 0x236444180b91051 0x2b6e2bd86c095b3 0x2aa256ec80d0fe1) (w 0x23140618a750a2e 0x236a554ca51141e 0xba256fc5c7078a 0x2acc0094ae1852a)))) (q (q (q (w 0x30453f8a811082 0x2aa44444ae38192 0x2b9622980529553 0x2b9e4758219109d) (w 0x1b5636b86d50009 0x59a36bc443085d 0x77a574c007001a 0xe7c1c64aeb842a)) (q (w 0x1bc43a4838a95db 0x2bc601e84c695df 0x2bce1c689810d85 0x1b5e26486d70989) (w 0x1cd257ac2cf0571 0x2bd417a4af7901a 0x9744634af985ee 0x8d411b82f695f7))) (q (q (w 0x99257ccaf915fb 0xe6c4604265846a 0x2c062e4891295ff 0x2c0e2e285c91211) (w 0x104a582c25d0719 0x9741744b0789ce 0x1bbe377875a9613 0x1d6e4368ac310dd)) (q (w 0x2c2e0448b09141d 0x2c3623a80c5140d 0x2aba56dc39f15b5 0x79410c88ef0736) (w 0x17140ae8a0103c6 0x2c3e09e81e29403 0x2c464e286b11251 0x17ca589c25d0c1d))))))) (q (q (q (q (q (q (w 0x1d3a58ac23b0bfa 0xd045674b178dd6 0x2c6e322863e9633 0x13ca58ec4750991) (w 0x2c7e33c867b089a 0x2c8603780710c85 0x11d4591c5c7120d 0xb9a592c5c9138a)) (q (w 0x137c12e86731362 0x30c41788c50616 0x19ce04485c90162 0xc241f58a2313a1) (w 0x97410d88eb0736 0x26c60f288c5019a 0xc54511c39b07d5 0x15ec427821911d6))) (q (q (w 0x1bac3b587b90bd2 0x20bc26f866b0fce 0x23641a689b1016e 0x145c2cf85a7078e) (w 0x2444309867314ea 0x172431f86450ca2 0x15ec573467383ca 0x1ee41dd85e9079e)) (q (w 0x1f9c37886eb0eaa 0x1d560f285c90fc6 0x26c62f489710d85 0x864427857b073e) (w 0x1d54338831511d6 0xd34488861309be 0xbac41788d9163e 0x7942e480b7055a)))) (q (q (q (w 0x184c55f47558516 0xe6c2bd89110de2 0x23ac427867b0e66 0x85c07880f305d2) (w 0x2314066825d0436 0x169c2de886d0eaa 0x2c0453a85170b3e 0xa2c04485c90d62)) (q (w 0x137c18586708eab 0x1b243508ada957f 0x2c9e10c884f163f 0x23aa54ac39b1529) (w 0x1bc43fe8a95164e 0x231412e82e90e66 0x1d5405880c3105e 0x224339828b0c72))) (q (q (w 0x229c56081e303ba 0x11bc23d8b150b92 0x2c9435884751602 0x1d56328863e8ce7) (w 0x1daa3c5c9a10f15 0xf1446e48a78dd6 0x249a4d0c341069a 0x184430982f90cfa)) (q (w 0x1ff439b86c305ce 0x1d243a686f10dd2 0x283c12e89a10712 0x15ec1cf80890976) (w 0x2804560885303c6 0x11e42e28b11115e 0x2c943398b03094e 0x17242e588888ce7))))) (q (q (q (q (w 0x26864e48475115f 0x1f9a500c6a10d8d 0x19cc4d048a7914e 0x268635086ca8ce7) (w 0x214a54ac6510d8d 0xe6c1cf88ef0432 0x2b0c05f8b0c964b 0xe7c422884f161b)) (q (w 0x194427c4b278b92 0x2cae1cf88509653 0x2c9e10c8b270b8e 0x2202596c5cb1081) (w 0xfc406382f905ca 0x145c044806f0026 0x2a0453b85a5155a 0x1ccc14585cb115e))) (q (q (w 0x137c33587e30de2 0x191432888950c26 0x208458a86430c7a 0x29dc35886730b96) (w 0xe441cf8b2d0446 0xe6c4424aad964e 0x23aa597c5cb164f 0x286c45185c9161a)) (q (w 0x2ab65568b2f0736 0x2ab41c883f3165d 0x1bc56081dc9663 0x2c54321823703be) (w 0x19cc5568a3b0d62 0x2cd61a6868e9667 0x2cca59bc06f03bd 0x2ab41c88b3107e6)))) (q (q (q (w 0x2c941f94aad8b8e 0x2ab44e483910b8a 0x2cce11d85f29663 0x2cc42e2839b11dd) (w 0x2fc5604aad955a 0x2cc611b81df03ba 0x132459cc55f03c5 0x2ab459881e5155e)) (q (w 0x2ccc3218b031392 0x19cc50f89c50d62 0x131421284f8955f 0x25bc3614b3b8992) (w 0x214c59d857b1616 0x2cc430982190436 0x195c55785c5124e 0x190c31e828b0ca2))) (q (q (w 0x2c0c35884a71666 0x19cc4e289c9143e 0x8dc321496f955a 0x287e3588b0d162a) (w 0x2abe3398b150c85 0x18f432c83c50565 0x14640928aaf162a 0x169450f8a170022)) (q (w 0x19cc05f80c50192 0x16d42d04a1792de 0x18f430086570826 0x2abe26484c50886) (w 0x166c51ec5b51479 0x17f435986991617 0x13242628443155e 0x25bc3398a17143e)))))) (q (q (q (q (q (w 0x19cc2d2896e942f 0x287c2ae81e2943f 0x2abe2e48b22943f 0xf14311824906b9) (w 0xb427a82b308ae 0x4c20980b10186 0x15642a985170a1e 0x180432c86510cae)) (q (w 0x18f42d2823700de 0x1ac450f8b150c86 0x25bc3398a17155e 0x285e28b85a48c47) (w 0x281e03780b5140d 0x2c2444080c715c5 0x1ccc3ff86c30af6 0x1f8c3f286f10dd2))) (q (q (w 0x281c41084df0cd6 0x2242e588950c26 0xa2c540896f155a 0x18f432886450c86) (w 0x29dc3588a7f1666 0x281e31188af0ce6 0x10942cd85b50825 0x22bc50384c90ab2)) (q (w 0x1ac4599863d0cae 0x19cc3118a7714fe 0x171c4f4462392de 0x772339c55f007a) (w 0x2a04009496f8246 0x93435789d8940f 0x2a2433086c8943f 0x4841a986af0ac2)))) (q (q (q (w 0xae415b82eb078a 0x167c2da8413143e 0x188c2d2846b097e 0x1ac44578a8114fe) (w 0x2ab653b89c90a2e 0x167a571ca07078e 0x5642b04b0d8b7a 0x184422b4b2392d6)) (q (w 0x1ff40ba86c30086 0xe2c3a486f10e16 0xe7c2bd8203069a 0x225c42f88211106) (w 0x167c2da84130b96 0x2cb43588561027a 0x29fc4e485171646 0x137c55d4b3194ee))) (q (q (w 0x1ed43e985e90c5a 0x1d243a586f10dce 0xca444a4abb8b96 0xfac2f4888509be) (w 0xbe42e587670f6a 0x1e5c40487229667 0x1a3c1488509047e 0x1bc43e887ef0c66)) (q (w 0x95412c82f11666 0x104c2288abb0712 0x169c2da86a50d46 0x11642c3859f156e) (w 0x221c43e888f0ac6 0xd34586885f0406 0x1fbe35885cb112e 0x1fba55bc6610d99))))) (q (q (q (q (w 0x224c4108883073e 0x29f453f85c70b96 0x2a0453b86b10c46 0x2ec25d89c908d6) (w 0x2b423f7cb2d115e 0x1fbc5984abb84ba 0xe7c55d88810176 0x172c44988971106)) (q (w 0x12fc5718b23165a 0x29fc311846b0976 0x42404486b1115e 0x29dc28b8b0d155a) (w 0x145c2d289c9140e 0x1fbe4e48a77140e 0x13042da85b9128d 0xe7c55d4aad8b36))) (q (q (w 0x224c44b88831102 0xadc1e34ad18b96 0x2b441e2835d049a 0x29dc3588a810c46) (w 0x2b8e1ba86ca95a3 0x11ac4b58ad11659 0x31c53f842b155a 0x2243f78009115e)) (q (w 0x2ab64e48a770aa6 0x1a3c5848af70fe1 0x220c440834d052a 0x29f42e58893112e) (w 0x28063228a008fe3 0x287c15b4ad18d12 0x143c3f883c715ef 0xd4556856109f6)))) (q (q (q (w 0x188c3f7842b018e 0x22bc5408a7f1392 0x1fbe0448a770d62 0x169427d83c70fe1) (w 0x1fbc03780c100e2 0x22bc4e486230112 0x19823f7ca770d62 0x1abc20986c709ce)) (q (w 0x2ab62e588808fe3 0x2b6c598c5a71341 0x15ec3da87fd0bd2 0x2cf62da859e9667) (w 0x2c8c2b0815f140d 0x29dc23584b912d6 0x2cfe4578a7f1392 0x29b25a0c4770b49))) (q (q (w 0x13242ac8425147a 0x109451e4a6d88ee 0x24da5a1c4c90b36 0x1f2c316860b0c26) (w 0x1d3c37386eb0fa6 0x2cbc322838d0e96 0x2a4435783f30d92 0x188c53e8a7f049a)) (q (w 0x2b6a53eca770d62 0xe343a486f10ffa 0x1a841d683f3165e 0x188c53e86610d92) (w 0x139c22c8aad04ba 0x1fbc53b8425098e 0x27242358a7f0826 0x89409e8b2d115e)))))))) (q (q (q (q (q (q (q (w 0x2cfc4ce84e90ac2 0x16f42098425098e 0x2d0c2358a6d0b6a 0x272453b8a7f0fde) (w 0x1fa43eb4225915e 0x2724112859e875b 0x91c12487f0844b 0x166420989a704ca)) (q (w 0x13242638a0708d6 0x15742ac85170a1e 0x29b43588623044a 0x272453f88af0fde) (w 0x139c55b422594ee 0xb5436342658826 0x93450f86af05e6 0x143c2cc84c704ca))) (q (q (w 0x99623586b10ab2 0x29fc45789c90b3e 0x1fbc112862314ee 0x1fc613b82f28faf) (w 0xbdc13b803b04cd 0xdd4357427785e6 0x198415c83c50d92 0x139c2b08277143e)) (q (w 0x104c21284c7133a 0x11ac13287d70b6a 0x29b43588a810c46 0x272453f88af0fde) (w 0x2d0a112c22514ee 0x1fbc11284c90ab2 0x29dc4e48a7f115e 0x99658b87ca844b)))) (q (q (q (w 0xef2235cb390449 0x2bf45394559869a 0x169c50047d78026 0x1f4c2f48adb0c5a) (w 0x1bc437387b50ffa 0x132c1c687490e96 0x131c2f6857b04ba 0x2c4459288531192)) (q (w 0x8943118b03124a 0x1fbe2e281e508d6 0x4a413a801d052d 0x1b0c319860f06de) (w 0x1f2c0b9817515b6 0x1bac38587fd0fa6 0x1d2c3a786f10dce 0xe7c12e838d0e92))) (q (q (w 0x213c46285ed0af6 0x243c45288fb1216 0x2b0c586875b1602 0x150c31185c90fde) (w 0x77c0f284590d62 0x9dc0ae855d027a 0x58c0b0801300e6 0x1f4a00ec22503c6)) (q (w 0x18cc3a58129901a 0x227c12e829515da 0x21141e485ed14e6 0x8e445a88bd15fa) (w 0x58c00e800f046e 0x78c09e816102ba 0x1ac4112862308b2 0x78c2ae85a4803b))))) (q (q (q (q (w 0x1324581822506df 0x1b2200ec46b003a 0x1bae322846b8d42 0x28ec1cf821910a1) (w 0x16d4289859a8eb7 0x742d089c48fdf 0x110c4e28919147a 0x7455784c9098a)) (q (w 0x17c434f48af8b8e 0x269e27384c6933b 0x2cca33ac6750cc1 0x2144265875b15de) (w 0x4c339815b098e 0x11dc1e283410242 0x78c09e81df03ca 0x271411288af1156))) (q (q (w 0x19ce00e85c7155e 0x27260ad81570025 0x2bb412a8af915f5 0x18c43228b1e9403) (w 0x1f4c3a486f10ffa 0x231a3a5c74b0dce 0x1d2c145829504ee 0x2934311891b08b2)) (q (w 0x22ac4e488510ce6 0x22bc4e28aaf08ee 0x280400e85c7044a 0x214409e86730c46) (w 0x2abc23b88ab1392 0x7411288af138a 0x1914366401d8b8e 0x89400e81e28ce7)))) (q (q (q (w 0x1d2e37783ba803b 0x1ff4378825d1599 0x28740448adb073e 0x74311891b0b92) (w 0x1f2458948af844a 0xc2c17287370dd2 0xcd41be82529393 0x19dc33e865d07da)) (q (w 0x12f422389c9123a 0x1a844188089082a 0x246451e811f115e 0x8ac28c891f0bda) (w 0x16842de812303ba 0x2b7c14a816b0172 0x4c4e285a5024a 0x2abc05f88ab018a))) (q (q (w 0x7450e86231236 0x17a225ec2250b92 0x1ccc37887b50af6 0x139c48e830b05ca) (w 0xa5425e84c10996 0x4942d38a3d15be 0x287404485a50b42 0x2464311891b0b92)) (q (w 0x2fc45580c50026 0x2e44188209138a 0x12f6112801d155e 0xa2c14a83c711b5) (w 0x246c2e48a1d1393 0x2806112801d0c46 0x1bc430987e3157d 0x281e18582e50e66)))))) (q (q (q (q (q (w 0x2936374874d0711 0x9745848b191339 0x17b448f8519073e 0x172450e89c50112) (w 0x4c48c86231236 0x2abc05f88ab018a 0x22bc3508225003a 0x1cd458448ab9402)) (q (w 0x22ac31987d30dce 0x22425e84591402 0x172450e86231236 0x288a25ec225003a) (w 0xb9439986f10ece 0x286c183820d0112 0x20c42e48a1d1432 0x7455780c50172))) (q (q (w 0x272425e8851044a 0x188c2e48a1d1236 0x158225ec01d044a 0x12fc51e88e51512) (w 0x145c2d2859f0616 0x237446c88e115b2 0x58400e81c7078e 0x171417c84bd044a)) (q (w 0x22412e82e70b92 0x172446c4733803a 0x89400980bf078e 0xf2444f48ab803a) (w 0x1714508489f8472 0x22be58184a7018a 0x22ac2e480c511b1 0xf1c44f801d044a)))) (q (q (q (w 0x23cc1cd8ab0913f 0x2e41158ab3106e 0x16942cf84950902 0x3400e80890c46) (w 0x12f40b081dd03ca 0x191431648ab844a 0x239422c8677133b 0x184c28b85a50976)) (q (w 0x182c46e88d90c22 0x9742e285c90bda 0x1ac400e83c711ce 0x1f2439a86e70fa6) (w 0x227c39987370dd2 0xa2c14a8733897a 0x272633e8936938b 0x17a417384df05f2))) (q (q (w 0x1bc437487b50e6e 0xe2422887490e9a 0xe7c2bd834d0ac2 0x12ec25f85a7147a) (w 0x167c42c81e511c6 0x2acc0ee83c70b4a 0x2b0400988390a2e 0x243c05f80c50172)) (q (w 0x17142e4825d124a 0x271445a892d1272 0x22411286230516 0x1d3625e86b1003a) (w 0x216439b839f1499 0x2acc584825d069a 0x74044892d1272 0x167c24a84810d62))))) (q (q (q (q (w 0x145c2d2800d0c46 0x19dc503893a938b 0x18c42f68645158e 0x1b9c22887d30c66) (w 0x2c2450c87350b0a 0x1d3435880891156 0x16d422c8009161a 0x12fc2b084bb0172)) (q (w 0x188c2cf84950902 0x5842d2801d001a 0x161625e8517044a 0x2712373c6450ced) (w 0x16163a684bd0b0a 0x17145888b251575 0x1cd600e8089044a 0x161439a85c51249))) (q (q (w 0x8940b0862303ba 0xf1c4714585897a 0x16162c286230e66 0x287c399c53d0d99) (w 0xadc12789d905a2 0x188c00680110b0a 0x161616d84bd0d62 0xadc1e2824d06b9)) (q (w 0x1ac411b806f0576 0x4c062890e8577 0x172457347358b92 0x2aec3e9c39b073e) (w 0x58c0628b0103ba 0x1ac404487350026 0x89400e82bb113e 0x2b3a39ac2db0c46)))) (q (q (q (w 0x7743e98b0904ba 0x2c042d2834d0aba 0x22411280bf00e2 0x21123e9c6b1003a) (w 0xe6c1cf88a31432 0x2c45a88bd1576 0xaec44f87d30e6a 0xb6c3a68585115e)) (q (w 0x7404482250c46 0x1e5a15dc4bd0d62 0x1cd63b985859012 0x1a3c26c84070a12) (w 0x1ff43f985e915ae 0x1f5437886e90f6a 0x26c22f4c5c50fa2 0x17a2374c4df0c26))) (q (q (w 0xf1c31688bf069a 0x1ba446886770c8a 0x158457b843108a2 0x16d451e839f0af6) (w 0x116425d84bf0b4e 0x16942cf81e5108e 0x145c2f681dd1566 0x232c4138ac10212)) (q (w 0x29cc46788cd1186 0x32405c889b11a6 0x2aa45078a51018a 0x1ac415d85c50b92) (w 0x8940e38623097a 0x20243c2401d803a 0x762e3801c844b 0xaee06280c914e5))))))) (q (q (q (q (q (q (w 0x270225ec4750b49 0xbe433745e9818a 0x1ba633e88f68c47 0x1bc646883071075) (w 0x1bc23a6c2db0612 0x20043e446f1927e 0x1e5e29c84128f0b 0x13023e4c0c90989)) (q (w 0x31452747d1884a 0xa0c31247d391d6 0xb8a3eac6770cf6 0x111420947f3929e) (w 0x228e32188f4913f 0x23d2455c3410791 0x2b4431648af8bda 0x26c61d68630929f))) (q (q (w 0x1cf24e0c0c90991 0x2114009473d945e 0x145698772908b 0xd2c56a4773880e) (w 0x1ec0dd49c58686 0x90612080129403 0xfd41f9827f075d 0x283e2268412940f)) (q (w 0x1b1a508c0ab03bd 0x1fcc1c74a198a76 0x231c2e688c88fe7 0x17c62fe85f09437) (w 0x13e125804f0825 0x179a506ca0d0bc5 0x1ef43f54a1d89be 0x287e23a84c08fd7)))) (q (q (q (w 0x264236fc6df047d 0x12542cf42cd859a 0x203438b4a2f8b4a 0x1b4c4c286c0901b) (w 0x29364c385e2930b 0x1644527ca5f1025 0x1ac42f94a518da6 0x116c23087728be7)) (q (w 0xe2c51681d494db 0xdd434b86ae94ef 0x18cc1dc868e94fb 0x156c2ab854094ff) (w 0x18ee31d83c89503 0xa14019844900a9 0x2aa610f83f280ab 0x16544aa880d0f59))) (q (q (w 0x13f43b947ad834a 0x184433e480d8a0a 0x117c0ca8594955b 0x2ac61ba83c2955f) (w 0x1b0a55bc19303a1 0x25ce309857b12e6 0x178a3f8c7f105ed 0x1e224fdc59313f6)) (q (w 0x1423386e30eca 0x2b0e32b863c9577 0x85c0f04ac788da 0x1eee3f587ba959b) (w 0x185630a84db0cd5 0xe2a3f5c6a90825 0x297425849b99372 0x1c7c0e84acf8bce))))) (q (q (q (q (w 0x184c32888d095a3 0x2b7e268866a95a7 0x1f363e68ad30c11 0xfda569c4cf0bcd) (w 0x7cc4234ae78666 0x1b4c40c87a695df 0x255257dc54f1033 0x204c3694b018e3e)) (q (w 0x273c16882b29027 0x220458088be9607 0x2c5e2d386ca9623 0x60a3bec77d080d) (w 0x28c43e54b19808e 0x234430986090da6 0x18244c586c28f97 0x1d22518c8d10c26))) (q (q (w 0x1f1c30447499306 0x2c7e05c8b288f8f 0x1a6c321806f1605 0x7dc1e48b108d37) (w 0x1782581c881104e 0x1ee40eb854d0b16 0x1f9c3f4871b0f4a 0x13ac46886130cd6)) (q (w 0x191444081511606 0x18dc58f84cb0112 0x2a34354869b0d3e 0x1324463840d1136) (w 0x1ac450d842f0982 0x13444b3458b9192 0x7940ee46378c26 0x203c4c185e08d37)))) (q (q (q (w 0x184c26887c6901f 0x1e9e3de87a68f8f 0x1f360a8854f0f9a 0x200c3fa86a712f1) (w 0x1f9c3e087e91012 0x1f1c33583950bde 0x234430984d10c6e 0x189c46588991186)) (q (w 0x2bea31bc5210c8a 0x194431b47c782a2 0x231c20d8681151a 0x1f9e377881a8c6f) (w 0xfda3f4c6d30782 0x1ac431b47f593c2 0x166a2c5c58b118a 0xfda2c5c58b0b6a))) (q (q (w 0xe4457f88270446 0x19b436184df05f2 0x25fc3f187fd0cd6 0x160c32888d10c26) (w 0x22022c1c6b10c8a 0x21940f281ed03ba 0x15042d385bf149a 0x226c009811d0242)) (q (w 0x18de0f281de8b37 0x13443e38acf1102 0x11e403888c50836 0x1ac446384590b36) (w 0x160c32888d10d3e 0x18d435486b11436 0x1dc43a945838b16 0x5141cf89b88b17)))))) (q (q (q (q (q (w 0x1ac454685828b37 0x82c5264583967a 0x131401c84c08ea7 0x17824c1c8c512cf) (w 0x260a3ddc66b0f76 0x2c5c3dd84cb09a2 0x194432288d10c26 0x2a3450d85830d52)) (q (w 0x86c0f049838d62 0x28c43e68aff1102 0x105401e87c30bde 0x2d43bd84c70f66) (w 0x137c26b8827080e 0x226446184cb09b6 0x1f3646886271196 0x23443e686130f75))) (q (q (w 0xe441fb47cd8c8a 0x19f414383f693c3 0x19443e64acf866a 0x2a344c1847f162e) (w 0x1c290840d0d02 0x286c2c186a9118e 0x1f363f785838d62 0x13444a1878b0cd5)) (q (w 0x106c32288d10c26 0x194435888c7118a 0x160c3e6845908ea 0x1e2e2c5838e8b07) (w 0x1f3641380b91101 0x1fbe2608967085d 0x23342c186570825 0x260e0a881d08b07)))) (q (q (q (w 0x1fda4d1c9a30da5 0x101c353877b0f66 0x1b0c26b836b15f7 0x1ff430a866b0d7a) (w 0x1822581c6130fc6 0xce43fa4b118c26 0x7cc4608827108e 0x226c0f281f903ee)) (q (w 0x1e8c2a647f5919a 0x1ddc2034b1f8f6e 0x2a344bf8b028eef 0x234432288cb1186) (w 0x104c29085131436 0x160c34088cd0cae 0x22022c1c6510d62 0x2b040ac8a1b95de))) (q (q (w 0xf0244dc89b0026 0x6942ca4ac1834a 0x1dee3bd840695df 0x1f32326c2c90c99) (w 0x1b4a3e6c1f9041a 0x7e44f2480f901e 0x101a581c54303ca 0xce441347358e6a)) (q (w 0x2c960fc81f71182 0x1b4a3d7c7bd0f5d 0x5441c547e78fce 0x2cb64cc88d09653) (w 0x11fa597c5b50d8d 0x2cce31f863d00e6 0x2a123f3c7e70779 0x23343fa8b25048e))))) (q (q (q (q (w 0x2ce64c385e4964b 0x2cf63698a4f0b25 0x165259fc5830d91 0x293e0cd86d3149e) (w 0x250a5a1c41b0961 0x11b43f54b458836 0x20043c68b45118a 0x1a8446689790ffe)) (q (w 0x124c3f5478d88b2 0x2a343c688d10faa 0x233459f86910c7a 0x160e35888c70b06) (w 0x17c23c6c09503a5 0x180c35745f18476 0xd7611c835c8d5f 0xad2159c2370565))) (q (q (w 0x8dc15c42b5846e 0xade11b82b68573 0xd7a133c23504cd 0x17fc4e9435f8472) (w 0xd6e11c835a8fd7 0x1892330c6010cc1 0xf7437846258bfe 0xaee05f82ba8de3)) (q (w 0x29f23ffc23715e9 0x8ec2f946038c06 0xa76117829c8be7 0x11a2353c5fb0d4d) (w 0xff4233446987fa 0xa7e117829e88cf 0x193a1a8c23106a1 0xffc286464f8bf2)))) (q (q (q (w 0x14261ff85088a1b 0xa6a285c3ff0a15 0xfec211429b845e 0x17be11985ee8847) (w 0x19d2400c5cb13ad 0x17444aa46758c02 0x9de57e827692ab 0xa5a4e9c3fd1575)) (q (w 0xff45364297845e 0x20361ff880c93af 0x2bda4fdc5c513f5 0x1b840024a6d846e) (w 0x1b8e37180048dc3 0x1236cc6d90009 0x1b7400246db8db6 0xae379802a800b))) (q (q (w 0x8fa36ec723047d 0x1c9c11f46f38e4a 0x8fe394823e8e47 0x101a392c775080d) (w 0x206c36944078ef2 0x1b4e40b86d28e4f 0x1c4a386c7bd0e19 0x1dc438047138f7a)) (q (w 0x1c3e3b8870e8e03 0x1f02015c7710055 0x20243bf47299012 0x1c1e40487068ee3) (w 0x1b62396c8090e59 0x202c37946d99016 0x1c9640587248de7 0x1dda36dc7fb0db5))))))))) (q (q (q (q (q (q (q (q (w 0x1f8439747758ff6 0x163f080048e5f 0x101a391c7e10e45 0x1ecc38444078fc2) (w 0x1dde3d9879a8e13 0x1dea370c7b30dc1 0x1d9437a47798f66 0x1b8e3b286e28deb)) (q (w 0x4a11ac2350025 0x8ec0094245848a 0x8de11b80128477 0x4a11cc2390025) (w 0x21fc00942438486 0x1dee45e80128ecb 0x4a3bfc8b90025 0x22d4009479b90c6))) (q (q (w 0x4e41280128f67 0x94a005c00b04a5 0x44129400f801e 0x17d420085ee8023) (w 0x17be13e87ea84a7 0x19d2301c5350c05 0x17544c14675893a 0x1eb62e887ac8f7b)) (q (w 0x2d0a3e0c5d50f8d 0x1d5c1de47c788be 0x3c00582388fc3 0x1fee1e783e68fd7) (w 0x2642404c4a10cf5 0x1d9a405c6190c36 0x1b843a3481792fe 0x1f863f087168e8f)))) (q (q (q (w 0x219444081950f79 0x209632d87d49037 0x2202431ca6503a5 0x1c4241487f83a6) (w 0x146a45ac4c70982 0x1bc15b451b8246 0x22f640b83ea9173 0x258e1f589630d85)) (q (w 0x19ec33b82f90c22 0x2996371879c9307 0x3c008800b14e5 0xea41d3832f14fb) (w 0x2aee46683f307ea 0x25426a88630965 0x2bd61c883f090c7 0xfd257bc4fb0b3d))) (q (q (w 0x141c4eb4afd85f2 0x2cfe2e785930b2a 0xf9a5a1c39107e5 0x10bc2634b47902e) (w 0x188a5a4c071000e 0x14d436546238c8a 0x2d360e888809697 0x2cca5a7c1450a99)) (q (w 0x2c40f04b518ca2 0x2c8c0af8a7296a7 0x2d5e09e81e096ab 0xbe43384b598112) (w 0xe4435b8b5b87ee 0x1af43f187fd0d86 0x2d642a74b5d8ffa 0x11642d04b59896a))))) (q (q (q (q (w 0xfac453867096bf 0x2d861a083c4914f 0x12da5b1c4950c79 0xb0c3274b658112) (w 0x2da63198b678c5a 0x283253ec8cd14f9 0x1cd42854a0d840a 0x2dae2d386cc8e6b)) (q (w 0x133c4eb8b6503c1 0x141427e813d02a6 0x22042a5854f16b2 0x26dc3e087a30f22) (w 0x106c44c88cb102a 0x231446986b1118e 0x117c5284b599192 0x164425485e096cb))) (q (q (w 0x1e8c52f89ed0a96 0x2db640a8813136e 0x1f8c26886130cd5 0x2dbe2d3867312fe) (w 0x2da25b8c4d1101d 0x1dd43ed8b738bda 0x4a422f8b6509fe 0x17b43164b759026)) (q (w 0x191432888cf08be 0x23445bccb6b16ef 0x2dee409812916de 0x2bfc3614b7d918a) (w 0x19ec33b83390c22 0x2dd441388cf0ca2 0x132c26784cd09a6 0x26dc4b089ed0bc2)))) (q (q (q (w 0x234446188cb102a 0x23145ac8b7d16e2 0x17042094b599192 0x21943668b7d8b7e) (w 0xfaa5bfc8cd03da 0xbe419c88c115fe 0x132c269867b104e 0xfd44604b818bca)) (q (w 0x2e0e3388b0305f2 0x2e1626886130bca 0x2ddc5c08b7f13c9 0x27b43f18b8511a2) (w 0x26dc4bf876f0252 0x15ac46287271026 0x23145bd857b108e 0x2a325bbca8d1192))) (q (q (w 0x2dfe4698b7b8d62 0x1ac44694b7796ee 0x2d665bb8b589703 0x1af25bbc6e50fbd) (w 0x132c33b861108d6 0x20544f689610bc2 0x14e450c446b936e 0x133c2668b749433)) (q (w 0x82c1f34b758bc2 0x2e265818846970f 0x874460893f1399 0x15ec4328847043e) (w 0x7942f285e70b5a 0x2e362f98b329717 0x27b44bf8b8b1709 0x15ec42384d1136e)))))) (q (q (q (q (q (w 0x1b4c5458b71151a 0x10245c64b6f96de 0x2a344668b590ca2 0x2e3655d88c096b3) (w 0x129c5ac4b039606 0x2cfa5acc8cf11a2 0x65456881d3003e 0x87410b88651102)) (q (w 0x7942f284d3104e 0x279259fc8991196 0x117c2f284b30396 0x204c0948b72971f) (w 0x13343ba87db08be 0x2d6422f8595171e 0x15cc2bd8847167e 0x230c46585770ad6))) (q (q (w 0x1e443768b6f0b0e 0x2cfe4db89ed0f5e 0x1b9a235c65108d5 0x2dd446746e78c22) (w 0x26dc4f68b3f08d6 0x2dbc46888c31196 0x2cfe19c83f488d7 0x82c10488c1104e)) (q (w 0x82c5c44b5983ca 0x204c0948b7896e7 0x11ae5b788d108d6 0xe9c53e4b6f96fe) (w 0x110c33b4b758752 0x113433c4b79888e 0xce433e4b7f8cf6 0x2e3e2358b809713)))) (q (q (q (w 0x1b542ca805d096d 0x153c307802513ae 0x1de452087c304a6 0x1e444f685e1099a) (w 0x26dc3d1878514be 0x13f428288151026 0x12da3e1c41b16da 0x2e4620e854f003e)) (q (w 0x189c2c184310f85 0x234c44c88c31196 0x17420d84b68f87 0x13345208b910daa) (w 0x27b42ca85e1099e 0x26dc3d18a5f0f22 0x233c22f88151026 0x2db428284fd0f86))) (q (q (w 0x230c4658b8f118e 0x11ae5b7846b1132 0x19ec19c8b731181 0x1b0c1b586a68f87) (w 0xce41fc4b6d8d7a 0x250a5cac2211727 0x1e4420d854b0b12 0x250e40a89b70f46)) (q (w 0x19143288631119d 0x203402f86cd172f 0x2e4425884b7099e 0x4a43c8854b0b12) (w 0x205440989b70f46 0x231c4a188d10836 0x169c44c88cb171e 0x11ae5b7846b0b56))))) (q (q (q (q (w 0x13ec2d3859f1191 0x106c40a87a30a96 0x123424384b09287 0x18400f86e296df) (w 0x250a5c7c4b50962 0x250e54688c708d6 0x211c0f282051719 0x125c2404b9996b2)) (q (w 0x2c40918a729737 0x167c2d081dd00e2 0xfcc4604b9d83be 0x23025cfc1e5040a) (w 0x19bc17c83e307f2 0x16ca1fcc49107c7 0xfe42d9c7750f62 0x46428443f9973e))) (q (q (w 0x18f208cc68b0d12 0x18b23d8c65308de 0x233c2f68ba196be 0x169c36686450ca2) (w 0x11ac46488130252 0xe4430e83f89747 0x230c46589850d7a 0x1b4c545881512c2)) (q (w 0x26dc4f685e703ca 0x23045ba884687f3 0x187610281ff173e 0x13442d389a107f1) (w 0xe4432283e287f3 0x7941fc8ad70d9a 0x2e8c46884d10bce 0x27b440a89610b4e)))) (q (q (q (w 0x11ac3698a8b136e 0x58c0af8a1a87c7 0xf8c5c043f99136 0x5745a643e39286) (w 0x1244326489b827a 0x1936309866b0ce2 0x234450dc6510d99 0x230c46586270c9a)) (q (w 0x268408c4b4d8b4e 0x230c4658a410b0a 0x121c3164b9f8bda 0x150c5cf4ba38922) (w 0x2e8c46788151532 0x2a2c5a688cf0bda 0x169c40986d30252 0x15cc2bb846b1286))) (q (q (w 0x1ac446983e30bb2 0x106c2a543e39286 0x1e8c2cf84fb1287 0x231c23588c9102a) (w 0x16f45cc8864969b 0x23245a68a4d173f 0xf8c5b888d108d6 0x1f0e32887c2969b)) (q (w 0x233c36686451741 0x2e9632e86c89743 0x233c2f68b9f1741 0x2e0440981290f86) (w 0x178426584d3104e 0x23444db8a4d13da 0x23245a683e316e2 0x27bc2f147c388d6))))))) (q (q (q (q (q (q (w 0x7945814b4d87ce 0x2de45aa85609703 0x2d5646686cd147a 0x2d545cfc5990d99) (w 0x2c5431e846f08f6 0x192c3164b558ca2 0xa6a5d0c6dd08ba 0x18b4319864b00be)) (q (w 0x101c266845d0966 0x4641a687990e5e 0x117646188cb0d16 0x1b52397cba11481) (w 0x26e4539834f00ae 0x230c09e815902be 0x29b41e44ba19132 0xd3436a88bf00ae))) (q (q (w 0x143c3478341069e 0x1cbc5d0856109f6 0x182c20a841f04b2 0x1ad435c86a50c12) (w 0x4a43c885ed08ba 0x204c4db87851532 0x234c5aa88cf102a 0x226446188cb119a)) (q (w 0x15cc2b585770ac6 0x1f0c2bd8847151a 0x2a34358846b1192 0x2e14546445d8f86) (w 0x2a2c3e1857b108e 0x27b42f281e50da6 0x234426883e3136e 0x11ec2d043e388ba)))) (q (q (q (w 0x11ae5218aa888bb 0xf12397c3750d5d 0x178a3e1c6cb0d2e 0x19143634a6d963e) (w 0x28361e78a0c963f 0x1fe449e840516d9 0x9bc1b586e50fbe 0x19c44bc86c30592)) (q (w 0x1ee43db8a8b12c2 0x101630985e10f76 0x27723dcc9f703a1 0x2db23ddc44b08a2) (w 0x1de43f287f712c2 0x10142d585a90c9a 0x56453944058c26 0x4941e247df82be))) (q (q (w 0x2e1615483c68fcb 0x26125d0c4810b41 0x16dc2094ba79342 0x8244134ba98b76) (w 0x77c1fc88470156 0x231c44081dd13ca 0x84c5ce43f983ca 0x2e7604481de93cb)) (q (w 0x168427d8459129d 0x2684345494f8b3e 0x81450488c09757 0x194c31e461d8c3a) (w 0x14e424d89468ca7 0x2eb632c86cc928f 0x2b0a5d7c2f907ed 0x1cb414d446f88de))))) (q (q (q (q (w 0x2a643444ac38dba 0x18444ee4bb1902a 0x2ed63228b6a9767 0xf3436e4bb78c5a) (w 0x206428189429773 0x250e0a081d09033 0x22025ddc49b0825 0x7940fc8bbd83be)) (q (w 0x2e410981de977f 0xfe60f983f89783 0x209c5e1c0b903bd 0x7940f982091102) (w 0xfe62a183f8978b 0x21fe04482bb10fd 0x26425e3c2d10565 0x1bcc3a04bc984d6))) (q (q (w 0x2bc5394317862e 0x8942334741816a 0x196436442259482 0x14f429a899a88cf) (w 0x2d3e2b68b4e9797 0x206a5e6c1210789 0x206e55d8aa90432 0x27925e7c7e50b49)) (q (w 0x55c15d4bd18b7a 0x2f5603784c497a7 0x2a525ebc4790c86 0x1b3a5e5cbcb147a) (w 0x11b432946038c06 0x259c50b8a728ca7 0x16825ebc47517ae 0x4c40934bd988ea)))) (q (q (q (w 0x2f764b885e297b7 0x2f7e3c084d70e49 0x192433682bf0c5d 0x182c3bc826d047e) (w 0x135c35186a50d86 0x2344596861309b6 0x17b444c88c31196 0x1e144bf87fd0fc6)) (q (w 0x2f864098129102a 0x108a5f1c7250f01 0x23025efc5e517be 0x7945b986c31686) (w 0x184c4bf8a4d0ffa 0x2c0c4234b7391a2 0x2dcc52681e507f2 0x2c0e20585c287f3))) (q (q (w 0x2d6a5b9c22307e5 0x2dcc41384df1716 0x1f8c3da839115fe 0xe9c2338a7c96b7) (w 0x1b9253ecb730752 0xfac5c5c30f0626 0x209c3be8a7d1182 0x232c2f284df09ae)) (q (w 0x2e0a53ec8991186 0x29f25c1c1e50bbe 0x2d6c35f86a10d4a 0x17942658bd71192) (w 0x1ed43f187fd1706 0xf8c462897f0ece 0x15cc2bb88cd0be6 0x2344309857b108e)))))) (q (q (q (q (q (w 0x109425c87d494fb 0x158427d8a5096b7 0x116423c87df16b6 0x19445aa863d1192) (w 0x29f42bd88470ac6 0x23342f988d307f2 0x2f7a3efc3e3118a 0x184c30580291706)) (q (w 0x230c46588d10f96 0x1ed42f6854307c6 0x20543c2897f0fc6 0x15ec42385730aee) (w 0x9643054a5187f2 0xdfc35f4a7d8c36 0xa2c1e1437f8c16 0x132c33b86450c5e))) (q (q (w 0xdfc3088b810bca 0x1a2c1a0834d117e 0x204c09487fd0f6a 0x1e14528857b108e) (w 0x25fc40a8a9907f2 0x384413437f8bda 0x130426484eb0112 0x1164242848b057e)) (q (w 0x192c022862d0c5e 0x1e0c39286f30dea 0x105401484230f02 0x1a9435a86090c16) (w 0x15ec5288a7d06fe 0x4a41fc85770ae6 0x205440986fd0f0a 0x1f7c46785ed12fe)))) (q (q (q (w 0x226446188cb0a86 0x38646983e3118a 0x7521bfc6850715 0x132c5d943f982a2) (w 0xe445b98afe8c97 0x1bf65ba8b728de7 0x1bf446087cd177d 0x187c352823f057a)) (q (w 0x2b5c36186c10ef2 0x135c26d88270de6 0x2f142f0884709be 0x25fc52687b50ffa) (w 0x226446188cb11a2 0x2ef23efc3e3118a 0x2aec46081f90f9a 0x178c0f28b59108e))) (q (q (w 0xf8c46287df130e 0x3860708a8d11a6 0xfca3efc4590989 0xcb452148bf8442) (w 0x1312528c3f307ea 0x1d045398b5588f2 0x2566236895894e7 0x82415d8157108d)) (q (w 0x2d6e23684c08577 0x1f42583c4e3160d 0x45436a47d189ce 0x28642094b758dba) (w 0x255250cc6510f76 0x206c4234b8182a2 0x18443618391073e 0xaec0ee481b8cee))))) (q (q (q (q (w 0x2c9419c8881104e 0x1f3446081e516fe 0xe7c37988468577 0x2c964cb86c28de7) (w 0x137c4138b838de6 0x234430986b1151a 0x203e3588a8d101e 0x2584361881b15fd)) (q (w 0x23243df87b71352 0xaec23a86110bc6 0x139c26384c10cee 0x231c328858316f2) (w 0x1b2a15dc6b1151a 0x2a34526481b8d52 0x27944134aff8d62 0x83444088650b6a))) (q (q (w 0x1fd45cc84130906 0x2d2432e865b1182 0x23343f787d51576 0x1fd65ac884703ca) (w 0x211c0f2820d1719 0x2f442414b8d96b2 0x1314440886500da 0x1f340fc820501fe)) (q (w 0x1fd44608409009a 0x2e3441384eb1576 0x2bfc0f28b59108e 0x384358880f0576) (w 0x1fda070c3e3118a 0x105456242bb8ef2 0x1fd62d38bd88f9b 0x203e1f188c501c2)))) (q (q (q (w 0x2a7a562c2990c65 0x6fa539ca730e82 0x211c54fc12f043a 0x22405c88811002) (w 0x1a842aa854095ff 0x104c2888133165a 0x1314263846d084a 0x169c4668a7315fe)) (q (w 0x231407085ad10ca 0x132c4db86ed07c6 0x1ed450e88270bce 0x2f8446788d112fe) (w 0x231c4bf87b50bce 0x15563288b6a8a83 0x29ce45a865b16d5 0x1a841a08a81024d))) (q (q (w 0x1a2434785110266 0x16342c484c510fe 0x196c316841308b2 0x182430886770c8a) (w 0x132c5398415084a 0x4a456e87850bce 0x204c40a87b50dda 0x233c2f6897f136e)) (q (w 0x234c46685410aaa 0x23242d68865118e 0xf8c46280e10b4e 0x17642bb864c8267) (w 0x1554468897f0fc6 0x16a446188cb0c4e 0x1f2a2a0c0e11192 0x184c30547cb8bda)))))))) (q (q (q (q (q (q (q (w 0x1dc4211802910ff 0x23443e584351482 0x16a42d588c31196 0x1e142f683e301c2) (w 0x16345db47cb902a 0x14d458b489b9136 0x15ec423889b0ac2 0x29cc27184e70826)) (q (w 0x17b42b188c9119a 0x16245b44535919e 0x1de43ee86b50d12 0x14d420a8609087e) (w 0x2b743c287cb0cc6 0x204c40a86ed0252 0x150446785ed136e 0x230c46588c70266))) (q (q (w 0x16a42d583e3118a 0x4ce07088c911a6 0x1d0229acb1701c1 0x150620a84c715fe) (w 0x28742a584cb104e 0x1ed437687a70bce 0x1554468897f136e 0x21942d383e3118a)) (q (w 0x4cc28180e10b5a 0x1b32344c8c911a6 0x119437147418cb6 0x1064088877d176e) (w 0x15342a5868f004e 0x204c3d3812915ba 0x1a2446785ed136e 0x16ac44c88c31196)))) (q (q (q (w 0x4cc28180e10b52 0x150c54688c911a6 0x1a2640781338266 0x253a3e5c5a715ed) (w 0x17b4409812915ba 0x3842d38689119e 0x1502099c8d30266 0x1bcc4038a311352)) (q (w 0x1fdc413825316da 0x1de426584df0e52 0x10c430984051482 0x189c2aa88d10b06) (w 0x231444c88c31196 0x4cc34085a707c6 0x16b443285a90b56 0x1b52202c0e11192))) (q (q (w 0x125c26045418116 0x1a2641284128b07 0x1a245a4840d0905 0x1b0a344c6b10fde) (w 0x287430988270de6 0x17c02d80de8de7 0x186c5cb880d008a 0x16240a2815305f2)) (q (w 0x153c33e8b6d09c2 0x1bd43fb87950a96 0x1c9420a8b79088e 0x10c445a877d0ef2) (w 0x1bcc46886890812 0x258409485e70996 0x204c37f87a713da 0x1ac446389b7102a))))) (q (q (q (q (w 0x230c46588cd080a 0x1a041f188c51132 0x23242d485ab0266 0x16e0998b7b01c2) (w 0xfaa06fc40d0cc1 0x1d9c2f386c30cd2 0x20544bf89ed12c2 0x1a4c2cf4405936e)) (q (w 0x14d402d80e10b4e 0x2f4c0ee405b8266 0x7dc460888115d6 0x2f1442381e5041a) (w 0x14d6281854c8267 0x2aa41fa83a9067d 0x83442388c11412 0x1bf2344c8270412))) (q (q (w 0x184c33846939412 0x176c3098b828de7 0x1a2446880e100b6 0x219402d81e50b4e) (w 0x1a2607088c90b5a 0x23040fc8bc11101 0x2d6442381e51576 0x23242d688650d12)) (q (w 0x16c1f188c501c2 0x16c3448b8d104e 0x7e434988c08d13 0x1a4e0f289e51102) (w 0x211a30ec1e50c39 0xf8c4628bc50d26 0x16c344861d10ca 0x209a344c0e10b4e)))) (q (q (q (w 0x187443286890266 0x3842d383e3118a 0x273c1e2405b80b6 0x11143dd88b481c3) (w 0x50453b41338812 0x187635586ca87c7 0xefa344c6ab0d91 0xb5436446938dde)) (q (w 0x203e1bc86c88dfb 0x782412c2f907e1 0x66c2c948278172 0x2266157864090cb) (w 0xbca44dc32705e9 0xe945a648c58516 0x68437148c98af6 0xc0436e48cb833a))) (q (q (w 0x68c37048cd85f6 0x123c32748cf833e 0xf2c1d083e6929f 0xbec180823e8743) (w 0x11b6236895a93cb 0xf1a4adc0b305e9 0x55c0f14a31855a 0x1fc413382f694e7)) (q (w 0x2a3615c82f09503 0x131a55dc32b05e9 0x1a7c3594aff8192 0x124c2414b178be2) (w 0x2d261aa83c2965b 0x190c31f849708fd 0xaee15d8b6c969b 0x2d6619983a907ed)))))) (q (q (q (q (q (w 0xfd25b4c3a707e5 0xd641e24b6d865a 0x131c24a889e86b3 0x2ec17a489f898a) (w 0xc24309896296f7 0x1b0c4c5860c92c7 0xf42af81669317 0x2e3613e82669707)) (q (w 0x74a5cbc21b07ed 0x217a5ccc1950ba2 0x2d42634bb38406 0x28f42cf4bb78856) (w 0x2efe1ba835c977b 0x2f1609080350471 0x2f46123831f1509 0x78a39ec73d05cd))) (q (q (w 0x28941f54bd382c2 0x2f5e0908238944b 0x16942d085331775 0x2cb42634bdf8886) (w 0x2f860b081dc965b 0xf1a5f2c2c115a9 0x156c2d24be78556 0x8dc11a82f68ab7)) (q (w 0x28961cc8a2497d3 0x2fae0b1816113fd 0x2fb61e7820107d1 0x2f1e3218bc70c79) (w 0x2fbe42881611089 0x13125f8c5bd10dd 0x190a5efc4c917be 0x12842e14bf388ea)))) (q (q (q (w 0x20a25fac6cb0d92 0xa2c4554bf78616 0x1b72455c2e3071e 0x2f8c2114bf98e5a) (w 0x126c27c4be387f6 0x2ff651a82e297f7 0x2b525ffc34d0711 0xfc2600c4010bea)) (q (w 0x137c49d4c03865e 0x301e5448412980b 0x1682604c12303c5 0x14cc2d04c0b8b7a) (w 0x269a606c5a50a3a 0x144c5de49a7884e 0x2d2c5de4c0f8826 0x2ab22dac40b0b6a))) (q (q (w 0x111c2174b4b8996 0x304e222842e9823 0x190a60ac5ed0d15 0x208260bc63f092e) (w 0x20ba60cc097014a 0x306660c88890126 0x2a1a60dc41b0969 0x5442a64c1d814a)) (q (w 0x22140fb882a983f 0x22540c988789843 0x195431f4c2391ca 0x41c0fc8c208cab) (w 0x54453b4c2583ca 0x30a626884b2984f 0x22123a5c74b0e4d 0x1cc2615c8eb014a))))) (q (q (q (q (w 0x23e214dc29b0dc2 0x1dea616c83d064e 0x30be49a800f0016 0x30c6190831b0015) (w 0x2384007800b1409 0x30d606181e09867 0x8d41784c3782b6 0x30e6007800b046e)) (q (w 0x30ca61dc2a1078d 0x4461c4c338022 0x2c00787649873 0x30f644880111122) (w 0x30fe364853d0d5d 0x445014c418d9a 0x310e479800b001e 0x311605e80c31405))) (q (q (w 0x23b25eecbdd0d81 0x31263588c478836 0x312e13f827905e1 0x196632c8c3f1759) (w 0x1aba61fc21716a5 0x276416887338e66 0x313e0248184989b 0x78a5e8c65d17a1)) (q (w 0x137c4884c518186 0x15ec41f4c5389a6 0x315e2bd885298ab 0x316610484df12e5) (w 0x19e262dc5ad10cd 0x9e41334c5d8ca2 0x317e17982f10186 0x4a630c45f0961)))) (q (q (q (w 0x318e06180b7017a 0x2f4a632c16318a1 0x319411b8517154e 0xf12553c2ad0556) (w 0x3340f14c6786ba 0xa9c1e34c6997ae 0x319e5648c66854f 0x77c635c06f078d)) (q (w 0x77c5e283c498db 0x41424f8086978b 0x31b45e24c6f81fa 0x118422d880c978b) (w 0x31c6250866088b7 0x31ce36586c9055a 0x2d3263ac04b0209 0x25bc5524c77855a))) (q (q (w 0x31c4365496f801a 0x31e61bc8c718d92 0x30f44adc26312b5 0x31ee15082ab046e) (w 0xbc405980ad0469 0x1d9211acc7b05e6 0xbd263dc0b3015a 0x2eea63ec0350076)) (q (w 0xa9432a4bbb8a7a 0x13d420484f68cab 0x13ce20684f289eb 0x13de05780b50ec9) (w 0xae263fc4d10bc9 0x91c62582f500de 0x19b2625c27f04f2 0xcdc61e4c818c26))))))) (q (q (q (q (q (q (w 0x1340c24c838662 0x12c2643c223190b 0x1b7251bc54b146e 0x2eec36647718ee2) (w 0x1e442594bbb8d92 0x32262e7845f136e 0x205a645c4cb1671 0x19443644c8d803a)) (q (w 0x3246094862e991f 0x104a649c45f0b29 0xbe44ae4c9589de 0x325e14a862e92bb) (w 0x1b724f9c9f305cd 0x11d42624c998e86 0x82c1cc88bc9937 0x17b44ca86d2993b))) (q (q (w 0x327e2bd8850932b 0x327a650c57b1081 0x15b442c4c9f8ad6 0x32962b6885c9947) (w 0xbc2653c31b07e1 0x212654c2f500de 0xcbc61e4cab8946 0x9f417a4cad866a)) (q (w 0x120c4a54caf8506 0x79c4a14cb18812 0x250e1a983c483cf 0x19ba55ac1f91569) (w 0x21a659c5a70ce6 0xbc0294cb580da 0x32de09a818c805f 0x27c265cc6ad0825)))) (q (q (q (w 0x6324f8c3cf040a 0x1156312845108aa 0x19d22f9c5fd0be5 0x2ad4610467585aa) (w 0x308610f8b68956b 0x99a5acc22316b1 0x2e427b4cbb807e 0x2cbe3548b2e89ef)) (q (w 0x1faa577c5d115dd 0x175460f47eb8022 0x14d62e68534983f 0x2f4261fc15b187d) (w 0x173c557424f849e 0x1f1e2e787c6955f 0x271a3c6c5d70f19 0x112c09945d18ba2))) (q (q (w 0xfe62ea83f88267 0x30024e3c5cb136d 0x93432c4bd18466 0x1cd61ff87348cb3) (w 0x2062112c3fd0449 0x71c61248198b9e 0x227e29c889e9803 0x16d214dc22f0535)) (q (w 0x174c5c845b58822 0x218e2eb88629723 0x28da405c5f71015 0x1c0684a378ba6) (w 0x171c5a740cf819e 0x2d3e2e48c2881a3 0x2dc2612c5c918fd 0x173c5b24b718b92))))) (q (q (q (q (w 0x232610588c896cb 0x1982614c3cf12a1 0x25c25a4c7f85a2 0x171e2e3841b09a6) (w 0x2a636d86fb0151 0x1cba37dca9107e1 0x2384619472f8d2a 0x30ce19383f491c3)) (q (w 0x182a65ec089161d 0x11d45ef4cbf8bda 0x207c269886c9983 0x331616882b89987) (w 0x3312663c63900e6 0x1832662c2f11952 0x95417a4cc98836 0x194433d4ccb8112))) (q (q (w 0x333e3e28252999b 0x33462ff86010cf1 0x1b5a669ccb1085d 0x7fc4344cd580e6) (w 0x336605d84c699af 0x18fc31e80730565 0x337610a83f299b7 0x203266fc0c5134d)) (q (w 0x31c5784ce18832 0x33960f283f299c7 0x2fa2673c4751295 0x30c40078ce98022) (w 0x1b5a618c31b0642 0x2f7a675c00708f2 0x117c3194ced88ee 0x128e251808699df)))) (q (q (q (w 0x33c617a85ef098d 0x1b32557c5ad155d 0x1ccc5d24cf38cba 0x4411d47338cba) (w 0x8ee2fe800b001e 0x1afa391c7230ec1 0x63c37147618c26 0xcac1794cf58322)) (q (w 0x1de03b81b499ef 0x1aba0dacb8b0ef9 0x37e6388c4101be 0x208267cc4df12e9) (w 0x11642d24cfb8616 0x33fe20d888899fb 0xe7c2b8814515e5 0x340e1a6838a9a03))) (q (q (w 0x34164db8791096d 0x2fbe2a1816317dd 0x2112683c0c919e1 0x2c42b800f0022) (w 0x2c3d94d0990ae 0x24b64968011001e 0x342e008800b046d 0x44007800b14e9)) (q (w 0x2eec33d490d921a 0x343e0c988709a1b 0x1322688c1d30ba2 0x13b42094b839706) (w 0x343e0d28d0e9a27 0x214268ac0971225 0x293268bc1510282 0x346600e885d0af6)))))) (q (q (q (q (q (w 0x346e3cd82030025 0x347610181ff1039 0x1c01b82b905e5 0x66c0d2885e9a3f) (w 0x348e0ca88669a43 0x30ba692c00f0025 0x11643184c2f8022 0x2ff43934d278c8a)) (q (w 0x34a6275867c97fb 0x34ae358815111b5 0x25f661280a512f9 0xe324b4c96903cd) (w 0x17c5f24d2d82a2 0x79a697c2e705c6 0x86c1fa4d318326 0x996132860a9a67))) (q (q (w 0x77269ac28b05c5 0xc241f44d37806a 0xe640f883e69a73 0x34ee1a5838e83e3) (w 0xdac11f4d3d821e 0x8da1b5c5fb04da 0x26da69fc15902be 0x16f40df4d41803a)) (q (w 0x35163028bfe9a87 0x1c9c3fe858b0d7e 0x24fc47b4d4792fe 0xa0419e474d8e9a) (w 0x22f2140c10301fe 0xce433d48bd8736 0x98c17a493f8ca2 0x352e049888a9a93)))) (q (q (q (w 0x1afa6a6c475120d 0xe945c34997932e 0x353e00e897e970f 0x1fe25e2cbc503b9) (w 0x15cc1b686a71716 0x35461f386c30d7e 0x190a6a9c05f053d 0x354c173447b88f6)) (q (w 0x15dc5694d5385c6 0xe741ca86e495a7 0x355e05d8c9a9aab 0xfaa3efc0890fbd) (w 0x2dc0ef4d599476 0x35463fe8d509ab7 0x35762b9857717c5 0x4624b3c47512cd))) (q (q (w 0x68436a45858b0a 0x1a4e34987269abf 0x3586192831f0e89 0x358e2e581f9168d) (w 0xf9a54ec6111539 0x1f9c4dc87670392 0xe045684d6592fe 0x2244624d678fce)) (q (w 0x1d12462c1d3077e 0x22417a4d698752 0x35b610f83f49ad7 0x3084190831b0e89) (w 0x21bc4288d6d9ada 0x21ba6b7c1ed03e6 0x7bc0f488511842 0xc9c18d88310e8a))))) (q (w 0x327c4c441ef8642 0x327c67c4d71803a 0x35ce64f8a4c99f3 0x110c33e4d75803a) (w 0x1aef 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,95),(21,130868802688602808906743815),(23,900812294585450633),(39,954875282531164297),(42,109413823348873),(45,11677712430),(59,386605299826214757733571640212996262854666),(84,1582191371073917348503010435743750),(103,927837191354318991),(104,188022327492633),(111,1090003066923942060),(112,133603213262982),(140,916177787583101432530488442964),(148,3416427),(153,1085487371528036553),(218,18777373889419200718953653516160606242),(243,10551960965571212951577),(247,64684652589828459817345055),(248,1441187618913247257),(274,262473514573395310948597170186),(282,463043982848657011876903919646),(283,94018043199622),(284,98416089710726),(285,124806650757288),(287,14905419600110310195234),(288,92918531571846),(289,95117554827398),(290,99515601338502),(295,16174669997),(297,194621209395299),(306,170981038243878),(307,11275657350),(315,96218677174414),(320,4868293345967603203088656224075916),(331,2170465435547780508135207559380998),(333,163425616307353245215308726278),(334,10994736874783114616842),(335,10994736881380184383498),(339,12550774923),(345,837765199746654346),(346,1053944579064430763),(347,1053937981860438154),(348,1053944578930204810),(349,7626468292737746201264895734382658),(358,18112759891526742782501742838389424141),(395,2271877479334687806636249575604240),(424,11289920815357093109778),(428,16308986003),(429,133053390684339),(430,133052988022930),(431,133053390676114),(437,14905496164052754554914),(439,986406529451417742),(447,11437508310083813441558),(464,11806208973589042167833),(470,3481963),(497,28411823021477616710524942),(508,1288077324331507726),(514,4169387547406205648928),(515,14794739153262386675778),(529,12027664488512367419398),(554,8597011493049802629268),(557,2028466291749516073564784185065478),(558,129207382007947),(563,16376488109),(564,12175328519691929477130),(565,869297543963713689),(566,1058459725644292241),(567,129207784661197),(573,1058470171944239243),(593,1067447680156934282),(606,129207314825423),(626,1026937277300465809),(633,959381633421082768),(634,131955422773392),(635,932325396946477086),(644,12470404365078758055954),(645,12470512451469814947858),(646,12470512453668838203410),(653,981902380739747991),(666,12618090910408166268950),(672,963137299094567713750344916998),(682,16175161437),(684,1414193508939948058),(685,986406529451745431),(705,1067467474789310662),(706,963229180482502800010052812884),(709,3547447),(717,51682885386265),(729,247616118703174372530829410332),(730,1794261),(739,1504250109599539217),(744,10551947470165694996494),(756,932333094467477639),(759,15637995687),(760,1917155),(761,1859799),(769,129757137756339),(778,202317723697225),(782,16309256373),(785,1657454966879428688),(786,15638003880),(795,10671472673),(797,1058470720626450610),(805,132506922590289),(806,7464206540632917199438080918487106),(807,1639371844329504812),(809,1085496717980852429),(810,1085496717980590253),(812,16242270381),(816,1080994218401956012),(825,1802349),(826,130307833077937),(836,16309387445),(841,423371354281426970),(845,10671538209),(851,1675403390463148084),(855,134706416484532),(873,3473502),(874,14351864145614343323654),(875,963884133267914886),(876,14499438098204019736582),(877,14647012050793696149510),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,132505110683753),(884,8560226104488653357120),(885,958573),(886,3514655),(887,3547451),(888,1080959577744744497),(889,202317723467824),(890,3350793),(893,106114684657816),(894,16376012973),(895,3514641),(896,3547409),(899,3186967),(900,3318039),(902,3514649),(903,3547417),(905,3514653),(906,3383583),(910,113810192195723),(911,2351198),(913,11695686131284848214050),(914,14499591248083033849922),(915,3539038),(916,3187043),(917,120960977592459),(918,3186987),(919,16443408563),(921,133057081671853),(922,282280555275775397087943393298),(924,2482270),(926,34155991687194967395319822),(928,16175038669),(929,3186995),(930,963869287847886934),(931,11326598117525976858630),(932,2892087),(933,423371354281492522),(934,8855301942176215605295),(937,423388948413816857),(938,132506923581610),(939,3416379),(941,963858841614336057),(944,206715971575864),(946,711649014735487006),(951,3547457),(952,12064621012759039246370),(953,2028448957264014187361744988487686),(954,14647165200672710262850),(955,3318099),(956,14942313105852063088706),(957,1089951383434608754),(958,15052993570294320398402),(959,1080944184179867760),(962,3449191),(965,238047623168022),(966,10551893412126692425745),(967,3481935),(968,3514703),(971,1026942225639637192),(973,702641815480746012),(975,3383639),(977,3449175),(979,3514711),(981,3383643),(982,27808651491856696322809878),(983,3514715),(984,1085496717980950733),(985,1053922586415644778),(988,28413151322158912619364374),(989,132506923507913),(990,1288077324331507738),(992,48384350666783),(993,133605428453563),(995,12322906976431727312975),(996,936862535503962271),(997,14697603155),(998,113808983597127),(1000,1085485721589465289),(1001,7084265876919165763648),(1002,1085497267870892232),(1003,657603620183785518),(1007,114363101437967),(1008,1292566082363998234),(1010,14161502355),(1011,423371354281492506),(1012,423370803921633306),(1013,1026919683100868776),(1015,963884683359764680),(1016,96218677321870),(1017,1844890605994411081750),(1018,129207314800733),(1021,11806208973589243494429),(1023,1053944579265749130),(1024,157232243351566),(1028,1085489020191482032),(1029,31737402160198258094604322),(1030,2028466291749516060052333485178886),(1031,15839207605),(1032,3383667),(1033,3407966),(1034,3440734),(1035,2629726),(1036,517963990832963663),(1037,16309256405),(1042,12953518129),(1043,932333094467453073),(1058,684627416971264024),(1073,34155069322960886986653713),(1074,104575551798932480008347677),(1087,196820165476390),(1100,1062978718233125003),(1101,869290946491195534),(1103,8412710712440176369806),(1105,8338838154005971812416),(1107,34155991687204313848217632),(1109,93702893695753803360682006),(1111,1053947873639292992),(1112,125903880405126),(1114,8634058125577939419334),(1116,1053937981860438159),(1118,51681408974880),(1119,106115221397649),(1122,52178000039512380190535807093535137818),(1124,423388946870272025),(1125,123615100291544634567647238),(1126,117269494144196338226946082),(1127,122407096840658888262115334),(1136,837768498281513018),(1158,927840490828922958),(1174,1053941280395296874),(1182,1639370194860736556),(1183,1085496716772778129),(1184,1504246261309063238),(1185,12550840467),(1186,24025825315),(1187,125359158403281),(1188,113813010628689),(1189,113813011112078),(1190,3383655),(1191,1639371844329545772),(1192,423374103127654432),(1193,131951596798041),(1194,10551947470165694996502),(1195,6420237140058287759494),(1196,1058459725644046478),(1197,792729753027223687),(1198,1950155949793017888),(1199,232752374496471756036974493710),(1200,3449209),(1201,4169360513163453653024),(1202,4280113035199748898848),(1203,1058466322915647623),(1204,287230502117848343158592847897),(1205,1026940026482163865),(1206,3383599),(1207,8634062628074900676755),(1208,3088737),(1209,4169387543007554961433),(1210,4280068011849469591584),(1211,1585315452715278367),(1212,206715971575896),(1213,2892063),(1214,279802862029813605686598426646),(1215,3383390),(1216,3088695),(1217,72846488431781304051630112),(1218,63777983365176),(1219,2891870),(1220,51682952740896),(1221,468422744456232998),(1222,3383611),(1223,1080950781651853342),(1224,2028448957264014187371642338213922),(1225,3481959),(1226,517972787328499750),(1227,63778654502968),(1228,63779258482776),(1229,1058466873409683663),(1230,1630433364417462346),(1231,8412692695292820635790),(1232,1802357),(1233,3022942),(1234,194071587651640),(1235,1085481323139809415),(1236,3547423),(1237,1058448728514674830),(1238,166029477404714),(1239,1531947),(1240,1914089222441615402),(1241,11806425149669892284448),(1242,1080983767806247005),(1243,3506270),(1244,51680805011478),(1245,2482463),(1246,8855139778499468304443),(1247,8670739917045080899614),(1248,932356186829086879),(1249,932341891634348191),(1250,2028404386283890317982686632820742),(1251,3506207),(1252,8634121175970641477738),(1253,13577312593941759467568),(1254,124523528807849813153808416),(1255,1094477525801844870),(1256,170428664791078),(1257,262466865186225991416331452422),(1258,72846340947968885637120134),(1259,2028466290842674116885172300431366),(1260,16375980203),(1261,2629947),(1262,132506923630800),(1263,132506923581642),(1264,106114684551225),(1265,118208238706841),(1266,122105197422654854925770786),(1267,113811198836895),(1268,963850593868234838),(1269,64683988425961073888247894),(1270,3514721),(1271,2892097),(1272,28413151322177056440451101),(1273,1508732266602610702),(1274,3449143),(1275,1292584776276508704),(1276,119861130018911),(1277,3394610785512663023642),(1278,2842939),(1279,981864992377716826),(1280,779210707002622091),(1281,864771402066083904),(1282,837749804301860922),(1283,106114952986776),(1284,120959232483488),(1285,14698537165),(1286,28413151358205853459415069),(1287,1049464071731683532),(1288,87971601719435),(1289,3481903),(1290,1445681871819423758),(1291,120410953302163),(1292,1085496718115152076),(1293,16175161564),(1294,12987016786332369551377),(1295,1058466322915647686),(1296,3383607),(1297,175926222913568),(1298,2398292923257224110102),(1299,157783676993558),(1300,1876188),(1301,2810143),(1302,2547999),(1303,14698561741),(1304,15772115119),(1305,423364756406321166),(1306,3547439),(1307,26599578134329822517215302),(1308,106114617548960),(1309,117660629778489),(1310,125359158419656),(1311,932341891634380959),(1312,14315123807345938333762),(1313,869297544836251801),(1314,229),(1315,96218006151307),(1316,87971601784979),(1317,1589797059895279630),(1318,51683221241888),(1319,3468402267055859392541),(1320,869297543158374545),(1321,1062978718233223343),(1322,113811198828694),(1323,132504104665263),(1324,19647258394225192422604814),(1325,3383631),(1326,2892111),(1327,3416411),(1328,968388282987126926),(1329,231454177542182),(1330,12507189738243388162054),(1331,2941271),(1332,132504104575136),(1333,62871780463815627174445190),(1334,28413151358217949630693398),(1335,196820165247014),(1336,13208949707552724402206),(1337,87421443268750),(1338,927821796849270862),(1339,28411823021477616710500366),(1340,1053929181941620766),(1341,1089999763288121374),(1342,24025776169),(1343,7505387856700126030729720984199195),(1344,96218677100678),(1345,232747236229651964539936358414),(1346,1085497267870630056),(1347,423355959239426062),(1348,132505715417264),(1349,3481969),(1350,70729023428980979902234762),(1351,131955691233424),(1352,12416557208),(1353,11806208971939372072977),(1354,134156593750236),(1355,972895730300797011),(1356,3449203),(1357,6494024117452704669832),(1358,132502963200105),(1359,990878239953150097),(1360,87421711753366),(1361,118208171581593),(1362,1053962723422486666),(1363,8080642281020750913695),(1364,106115221397657),(1365,986406529787314318),(1366,132505111232617),(1367,12765628834200219279389),(1368,134702725243050),(1369,68916852360325877348851855),(1370,105563720646689),(1371,86441664356061815668711446),(1372,968387732895285383),(1373,1085463728604979342),(1374,65289669010057027776749704),(1375,1657386792259018769),(1376,11584965138294637936671),(1377,2028384577127457100133599765872650),(1378,13355924648406880313355),(1379,129207784562893),(1380,12550873269),(1381,1445688469694595098),(1382,716156463458951310),(1383,1085481872358973600),(1384,423355959239458838),(1385,1585318751183118368),(1386,2028404384168011861222355525255174),(1387,1693416687716180024),(1388,6862832853051513225232),(1389,25233883161),(1390,3416435),(1391,1657386792527921231),(1392,11142315338119445266446),(1393,14765433011),(1394,977373487780929670),(1395,869295894494970001),(1396,117657945956491),(1397,106113543676046),(1398,170426852646934),(1399,12765561280205473407007),(1400,936862532081139847),(1401,468422743516561430),(1402,12953452601),(1403,14765744211),(1404,8633913992245169733770),(1405,289712427268365160154757873716),(1406,12953321521),(1407,936862535235526815),(1408,3468397745861227175958),(1409,995415378108162204),(1410,170428060786710),(1411,1085492868750647503),(1412,166029410254862),(1413,1026941125658230984),(1414,14698561693),(1415,10671472663),(1416,196820165476422),(1417,196819158614063),(1418,1982691),(1419,1099006966301868210),(1420,55616491349509745386070151),(1421,129207784259693),(1422,1058466322848465038),(1423,16376365165),(1424,129207784038539),(1425,68916704763853643288092819),(1426,57180913598520),(1427,105563719933982),(1428,1396163716999168031),(1429,117657945423929),(1430,70730204160228680669446282),(1431,133606502260949),(1432,958557),(1433,8707921672962785788108),(1434,1666395090623021115),(1435,94018982895755),(1436,51683221176352),(1437,72543482209186732198461582),(1438,423388948615282714),(1439,132504104468625),(1440,120410617798795),(1441,12953321529),(1442,1504264403787833418),(1443,423374103127719968),(1444,133603213615274),(1445,132502963167313),(1446,8670987648019868237962),(1447,1504264403250921486),(1448,8892389113699881304268),(1449,720663361621205127),(1450,1058460275534053515),(1451,87971601694743),(1452,106114214731921),(1453,1058460275534569670),(1454,124526480584157326647951440),(1455,14765744203),(1456,1531955),(1457,1062978719844114637),(1458,481935743771099215),(1459,901329760518984575619112189995),(1460,106115020095641),(1461,1933405),(1462,106114483224721),(1463,12322848430735546228806),(1464,62128581705807),(1465,106115221364881),(1466,16616688715106468934918845048620662790),(1467,13466573562360965169186),(1468,132506990485703),(1469,932341891634348177),(1470,125359158263965),(1471,132506990485680),(1472,10551947485560669732895),(1473,7637861857213501554830),(1474,15772115117),(1475,175926223011865),(1476,1085495067505336465),(1477,123616834470152191827386402),(1478,15637733510),(1479,67963555842068352477073370509482319890),(1480,103375480398456633684475911),(1481,1085473625417711761),(1482,1085473625417687185),(1483,869295894964723857),(1484,10551947455322220896270),(1485,1067481768373346442),(1486,10738720783),(1487,129757070647499),(1488,8634067138824441004170),(1489,1630361895557636173),(1490,16376537261),(1491,120952588009528),(1492,1026942225773822109),(1493,1666452816124461106),(1494,15772385453),(1495,106115221422129),(1496,522480785271013458),(1497,711654505246343185),(1498,893021),(1499,968388282986668167),(1500,960671696029296940649682370594),(1501,129757674610888),(1502,125359024128200),(1503,134706416214162),(1504,113810125070481),(1505,113810192195729),(1506,12550668447),(1507,8670987639222433071242),(1508,16617053857906804222948496783695994914),(1509,72846451628437177124905160),(1510,12550594707),(1511,120410080764051),(1512,29922832695026112912244742),(1513,118208171499662),(1514,936862535503929483),(1515,98416425255046),(1516,129207382008015),(1517,7859258829188820549779),(1518,4280068014049029718048),(1519,1026941125456904334),(1520,118208238706835),(1521,247614002861602096447494873094),(1522,16616688737389691836617105506075492358),(1523,12550791307),(1524,788210208669253766),(1525,8043748777478558138458),(1526,11806208973588706598929),(1527,7932816107608877383704),(1528,995415928534122524),(1529,1058470171944542378),(1530,134155050057884),(1531,6862837375892594237487),(1532,11031603344631304355874),(1533,1080985420631179408),(1534,423364756406353958),(1535,1396179110363332646),(1536,62871226962395530910769183),(1537,132504104665261),(1538,1090003058870067217),(1539,8892357583554284716208),(1540,116009148244110),(1541,14698496157),(1542,1089991520709853330),(1543,1094500068475109576),(1544,128107467563142),(1545,119311374540934),(1546,1666395641519890482),(1547,129207784546474),(1548,927828394320977935),(1549,12322848427437078470670),(1550,3468343696068628963350),(1551,1540279456911474719),(1552,106115020071065),(1553,8855274911783164182555),(1554,1585329197416046624),(1555,28412966746641680138756110),(1556,3468280652271989293085),(1557,7600923336362504347663),(1558,8929021365024385925136),(1559,8929251051358054056050),(1560,8412584591307564245134),(1561,106114617442449),(1562,788217906391597191),(1563,788217906391621767),(1564,8412526042313250930856),(1565,12550791341),(1566,810742502202261534),(1567,87421443252359),(1568,16242278580),(1569,864790096045736000),(1570,7084337941660231131200),(1571,963875878675734592),(1572,1094480267869478976),(1573,1053944579802652841),(1574,133052987973803),(1575,65289410570967669760229511),(1576,96217938968711),(1577,131955220422673),(1578,85772108242972),(1579,119856968712281),(1580,508958438697672721),(1581,837755298839748666),(1582,132506923630768),(1583,833262699832230047),(1584,100949253964441708053258310),(1585,788217355763310608),(1586,118209245339783),(1587,133053457834130),(1588,62266284428245546518528134),(1589,12550529163),(1590,102815075917963),(1591,435806883542358030672054009992),(1592,134156526633132),(1593,9003092074696912765099),(1594,62870636635070971071570062),(1595,71032730812578761746538634),(1596,1080992565845991596),(1597,6457072074813548388382),(1598,96768768532615),(1599,1080994218401956011),(1600,202317723697200),(1601,8892141388778314014750),(1602,65289410570967669760229521),(1603,65289410719586457463455889),(1604,481935193277063182),(1605,114905274089504),(1606,321),(1607,16376537323),(1608,1878060425422848042),(1609,104576031423286146071388186),(1610,8892357580805304320145),(1611,13355929156955920621615),(1612,11326751249810657181730),(1613,1058466322915647630),(1614,51681408974873),(1615,14362542169),(1616,86871619870750),(1617,1053925882802675799),(1618,1089954680358510679),(1619,106115221545133),(1620,96768768655499),(1621,1067447679351627914),(1622,8892199937224012447774),(1623,128104850071694),(1624,8634058125027780444298),(1625,1657386791521091632),(1626,918845935957803149),(1627,65288783476248604570755208),(1628,1103507266723184821),(1629,13356040359),(1630,10670497807),(1631,1612351895698735142),(1632,1058471271456170126),(1633,927827294809628700),(1634,8744810635517526139046),(1635,130305752514731),(1636,1612345847042400294),(1637,96768767614991),(1638,132506923434160),(1639,224308023345251),(1640,16175112368),(1641,579421832738865784024302960774),(1642,7896138802688328556678),(1643,864776894657339417),(1644,936862535235526801),(1645,8707921672960638042284),(1646,106115221414045),(1647,1085481323139948679),(1648,2028466291749516060051783729364998),(1649,936862533691826311),(1650,12953518113),(1651,1058466322848489614),(1652,564555066033151200969620537478),(1653,1058463574068936843),(1654,1026941125456412811),(1655,13355924648408021327914),(1656,8597119600882410184846),(1657,16175038637),(1658,123615100178952994481725446),(1659,1085463728873414798),(1660,529884280275441697104777707537),(1661,5829819707764255350814),(1662,14698561611),(1663,927828390495969310),(1664,57180443426841),(1665,1396179110363332630),(1666,423381800648753166),(1667,8597119600882410184863),(1668,810742502202212376),(1669,8412526040113959207050),(1670,1085497267870826672),(1671,981870484633411611),(1672,708167594684214036332414230542),(1673,8892357580805304287377),(1674,8929151935873978343439),(1675,117657944973335),(1676,1089954680358535200),(1677,5756041755717075517473),(1678,83572547657757),(1679,70729023428980979902242951),(1680,711654509138894875),(1681,6862891406993494630427),(1682,564555065922452710034360025104),(1683,1630433370859986986),(1684,1085495067438088337),(1685,1094476967924981783),(1686,1396163716999069727),(1687,3367548648892260790728930442054176270729756678),(1688,10551960980964509982745),(1689,106114684543121),(1690,1360181098931675174),(1691,87971601703047),(1692,11806425149670160719904),(1693,1396148322628190227),(1694,1396148322628231187),(1695,968367938397724810),(1696,428),(1697,120407261946004),(1698,11437499297388074328120),(1699,4280162593489897873464),(1700,792729753027199111),(1701,7895918079570966880271),(1702,8670956120623251374158),(1703,413),(1704,560838512118012485123487381161944920899616),(1705,747805852612901954708832616486),(1706,1842027227001487394),(1707,8670956117324985655441),(1708,96721961640372293482184736),(1709,96218006151313),(1710,30226429398163303676043270),(1711,963137300016918435382201303046),(1712,8892294512816187367510),(1713,35738154893343),(1714,28412155107921784841060383),(1715,28411970635976346995777562),(1716,64684652625860011387723862),(1717,96768768655375),(1718,7896075754493575372886),(1719,7896075754488809660447),(1720,117657945374752),(1721,963853889449984032),(1722,117657945473056),(1723,1085495067035623600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d126bcc14d0da9 0xfcc190831b06e2 0xdc452b4d7b87ea 0x23b451d83e69afb) (w 0x1b345bf8b7c9aff 0xbe445e4d818cba 0x19bc5da85e49b07 0x1dac3b68a8b13da)) (q (w 0x23b25dac4df1ab2 0x205c6bf4d599b06 0xed43c68906902f 0x95433e89d1160e) (w 0x104c3a28cc50c42 0x196c32889a90b16 0x1b3439386a90d56 0x35fe46d89190d96))) (q (q (w 0x6226c1c24904cd 0x144625869f0a36 0x347c6c187450be2 0x2dfc3628651198a) (w 0x16fc5be81b71512 0x360440b8d7f0b7a 0x222c6ac88ed1232 0x6de00e821d1062)) (q (w 0x6dc48e83151769 0x23b410e801d1062 0xb4e16981ba836f 0x146e2de89f91ab1) (w 0xc943a286ab0d96 0x137c3374817863e 0xc8c3b588311516 0xb5451d874507d6)))) (q (q (q (w 0x1b2c36686ab0c8a 0x247428d88ed05f2 0x4bc0b4451b902e 0x14468f818b031a) (w 0x1d146628c4b1512 0x1aac32d86510826 0x360436586cd0d52 0x322c33e40519232)) (q (w 0x19446628d1f171a 0x16f45be89f916fe 0x24646c080510b4e 0x74309899680a3) (w 0x28ec365891d0d42 0x6d626b81b48ed7 0x25fc30987671aa1 0x16f44fc8a3b117a))) (q (q (w 0x146c028891d0ed6 0x23b44548917036e 0x7461440518d02 0x14443788ed05f2) (w 0x263446241b791b6 0x2e3228dc7670e2a 0x146c1f3476b806e 0x21bc0c983cf1476)) (q (w 0x144476801d11b6 0x2612028c1b71116 0x6de00e86a1193e 0x1b2c28dc5a71ae9) (w 0x21441cc8817836e 0x412028c05111da 0x18743a248c5809a 0x21962d6886492ff))))) (q (q (q (q (w 0x22f24cbc01d12a1 0x167c48a49f9803a 0xef434681a509f6 0x351a408c98d1022) (w 0x204c56e868b1476 0x1b2c350891f069a 0x2ed6028801d11b6 0x204a614c65d0e89)) (q (w 0xef43ab8c8b803a 0x236c51d8d649a8f 0x222c00e834111da 0x8746554d51976a) (w 0xdd40df81c30da2 0xd6c006811d049a 0x1a5436541c386be 0x35441e7886f0386))) (q (q (w 0x70e47688db176a 0xd041a68051123d 0x6dc365405191b6 0x23b40dbc8510732) (w 0x12143b941c38386 0x534030835f8a46 0x164c2f185e5028e 0x27b44aa85d115de)) (q (w 0xef43ac86ed0f5e 0x2df448a8431034a 0x245c47e801d0b7a 0x169c44588a91232) (w 0x2b2e0c98aca8da3 0x51c0a680590da9 0x1b740c98ab703a6 0x1c4c37681b3058e)))) (q (q (q (w 0xe5c1c983bd0eb2 0x245c47e83e907ce 0x64c2d388ed1152 0x222c368886f1596) (w 0x17c1af4059803a 0x178c2f28147029a 0x74c1e08aef0b26 0x26343d589ed03a2)) (q (w 0x6943b3876d0e2a 0xf044fe8aee8367 0x53436a805f00c2 0x6940e881d3028e) (w 0x87427788c4858f 0xc441898831123a 0x74c16380890dba 0x694454891711fa))) (q (q (w 0x117c270435f85f2 0x2e2c3ca829d0622 0x1df43928731047e 0x19c29184850ef2) (w 0x2bbc2c985e30bca 0x1d5c52f87b50782 0xfac1af87170e2a 0x10c40d281b31476)) (q (w 0x21bc2de8b7d122a 0x1641e683cf0796 0x22a448c891711fa 0x169c44588ed05b6) (w 0x148c5e44059803a 0x164c1c385e3079a 0x7c41d083eb090a 0x1ee452f89f50f6a)))))) (q (q (q (q (q (w 0x1c5c38c87150366 0x10c40d289550f5a 0x23f42de8b7d122a 0x169c4548919122e) (w 0x1f8469841b38732 0x6cc43783cf0326 0x7402c88511a2e 0x23b446d80510386)) (q (w 0x23b444581f91116 0x16600e872680a3 0x27aa0d9cc8d07cd 0x30dc0ee81df02ae) (w 0x7c602881c38422 0x6da1afcc8d07d5 0x2d1a0dbc8ed03e2 0x6dc43783cf1476))) (q (q (w 0x81400e88ed11b6 0x6de0db886f11da 0x1f520f8c34d0fcd 0x134c4838aff16f2) (w 0x246400e89f10996 0x13861cd83e6870f 0x8142f287bf0ede 0x169c33d84cb003a)) (q (w 0x85c0ef46d190de 0x241c41880c90e2f 0x27b42f28c2509be 0x23241f388510eda) (w 0x146a38cc8ed1476 0x6dc0e188510416 0x2be20e1c8ed00a2 0x32ec32882f700e6)))) (q (q (q (w 0x134c48380c9070e 0x236c476801d13e2 0x131402881b70b4e 0x134c48380c915fe) (w 0x14419583251062 0x169c00e89f10996 0x236c0e1886f036e 0x327a1c3c2f911da)) (q (w 0x20c405b81df042e 0x28341c3891d09be 0x169c028801d13e2 0x236c0e1886f036e) (w 0x2e321c3c2f911da 0x1974662867d1a3e 0x179436884cb0ca2 0xf9c48e876d13da))) (q (q (w 0x14400e82050e32 0x21bc1e781b70b4e 0xe1c47688db0386 0x1d2468140519476) (w 0x327c48f839f143a 0x35b44bf88511a2e 0xca448e831b0642 0x740f783271062)) (q (w 0x39c2458a40836f 0x1eac02182c70b2a 0x1ed40c489a90e02 0x1ee42f2813d0f7e) (w 0x1982021c1930b5a 0x116424b88631a9a 0x10c073c9150b42 0x158c2bb8573069a))))) (q (q (q (q (w 0xde44ba8cf9123e 0x1b3435086ab06f6 0x22a448b88fd0d96 0x64c48e84df003a) (w 0x70e1e986dc8087 0x1ed44d48811058e 0x23f42d685e50f7e 0x39c1a688a9122e)) (q (w 0x1a84355839d123e 0x64c36586cd0086 0xd8417c81b710de 0x7bc18d83210e8a) (w 0xc9c41884df003a 0x1312021c329123a 0x2ce2073c94b17f6 0x7426f80430b4e))) (q (q (w 0xca448e83271062 0x6fa021c88b03de 0x6de66e821506ee 0xfcc10c875b19f1) (w 0x80c36586a106f2 0x20c400e81b710de 0x21441048b38836f 0x169c41884df1ada)) (q (w 0x21bc1018b3883df 0x137c0db85a703de 0xc6c1908745003a 0xca448e83271062) (w 0x10e02888db0086 0x312a0dbc3790d95 0x33e20f7c28718ba 0xb1e0f7891d1342)))) (q (q (q (w 0x2a4441881b70e8a 0xfd41f882210722 0x1446b7801d1ada 0x122e0db83f0870f) (w 0x2902368c1ef1851 0x5342d881d30a82 0x15dc2b986ed028e 0x26244db8ad11672)) (q (w 0xebc111883109be 0x74454891711fa 0x327c4b445418326 0x24742a083a910a2) (w 0x1b2c36686a10da2 0xe1c43781930916 0xfd446d801d1ade 0x10c02883f10722))) (q (q (w 0x20c416383ae870f 0x34cc0f282190eb6 0x222c24583f507e2 0x10c028801d070e) (w 0x34c45f88914858f 0x178c3df89a912aa 0x169c4288d17193e 0x2dfc6864387803a)) (q (w 0x1b4648c865d0917 0x1d1436885411239 0x35b41d383a910de 0x35bc1fa83f1070e) (w 0xb1c021805111b6 0x79410c8d72870f 0x741c3888b07ea 0xb1c2d3804300a2))))))) (q (q (q (q (q (q (w 0x14638f878c8087 0x752163c5ad1671 0x68436a809f029a 0x359c46686ed033a) (w 0x7e46b18951138e 0xe1c1c98d62870f 0x183c14a8252870f 0x55400f802705d2)) (q (w 0xd2c46687290e0e 0xe241c68bff0686 0x34f43f3454184ba 0x1b46393858b0696) (w 0x19ec54484a10825 0x1c6619c8d288e03 0x1c7e1ce82570711 0x1c9617481cf071d))) (q (q (w 0x35e23a4c19d1abd 0x94c3054795828e 0x96c12b89c48f5b 0x1d2a3f0c28d0526) (w 0x94c307474b852a 0x29f23f3c7c50046 0xd2c4e286e3199e 0x2e1c2a083e49023)) (q (w 0x1dbc51a858b0f0a 0x28ec1c38727102a 0x74454891711fa 0x317448e438791da) (w 0x231c1c388da90c7 0x14b435343878086 0x15042bd8adb0ea6 0x271437280990ff2)))) (q (q (q (w 0xba4171801f0602 0x27441c68bff0766 0x28d42c589610f0a 0xf3412e8727102a) (w 0x22a448b88fd0796 0xe1c00e8043118e 0xe1e51d88ed11b6 0xbf40ec821b1061)) (q (w 0x73c00f888b1022 0x22a448b88fd027a 0xe322a0c05d0112 0xbe42a0875395ea) (w 0x9741df82e305d2 0x184430988628a83 0x9c173860d05f2 0xbe462e4863803e))) (q (q (w 0x184c011891d05ce 0x94c305860f0c22 0x218c1c68d550f8a 0x1504149828d1022) (w 0x22a448b88fd1236 0x78c445454184ba 0x2046044813d039e 0xb8c17482f90ea6)) (q (w 0x2b523a9c295077e 0xa4c146839510c6 0xeec38f8389071e 0x974454891711fa) (w 0x218c1a6854090c7 0x162c3c287531236 0x20543688757146a 0x150612e88130e4e))))) (q (q (q (q (w 0x236a368c39119b9 0x7402188c70a82 0x86c0ef4541870e 0x23444588310ea7) (w 0x3172431c0890132 0x1844309891d066a 0x1d143288688918b 0x231630988c5123a)) (q (w 0x231448e832f18b9 0x2712462c6110c26 0x23f41c68863003e 0x1b72464c8a9122e) (w 0x1b824b4c795072a 0xb8a4bfc09f0132 0x1a9a4dbc2c5051a 0x1afc36187f70ae6))) (q (q (w 0x232443182710dc2 0xbe457a838d003e 0xd2c1d982e905c6 0x1a0445488fd0686) (w 0x1fde12e89b712c2 0x1a0431388c50f59 0x1fa440882e890c7 0x218c48d82951023)) (q (w 0xe241c78d550f8a 0x162c3c289b70fee 0x245c3938815146a 0x236c12e801d1152) (w 0x10c4638541070e 0x1c9c51a88108fef 0x222c3ad83f29023 0x1b7440882930f2a)))) (q (q (q (w 0xe3c38f8391072a 0x28d42c589b717fe 0x22a448b88fd0e4e 0x9743fb891f069a) (w 0x7402188c711b6 0x222a021c541070e 0x14e438043879a2e 0x1c063ca86dc8a83)) (q (w 0x2f7a393c9bb05c9 0xb54320475b9642 0x13b464a47f7859e 0x218e14a83ba9023) (w 0x231619b83310e89 0x11a420b84cf0961 0x7ba258c7890efa 0x17b434741ef864a))) (q (q (w 0x23266548a8c8f13 0x193a4dbc5a71529 0x116426149bb96ee 0x184c4d186708987) (w 0x204c09486329347 0x2942e849c78bda 0x1f7e3ef863093d7 0x288a3a3c74706a1)) (q (w 0x1c440d549f1860e 0x132c08041ab8db6 0x1c4606382f48203 0x27f61fd83ff0aa1) (w 0x95416f82f500b5 0x1d1a506c2f90112 0x1df23a3c231022a 0x2a362b4856509b2)))))) (q (q (q (q (q (w 0xc461cb831107d5 0xd94391c72307b1 0x2dde20d8b129597 0x207a5c3c3930db9) (w 0x134441d4b8b8126 0x24225dacc53105e 0x2042094bc989a6 0xe6c1cf884a97e3)) (q (w 0x345c0a2884097f7 0x2940ea4c298a86 0x254618489509897 0x104a629c00f1a15) (w 0x28ca64acb7d0e82 0x194441c4a3384ba 0x24d46174cab9076 0x2d1e1cd8b46985f))) (q (q (w 0x2e6a662c6210cf9 0x20aa5cdc0730c72 0x26ca67cc8eb012e 0x1df2685cc2513de) (w 0x1b522d7c5b10b5e 0x12ac2ca8591022e 0x3332686c0a3013a 0x27cc60d47f78fee)) (q (w 0x17dc35e49f384ba 0x54448a46bd8bf6 0x34f63768b989a2f 0x1652546c6e51519) (w 0x204c59c8a5f090a 0x13ac66648138b56 0x354603f81c09a9b 0x349600580111a49)))) (q (q (q (w 0x35662db81370379 0xba23d6c7290f59 0xc2445e47398e72 0xcdc3108d28917b) (w 0x359603c80fe9abf 0x207a6b3c04b0305 0x33226b6c205041a 0x15ac3614cc984ba)) (q (w 0x14fc0c24d6f8736 0x106c3074d738a72 0x35e61aa83c49aeb 0x3334328844d1775) (w 0x17c3704c5d98ba 0x36064a381bc9aff 0x3c00580110f35 0x36162de86cc9b07))) (q (q (w 0x3c00580110efd 0x3626102886c9b0f 0x362e1a685030d1d 0x22dc49789031321) (w 0xbe404481029b1b 0x1534670854e9b1f 0x36460f6886899c3 0x21a2560c2951581)) (q (w 0xb3c6294d938b5a 0x238c55788669b2b 0x365e0f68866955f 0x2ffa6ccc25d197d) (w 0x290c1f84d9b84aa 0x367e3b089369b3b 0x33226d0c76111c9 0x7dc40f4da38c26))))) (q (q (q (q (w 0x9346384da583da 0x33ee67d88949b4f 0x24da6d4c1f71051 0xcfa6d5c8e5052a) (w 0x2e4a6d6c249049a 0x2ecc4104b938446 0x2944414bb39b4a 0x2fdc4724daf91b2)) (q (w 0x2444185882e97ef 0x36ce0f68ab69b63 0x36d644481f7105d 0x36de12686ab18e1) (w 0x36e642d820b11ed 0x36ee0fc81f31095 0x36f60fc820b1081 0x44007800b13fd))) (q (q (w 0x20741968d0893ff 0x20fa684c1f703e6 0x217a6dfc1f303da 0x37066df884103fe) (w 0x213a498c9311b0d 0x13444c44d878af6 0x248e49189fe9b87 0x361c269857b1039)) (q (w 0x34ca4ffc5e30bca 0x314c1e14dc5865a 0x214410488309b8f 0x372e41b8d249b93) (w 0x347441f8209103d 0x373604988289a3b 0x254a6e7c57b1091 0x178c2f28d8709a2)))) (q (q (q (w 0x7dc10488409ba3 0x20840f9881c9ba7 0x7fc4364dd39ba6 0x7fc43c4dd5909e) (w 0x31644884dd790b6 0x4e262cc84f105e 0x4e60dd81c10a7e 0x8846ecc32d07dd)) (q (w 0x377623a8bc69bb7 0x12344b0852d0575 0x2054309899909b6 0x1cca6efc989149a) (w 0x194466d4733849a 0x378e5908cea9bc3 0x2db2169c3ed05a5 0x69441443ed8442))) (q (q (w 0x7540e880931066 0x244c269883c9bcb 0x37a637e8c709bcf 0x23726f5c6131649) (w 0x30846924c5b98b6 0x20de0fb8da5106e 0xfba692c2d5067d 0x65446e4da5843e)) (q (w 0x2afa6f7c8671bdb 0x25544384abf8c26 0x88c5734df1956e 0x360e43a8d829be7) (w 0x37d642d856d1239 0x37de40f84df10f1 0x37e626584c71769 0x236a651cca31235)))))))) (q (q (q (q (q (q (q (w 0xaca6fdc8490ada 0x2dc46ea4b37966e 0x1dfa6eaca4d1bae 0x345441e4dfd9bd6) (w 0x37fe05f81e29a2b 0x1d32251c2d70945 0x5745f7474d85b6 0xdae116836a97df)) (q (w 0x31822e9c5d31835 0x17144324c618b9e 0x21962e58db28b8b 0x2b4a6d9c2131421) (w 0x34246dd4ad38b92 0x2a166688a849a13 0x309a561c22f1585 0x8c43f045d58baa))) (q (q (w 0x26ee2fc89ba8fc3 0x1ee24eaccd113a9 0x173460d45cb8b96 0x25f62e4897c8f73) (w 0x30724e2c2311389 0x173c6824c1b8bae 0x1462eb8050983b 0x33822ebc5cf1a19)) (q (w 0x1af415d45cd8b9a 0x173e2e78c928577 0x12c22a0ccd10a81 0x134c25944b18b92) (w 0x13ce20584f28b93 0x1474299840d1741 0x16b440f4ba1954a 0xb446294c279066)))) (q (q (q (w 0x33863f58dc69927 0x28f436587411971 0xb3c15b425184a2 0x20cc55f89269973) (w 0x343669283f49a0b 0x174a6e3c649047d 0xc2c41c4e018f1e 0x23f26d5c2951b56)) (q (w 0x15ac46d49fd93fa 0x380e1b2880a91b7 0x2f8e305802917c5 0x2472702c56b0e89) (w 0xc841fb4e078ad6 0x382e2688b5c9c13 0x2232706c25515f1 0x2872707cd211a1e))) (q (q (w 0xa846294e1183ee 0x385626885d29c27 0x36ee6dd8dbd1109 0x318a70bc2091055) (w 0x2122631cc45041a 0x292270cc8d50416 0x2dc5664e1b842e 0x387e0578cea9c3b)) (q (w 0x10962128a0b0825 0x168427d85a714d9 0x2bc5aa4a6d8b4a 0x388670b884a96ab) (w 0x388e097821d0305 0x134712cb7d037d 0x36444424e27825e 0x11ee157847a9b23))))) (q (q (q (q (w 0xf22714c21d0375 0x23ba715c239046e 0x7e442f4d939b26 0x22226c8cd91040a) (w 0x60a716c8eb03f2 0x1d92572c18715ca 0x1b52717ca0303f2 0x7c6bf4e318222)) (q (w 0x16ac3be4d7f847e 0x2f560398bd49c67 0x1e2271ac0ad19ed 0x265447a4e378a06) (w 0x1ccc6f04e3991f2 0x103c24b87d49c77 0x103e45a84c10812 0x38f622284490311))) (q (q (w 0x115a71fcc4711d5 0x1302027c621009e 0x2f244194e41960e 0x25764ae87be9793) (w 0x207223fc4bb08fd 0x1e6a25dc20d0416 0x17b46774e43840a 0x20aa723c8eb1c8b)) (q (w 0x35b66b688690406 0x392644881f911e5 0x3564081804d1a25 0x38d403c80ad1536) (w 0x9fc7094d138656 0x2fa26acc2f505ee 0x346064e138192 0x32a612a8ca89c6b)))) (q (q (q (w 0x17fe2ff86010ced 0x2852725c4470859 0x167a50ac9b30612 0xe446814e4d8a2e) (w 0x30a41c34e4f827a 0x39461978c52870f 0x2d4a729c25d13a1 0xd144e84b5382c6)) (q (w 0x395e0ae8e1c9cab 0x213a72cc5130b3d 0x81c42d4e5b8ae2 0x394c4684e5d9076) (w 0x394e13c83f691a3 0x77a72fc2ab1501 0x3140f14b219642 0x4ea731c1631cc3))) (q (q (w 0x39960c2818b06ee 0x207a23ec49508f9 0x224a0fac1f503d6 0x1256446888916ca) (w 0x23ba733c1f911e9 0x8344174e6983f2 0x83441c4e6b91d6 0x39a6734888c9cdb)) (q (w 0x20aa737ce671125 0x82c42c4e718656 0x97439c4e7391ea 0x27dc3c64739803a) (w 0x20224fbc01d09a6 0x36cc3d948098936 0x38261d48e089ceb 0x39de00e8bfb1371)))))) (q (q (q (q (q (w 0x39e609781590309 0x2c0a73dc65116fd 0x134444a4b038812 0xc241f24e7d9112) (w 0x388625d8e209cff 0x2da451c8b591b05 0x7946198dd29d03 0x3a161108c329d07)) (q (w 0x21e26c4cd8911d5 0x36245b888f7040a 0x23da5b8c01d149a 0x2cfc6e949bd937a) (w 0x3a1e2688db89b13 0x1faa744cc2b0e71 0x382745c3550542 0x3a2c1e24e8d97ce))) (q (q (w 0x1fc15b4e8b878e 0xaac11b4e8f80f2 0x3a4e2f58bc69d23 0x6ea69ac2f91a69) (w 0x7440a4e9582f2 0x745138c4a902b 0x135404b873c944f 0x3a5e47b882b0e9a)) (q (w 0x80642f82011041 0x374274cc15d1599 0x7462c4987930e 0x3a6e6a787b498b3) (w 0x2cf24c3c01d130d 0xcd47284b3d803a 0x19445dd87d49ca3 0xe4445f4e9d948a)))) (q (q (q (w 0x7d60fa82009d3f 0x742100c01d17b9 0x740ea41d1803a 0x152e00e854a83ab) (w 0x178a2f3c01d0bcd 0x740e945e3803a 0x75e00e81d683a7 0x164a2cac01d0b29)) (q (w 0x742c84593803a 0x179600e85e48b23 0x153a2f0c01d0bc1 0x742a8454f803a) (w 0x153600e854c8aa3 0x27322cbc01d0b2d 0x7425949cd803a 0x12d600e84b48967))) (q (q (w 0x2a1a25bc01d096d 0x745414a87803a 0x257e00e895e9507 0x293253bc01d14ed) (w 0x7450e4a4d803a 0x2ade00e8ab6943b 0x26e24b9c01d12e5 0x742cd49b9803a)) (q (w 0x261600e89848b37 0x2e3a369c01d0da5 0x743f44b8f803a 0x2b4600e8ad08fd3) (w 0x16a5b7c01d16dd 0x744c4405b803a 0x293e00e8a4e9313 0x2ec24cac01d1329))))) (q (q (q (q (w 0x744ba4bb1803a 0x2f7600e8c9c92eb 0x266259cc01d1671 0x740f34999803a) (w 0x327600e8d1083cf 0x1d2a688c01d1a61 0x74163474b803a 0x271e00e89c6858f)) (q (w 0x2d1a5fec01d17f9 0x745194b47803a 0x27ce00e89f29467 0x204a506c01d1419) (w 0x743494813803a 0x27fe00e89fe8d27 0x22f2698c01d1ba1 0x741f148bd803a))) (q (q (w 0x254600e895087c7 0x377a0f8c01d03e1 0x746f54dd1803a 0x172600e85c89bbf) (w 0x37c26f5c01d1bf9 0x746f24df1803a 0x2c9600e8b249bcb 0x27f26eac01d1ba9)) (q (w 0x7471c49fd803a 0x370e00e8dc29bfb 0x268a202c01d0809 0x7458049a3803a) (w 0x312e00e8c4a9603 0x3842536c01d14d9 0x745d34e11803a 0x2e9e69e8d40803b)))) (q (q (q (w 0x16a541c25d1505 0x1e9c2a74d3d85e6 0x28ae51585509c73 0x99a2eac5d51081) (w 0xbca750c2f3006e 0x246a3b5c2f10ed6 0x348a3dcc45f0f72 0x222a4aac1d112aa)) (q (w 0x352c4184a839506 0x352e15087449a47 0x6f2751c09503a9 0x15e43be4ea580f2) (w 0x12443374ea78aea 0x135c3da87e30bca 0x3aae05284b49d53 0x3ab626685ab0bc9))) (q (q (w 0x712072c4df01c9 0x64c0e94eaf96fa 0x1c9e39381d49d63 0x3ace29281170ee5) (w 0x1dca75ac26d05c5 0x2f92085c52f0216 0x43c031802504da 0x7540e982e705ca)) (q (w 0x14be1b489a9146a 0x43c01280630dc5 0x312c0e982e705ca 0x2f96052871512da) (w 0x77275bca5d0bc9 0x14bc1f44eb98426 0x1dea297c76f07d6 0x3fa75dc0b10156))))))) (q (q (q (q (q (q (w 0x77444b4ebd9022 0x3b060f281f91d7f 0x3af60bb81371d79 0x55c0ad8db30ef5) (w 0x217443d883d1d82 0x82c102820d112e 0x27b42f04ec183f2 0x702761c56b1a82)) (q (w 0x57448f8ec30b4e 0x1a41048de710ba 0x36cc0ef883d017e 0x55c3bd4ec583ca) (w 0x6dc5034ec782b6 0x3aec0ef4ec999ba 0x82441e81e51d77 0x3b2e7628ec710ba))) (q (q (w 0x77c0dd80eb1a65 0x82441e8ecb0236 0x7947628ec710ba 0x3b0a08dcec111f2) (w 0x28447634d338996 0x7fc101885d107a 0x46e0f2811b10f6 0x3f46ed8333185d)) (q (w 0x3b160bb8179026a 0x3b1e1d483a7185d 0x22fc43d4ecb87de 0x3b3643d807f1d8e) (w 0x21ec7668ec50375 0x3b3626089129d8b 0x30bc767c1350375 0x3b4676580eb0666)))) (q (q (q (w 0x3b4403f8e951bb5 0x217441e887b1d8a 0x225c0f981f703da 0x3b0447c81e50236) (w 0x4d45738c2e8237 0x6ec1f68ae79d8e 0x60c07b83ee9d2b 0xfb47638e9515ce)) (q (w 0x7dc0f6883d10f6 0x23e40f281dd112e 0x41a573c11b1d82 0x30ba74ac185128e) (w 0x7cc75f4d679ace 0x79408d8ae710ba 0x2b9e4d480588237 0x2bc6b24ebf83ae))) (q (q (w 0x6f40bf81069acb 0x26a40ea417f8102 0x3b1614a87e89d83 0x14ee29d85390d95) (w 0x11fa768c21903b9 0x14d4477447f8926 0x3b5652f85969da7 0x280a596cb2d0991)) (q (w 0x2cf276bc16302c2 0x39c44604ed98a06 0x3b6e192805a9ce3 0x33a6007800b19d1) (w 0xae400380c119a9 0x1c66a42b5856a 0xbc266ac2b71172 0xd344724ea19d42))))) (q (q (q (q (w 0x3b7e17b805a9dbb 0x38d615b80731c69 0x212a770c49d0d99 0xb0c1df4ee3828a) (w 0xb0c4dd43bf8596 0x3b9e1a6838e9dcb 0x74a186c30d0dc9 0x9743064ee98126)) (q (w 0x3bb628185509dd7 0x3bbe3b689ed0bc9 0x25566f8895511b9 0x20526f8c6511775) (w 0x3bce3458ef19532 0x7ac04c879503a1 0x3bde54586d29deb 0x23aa77cc4190c11))) (q (q (w 0x2a2c4e54efb8736 0x154277ec6d306be 0x152425b4eff8f4e 0xd7a780c79103ae) (w 0x1ee42594f038612 0x75c25785508f73 0x6540f344af8b2e 0x3c16275867a83cf)) (q (w 0x3c1e05980470209 0x27a24a1c94313d1 0x3c2661f8db31c36 0xfca785c20511d9) (w 0x10c0f28f0d9592 0x1d1419983f49e1f 0x3c3e0f28b6d1e1e 0x26c43694f0b9e16)))) (q (q (q (w 0x2144784888a9363 0x3c2c437820b03f2 0x222a785cf0f11da 0x3c2c41881f70c6e) (w 0x1bc1e380429e1f 0x222c5248f0f13d2 0x3c2c6e4883103ee 0x56c7684f0f83ca)) (q (w 0x7dc476888b1e1e 0x3c2c418820d1b92 0x31ae63589e89b93 0x29240ee81df02b6) (w 0x2b2a785c2110086 0xea45544f0f858a 0x247446281069e23 0x3c5601a81849e27))) (q (q (w 0xf9a076c0ed1b01 0x257c38a87671e1e 0xe4409e81d514ee 0x22a448b818d030a) (w 0x9a40d683b11b92 0x222c0218f1111da 0x22f448e495f8112 0x41c4638a779022)) (q (w 0x62c03c80ad04fe 0x372448c81690482 0x4bc09b8f1111da 0x360610e804b12be) (w 0x29dc083845717e1 0x231c0c5827f050e 0x360405980350072 0x372448c895f026e)))))) (q (q (q (q (q (w 0x3c44476804b043a 0x14b45f2877c92bf 0x28ec1f586c10ece 0x179c2f184cf099a) (w 0x245c29787bf100e 0x23b46e488fd1152 0x160253bc5631e22 0xa1c2288183026e)) (q (w 0x160674783c688a3 0xa240c080ed0cf9 0x2474025821d08a2 0x241c53b82f90612) (w 0x2d401a8037118e 0x3c4447689190166 0x13b408340378112 0x4dc40841818102))) (q (q (w 0x201a076c21d01da 0x1144361813d1d82 0x28ec076867d0c22 0x12c10e8dc91232) (w 0x257c2b180891e22 0x372420240ed9116 0x158c78888ed1476 0x3b6076891d12be)) (q (w 0x904228c12f0379 0x241c2f18d650b4e 0x231c2978a770f7e 0xbe419180eb01ea) (w 0x257c2b1803701da 0x23f445489170112 0x23b4025821d1b92 0x258a01bc88b1e22)))) (q (q (q (w 0x3c444768dc91476 0x26ca076c323118e 0x1efc3b780f59476 0x23b46e480f489db) (w 0x1040bc828881eb 0x904226844304c6 0x113609b812f0826 0x11340c683910809)) (q (w 0x372448c80f500b6 0x132c4bb87bf0ede 0x6fa226cf1111da 0x251c2258413026e) (w 0x3f403c8081089a 0x87448c80ed020a 0x3b601b888b0096 0x112e48c8947037d))) (q (q (w 0x4f46258d5900b5 0x112c0c6818504f2 0x4dc48387bf1352 0x132c40884eb12ee) (w 0x3b448e88c5020a 0x92410e8dc91232 0x10c78888ed0096 0x2dd2076c0371116)) (q (w 0xe34010805d06ca 0x26a42c581d50716 0x169c2f285cb0f7e 0xfac1f382c5037e) (w 0x6ac3718e328897 0x1794010805d022a 0x7540e8838b071a 0x1db438a8a2113da))))) (q (q (q (q (w 0x15cc265844b0ece 0x9fc09e81050aee 0x245c0c681850722 0xec46e488fd1152) (w 0x12c134821d035a 0x222c0218f1111da 0x9a60768563006e 0x90420984430081)) (q (w 0x9e407e80790102 0x12c10e817904fe 0x283a020c12f026e 0xa2607e82890102) (w 0x241c3b387151895 0xc8c46384e501ea 0x4f40b4803b0512 0x204448e80410316))) (q (q (w 0x3c4410e8dc91232 0x158c01b888b0096 0x9a4097813701da 0x104c01e84568077) (w 0x1e4040818b0482 0x41407f827f0506 0x9a409b812f0076 0x246401b80ed0ac6)) (q (w 0xde785804b043a 0xee2d385631499 0x372456481bf196e 0x3a2c1ae81350086) (w 0xdc10e8919078a 0x10602380090086 0x2f9c1e389431a95 0x10602180370082)))) (q (q (q (w 0x27a2076c3911a15 0x1fc0dd812f054e 0x41207ac21d0086 0x158c4a385e312ba) (w 0x1e44a142698b4e 0x8743a281350376 0x3d607a8043006e 0x1fc144cac90e89)) (q (w 0x10c01b821d0376 0x23b451d82688897 0x1d142258cb71552 0x24640df81bb00fe) (w 0x11c10e80371b92 0x25f4483444b81ea 0x3af42d384e5123a 0x1d1403f81c101fe))) (q (q (w 0x4f42258137026a 0x3c244458dc91232 0x87402088c7006e 0x23b2225c0f5008e) (w 0x62c48e890701da 0x251c40884e5065a 0x70407f80fd0b4e 0x4dc09a874500fe)) (q (w 0x3b610e8dc91232 0x1d141d3826911d9 0x60c0c2807f0722 0x112c07681bf0376) (w 0x372448c80f5008e 0x87402088c7006e 0xd45e681688083 0x3b602080431e12))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c16282710e45 0x1dbc4b083eb07ce 0x23b42f187bf0f6e 0xd841d385630722) (w 0x3a43a281850306 0x6fc0dd85a700fe 0xec46e488a9122e 0x10c01b821d035a)) (q (w 0x3c4a076c0ed0082 0x247207ac4cb09a2 0xbe418481071022 0x3d42f287bf0a5e) (w 0x2cc05a88c7120e 0x23f44548917008e 0x31ac0448dc91232 0x7042d383ed11da))) (q (q (w 0x4bc09a874500fe 0x222c02080ed026e 0x10c10e80371e12 0x10629f813a806f) (w 0x1b4a076cdc91671 0x2c3c51240f5875a 0xc240448dc910a2 0x3b62d680ec8277)) (q (w 0x1cac2d384ed0bc9 0x24540f1815b13d2 0x137c04b890701da 0x29cc43787171062) (w 0x37241ee813b1e16 0x3b604488c704ba 0x4ee51a858b1155 0x1efc3f68cb30bc9)))) (q (q (q (w 0x20c418584df0276 0x78c0ef813d0436 0x10c07688ed1b92 0x3b604488c704ba) (w 0xd7a09dc19515a1 0x23b451d83091b92 0x88c5954269918e 0x34d41e3444b87e6)) (q (w 0xe343a78a1307e2 0xfcc11183870896 0x10c0768d2304d2 0x1e52076c8c704ba) (w 0x222c54181d30322 0x9a66e488fd1152 0x6001800102a9 0x292461f8c6d13d1))) (q (q (w 0xf5c36e8269042e 0x2144376803710de 0xe641cb83930e76 0xc2450a82e714b2) (w 0x22a448b804311da 0x9a6463825d1b92 0x88c1c388251505 0x372413483f30436)) (q (w 0x112134c0ed118e 0x39439e82750882 0xb9c39d86ff09be 0x1bd43be40458616) (w 0x11040b68529008a 0x287439e85e50032 0x245c26f8ea901ca 0x27b437f8dc911fa))))) (q (q (q (q (w 0xc2c173896d0e76 0x66463825d1062 0x9d422085290599 0x1cf433785e501c6) (w 0x137c75480e5143a 0x1f8c39d89ed0dfe 0xd8c18582e712da 0x27d400c838d071e)) (q (w 0x20c418582e70e6e 0x245c12e80ed04d2 0x231c6e488fd1152 0x231c6e488bc8033) (w 0x38e26f85e4808b 0x396521822316d9 0xfd45b683330511 0x10c00c804511da))) (q (q (w 0x88409d886e81db 0x10c072838701da 0x11447680191b92 0x26bc39340ed838e) (w 0x71c69180431b92 0x4ee46388310616 0x28ca0b6cc4d078d 0x3b44188d230616)) (q (w 0x1cf2076c1c7118e 0x348c309830b09be 0x178a072c0e51062 0x31fc36685a7193e) (w 0x75427280891936 0x27b41e385b51416 0xe3448387510dda 0x3941c3813b144e)))) (q (q (q (w 0x198c48c8dc904ba 0x23b400c8391118e 0x24540e38043008a 0x8645e240e581da) (w 0x222c021804511da 0x137c4b940ed81ca 0x4ee6e4821b1062 0x4ec134cac9140d)) (q (w 0x6442880430722 0x23b4072888b01da 0x169c59c4019808a 0x35a2072c6cd008b) (w 0x13442f340ed874e 0x9d62d685948277 0xe22144c6870b2d 0x20544fa82cd96c2))) (q (q (w 0x30ca225c0431476 0x32cc071444d8446 0xb3402144ed89be 0x28722dac81513ea) (w 0xc9c41884df1396 0xe446e483f105f2 0x350454589ed0b6a 0x112e22580190da6)) (q (w 0x16d60218a310031 0x137c10c8dc91ae1 0xf146bd821b1062 0xf8a2e5c0190086) (w 0xe4407688511ad6 0x3724745832107e2 0xd0422582551232 0x641e382a1078a)))))) (q (q (q (q (q (w 0x3b62e5888b0086 0xa84638837501bd 0xf141e380ed0897 0x16d402180190cc6) (w 0x16bc26b8b3881db 0xf5411f86e50ef2 0xc4c18785730aee 0x28ec4fc840507ce)) (q (w 0x372447e88a9122e 0x16d63b380ed11da 0xe1c10980b703b1 0x1c8c1b289b9027a) (w 0x2f741f38313061e 0x21bc01b88510732 0x372445489170b6a 0x23b402180190762))) (q (q (w 0x13b200cc76701da 0x372400c8831062a 0x1f8c3da80ed11da 0x30c44540199a9e) (w 0x3b655886c8806f 0x2c920ecc2ad0ea9 0x35022dac9891696 0x18444b245cb8f22)) (q (w 0x1a1e33d867705f2 0x205237ac3750789 0x34d43aa46ff8f0a 0x2e42634717999a) (w 0x27a440080368e4f 0x179c3df83591352 0x2244288dc9193e 0x29345988984806f)))) (q (q (q (w 0xe441d488168e57 0x37243a2833507e2 0x2a1239dc019123a 0x2474123865d065e) (w 0x35e439d474f8032 0x1cee02186b30e9e 0x26c23a7c2491d15 0x61401b476d88be)) (q (w 0x1041148a8909a6 0x1db448a85bd147a 0x30c0638831120e 0x31f46a480b3005a) (w 0xf1c14582ab13d2 0x246c3a787451ac2 0x1b241ac86450ca2 0x168a016c9190d96))) (q (q (w 0x12043b689150f86 0x188433e8b07120e 0x191432d86c50826 0xaac14586a91232) (w 0x35841e382ad1236 0x1d146b0848b0d56 0x1acc48c802d0d56 0x6448e873b0086)) (q (w 0x20c477789f0805b 0x1a1c2d384cb1022 0xde48c8dc90d9a 0x20c417c88110cf9) (w 0x3234020c9f107d6 0xdc32d84130c42 0x372435086a91476 0x1acc00c891d1232))))) (q (q (q (q (w 0xb4463873b11da 0x24646e480408903 0x24642098621191a 0x231c36486cb0942) (w 0x122e12e83888083 0xd042d1c0590b16 0x1b2c0208533162e 0xe6c46386c90ca2)) (q (w 0x1cec4768019123a 0x35e401687450902 0x162016c0430d66 0x28ec01b40418b16) (w 0x30ec35086a9118e 0x2474016865d174a 0x23b402186b30032 0xe9c52b40198e76))) (q (q (w 0xde50986d2805b 0xb9c1748dab17ed 0x1f5431a87ee8903 0x17f62f985fd0be2) (w 0x18862b285690ef9 0xae231ac5cb0f8d 0x169c526468793b2 0xfcc13f8d948e77)) (q (w 0x15ec4c4474587ea 0x9d60cd82748e9f 0x106c3b6ce391a81 0x1f0e3d38d408f6f) (w 0x7723e3c56b1311 0x7945e247ed827a 0x13407b8eae8fdf 0x20963288a52902f)))) (q (q (q (w 0x183a418c80d0a95 0x1fea12fc25304be 0x3d4319486f83d6 0x22a61cd88d481eb) (w 0xcf2455c35f1109 0xfe219ec2430482 0x2392462c8970236 0xf1a463c927034a)) (q (w 0x1a541e249178562 0x1e2e3c580589233 0x2a124a1c6810e65 0x1fa24aec2470cba) (w 0xc24171495f869a 0x25b61cf881c92cb 0x239c49c829517f9 0xef41e586dc92e7))) (q (q (w 0x2e1a4bbc1cf0f2a 0x25dc56889b90e92 0x25de02c86ef138a 0x25f623c82af0c85) (w 0x26c62738bcb160d 0x1d6a4e5c069010d 0xcd4617475b88ea 0x50458049e9865e)) (q (w 0x9fc1bc8c2e941f 0x117250ac3f507e6 0x1240c4445d8b7a 0x289e10e8c84944b) (w 0x28ee666828313b9 0x85466e8ac90e89 0xdc43a24a53878e 0x114c3cb4a5987e6))))))) (q (q (q (q (q (q (w 0x61a229c183030e 0x11fa077c18901de 0x29425b447f80e2 0x29de11181068f2f) (w 0x28ae0a88a2b07f1 0x1faa2a0c9470a81 0x17b47794a83863e 0x243c71b89069563)) (q (w 0x1532483c9091226 0x20543d18a4d0f96 0x2cae20d8eec8f97 0x23b224cc4991969) (w 0x30544924b4b9da6 0x36447528ab496eb 0x29ec7794b8783ca 0x17b46484a7b912e))) (q (q (w 0x2b9c2e84ba59916 0x9e45648c528ba3 0x2f9619383f69797 0x2fc62b681450a9d) (w 0x102432984e30bf9 0x132424984c689c7 0x17f610d88268927 0x23e260ac4fb0a95)) (q (w 0x1d02558c8f51562 0x15ac4bc45b98b72 0x313663f83c692f3 0x179a635c56b0bc5) (w 0x143c5de4c6d8ad6 0x85c0ee4c858816 0x32d65e681e29923 0x3642300c6011925)))) (q (q (q (w 0x2d7c25b4c93961a 0x22140f4882a9a17 0x29220f4c1f510d2 0x33442a041f58422) (w 0x10462088c848a83 0x2eea2ffc5ff0fa9 0x7dc4fb47d5948a 0x13e205804e93ef)) (q (w 0x5fa5ddc3ff1d65 0x102c278417f843a 0x321610e8d1289e3 0x13a225c2ad0895) (w 0x1034278404f89de 0x5b6126816c89df 0x2a278cef503a5 0x1a7a689c3a9074e))) (q (q (w 0x31c6a4469f9232 0x31460ad8c509233 0x348e605807103b5 0x35aa100c56b0401) (w 0x87c3a24d3585f2 0xb445424d499842 0x12d420d89149a97 0x33fc53747b98f72)) (q (w 0x338248ac88b112a 0x1a409c4ce1948a 0x35666878dec8273 0x1faa6b0c0971075) (w 0x50442947eb95c6 0x61c11180529ad3 0x87c51c4d6b8312 0x35ee1cf89849ae3))))) (q (q (q (q (w 0x222448481a511b1 0xa961528ea09b03 0x327664e8def03a5 0x7dc6d5c4d31671) (w 0x37be1b187469bdb 0x23da719c5230e69 0x188c1f84e398736 0x2b9c0e946238d9a)) (q (w 0x225418a88209d1f 0x3abe0ac8e229d4b 0x39e2759c21d1cf1 0xa0c33b4ebd92d6) (w 0x2944884ec18cf6 0x5640934ed3912a 0x3bb62bd884a824f 0x152a541c3251505))) (q (q (w 0x30845d94eef8836 0x10543064ef39ba6 0x3c265d288f89deb 0x78c5fd813d1609) (w 0x31445398a029e17 0x32467181e29e1f 0x270433a8b9e9e23 0x3c4452a803d18fa)) (q (w 0x19d60648c091406 0x31f407d8b0d0455 0x29544f38f0f19c6 0x2c7457c422b8192) (w 0x23b42b687ca9383 0x2f4c09e81e51096 0x280c52a89e71e1e 0x19d2115c0c90456)))) (q (q (q (w 0x280c52a803d163a 0x33b411580c91812 0x2622115c0c911e6 0x106c48846758412) (w 0x95412e8ede973f 0x178c74385e09813 0x23dc26888ea99c7 0x3a1e26888e499db)) (q (w 0x3b7e2a58c1f19fd 0xe740a9814b15a9 0xc741918c3c95ab 0x7946198dba9e1f) (w 0x140c05d84949e23 0x25ac44681051116 0x169c2de85c1128e 0x3a340df8185112e))) (q (q (w 0x2244004812f179a 0x364411a8f139462 0x794788804b1e1e 0x91c7878f111b3a) (w 0xe1c2b887b6846b 0x92411a488b9116 0x7946198d90846b 0x3c3e09781ba9b3b)) (q (w 0x1a842b18b271309 0x93463c837d031a 0x31e609e89b886fb 0xd041b88b270306) (w 0xf1a1bec13506fa 0xdf41d882db137e 0x30cc448832b102e 0x1bd4638437d826a)))))) (q (q (q (q (q (w 0x5a237aca31049a 0x289c7838f131a7e 0x2df42a08811009a 0x6fc09a88910b7e) (w 0x4d41be86f5078e 0x30ec61e437d97ce 0x3c4411a8d9d06fa 0x222c420423583ca)) (q (w 0x1bd60038b2c86fb 0x1b2240bca2311e9 0x12da445c6b10d5e 0x12ca4dfc6d30f1e) (w 0x17b45884d9d88be 0xddc0c24f118836 0x34844334f138316 0x343e68788dd032a))) (q (q (w 0x23aa4e5c9cb0209 0x3c02690c86d079e 0xe644774f018dda 0xeb43164f1790a6) (w 0x23bc47a845f0da6 0x22540f588789e33 0x35047808ed483d7 0x3b56052845f1916)) (q (w 0x24ec4938e37126d 0xc243374f01923a 0x2f8e5f186089e37 0x262466185ad1791) (w 0x86c6614bc9949a 0xe7c41f4cc3842a 0xf1c1aa87449e3b 0x27439c4355878a)))) (q (q (q (w 0x52c69d4f1f8526 0x28841bf854c9a77 0x123c3164f218f3e 0x9b43054f23890a) (w 0x16fc40d4f2584e6 0x20fc102884a9037 0x3ca62f688e29e4f 0x134c04a8e010e35)) (q (w 0xfc37a471b9d46 0x1bd606482f71502 0x23aa700c2951359 0x10f40854ea38dea) (w 0x3cb62f986429e57 0xf1c02d828b0e71 0x271a797c089188a 0x31dc47588f508be))) (q (q (w 0x161c39c805b14aa 0x123c26a8ee49e63 0x4a43c2862d14fa 0x117c2f68c890d4a) (w 0x23d45588c8b102a 0x2dc63b8ea31056 0x161c34088a114aa 0x31de0448f310516)) (q (w 0x414f80271329 0x1b74384872d02aa 0xe241ca839f047e 0xafc2c5871f071e) (w 0x16c12e8a3300b2 0xa2c1e4834118ee 0x3cbc00681091e62 0x71c45088f10be6))))) (q (q (q (q (w 0x78c04483b10a86 0x333451d833a8003 0x18ac3c28b768e13 0x172c25b8739102a) (w 0x146425e472d8836 0x26fa63bc8eb0fa6 0x11643588c89988e 0x2ac50185190b4a)) (q (w 0x171a751c0890162 0x16c4768d410f22 0x1e4426984b49dcb 0x20ac0448c471a82) (w 0x311e3588c771d46 0x1f4c41586b11dc9 0x31de00480c30162 0x694751c731053d))) (q (q (w 0x3afc15f81a3119e 0x228447487391466 0x189c044805b02a2 0x23bc63b8885002a) (w 0x54438d401591da 0x31c475882b03ee 0x221447680150166 0x168200ac6b118ee)) (q (w 0x287c2658475008a 0x1c6e00a8039008b 0x178a772c6b111d9 0x26a43da81d50a8a) (w 0x169c25b879314b6 0x13ec2d2859f08b2 0x31dc44280891456 0x1ac471f88eb11da)))) (q (q (q (w 0x342a38dc71b002a 0x5442a787a50f1e 0x38fc47588ed0ad6 0x1ac44428ab5016a) (w 0x1c6c63b8089002a 0x5438d8d910b7a 0x1174501401598ee 0x117600a8b0d0a32)) (q (w 0x7a402284151455 0x311c4428089015e 0x1c42d284fb08ba 0x38fc6c88a2a83d3) (w 0x1c42d284fb03d2 0x150c62388850112 0x116464441e988ba 0x146425e85a511d6))) (q (q (w 0x5404481e91406 0x322200acee50a86 0x7a647788f508be 0x11763288b6316a1) (w 0x33bc031841f0ee5 0x3c8c219850709fe 0x2d942f685cf096e 0xeb43c7845f1b3a)) (q (w 0x1c6e6a087af0da6 0x1cb422c85eb1145 0x31244768c890c1e 0x1b4c4c988eb0d62) (w 0x1cb639c828b04ba 0x23d414a83c711a9 0x1cb458a84590c86 0x1ba23c9c7390516)))))))) (q (q (q (q (q (q (q (w 0x33b2374c6110c26 0x1ba46cc88f50eaa 0x2c543c984b30996 0x1cb414582f911f2) (w 0x1e3c47587391466 0xe32374c6d31326 0x1f146aa8b250a8e 0x1b4c4c9860b04a6)) (q (w 0x1aca396c0590b16 0x1c5c47a47938d02 0x228e74c8f0a8e2f 0xe3c5fd813d1599) (w 0x33e252dc34d17fe 0x1ba40448c2b1146 0x3c2a451c0590b16 0x1642c581e302ba))) (q (q (w 0x12fc01d8560959b 0x23bc50b85170b3e 0x3b5c5f0800103ca 0x23e456680bf0fa6) (w 0x1ce201dc4a70d62 0x2b360448a17935e 0x2ffc38f8969071d 0x28cc2c582bf0526)) (q (w 0x23541a680590e72 0x23e445088e911e2 0x224566896984ba 0x1c02566c6b1110a) (w 0x1c7c1c783950582 0x6945ff81f112be 0x1c0602c858b069a 0x23dc78484eb0e2d)))) (q (q (q (w 0x26bc5fe82ff0592 0x23c41ce8395047e 0x16451a825d0be6 0xb3445088d50d62) (w 0x1642c5814712fe 0x1c0446a80931056 0x23e412e88ef0132 0x23c447488a10d62)) (q (w 0xb345b0838e859b 0x23c404c870111aa 0x162c12e88a111d2 0x1ac447c88ef00b2) (w 0xb3450b8968859b 0x23da166c6b1110a 0x105430984c709d6 0x1ac447c89951b32))) (q (q (w 0x330447a470184ba 0x2672380c8f30e02 0x1844264867908b2 0x37f42f68d99082a) (w 0xbe43a68bf311ea 0x24c39c8a330516 0x264c1d687011056 0x23e42f982cd0da6)) (q (w 0x2b34442825d0d62 0xb3461586e8859b 0x1ba605c8a5a859b 0x23d455886b71b31) (w 0x17cc71d470191f2 0x162c5ff870105b6 0x1b4c4c9825d00b2 0x228c01d88d5069a))))) (q (q (q (q (w 0x1c0635888f9059a 0x20ac3808abf11ed 0x1643f1858b0dd2 0x228c01d88d51a9e) (w 0x1ac447c825d059a 0xb3626986748077 0x165a33acd3703bd 0x3bdc33846e9834a)) (q (w 0xc1c049852e8e03 0x228e51487ea8e2f 0x23ce4468e371125 0x25a601a803d1659) (w 0x268a4cec6f106bd 0x7e444a4a178612 0x16250bca171453 0x1e9c2a647178e2e))) (q (q (w 0x2b3601a8af094b7 0x702578cb07081d 0x20e04182d90942 0xb664158a1d11ed) (w 0x92c5978b071d81 0x109c02484568497 0x11e623c88988093 0x165c2ca85250a15)) (q (w 0x204c6a089d30f5e 0x1c0608e5e8943 0x226625486308a17 0x274e1848efd1311) (w 0xc6018827b04cd 0x4ea13dcd550ec1 0x76a09dc9b313de 0x5747684b618156)))) (q (q (q (w 0x20e418a88f496c7 0x2d861098b609857 0x77c52380c31409 0x1b9e26586e6988f) (w 0x99a624c21517c1 0x2dc10d82f51ca6 0x22ca63bc009064e 0x3226117823319de)) (q (w 0xb9267ccd4b0ed5 0x2f843bd4037806e 0x1ce2685cb531b66 0x4840f18d378112) (w 0xf1c14588d318ce 0x37f612e8bfc9a97 0x352c1f88e3785f2 0x352e46983c70516))) (q (q (w 0x28ca4d7c9af05c9 0x234c729c30b0126 0x397e6a5883d112e 0x168c1a989e915e9) (w 0x234c1a08e5f1276 0x2bd65b68ec68b47 0x37646b34e5f8446 0x34626b3c2231cbe)) (q (w 0x79c494859f0b4e 0x88443d8ae710ba 0x168c6b38a0703ca 0x4841a98125023a) (w 0x26e2090cd4b112e 0x225c0f3c39f0282 0x2a1a2d1c3411a96 0xbf436e4d678236)))))) (q (q (q (q (q (w 0xa2c17482e504ae 0x74c0c883c70f2a 0x359c02c8a351352 0x46c49989051176) (w 0x225c41e809310f6 0x21741f98223043e 0xd846a588d30b46 0x486090835d06e2)) (q (w 0xf122d1cec707e5 0x292475d41218242 0xc2c52580e29a97 0x292e0a08a868617) (w 0x1d4e41e80b90ea5 0x28246b3ca150d95 0xddc0dd4dd98b4e 0x2e5c02a81049cbf))) (q (q (w 0x156393821b0172 0x26e2525c0931495 0xb9c3f08b979686 0x2bf402c8a3505ca) (w 0x353619c8d4c8fc3 0x1e6417c8e010941 0xfd448288bb000a 0x5440a3885d0446)) (q (w 0x283c51a801f0132 0x46c02c85d115a2 0x239c44b88d3034a 0x1742250c9290242) (w 0x128441e81f70126 0x48447388d3112e 0x2243f044a19252 0x105443d84c7042a)))) (q (q (q (w 0x26243b685ad0996 0x24cc482856b18d6 0x283e6a089ed0236 0x337274cc56b1439) (w 0x86443d8a691d8e 0x514635885d0b5a 0x35044f6811b141e 0x24ec74c8752941f)) (q (w 0x234c6a089ed141e 0x46c494812111ce 0xfda3a9c9130942 0x376452649e993d2) (w 0x892507c11b0af6 0x293429187350006 0xb1c2e284d909ba 0x21ec41e85ad149e))) (q (q (w 0x24cc50782150436 0x247c5b1885d0236 0x1cd2001cd410f5e 0x3b1452685230696) (w 0xb1c2e284d909ba 0x21ec41e819b0b5a 0x1ebc49982150436 0xbe44d642259a82)) (q (w 0xc14a822507ea 0x24a408d8059146a 0x239c46984a10ea6 0x133c71940038242) (w 0x16b416385c5149a 0x27b475687af1266 0x2eb46b342259a82 0x2ce46ce85a71272))))) (q (q (q (q (w 0x8546858de71a2a 0x46c6a08791094e 0x44c10d87e08697 0x171411284ab1bce) (w 0x21ec2d68a4f058e 0x24cc482811b0696 0x247c6a087af094e 0x239c08d89ea844b)) (q (w 0x350437689290242 0x1f821a5c8d30006 0x26242d684ad1986 0x32940a28bf1149a) (w 0x129c499890510ba 0x12861128d410f4e 0x24ec5b68ec71725 0x1f1c25384d11bce))) (q (q (w 0x89408d84a10432 0x24a4001834b112e 0xe09088e711a6 0x8962d38a090b45) (w 0x2624112857b10b9 0x24ea112c11b1672 0x8942688de7167e 0x15ec1664225894e)) (q (w 0x86c10c883d10ba 0x7cc5434225844a 0x29021a5c0a50282 0x3aac2948487086a) (w 0x13446e18b4f184a 0x3b1c4f444a1814a 0x128449d8a691842 0x3ac43a4887b043e)))) (q (q (q (w 0x1e444f6814d03a6 0x46c6a08a870dda 0x225c052834b10ba 0x24cc48288bb044a) (w 0x896469812111ce 0x234a1a5c75b1bb9 0x29b2250c11b1496 0x17cc48f81450ae2)) (q (w 0x48449a84750696 0xc11289130236 0x239c14a8dfc8957 0x6c41dd44dd9272) (w 0x2bac4e2887b0782 0x1ce40448091011a 0x1d5c26e830305fa 0x24cc4828d191916))) (q (q (w 0x239c49c829502d6 0x128444b84ab0236 0x30ba250c12111a6 0xcb41998a151b4e) (w 0x359a26ec21b07ea 0x21ec2de822107da 0x225c0a08ad10326 0x1f7a2d1c11b09ba)) (q (w 0x1cd63698a87075a 0x33041108b3f0b45 0x754688808910f6 0x1522d1c11b126a) (w 0x12ac26e84eb0672 0x20f40b582251226 0x2b9c2d140558942 0x20f402a88970282))))))) (q (q (q (q (q (w 0xc09088e70942 0xd2a02ac2251226 0x132c3e344a1962a 0x13760a887ca8957) (w 0x26b417c8af507ed 0x24e402c8295146a 0x234c49a82230942 0x894489812111ce)) (q (w 0x128602a885d0006 0x8640f0813d071d 0x2440468897138a 0xa5439c80890126) (w 0x24e44fa830305fa 0x9741a5881512e6 0x24d44998905162a 0x244c09088e711a6))) (q (q (w 0x15442e8003044a 0x202a001c4a1107a 0x2c941b682c50a5a 0x12340d9835f130a) (w 0x22ec74d85e30bce 0x23e41d2820b120a 0x15642e857b0006 0x26242d484cf0ef9)) (q (w 0x27b47568ea7149a 0xe8c1af408d9a82 0x16040e040918602 0x6e40c64121843a) (w 0x1394026856301fe 0x169c2db8ba9149a 0x48610e8cc10242 0x1b74278818f0da9)))) (q (q (q (w 0x132c4e9418f872e 0x21ec1eb818e844b 0x1bb402a89350242 0x25441b483911a82) (w 0x27c04c80891e06 0x16429780a51226 0x22ec08d8309120a 0x234c00188f91266)) (q (w 0x234c08d82248243 0x3b120c7c00311f2 0x1b743a48ad11c62 0x326c49c897304da) (w 0x48447383cd031e 0x224781895106d2 0x294489809f0132 0xc2448280590a5e))) (q (q (w 0x23e449988bb0236 0x25ca090c8d30006 0x239c58088d30706 0x136c78d418f8236) (w 0x1b543ee8a41127a 0x165c2d4811312fe 0x189c262845915de 0xf3458081a5031e)) (q (w 0x2a2c6a087af11ce 0x25446a78ea90da6 0x27c04c80891e06 0x16429780a51226) (w 0x22ec08d8309120a 0x234c00188f91266 0x8fc1368d52831f 0x44c2cb42258e62))))) (q (q (q (w 0x233c37082fd95a2 0x189c2628459044a 0x1b4c5098d410f5e 0x67c0a38ad0844b) (w 0x1652181c9290236 0x654171866d0c52 0xf6413682730b5a 0x1ebc1128939047e)) (q (w 0x1b4c5098a8b1a82 0x224781895106d2 0x294489809f0132 0xc2448280590a5e) (w 0x23e449988bb0236 0xec43b188d30006 0x4bc19e418f831e 0x158c0c681050092))) (q (q (w 0x16a42098a4d009a 0x1df404080790a42 0x87426d86110502 0xb2c43d8f1b0cda) (w 0x24cc48282bd07ae 0x25443318055126a 0x353c75486d31516 0x234c78183910612)) (q (w 0x63c00188f90236 0x27c04c86e31252 0x244c090830312fe 0x1642978089014a) (w 0x24cc08d8309120a 0x22ec469800311f2 0x93 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,532372252231853458786223874112),(1,133053860397170),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,8966176086144683466816),(12,1753174),(14,14764671032),(21,130868802688602808906743815),(22,1085473625216508057),(23,900812294585450633),(24,1368201),(27,26391433527310),(29,118210385412143),(32,311),(33,14362820694),(34,1058466322848464928),(36,73147686715925785650012191),(39,72845750544066088493457553),(40,355801964828901393),(42,133052585148530),(44,432),(45,1425454),(59,386605299826214757733571640212996262854666),(65,7563957798874498990237),(70,123314123359377918959812633),(72,292759817054060569),(84,1582191371073917348503010435743750),(103,927837191354318991),(104,188022327492633),(111,1090003066923942060),(112,133603213262982),(113,1585329197415661585),(114,15838347296),(115,8855432564711244300430),(118,129754922918058),(119,65288783350142316842197135),(122,58830449360938),(128,6493907013966452818001),(133,16617236399593237087901235419493253126),(140,916177787583101432530488442964),(141,16241279009),(144,73148092544295407260147743),(147,7933045805483658739859),(148,3416427),(153,1085487371528036553),(156,54407565547910614098239627),(157,34155401386890355515187232),(182,16241877165),(191,544759209186050283942687482001),(192,72845344589573134576918664),(213,1825580289944514897476308764278790),(217,35738154893344),(218,18777373889420711876228171802628988962),(219,14765465781),(225,960671695881713977011655163933),(232,1288047087694594070),(233,1288047087694594062),(234,1288047087694561294),(235,1288046537603203086),(236,1085496717980688559),(243,3355697177),(244,70730204191747822760493070),(245,8855148809891133005857),(247,1085469777194246313),(248,63225945612314),(250,87421711753363),(256,522468140148785184),(277,8080606254972510920768),(282,6899870500373311791134),(283,94018043199622),(284,98416089710726),(285,124806650757288),(287,14905419600110310195234),(288,92918531571846),(289,95117554827398),(290,99515601338502),(293,8966203117090108989609),(295,16174669997),(296,132505849626805),(297,194621209395299),(303,108211921663782133833261063),(306,170981038243878),(307,11275657350),(308,869297544836153496),(314,1558295503815794717),(315,96218677174414),(317,123626537529618948589715490),(324,104576326593708772664172570),(331,2170465435547780508135207559380998),(333,163425616307353245215308726278),(334,10994736874783114616842),(335,10994736881380184383498),(338,1058442681200779432),(339,12550774923),(345,837765199746654346),(346,8634040110628264575147),(347,1053937981860438154),(348,1053944578930204810),(349,930965367765784113939005112386),(355,50033148035101),(358,48383813427217),(361,7121276475701340643476),(364,106394327428013047157358624),(382,104575441037370805442527251),(385,1089990964241752083),(389,34155548816712912097910798),(390,1012665177679242374300435759121),(392,1441187617638187025),(395,2271877479334687806636249575604240),(421,71032804635591001771557038),(424,11289920815357093109778),(426,1094500066730139808),(428,16308986003),(429,133053390684339),(430,133052988022930),(431,35737886392352),(437,1819518574713471015),(439,986406529451417742),(446,963857191877074974),(447,11437508310083813441558),(451,117658348617751),(464,11806208973589042167833),(470,3481963),(479,1414190210337841178),(497,2066260533831104929806),(502,106114483200145),(508,1288077324331507726),(514,508955140767023136),(515,14794739153262386675778),(519,8892384605701536342214),(520,14698602709),(529,12027664488512367419398),(530,8412701704141678436551),(549,8929305098402343018667),(550,106114617385105),(552,8117288054694513631372),(553,564567458592767445992035500180),(554,8597011493049802629268),(557,2028466291749516073564784185065478),(558,8892389113700082729166),(563,16376488109),(564,12175328519691929477130),(565,869297543963713689),(566,1058459725644292241),(567,129207784661197),(572,1062978718568669323),(573,1058470171944280203),(574,1053963823470985419),(575,119860794843279),(576,747788327911460538984306098190),(581,170428060811311),(585,113813212414094),(586,70730204155700334916419614),(588,111611974221965),(593,130302598029450),(597,14026465312),(599,57496048109911269118111202800784588822),(600,67797402372311843970799021536437616650),(601,1504246261309063182),(602,1504246261309030414),(603,1504245711217672206),(605,83572547919905),(606,129207314825423),(609,936862535235256395),(622,986336702744494111),(624,175926223011872),(625,132506923425997),(626,1026937277300465809),(630,13578388967444692860945),(631,131955691233486),(633,117112015798416),(634,131955422773392),(635,932325396946477086),(644,12470404365078758055954),(645,113812004266123),(646,12470512453668838203410),(653,121510397411360),(663,71946493676246668789299004826024402958),(666,12618090910408166268950),(669,1777877),(672,132505983983792),(677,1540279456911474758),(678,1540279456911474710),(679,1540279456911376406),(680,1540278906820018198),(682,16175161437),(684,1414193508939948058),(685,986406529451745431),(705,1067467474789310662),(706,963229180482502800010052812884),(709,3547447),(712,1558296054712647754),(713,1558296054712647706),(714,1558296054712582170),(715,1558295504352788506),(717,5838880793),(727,15052993575241854238749),(729,247616118703174372530829410332),(730,1085464273125572640),(732,16175030477),(738,1558295504352665629),(739,1504250109599539217),(740,1504245711217238030),(741,335),(742,56826525286097205461726639515913764870),(743,12765628834750780792858),(744,409860003831472142),(745,1504250109666910222),(746,391234994805311220671295193102),(747,64640729236572871077548868048787881999),(752,193520221225040),(753,193520221224992),(754,193520221159456),(755,193519952724000),(756,932333094467477639),(759,15637995687),(760,1917155),(761,1859799),(766,932351236409311377),(767,132506990543048),(768,130304208887976),(769,129757137756339),(778,202317723697225),(782,16309256373),(784,15052993573043837698114),(785,13577794536283472535632),(786,15638003880),(794,481935193746833487),(795,10671472673),(797,1058470720626450610),(805,132506922590289),(806,7464206540632917199438080918487106),(807,1639371844329504812),(809,1085496717980852429),(810,1085496717980590253),(812,16242270381),(816,1080994218401956012),(825,1802349),(826,10738720903),(835,1099006964422500490),(836,16309387445),(841,32989308600346),(845,10671538209),(847,1094498968359362738),(851,1675403390463148084),(855,134706416484532),(862,25233760344),(872,106113543675961),(873,424),(874,14351864145614343323654),(875,963884133267914886),(876,14499438098204019736582),(877,14647012050793696149510),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,132498466873425),(884,12765556771658043711519),(885,958573),(886,3514655),(887,3547451),(888,1080959577744744497),(889,202317723467824),(890,8634058125026035843231),(893,106114684657816),(894,16376012973),(895,359),(896,62129386946608),(899,3186967),(900,72846451538350338552987792),(902,3514649),(903,3547417),(904,932341891634348167),(905,3514653),(906,3383583),(907,247607957531388113819781029905),(908,1085495067438227601),(909,2332742053814889271279055465103374),(910,113810192195723),(911,170427658133545),(913,247606446115881701997610811420),(914,767614100101202774585883484187),(915,936862535235395729),(916,3187043),(917,5906038816),(918,2312457169540379979595568910745634),(919,16443408563),(921,16242319533),(922,515045622238861879591110434838),(924,3154460686),(925,14831779872),(926,34155991687194967395319822),(928,16175038669),(929,3186995),(930,1026926829993549984),(931,282270278373146871828672757766),(932,117570471193471488694116358),(933,481918149437308975),(934,1080969473349263407),(935,5368971289),(938,132506923581610),(941,8670996659618042208395),(944,206715971575864),(946,711649014735487006),(949,128104917229738),(950,48384350666774),(951,3547457),(952,12064621012759039246370),(953,2028448957264014187361744988487686),(954,14647165200672710262850),(955,3318099),(956,14942313105852063088706),(957,1089951383434608754),(958,15052993570294320398402),(959,1080944184179867760),(962,3449191),(964,1666395091227000882),(965,3355754518),(966,10551893412126692425745),(967,3481935),(968,3514703),(969,1753203),(970,14351864145615215845386),(971,12322780866295170981919),(973,702641815480746012),(975,3383639),(977,3449175),(979,3514711),(981,3383643),(982,14353179240691906969638),(983,3514715),(984,1085496717980950733),(985,1053922586415644778),(987,48384350740502),(988,100953939995950404038418446),(989,132506923507913),(990,1288077324331507738),(992,48384350666783),(993,343),(995,5839126560),(996,936862535503962271),(997,986336702744494102),(998,113808983597127),(1000,1085485721589465289),(1001,7084265876919165763648),(1002,15839404232),(1003,657603620183785518),(1010,14161502355),(1011,123323641982917586045755399),(1012,32438948806682),(1013,1026941673333424296),(1014,10738720791),(1015,12550660129),(1016,96218677321870),(1017,1844890605994411081750),(1018,129207314800733),(1019,1085496716772851885),(1021,11806208973589243494429),(1023,1053944579265749130),(1024,157232243351566),(1028,132505983885488),(1029,31737402160198258094604322),(1030,2028466291749516060052333485178886),(1031,15839207605),(1032,1085492868750647441),(1033,50032946708506),(1034,420),(1035,11806970155047147929632),(1036,517963990832963663),(1037,16309199005),(1042,1085496716370075823),(1043,932333094467453073),(1048,465522895143708307142464802077541291606022),(1051,58337017233056073467043871),(1058,684627416971264024),(1073,11585037196439035723823),(1074,1288061931101593622),(1079,11806208973589243486237),(1087,196820165476390),(1093,129756802220212),(1100,109411771653773557225807914),(1101,869290946491195534),(1103,8412710712440176369806),(1105,120958292951208),(1107,34155991687204313848217632),(1108,105565598990393),(1109,7084261323835139424286),(1111,1053947873639292992),(1112,125903880405126),(1114,8634058125577939419334),(1116,1053937981860438159),(1118,62126769430560),(1119,106115221397649),(1122,10552627568140756901902),(1123,8855419042361449373723),(1124,8633913992795529773222),(1125,123615100291544634567647238),(1126,117269494144196338226946082),(1128,11438062285275519262770),(1133,117660227149882),(1136,837768498281513018),(1145,916146359275120907338318757918),(1155,916148777717326217366827810866),(1158,927840490828922958),(1162,108207716256548272279437342),(1163,15772115083),(1164,932341891634372743),(1169,981883686357368922),(1174,1053941280395296874),(1176,1080962878159519856),(1183,1085496716772778129),(1184,1504246261309063238),(1185,16174653555),(1186,24025825315),(1187,125359158403281),(1188,113813010628689),(1189,113813011112078),(1190,3383655),(1191,1639371844329545772),(1192,508942496047685664),(1193,131951596798041),(1194,86446239720617418101612566),(1195,6420237140058287759494),(1196,1058459725644046478),(1197,792729753027223687),(1198,16174678189),(1199,63225878364186),(1200,3449209),(1201,4169360513163453653024),(1202,11142342363015744405542),(1203,1058466322915647623),(1204,8634058125024424968327),(1205,1026940026482163865),(1206,83572547854352),(1207,8634062628074900676755),(1208,3088737),(1210,522465940655767584),(1211,1115127105272572521701011130259565041342824454),(1212,206715971575895),(1213,2892063),(1214,1058470171138973835),(1215,122406174417886809864421391),(1216,3088695),(1217,72846488431781304051630112),(1218,7785349176),(1219,1080977170467880992),(1220,5906235424),(1221,468422744456232998),(1222,3383611),(1223,1080950781651853342),(1224,2028448957264014187371642338213922),(1225,3481959),(1226,63229099819046),(1227,35738154827808),(1228,7785554008),(1229,1058466873409683663),(1230,8855220860884946976800),(1231,8412692695292820635790),(1232,1802357),(1233,7583957040),(1234,194071587651640),(1235,1085481323139809415),(1236,3547423),(1237,1058448728514674830),(1238,166029477404714),(1239,1360189895024697358),(1240,8892389114799460065487),(1241,11806425149669892284448),(1242,1080983767806247005),(1243,134156593750109),(1244,3758506006),(1245,33853944681719847509622818),(1246,8855301932278463569979),(1247,43435675926542),(1248,542280306423910036403689472138),(1249,932341891634348191),(1250,247607957310045204831870730246),(1251,63229099851818),(1252,8634121175970641477738),(1253,4219246330294658346999938901188744),(1254,15200626067479390978080),(1255,1094477525801844870),(1256,170428664791078),(1257,508950742720438304),(1258,8892375595203142484102),(1259,2028466290842674116885172300431366),(1260,16375980203),(1261,2629947),(1262,132506923630800),(1263,132506923581642),(1264,106114684551225),(1265,118208238706841),(1266,122105197422654854925770786),(1267,113811198836895),(1270,3514721),(1271,2892097),(1272,1441187618040840209),(1273,3210093800229582528526),(1274,3449143),(1275,414374598507970577),(1276,4362469408),(1277,3394610785512663023642),(1278,188030850195478),(1279,12987435652987310800928),(1280,779210707002622091),(1281,864771402066083904),(1282,837749804301860922),(1283,106114952986776),(1284,120959232483488),(1285,14698537165),(1286,3288653839),(1288,87971601719435),(1289,3481903),(1291,8855148768106536886305),(1292,1085496718115152076),(1293,16175161564),(1294,1585329197147226129),(1295,1058466322915647686),(1296,3383607),(1297,175926222913568),(1298,65289410679054060817121415),(1299,65289410557456870878118033),(1300,1080950779504238625),(1301,3210102802479961071630),(1302,2547999),(1303,14698561741),(1304,15772115119),(1305,3221610510),(1306,3547439),(1307,26599578134329822517215302),(1308,106114617548960),(1309,132506923434153),(1310,125359158419656),(1311,932341891634380959),(1312,14315123807345938333762),(1313,869297544836251801),(1314,229),(1315,96218006151307),(1316,87971601784979),(1318,6174736416),(1320,869297543158374545),(1321,1026926830463213725),(1322,113811198828694),(1323,132504104665263),(1324,1026926829926441120),(1325,1932092624492707862),(1326,2892111),(1327,3416411),(1328,968388282987126926),(1329,231454177542182),(1330,12507189738243388162054),(1331,2941271),(1332,132504104575136),(1333,62871780463815627174445190),(1334,8080583679793862803478),(1335,196820165247014),(1336,13208949707552724402206),(1337,87421443268750),(1338,927821796849270862),(1339,62871263855890825760309384),(1340,1053929181941620766),(1341,8929278060857431310366),(1342,24025776169),(1343,7505387856700126030729720984199195),(1344,96218677100678),(1345,8892357563211104788655),(1346,132506990280872),(1347,17594266599438),(1348,132505715417264),(1349,3481969),(1350,16617155297192223428673112734328700945),(1351,131955691233424),(1352,12416557208),(1353,11806208971939372072977),(1354,134156593750236),(1355,972895730300797011),(1356,3449203),(1357,6494024117452704669832),(1358,132502963200105),(1359,990878239953150097),(1360,87421711753366),(1361,118208171581593),(1362,1053962723422486666),(1363,8080642281020750913695),(1364,106115221397657),(1365,986406529787314318),(1366,132505111232617),(1367,856725236208822013031818412063),(1368,8929278079549129097266),(1369,68916852360325877348851855),(1370,105563720646689),(1371,10551803340134145040406),(1372,968387732895285383),(1373,1085463728604979342),(1374,65289669010057027776749704),(1375,202317723197457),(1376,94904624852840169098043423),(1377,247605539200129040543652315146),(1378,13355924648406880313355),(1379,129207784562893),(1380,12550873269),(1381,247606446115877198397983440924),(1382,114363102060679),(1383,1085481872358973600),(1384,17594266632214),(1385,193519348686880),(1386,2028456381881381885239714008719370),(1387,1693416687716180024),(1388,6862832853051513225232),(1389,25233883161),(1390,3416435),(1391,1657386792527921231),(1392,11142315338119445266446),(1393,14765433011),(1394,455612715245090992391564951686),(1395,287),(1396,117657945956491),(1397,106113543676046),(1398,170426852646934),(1399,12765561280205473407007),(1400,72846414734948479882879174),(1401,468422743516561430),(1403,14765744211),(1404,8633913992245169733770),(1405,289712427268365160154757873716),(1406,12953321521),(1407,936862535235526815),(1408,409860003831472150),(1409,121510666248348),(1410,170428060786710),(1411,1085492868750647503),(1412,166029410254862),(1413,1026941125658230984),(1414,14698561693),(1415,10671472663),(1416,196820165476422),(1417,196819158614063),(1418,1982691),(1419,1099006966301868210),(1420,55616491349509745386070151),(1421,129207784259693),(1422,1058466322848465038),(1423,16376365165),(1424,1058470167984726155),(1425,68916704763853643288092819),(1426,6980042808),(1427,105563719933982),(1428,1396163716999168031),(1429,12618090910408099094550),(1430,8634058125027579117706),(1431,133606502260949),(1432,958557),(1433,8707921672962785788108),(1434,1666395090623021115),(1435,6862972516324592582815),(1436,6174670880),(1437,72543482209186732198461582),(1438,50583642456090),(1439,132504104468625),(1440,120410617798795),(1441,12953321529),(1442,1504264403787833418),(1443,4362567712),(1444,133603213615274),(1445,846816881224440323224990384150),(1446,8670987648019868237962),(1447,1504264403250921486),(1448,8892389113699881304268),(1449,968361891486376071),(1450,1058460275534078091),(1451,87971601694743),(1452,106114214731921),(1453,1058460275534569670),(1454,124526480584157326647951440),(1455,14765744203),(1456,716158662482206859),(1457,118210453299353),(1458,481935743771099215),(1459,901329760518984575619112189995),(1460,106115020095641),(1461,1933405),(1462,106114483224721),(1463,1504253408134668358),(1464,8855365002467409100888),(1465,106115221364881),(1466,111834272372428192889913394),(1467,1612342548507516975),(1468,132506990485703),(1469,932341891634348177),(1470,125359158263965),(1471,132506990485680),(1472,10551947485560669732895),(1473,7637861857213501554830),(1474,15772115117),(1475,8117432170432009691169),(1476,1085495067505336465),(1477,5756032695184325312527),(1478,15637733510),(1479,8296332496021207130562548075782162),(1480,103375480398456633684475911),(1481,1085473625417654417),(1482,1085473625417687185),(1483,106113609908246),(1484,10551947455322220896270),(1485,130305953980587),(1486,10738720783),(1487,1080977167783485511),(1488,73148646149317541103812746),(1489,1630361895557636173),(1490,63229167231018),(1491,409845160357371918),(1492,1026942225773822109),(1493,1666452816124461106),(1494,15772385453),(1495,106115221422129),(1496,63779392733266),(1497,86871888756769),(1498,131955220938833),(1499,968388282986668167),(1500,960671696029296940649682370594),(1501,2028471242300489109506482273075206),(1502,125359024128200),(1503,134706416214162),(1504,113810125070481),(1505,113810192195729),(1506,12550668447),(1507,8670987639222433071242),(1508,8043708243432174190624),(1509,8412557572458243514535),(1510,12550594707),(1511,120410080764051),(1512,29922832695026112912244742),(1513,118208171499662),(1514,114363102224523),(1515,98416425255046),(1516,129207382008015),(1517,7859258829188820549779),(1518,4362469401),(1519,1026941125456904334),(1520,118208238706835),(1521,7261360159862230810430224095346760),(1522,869295894897623185),(1523,12550791307),(1524,788210208669253766),(1525,8043748777478558138458),(1526,11806208973588706598929),(1527,968361341193633816),(1528,188022327394329),(1529,1058470171944542378),(1530,134155050057884),(1531,8855274904080005603375),(1532,11031603344631304355874),(1533,12886147129),(1534,26391433527334),(1535,1396179110363332646),(1536,62871226962395530910769183),(1537,132504104665261),(1538,1090003058870067217),(1539,8892357583554284716208),(1540,11409670183),(1541,14698496157),(1542,1089991520709853330),(1543,1094500068475109576),(1544,128107467563142),(1545,119311374540934),(1546,1540347076943732806),(1547,129207784546474),(1548,927828394320977935),(1549,355810211233259542),(1550,409871001766641678),(1551,1540279456911474719),(1552,106115020071065),(1553,8855274911783164182555),(1554,1585329197416046624),(1555,981870490338172944),(1556,86871619854359),(1557,8633940996796946661425),(1558,8929021365024385925136),(1559,1089970077414260850),(1560,8412584591307564245134),(1561,106114617442449),(1562,788217906391597191),(1563,788217906391621767),(1564,8412526042313250930856),(1565,12550791341),(1566,810742502202261534),(1567,87421443252359),(1568,16242278580),(1569,864790096045736000),(1570,7084337941660231131200),(1571,6862977013326344765498),(1572,968380033428332691),(1573,10551893420373096783894),(1574,1080994218401956027),(1575,65289410570967669760229511),(1576,96217938993287),(1577,1026919682631098536),(1578,85772108242972),(1579,119856968712281),(1580,8855364980476371124280),(1581,981886983817895994),(1582,132506923598000),(1583,833262699832230047),(1584,12322906976431257542726),(1585,7084337941660231131169),(1586,118209245339783),(1587,133053457834130),(1588,62266284428245546518528134),(1589,193520221216800),(1590,193519885615136),(1591,435806883542358030672054009992),(1592,134156526633132),(1593,9003092074696912765099),(1594,62870636635070971071570062),(1595,869290946021449873),(1596,10133897266),(1597,6457072074813548388382),(1598,96768768532615),(1599,1080994218401956011),(1600,202317723697200),(1601,8892141388778314014750),(1602,596756015787733446905841197195),(1603,65289410719586457463455889),(1604,1630431714076123171),(1605,416),(1606,321),(1607,16376537323),(1608,87421443293329),(1609,986403780001251361),(1610,1085492868750573725),(1611,13355929156955920621615),(1612,11326751249810657181730),(1613,1058466322915647630),(1614,86446239720617418101612558),(1615,14362542169),(1616,86871619870750),(1617,1053959970750283865),(1619,106115221545133),(1620,96768768434215),(1621,1067432284041068560),(1622,8892199937224012447774),(1623,128104850071694),(1624,8634058125027780444298),(1625,1657386791521091632),(1626,102815008710798),(1627,65288783476248604570755208),(1628,1053939631262097546),(1629,13356040359),(1630,10670497807),(1631,1612351895698735142),(1632,1058471271456170126),(1634,1085481872895901865),(1635,130305752514731),(1636,1612345847042400303),(1637,96768767614991),(1638,132506923434160),(1639,224308023345251),(1640,16175112368),(1641,579421832738865784024302960774),(1642,8634040110627459268779),(1643,864776894657339417),(1644,936862535235526801),(1645,8707921672960638042284),(1646,106115221414045),(1647,1085481323139948679),(1648,102816418201768),(1649,106394327428017445472501839),(1650,12953518113),(1651,1058466322848489614),(1652,8412526041763293757582),(1653,1058463574068936843),(1654,1080977173152145472),(1655,13355924648408021327914),(1656,8597119600882410184846),(1657,16175038637),(1658,123615100178952994481725446),(1659,1085463728873414798),(1660,8892380079009949917352),(1661,8855148803289835233310),(1662,14698561611),(1663,927828390495969310),(1664,57180443426841),(1665,1396179110363332630),(1666,13577884622017230749743),(1667,8597119600882410184863),(1668,6641625096038660710431),(1670,72544293802859085679558800),(1671,8043618172539943247899),(1673,8412584594056007590023),(1675,981902372550991895),(1677,5756041755717075517473),(1678,85772108693537),(1679,70729023428980979902242951),(1680,7600923335263932358715),(1681,8080394567646874615947),(1682,8855504605810728960144),(1683,1630433370859986986),(1684,1085495067438088337),(1685,1094476967924981783),(1686,1396163716999069727),(1687,3367548648892260790728930442054176270729756678),(1688,12987588805061992218656),(1689,14026506327),(1690,96218407903247),(1691,9596952618),(1692,11806425149670160719904),(1693,1396163717200396307),(1694,96768432914478),(1695,968367938397724810),(1696,428),(1697,120407261946004),(1698,11437499297388074328120),(1699,32989308665882),(1700,1026926829389455513),(1701,8928944795037245513842),(1702,1085496716705669265),(1703,413),(1704,990887036516016273),(1705,747805852612901954708832616486),(1706,1842027227001487394),(1707,8670956117324985655441),(1708,8043618171432042995739),(1709,96218006151313),(1710,30226429398163303676043270),(1711,1085481323140030609),(1712,8855085735304879267855),(1713,35738154893343),(1714,62871780292669494613074056),(1716,981868287690530839),(1717,4381495708741934918596408827347078),(1718,105563586428961),(1719,206715166056513),(1720,869290946961055897),(1721,8154420235271450837128),(1722,1612342548507516966),(1723,1085495067035623600),(1724,16308986037),(1725,7785349145),(1726,1085473625216540847),(1727,16616688715104353277841031299877453839),(1728,8043708259925788049435),(1729,810742502202245148),(1730,15839486109),(1731,113259898937422),(1732,8892199926227621052449),(1733,13651108582384393183291),(1734,594245071879327059109264850984),(1735,7674566190327541407759),(1736,105563720744993),(1737,981890282352779328),(1738,1026919682966642856),(1739,837755296490463263),(1740,1612351895698735151),(1741,1396207701423775800),(1742,12322906976431257542670),(1743,13873032535990797680696),(1744,13873032509602518220856),(1745,1612350794844725295),(1746,869295894964707481),(1747,134156526633141),(1748,837748699420696607),(1749,50582836740113),(1750,1080963428250927248),(1751,7600896314764337471503),(1752,8855364976073895190575),(1753,87421711687819),(1754,927828394321231905),(1755,133606770819253),(1756,1080969473886650401),(1757,105563720712225),(1758,86871619674145),(1759,85772107784223),(1760,86871888822305),(1761,62128313196576),(1762,106114483216529),(1763,1000289707918863523600560095266),(1764,14362001441),(1765,810742502202146832),(1766,6862837345655286128655),(1767,102264782659642),(1768,4206366610545158144032),(1769,86871620321313),(1770,8855364982675931365464),(1771,1080949682677350433),(1773,869295894763380881),(1774,71032730817082911062605962),(1775,7584022584),(1776,8892389113697733558444),(1777,1058470171608998027),(1778,708167595791243854139286085654),(1779,1089984369185931345),(1780,134156526633137),(1781,8855094756801476493368),(1782,50582836731921),(1783,282270278373169389826809610246),(1784,1085496718115086536),(1785,869295894494912657),(1786,1080981568514555993),(1787,1080949682140225564),(1788,1080972771884908625),(1789,963872585039945786),(1790,3221610538),(1791,113810125013131),(1792,1360145915297792047),(1793,259992798496344135259270774818),(1794,963869287847886937),(1795,131955757547609),(1796,869290946692645017),(1797,124526480584157326647951439),(1798,8633913992243559088167),(1799,981871590654828571),(1800,1585329197147217937),(1801,7637740263871517638790),(1802,1504264403787833358),(1803,864770297587572761),(1804,864793393237540897),(1805,87421443268753),(1806,788217356233130129),(1807,1058463574068961419),(1808,105563317993505),(1809,55616380669045303061651592),(1810,1026930676941955220),(1811,68914675383286714017652873),(1812,707149264069992588),(1813,102814136221830),(1814,927847086958428193),(1815,7084261373319203307553),(1818,73148646149317538956542123),(1819,11878653994),(1820,131954281152569),(1821,8929309628393403662510),(1822,7416487435122425118868),(1823,963883582840430656),(1824,8892357580805170086086),(1825,5756041752418271633441),(1826,13355960682152842616874),(1827,896330855206393169521058250794),(1828,125906967576609),(1829,128106930692230),(1830,120960977658003),(1831,1396217599444803643),(1832,8892357570357997478059),(1833,62125561339921),(1834,1396179110765961254),(1835,968370137823649937),(1836,133605428519125),(1837,927825092095434830),(1838,8855121781696299016225),(1839,833265447604560012),(1840,113810125013127),(1841,118211392823431),(1842,534854175943384603354314457224),(1843,1053947873034772511),(1844,981890282486972449),(1845,927847086018904097),(1846,1053921484755968033),(1847,1053947876525031457),(1848,8892195431967533416464),(1849,1053947876122378273),(1850,70728027219216661935603818),(1851,105563317223446),(1852,65289927079803932852248712),(1853,132506923376816),(1854,1080977170870444062),(1855,11806425149670160793647),(1856,58337127877493368577728540),(1857,869290945954381857),(1858,106114617417873),(1859,1080966170586767418),(1860,7600923336362504347690),(1861,1094500066327388328),(1862,133603213566086),(1863,17594266632206),(1864,842269349062525062),(1865,8670879544034477555811),(1866,37887480728195765903539943364824760456),(1867,594269252609454745176567570470),(1870,16175161544),(1871,106113409359929),(1872,96768768688296),(1873,14905446625006609326090),(1874,8855148803290908991518),(1875,15052993573043099418649),(1876,1855545174051389472),(1878,1585317101915709472),(1879,64986551913254707258335368),(1880,10551803340134145040398),(1881,65289927066290934544212104),(1882,11142090152090762821673),(1883,184174372323360),(1884,87421711728785),(1886,564565645203929936007949082760),(1887,17044175241230),(1889,6174728272),(1890,481917599077490714),(1891,8929093428119875035250),(1892,8117436675131887034520),(1893,73147133322625620112515186),(1894,8929160991461878939726),(1895,815239504021627020),(1896,106113543643286),(1897,8855364983772758269967),(1898,32342123373969347006685210),(1899,7932964730244871307328),(1900,517964540790104090),(1901,132503030800430),(1902,1080966172868739123),(1903,12618500774807896514642),(1904,14765662413),(1905,864774697177841687),(1907,1396179110363185174),(1908,10551749296938616569873),(1909,196819561267247),(1910,105563317542976),(1911,1540279456911474767),(1912,371),(1913,869294244489199649),(1914,196825936887846),(1915,369),(1916,1612345847780663369),(1917,113262583201849),(1919,1932092074401251350),(1920,916148777938759206044940763186),(1921,508942495779250208),(1922,1085497266461343889),(1923,62870636662092568835793031),(1926,106115422920864),(1927,720662262310920332),(1928,13208386732862774894671),(1929,7969808679346279465096),(1930,65287897906425678936473735),(1931,981890282084319289),(1932,70730204092622452745166912),(1933,13577312604387119996975),(1934,85772107980828),(1935,43434669105163),(1936,124825907931286051821649942),(1937,1630361895557537869),(1938,196819158507561),(1939,864776900562919448),(1940,1053944575104409658),(1941,136128400686889749762659555718424179056646),(1942,129207046324394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2624290843f1481 0x12426584e50e02 0x244c09083030daa 0x14bc0528099013e) (w 0xc246a780591d52 0x24d449989051176 0xc47c811b11a6 0x1ebc0cf82fc8093)) (q (w 0xe6c47c41219a82 0x23e408d835f0006 0x2ab4775418f8006 0x13ac263841511a6) (w 0x20543c2818f05f2 0x6ea0c7c0491276 0x874097818501d2 0x1bb402a8b9910f6))) (q (q (w 0x2bc05a877b1a82 0x63c0448a87027a 0x2ea40de42258236 0x4bc0c28a2701d2) (w 0x1e5446640e9843a 0x24cc48288bb07aa 0x9b600188f911a6 0xe44077811d0789)) (q (w 0x3ac4473826d1ac6 0x24a4074887b0322 0x1dec02a8935044a 0x241429780af016a) (w 0x24cc45d805911a6 0x2240e98a87027a 0x1bb447c811b031e 0x301a074c0031a82)))) (q (q (q (w 0x16b44948a0b0a76 0x46c2b185e3126a 0x3bc54f887a81df 0x3a42b185e30b4e) (w 0x2bc297877b05f2 0x22ec0c78089016a 0x1544698933120a 0x12449d88f90236)) (q (w 0xc6a089ed00b2 0x25ac462891e81d3 0xbe40e3893502fe 0x22ec02c89050a5e) (w 0x1bb446980a51266 0x244c4c484cb00aa 0x27b42f185a701d2 0xc47c811b1a82))) (q (q (w 0x1fc0278c2e81df 0x41408384130072 0x87449a80470302 0x30bc32f84a48073) (w 0x1c4026804b0826 0x1dec03c8103020e 0x4bc09b81350072 0x132c2d380ef037e)) (q (w 0x24ec49a89890bc6 0x14bc17c89ed0092 0x24cc45d8059120a 0x234c0748913014a) (w 0xc6a088f90236 0x30ba027c055043a 0x13402584130106 0x1e4081810700de))))) (q (q (q (q (w 0x4d440880390ef6 0x87449a812f026e 0xe45138e248073 0x24d410e804f0ac6) (w 0x4f4024893b00aa 0x241429782f91836 0x29449988bb00b2 0x46c46980e91226)) (q (w 0x1da01cc00311f2 0x279437b812b07aa 0x1b8436a877d0b5e 0x10cc01384cd19ea) (w 0xbec05287970966 0x183a027c191021e 0x24e412e82e90c56 0x2ce42548a3d1cf6))) (q (q (w 0x13c22c85a10b4e 0xe443d81951252 0x306c29781d305f2 0x284c0748913014a) (w 0x1c4c37687910f0a 0x350440a86d300b2 0x24d449989051176 0xc47c811b11a6)) (q (w 0xe6024893b01aa 0x12620d856b0a9d 0x11642d38eb70965 0x1c5a027c5a50b3e) (w 0x46c49989051176 0xe441e800311f2 0x1ccc384403991a6 0x46c32880e480ef)))) (q (q (q (w 0x15410b8d4a8107 0x27e201cc039112e 0x46c01c883d060e 0xe469800311f2) (w 0x225a01cc56b1b85 0xc04480c903a6 0x2dfc3ea867a80ab 0x91c13e88c881cb)) (q (w 0x3be2c4894081d3 0x4ae2828149095d 0x23e461683291809 0x1cc596417f8006) (w 0x1cc65841818992 0xbba0c7c42f0dae 0x1a8413d41918516 0x192432386c70efa))) (q (q (w 0x184c2bb866b0c8a 0x258449989051176 0x169c6a787e3102a 0x46c4c48b390a52) (w 0x241432642259272 0x189c6a787e31266 0x2ce429482250aee 0x24ea112c11b1312)) (q (w 0xa041c2250106 0x268435f426d94ae 0x184413688f90736 0x121c70189d084db) (w 0x9ce31786310c0a 0x95447383b313a1 0x9cc14582f1078e 0xb1436586a10d7e)))))) (q (q (q (q (q (w 0x22ec1cd89f907ce 0x258408d8003120a 0x353c3b3881513ea 0x9ce2d386d3075a) (w 0x191413983f111f1 0x20544b0826d0cf2 0x24e459c85290b4e 0x2624112893b0106)) (q (w 0x19cc139426d8236 0x93c1368ec711f2 0xc59c85290b4e 0x89449d80831272) (w 0x46c4c4857b10ba 0x89610f8e088107 0x20c127c2f913f1 0x1bcc49d426d8236))) (q (q (w 0xc13688f90652 0x20c17c8d4f0fc6 0x9b608d89f88107 0x954139c41514dd) (w 0x20f405d8b7b098e 0xc26884df1226 0xbb4750427b8996 0xa2c44c89128503)) (q (w 0x183414082f3098e 0xeb4001827d0bde 0x184433d86450da6 0x1e1413d893b0cfa) (w 0x9f604184cb102a 0x132c20a84a91d99 0xa2c318860d08b2 0xeb4001827d05e2)))) (q (q (q (w 0x24e433d86450da6 0x24ec33e8611199a 0x132c40a878504f6 0x9f613682f90106) (w 0x10e42b9836d1321 0xf9c59286bf058a 0x353c3b3881512c2 0x18c4242839b0503)) (q (w 0x95413582f10516 0x191449c861104fa 0x24ec33d8ccd0cfa 0x24cc48288bb04f6) (w 0x20543c2811b0006 0x20c26586d3075a 0x2c92136c26d05f2 0xb41c8885d0af6))) (q (q (w 0xc32e8c2f07e2 0x5fc33e86110cf6 0x20c265826d11f2 0x20c48984d11276) (w 0x9f6400885c805b 0x22405b8b93112e 0x19f40168caf050e 0x244c6f384d11276)) (q (w 0x132c6a086ed0006 0x20c13688f902fe 0x19f413d893a805b 0x2ec17a84c70bde) (w 0x132c40a87850006 0xb4041826d02fe 0x654559892884f7 0xb44765821f10f6))))) (q (q (q (q (w 0x19ec49a8b8d05e2 0x3043bd811b00aa 0xc33e8cf1018e 0x224462891f04fa) (w 0x19f4683889719e2 0x9ec41e84df1276 0x9b447c817f005a 0x350437680830996)) (q (w 0x31c26440038006 0x19f2016c4750856 0xed44dc405599e2 0x77a041cad10366) (w 0x66c434411b8272 0x5fe22c8a7e8273 0x1dd41a485010d1d 0x26ec3ec87db0daa))) (q (q (w 0xb2413886670c9e 0x2ff421b80610046 0x16451a8cbf05d2 0x322c56e86d31326) (w 0x9b62f680f50912 0x250213dc5cb18c1 0x15442b485df08b6 0x1e9c3c8841b0f6e)) (q (w 0x15142c9427d9a82 0x107425a42ef8bb6 0x176c2c889d70146 0xbf62b485df0aca) (w 0xc0e2d485ab1481 0xbf42a8810f05dd 0x9f2177c41b1dde 0x177c2a285d30146)))) (q (q (q (w 0x1e443d387af05de 0x3bc2f0427d9a82 0x117c12f845a81df 0x290439485d7096e) (w 0x3bc26784cd0bba 0x1b4c3d789ed1326 0x106c27e85031a82 0x12ec6ad8dbc81df)) (q (w 0x1e44077425f83ca 0x210c12f88471a82 0x2d4a177c855109a 0x2f84422430783ca) (w 0x21441838db3067b 0x36f41ee8f2705de 0xcf2177c1e50976 0xcf66d9830796a6))) (q (q (w 0x97c423827d10a2 0x3c9c42a884305de 0x79425d8dbd07ba 0x9f65748b6084bf) (w 0xbbe2d584cd0bc1 0x1e9c3d782fd0a99 0x21146a081090f22 0x77c428813d0162)) (q (w 0x2154421833d03ba 0x36f40f28d5b108e 0x3c9c12f8dbd1b66 0x213a12fc4bb07ba) (w 0xf74793825f1782 0x2c3212fc4bb1b7a 0x9f433a88450246 0x36f40f281dd0976))))))) (q (q (q (q (q (q (w 0x97c42983dd1e4e 0x12ec6de8f27067a 0x70213ec1e507ba 0x1ac400142fd8b7a) (w 0xde41998d088693 0x16f445f83f50d96 0x79419e884103ca 0xbf219ec27d1096)) (q (w 0x2f84575884500d2 0x212c19e8dd30cea 0xc1a19ec1e504fa 0x370468e83079422) (w 0x370219ec1e5067a 0xfca183c1e5060e 0xe8e0f2826984d2 0xe963f187b509d9))) (q (q (w 0xe921ecc093135d 0x30c07043e79a9e 0xd041f185d4883b 0xfd40f286b10032) (w 0x153a217c3f10722 0xe2c3a887a719fe 0x1c442ea842f0ae2 0xbb41e28341139e)) (q (w 0xfd40f283910112 0xfc400c83c70556 0x2f2a176c6b1070e 0x1074176442f948a) (w 0xf1c155842f05ea 0x30ec52183f11876 0x1aac63942ed87e2 0xc8418d8ce11692)))) (q (q (q (w 0xbb635982ed0652 0x1bea20ec24d140d 0x10be12386cd1a4a 0x5b4522821906a9) (w 0x1b044c08b2886ab 0x26942f0443f8ad6 0x1a8421f898f0ad6 0x169c1e186c90682)) (q (w 0x28243a2839105aa 0xfcc1fa8a6916da 0xd541268a450032 0x1b342d3820085ab) (w 0x79400c83c705a2 0xf1a100c39105aa 0x80610086a113b2 0x8041f882cf078d))) (q (q (w 0xcb428d842e8403 0x79417683f11806 0x8041d78201083a 0x31a2100c24d048e) (w 0x36b450342d5897a 0x1cec365432d87ea 0x79464f86b30d2a 0x216a134c3c504d2)) (q (w 0x3c843da4355828a 0x178a20ec9750bce 0x1fca217ca1d184e 0xf9c44a443f84ba) (w 0x54421f43e79042 0xd041e3828b00b6 0xf9e17c83e7078a 0x2c0c0b485391ad5))))) (q (q (q (q (w 0x32e471a80070b86 0xdcc3648c8f0cb6 0x1fac6bc837506a6 0xf141f383351ca2) (w 0x7941118219078e 0x11ac52183f107e6 0x2914176820104d2 0x64c6e642018032)) (q (w 0x2a1c5c58ad1150e 0x1cdc3d185cc84d3 0x38f4019805285db 0x1322029c5610312) (w 0x32f41c7418988b2 0x10fe355800287cf 0x1894205844715e1 0x1226308871888d7))) (q (q (w 0xef2250c6811881 0x252a252c3d1068e 0x12be5f9847505d6 0x2a0225dc6910005) (w 0x2dc0f144ed8112 0x221475288aa89e3 0x7ac4cb4501964e 0x146e47288f7137a)) (q (w 0x3b8a29dc0a51d1d 0x212a2a7c14504fa 0x20dc61e455184fa 0x113c01781868acb) (w 0xbe1248cb7026a 0x23da095c19f0255 0x2c44472444f9622 0x11dc5d4859c8ad3)))) (q (q (q (w 0xd345ab89b88b03 0x164e6b089108b13 0x20a42c4cb430b11 0x25c00180891e1a) (w 0x23642c480028b3b 0x3064044859d1e1a 0x35ec5988a4c8b13 0x20742d1c57b0b3b)) (q (w 0x168c42745b7812e 0x79410c85b70b87 0x1d3a2c4cc190b12 0x170c05288411cfa) (w 0xce40f2821b0446 0x145400145898b12 0xd5e1ab80028a2b 0xa2dbc6810d5d))) (q (q (w 0x1a6400145c3939e 0xd76340835c8b97 0xa28fc6810a3d 0x144c00145d58d52) (w 0x1476340851c8a27 0xa28cc5190005 0x1a5c00145d78d3a 0xd6e340835a8bbb)) (q (w 0xa2efc6811629 0x303c00145ef965e 0xd661ac80028c4b 0x1962315c68118cd) (w 0x1a0406f464f8d02 0x1966695800281bf 0xa32dc6811c75 0x3a2c001465f9cb2)))))) (q (q (q (q (q (w 0x38607080028ceb 0x2efa348c6811741 0x1a040b646958d02 0x112e340844a82db) (w 0x2ac234bc681120d 0x1a0453d46998d02 0x1a7e34f80028d3b 0x3c02354c6811819)) (q (w 0x3a3400146ab8d02 0x187630e80028d5f 0xa358c81b0005 0x54001424b8496) (w 0x1de3408076802b 0xa344c6890005 0x1a042c440039b6e 0x1a061cd882a8b13))) (q (q (w 0x385a359c9bd11c9 0x85452346c78416 0x1bde72388ee8de7 0x19f427985b717e9) (w 0x314c0b0828714aa 0x2b243158c77154e 0x294c1e383f112ba 0xa1e1948cd10692)) (q (w 0xf14155844b0b85 0xa1e1438c65078e 0x72279cc651c55 0x35da37dc5630a82) (w 0x1bec2b0842d1c96 0x205c1cd8c2b126e 0x29546328d4f0ece 0xbac05b8be103ca)))) (q (q (q (w 0xa1c47a816103c6 0x1f941e382ad09e6 0xe640d946fb89e6 0x600088ee8e13) (w 0x26142f686eb0c5d 0x37a317c6d3075a 0x1584216840b13aa 0xa2c1a9862f0ac6)) (q (w 0xf1c17c83c51876 0x2a94000839b13f2 0xd246328be103ca 0x189c279816114aa) (w 0x13cc3f282870df6 0xe6c2b18b248c5f 0x31940008e4b0ac2 0xd243088a55050e))) (q (q (w 0x189c31787e5154a 0x13cc0b08a550df6 0xabc540400197ce 0x23aa05ec007017a) (w 0x265447144f39b56 0x22544c7866e8c5f 0x224c53c8c968dd7 0x1c463098cbe8df7)) (q (w 0x6d2389cd9911c5 0x82c12f41b589b6 0x1c5e1a6869884bf 0x23d2394cc5b1499) (w 0x370c46c47339b32 0xd344dc473b91ca 0x23dc42d83990e9f 0x21dc0f688928ea7))))) (q (q (q (q (w 0x1d8e1a68ec48eaf 0x1dee58b86a11309 0x14d2339c6730c59 0x137c4d147978f86) (w 0x1f86322867e8fbf 0x29323f5c089150d 0x25c51947f38ad6 0x25842b586c0812f)) (q (w 0x1b243508019102a 0x250c1a4481b8cba 0x28ca40dc81b103b 0x1a0402d8ec301b2) (w 0x169c17c8331063e 0x207400c86cd01ca 0x206c0f2865d14d2 0x2354102886681b3))) (q (q (w 0x207661b805a9037 0x31ac41ec3490031 0x1b342d38d4f0f6a 0x197606c865d1286) (w 0x182a422c4cb1671 0xa8475048478dfe 0x4e447742a1848e 0x2a2c2d386228273)) (q (w 0x3172426c6d31672 0xa1c10048518652 0x217626b85e0850f 0x1e5a43dcef31569) (w 0x388c6e48563027a 0x203c3448eaf196e 0x399a44bc04d03ca 0x2266716849516ca)))) (q (q (q (w 0x13ec2818357162d 0x225c32886c51132 0x37242de8e690b4e 0x39245be804d1d7a) (w 0x17046dd81e5156a 0x11ac075867c86af 0x194424181bb0dae 0x20442de800d0012)) (q (w 0x13475e812f0b7e 0x3ae5be8d5f0b82 0xcc422a880f0021 0x357c0758f050cee) (w 0x39244088b7d03ca 0x36ec09785bf156a 0x1fc08340eb86ae 0xcdc66243318662))) (q (q (w 0x13407583310022 0x39246dd8b7d1022 0x3ae2df81e5156a 0x114c1d383a90021) (w 0x3c3a22aca4506af 0x36459f8dd3010a 0x340f285c101d6 0x22440f6887481d7)) (q (w 0x104c0268a7688d7 0x2a12241c3391022 0x48c58b8b590ca2 0x340048bd702b2) (w 0x4c41ab46c58672 0x21c241853d0d8a 0xce44044131801a 0x11ac0988dc086af)))))))) (q (q (q (q (q (q (q (w 0x3640f28bb306ae 0x632075c0eb1b22 0x3a098cd13008e 0xfbc362c3a70752) (w 0x14fc09887650daf 0x1344e541318a72 0x4c440884130906 0xce423580eb1b82)) (q (w 0x3640f28bb306ae 0x7b43cd41319b22 0x35cc01a8c6e8a73 0x21c29c80470906) (w 0x3640988dc10dae 0x2ecc235833906ae 0x4c607581e51b22 0xfba1abc1f70025))) (q (q (w 0x344c005846b866a 0x2140dd813506ae 0x170407581e5167e 0xfca241c0d90262) (w 0x3640f284830d8a 0x14e60f28d888907 0x15fc0f444838906 0x2d401a8e2d144e)) (q (w 0x6e403c80891c5e 0x79473d8c01020a 0x13409885bd01d6 0x2d60fc8ab51b76) (w 0x13f43be8b910dc5 0x1e443d3819f0346 0x350476a8899099a 0x37247168ec308be)))) (q (q (q (w 0x1eec2bf81331cce 0x22842188dbb0ac6 0x7a60fc88e911e2 0x14fe02c858b1609) (w 0x6141c88809827a 0x310c09a81e9031a 0x2d4195833700b6 0x16f473485a703f2)) (q (w 0x2ad46dd804d0662 0x104c40881e50262 0x17042df8483156a 0x3bc24a40b58262) (w 0x350409987911c5a 0x221c447832b00b6 0x158c55a888d10fa 0x36ec2bf8dc90f76))) (q (q (w 0x104c2de85a71512 0x2d409885bf0b82 0x31ec78a80d281df 0x4140dc807909ee) (w 0x2c9c4044133820e 0xcac641805b1e26 0x204402680ef0266 0x3ac0f28ab51b76)) (q (w 0x16fc2e080b50826 0x308465640ef8262 0xfbc68987648267 0x14e406c81330dae) (w 0x3ac0f280b501de 0x30f205aca450262 0x28e474180eb9c12 0xbe470040ef83ca))))) (q (q (q (q (w 0x377a099c3f50263 0xd246e481e98ad6 0x22540f283f30722 0x30cc43d80ee8663) (w 0x2ffa077c1e51102 0x162c12e83379686 0x120e44181e500b2 0xbe41e3828b1359)) (q (w 0x16451a848307ea 0x2d40f2833101de 0xa2c2ef864281df 0x2b044af845910b2) (w 0x21241a681a515de 0x350437787af0746 0x169c0f9885300b2 0x36ec741805b0b7a))) (q (q (w 0x26e2198c1c71b7e 0xe44424834d0fda 0x215c2a88a5319ba 0x2372241c1e51082) (w 0x12564dc8797069a 0x5c466e87971119 0x125229cc1450722 0x8040a285390ada)) (q (w 0xcc42de8dc90906 0x3c5c0b88796892b 0x37242a780411a06 0xcc42de84831c32) (w 0x1fbc6dd4171892a 0x280a0b8c171092a 0x120e5f08db316a6 0x7946dd85510d8e)))) (q (q (q (w 0x9745ff449582e2 0x15b602c858b0a73 0x16c4588a53140a 0x31246198db316a6) (w 0x6ea2dfccdd0722 0x281c5488377010a 0x5c42df8cdd0b82 0x397c08d437783ca)) (q (w 0x33741bb81df00d2 0x3bc0b881e51892 0x82c24a411b8662 0x335a08dc11b0aa2) (w 0x46c0b8c5510416 0xd340f28b968663 0x3724100814510ce 0x12560f28be086ef))) (q (q (w 0x2d4c24a8a110f35 0x7fc1bb81ff03ca 0xdde198811b1b82 0x375224ac5df1699) (w 0x26e409e8c9f0bfa 0xd341f98b3f0722 0xddc18382011092 0x46c6e085a703ca)) (q (w 0x46e08d8d1d0662 0xcc66e582031b05 0xa5a1bbcce51ad9 0x237c471825704b6) (w 0x27f41728345069e 0x2244dc8d03071a 0x3b440ef813d02ba 0x1e9c02c858b146a)))))) (q (q (q (q (q (w 0x80c41445bf9a82 0xbe42df45fd90ce 0x193c0b683f500b6 0xea41d383311472) (w 0x35b45d983770722 0xb9a0b6c11b03ca 0x1e5436e8257060a 0x9741c74331839a)) (q (w 0x162c2dfc34d06ef 0xda429c46c780b2 0x257c14682930662 0x162c36381c903e2) (w 0x16a0e4c059146a 0x219c43c81c91d02 0x7b4430887310d6 0x2dca198c1e514a2))) (q (q (w 0x46c0b68d91074e 0x1b1c5b68c3c8d8f 0x2d46c8833116b2 0x5b60b6811b03ca) (w 0x198c3a680891465 0xcc60588c451182 0x1914314864111e9 0x1e44172866f0966)) (q (w 0x353c6a08a350fc6 0x2304331874d00b2 0x1bc055882b09aa 0x31141988a0300e2) (w 0x3be2198c0890fa6 0x46c52646298876 0x1b1e7218a028c83 0x1b5e009820d1405)))) (q (q (q (w 0x153c7718f0306a9 0x1dbc1f2479b9372 0x279c02d43e580b2 0x13844f78c6a8f77) (w 0xe6c2b584048fa7 0x20260da8b388fdf 0x38ba42bc2f91465 0x1532435cab5015e)) (q (w 0x2fa23e1c56b0f86 0x1b40de47eb8fd6 0x220677f8d4090eb 0x1f0a1f4c6f107d1) (w 0x1f0e00c84fb027a 0x22460f281bf1765 0x1d923e1c55d0f85 0x7cc424489786ae))) (q (q (w 0x7cc42948999106 0x394c00948ab911a 0x3642458c7650efe 0x2aa243ac1e510ea) (w 0x5e455448bb8722 0x2c9c78148bf8376 0x3152460c895110a 0x291a462cc570b5a)) (q (w 0xa5439c48cf8422 0x239e773862e91a7 0x29141f68c21001d 0x27d412e88e691f3) (w 0xbc5ea48e7902a 0xf141e3862b06ba 0xbe0038165043e 0x2b342498cb109f1))))) (q (q (q (q (w 0x124e458803d006a 0xfd227cc21f117d 0x2a3c61085b71bd2 0x239c10f841514d6) (w 0x124c003802f02ca 0x2baa017c2db027a 0x2afc3bf4493817e 0xbc0b184930026)) (q (w 0x384a017cd4f0fc6 0x1faa379c1630de6 0x25a4009876503ee 0x39c0e04013827a) (w 0x2a0410f806b00e6 0x4c00380c102ca 0x4e017805b0de6 0xa8c36283271b49))) (q (q (w 0x4c1a4402f948a 0x1c54082af005e 0x15f44cf40138182 0x3692017ca450aae) (w 0x87c53483290d8a 0x1604009406b948a 0x2a04039806b1296 0x1f0c00380c1005e)) (q (w 0x1a427c4013948a 0xd346d4402f8992 0x1bb46f2825d071e 0x1ae40a89f51a82) (w 0x27d403585bf1105 0x157c017406b902a 0xbe003816902ca 0xd240358b5911f1)))) (q (q (q (w 0x1cc5a0813d078e 0xbc0b2801300b6 0x4e00381690f86 0x25ac03e821f0375) (w 0x5940b4817b148a 0x5f4554402f800e 0x1b1203ec00702ca 0x87c03e818d1402)) (q (w 0x2914017800702ca 0x11f45c2806a80fb 0x70403a82fd0692 0xb3c6ed805b019e) (w 0x87c1f7831b00f6 0x1b603684f880eb 0x115a03dc1b90b41 0x7045d484f50ab6))) (q (q (w 0x2d640bb806d00f6 0xfbc09a800f0506 0x1b6522821f02f2 0xb9414583c700d5) (w 0xd2409e8059146a 0xc8402d8c1900da 0xbe403a800f16b2 0x87c0b4813d07de)) (q (w 0x4d40bc802f0026 0x2914003816500fa 0xbe1d4846a8027 0x4c5548a690d89) (w 0x29140038165043e 0x29146b88c388027 0x1d6522841280db 0x28f203dca4512d5))))))) (q (q (q (q (q (q (w 0x2914591407d948a 0x465228010819f 0x2a007ca45001d 0x291450c400b948a) (w 0x596522894681cf 0x2df20bbca451751 0x29145ef4179948a 0x5f6522862482f7)) (q (w 0x2ef20c6ca451615 0x291458341b9948a 0xa8e5228c388507 0x314a157ca451861) (w 0x29147204413948a 0x1096522842488af 0x19d2235ca451909 0x2914728447d948a))) (q (q (w 0x13e6522881089eb 0x33a22abca451d29 0x29146f8455b948a 0x16fe522889e8b03) (w 0x3652312ca450e89 0x29142294675948a 0x139652284e488a7 0x1d6a379ca451361)) (q (w 0x29146a44745948a 0x1fae5228c948eb7 0x3302408ca451505 0x29141a5489f948a) (w 0x22c65228a588697 0x389a45fca4518b9 0x291442848e7948a 0x23e65228ebc90a3)))) (q (q (q (w 0x70a362ca450d89 0x65c3a586d507a2 0x96c3b1834d0332 0x51457641c384ae) (w 0x96e19483f484af 0x148c08b8a650a19 0x28420d87b71102 0x45e5438ad100ba)) (q (w 0x12340b98f2b02e9 0x178c2aa898e87a3 0x3aa286c56b0bce 0x3ae10f8d711842) (w 0x1b2291c56b0a95 0x1b619482251842 0xe6c1f582f9117d 0xffc2008b34844b))) (q (q (w 0xffc1fe86e8920b 0x241677889048dd3 0x23a2483c1e513cd 0x19f417c832907d6) (w 0x179c36184cb0c22 0x1e7c3b787b50ffa 0xfec2b5854b0f52 0x23fa2a5c90707fe)) (q (w 0x26ac44f88d71702 0xffc1fd8a2b0112 0x1ba444f88fe8f3f 0x1ba644389ab11ae) (w 0x1ba405d81f71059 0x297c69682550f3e 0x1ea43d089a90b16 0x152c443815113fa))))) (q (q (q (q (w 0x192c304454b91fa 0x1e943c789931282 0x148c20083fd07f6 0x152c47d83fb07fe) (w 0x24141ffc34911fa 0x148c0ec88d68a47 0x183a0ecc3ff0bbe 0xffe461825d0dfe)) (q (w 0x76620083fb03b2 0xe441cd8a5711d1 0x10041fd83ff03b2 0x2504373862c83b3) (w 0x1e143c783ad0c12 0xff41fd88150da6 0x148e0ec89010802 0x1dbc1cd820d07d5))) (q (q (w 0x19e417c854b80b2 0x184433b84eb105a 0xfec40a87850c12 0x1b4c1d6862d0c8a) (w 0xff40ec89010802 0x23a2291c52311f6 0x191433c85230652 0xeb4304862d0c22)) (q (w 0xfec40a86d30f0a 0x764480840107fa 0x76620083fb07fe 0xfec40a87851621) (w 0x7660ec89030802 0x26a41f58d3503a9 0x68c0e943fb8ede 0x22bc07a43fd8136)))) (q (q (q (w 0x13e433d43ff8c4e 0x1a3c20a8a968803 0x13342f245238c12 0x58c05881e28c13) (w 0x19de23a8aaa8c97 0x1b9e03a850f0319 0x1902374c51117b5 0xa92320c5a71942)) (q (w 0x1746f742a5848e 0x1ef41fc838f1a5a 0x1e3e0ec89a90b16 0x152e47b854b1075) (w 0x1e7e0ec83e11011 0xc3c18987230b5a 0x16ac2d48afa8f43 0x7f43fd47a583b2))) (q (q (w 0x81e1038a9283fb 0x1d9c69c8e390365 0x3bec78147a99a9e 0x13444d148099222) (w 0xf74416c8090612 0x28c04e86d4910f 0x18c3ca40a383b2 0x2392461c1d90a76)) (q (w 0xba414583b30786 0x4441b288cd0146 0xe341c489f90682 0x24bc45b825d1c72) (w 0x20544fa8809110e 0xf743d486d31426 0x267405c81e29013 0x97471c838d027a)))))) (q (q (q (q (q (w 0xb6c1ee881513ea 0xba403181d2910f 0x221c460879512fe 0x4441b288cd13ca) (w 0x284c37688d1071a 0x35043d489f913ea 0xb6c12e88150da6 0xf7471c88b7125e)) (q (w 0xb7c3c747a983b2 0x2a1c02c835f013e 0x132c261488782a2 0x3c941c544c38b2a) (w 0xb0c14d8ac3029a 0x1a142c780f50c5a 0x27d464581290bda 0x67c0d188150f0a))) (q (q (w 0x13ec02948cd83b2 0x23461a4820080a7 0x1b0a22ec45d1435 0x2dbc3b948d78c26) (w 0x30742c8859700ba 0x140c2b7856713ae 0x8cc6ba456783b2 0x1e541814773845a)) (q (w 0x293437684cf07fa 0x23a60ec8d411312 0x1764181843504f5 0x28b40e848fb83b2) (w 0x13945aa48fd8716 0x240651488f691ff 0x2252481c32711ed 0x6ca482c87903da)))) (q (q (q (w 0x3ac2483c8f70d66 0xd1c15f826f1afe 0x1a4c483851b0dda 0x22dc6a08ad11a8e) (w 0x21e44728895125e 0x76447b81eb0d66 0x146e5868c2283d7 0x31aa489c5191619)) (q (w 0x21e44828ab712f6 0x14642cf85a71226 0x247444a815111ca 0x2c3435949138692) (w 0x1fca3e9c8f70fa6 0x247428c859f0b4e 0x2c346eb47f38692 0x79448985191492))) (q (q (w 0x18ec34f47f38fe6 0x16943f980090b86 0x1a7c2f8800d0a32 0x3400487f30b86) (w 0x12b44c445f18a32 0x13c488463b8eda 0x7940f18bb50112 0x167c2d389f68d3f)) (q (w 0x244434f88951846 0x245728b0d1076 0x114c11187d28d3f 0x28bc2cf89050b4e) (w 0x47434f8e1d161a 0x494004800d17ae 0x17c41ad83710492 0x241447381828d3f))))) (q (q (q (q (w 0x22540a88c4b03ca 0x240068bd7023a 0x240068bd71922 0x2fb443c41839222) (w 0x3b4410888f70e9a 0x2b940f283f9112a 0x1bb40c1883b0b26 0x16c6a78d410ece)) (q (w 0xd6c12483710d3e 0x240068bd7023a 0x60e48e85f111ca 0x60c42d83410b35) (w 0xb3441d4183923a 0x216c1f883271bea 0x158c03d8ce28d3f 0x2f4c0a088948fa7))) (q (q (w 0x12dc71e808910b6 0x1f4c2b08415085a 0x11642d38e390716 0xf7451785a50b3e) (w 0x179225bc9110012 0xfc40f28327176a 0x23dc2cf85a707e6 0x1ed43c889f5096e)) (q (w 0x1f4e6a78d41102a 0xfcc1f8858910ad 0x27d402d84b711ee 0x20543e987b50f22) (w 0xd6c1b88d4f1a82 0x2f5c08e83410306 0x17c40928009001a 0xdac13086e0823b)))) (q (q (q (w 0x7640a88b29071e 0x12f46d3835a8307 0x4762f88125023a 0x4745178c4d0d91) (w 0x1b221b5c125097a 0xdac2d283c71736 0x2a1a25bc11d024a 0x225476987d382a2)) (q (w 0x77410b8df48fe7 0x16c3f98b7105aa 0x167c2d3800917ae 0x2474092800d154a) (w 0x28c443c88f7040a 0xb565528b0d0402 0xdac1a9853d0b6d 0x308c0f5436b878a))) (q (q (w 0x16662cc817a83d7 0x13ec6458add0f11 0x1fce2f8889f126e 0xf24489c28b138d) (w 0x11643f9834d11ca 0x22444f8937024a 0x2242cc85a10be2 0xf2422c8912923f)) (q (w 0x4941a688e50b42 0x17c444f89370b32 0x7dc54343c98fe6 0xf2405d883b123e) (w 0x48c52a889502a2 0x3772091c517123a 0xd343c443c98bbe 0x13ec49b8c8b15ba))))))))) (q (q (q (q (q (q (q (q (w 0xf242f887e511ca 0x17c400681230fca 0x2b821e4cb0d0247 0xf2443c81c307ce) (w 0x27d41a687630a36 0x16c36988151426 0x24dc2f8892f116e 0x7644728123097a)) (q (w 0x2be412a878a87cf 0x3452a80c9027a 0xd341f38123097a 0xd6a28dc5f111ca) (w 0x4762f8811d06ea 0x1bb414584ed1d61 0x23941a68d410fd2 0xf244828c2310f2))) (q (q (w 0x17c4004851b112a 0xdac2f8435b87ce 0x48e091835b0b3e 0xb54726853d0e5d) (w 0x340918125096e 0x37d416642d5878a 0x4721adc83b10b6 0x18ec400411d85aa)) (q (w 0x37d40a181f315ce 0x247444a891110b6 0x106c5b78b388287 0x18ec3718621099a) (w 0x2b4454381a10142 0xdae0ec8d410f22 0xdac0fc8aa911ed 0x1bb41c8886510f2)))) (q (q (q (w 0x22dc0848d411372 0x48c0a18911125e 0x17c416a88e5069a 0x50e44a891d02a2) (w 0xdae1d483a71261 0xd3444a81e710b5 0x20ec226805a83cf 0x308c0f5878d0a76)) (q (w 0x79c093812f120a 0x24440848d410dda 0x17c416a88e50246 0x50c28b811d112a) (w 0x4bc1088d428213 0x55c76882d5120e 0x3b4434d8e390212 0xb3208ec10902ae))) (q (q (w 0x2444109883b12a6 0xe4434f414390b6 0x2f8409e89b90ea6 0x24440a181e783ba) (w 0x23941a6811d0246 0x7ae08485f105aa 0x47409181e71221 0x17c416a88e5069a)) (q (w 0xe7c42d41e78212 0x145c02743c9823a 0x2c3c48e8089176a 0x24441e48d0306aa) (w 0x20544fa88e50246 0x42408e85f105aa 0x86c09e8752809f 0x23940f3804f09e2))))) (q (q (q (q (w 0x42408e85f105aa 0x7ec6ad883a809f 0x7ac43c804f03ca 0x13e08e885b0212) (w 0x23dc3a6839906bd 0x2c3c1e489b883cf 0x48c0068009019a 0xb54472834d0212)) (q (w 0x2472027c04f0be2 0x42410d8be10b36 0x23941a6811d10b6 0x13e02785f105aa) (w 0x247443c814317c1 0x1d4c1cc835503fa 0x47442d804f11ee 0x23940918d4f0ece))) (q (q (w 0x13e08485f105aa 0x33243db86bb0719 0x1b4c4c9891104ba 0x209a084c81513ea) (w 0xf5c546411d842e 0xc442f185e50726 0x1d9c3da8a9307d2 0x20ec02d892f116e)) (q (w 0x21e44da8d4f03b2 0x47452481e50422 0x55c76888f7009e 0x3345394143923a) (w 0x7ae0068009042e 0x50e0ab814303ba 0x8445da89b51671 0x295470e81dd03ca)))) (q (q (q (w 0x50e0ab804f0286 0x79443c8bb5058d 0x295470e81dd1546 0x50c0ab804f124e) (w 0x7ee4738eb28287 0x7ae0a181eb1491 0x16c519808914e5 0x50c0f5811d0de2)) (q (w 0x50e0ab8ed111ee 0x7ae4da8dd70bc5 0x81a16ac2131ab5 0x31240f542078732) (w 0xe3c1cc816f11ee 0x216c02d825d17fe 0x353c3da834d0286 0x295402780590b16))) (q (q (w 0x97412b416f8692 0xf2652a805a8727 0x24740a1885b0726 0x5be0b780590b16) (w 0x270a0fec39903f9 0x81c1f5805b05f2 0x9545e0883b1cba 0xe640fe838d10f2)) (q (w 0x1b4429f41fd90b6 0x23dc10a89e700b6 0x1d9c02c858b03fa 0x50c0b7813d1a9e) (w 0x7f46fa81ea83fb 0x5846a787b50286 0x4220b7c04f02de 0x356c02d891d06aa)))))) (q (q (q (q (q (w 0xd6c0a18be102de 0x5bc488814317c2 0xe84186808c8213 0x20ec47b8bdd0622) (w 0x4240f28213042a 0x24bc45b8d4f0ece 0x13c493814310b6 0x2360ec816f1222)) (q (w 0x2344da89531ba9 0x2360a1804f02de 0x13341ea83d71b19 0x24438485750af2) (w 0x26d447b8dd51672 0x33475c821b10f2 0x216c00680091222 0x5840f1804f0286))) (q (q (w 0x2f840f2800100b6 0x7aa048c08d11ca 0x2e40f38c4912a6 0x216c6a787b50122) (w 0x5840f1804f0286 0x2f840f2800100b6 0xd62048c08d11ca 0x24746fa83550f2e)) (q (w 0x50c02789270122 0x3afa046c08d11ca 0x33ba048c8951da6 0xa5a084c45f16ce) (w 0x76436d416f83b2 0x160ec800483cf 0x1b8a0fec1d90dc1 0x764326420783b2)))) (q (q (q (w 0xc360ec85b2852f 0x101a1acc1d90ee9 0x7643bc435b83b2 0xf5e0ec8a408743) (w 0x1b521f3c1d90ef9 0x76436c43e983b2 0x11360ec8b8e880f 0xa6a25bc1d91195)) (q (w 0x76415d429b83b2 0x13b60ec880a8577 0x12c2278c1d91a5d 0x7644bf44b183b2) (w 0x14f60ec87948a37 0x1d222bac1d91389 0x7642d7457983b2 0x6ae0ec81aa8b33))) (q (q (w 0x37422cdc1d90e8d 0x76429745af83b2 0x16ce0ec8ea68a5f 0x25da085c1d90215) (w 0x76431045f183b2 0x2a60ec80a88c43 0x6d2326c1d915a9 0x76438d41b583b2)) (q (w 0xa060ec82808d3f 0xc0a136c1d904d9 0x7640e4430383b2 0x70e0ec81c28393) (w 0xf4208bc1d9022d 0x3043bf41d983b2 0x1aee0d68d5887a3 0x4a368c1c71a1d))))) (q (q (q (q (w 0x347c4644013801a 0x1b660c986928dab 0x1b6e04480af0901 0x5ea370c1f111a9) (w 0x306060817b88ee 0x1b8e44a8abf1041 0x1a405782fd1765 0x1a60f2817b017e)) (q (w 0x16842d388450981 0x143c212806908ee 0x143e12e86da884b 0x109623b84250b49) (w 0xa0c22b8c110cf9 0x28d451982f90a1e 0x30402d800700b2 0x14cc212817b0112))) (q (q (w 0x143e23b85a50b42 0x39941c3856b14d9 0x640348c130892 0x5ec05f800702d2) (w 0x16942998425001a 0x11dc2d085bd00fa 0x208412e830a82d3 0x2243e9430b912a)) (q (w 0x8a40b484570616 0x30402d85bd0402 0x5ec05f80af0112 0x169c212801900d2) (w 0x11dc2d285a10a66 0x172c3a240698a1e 0x3435485a500d2 0x20a2034c477084a)))) (q (q (q (w 0x1bb477488390ec6 0x632057c05b1a82 0x14542cf40c18a26 0x5ee1f483d682d3) (w 0x8a61c58ad7069e 0x32fa185c2c30535 0x2dbc31044258dfe 0x35043428a5a88af)) (q (w 0xe7c0a28d7b1372 0x10cc2468bba88ef 0xe6c1bf86c08867 0x118e2318ac486ff) (w 0x4fc0218aa310b5 0x14f41f488950296 0x239435983cb0dba 0x4fe1ee88b7125e))) (q (q (w 0x143e6a3838115a1 0x10f400b85ab0215 0x5d40b985e30bce 0x1743a8870d13da) (w 0x7cc1f1838b11fa 0x68c0ec410b8282 0x20042f185e7002e 0x1bb44f6817503a2)) (q (w 0x5e0a081f30e1a 0x68c2d5868513f5 0x1d0c1f4835b06a2 0x14c409687030e0a) (w 0x5cc220801b021a 0x6e1b381f302ea 0x16ac21d82290b35 0x178c2f381a30042))))))) (q (q (q (q (q (q (w 0x1c543df81d11002 0xd9c00d870b0e1e 0x1d4456d86c3071a 0x5040858017100a) (w 0x213a00bc57b03e6 0xfa436e401b873e 0x4360f283f48217 0xcac481412d8aa2)) (q (w 0x3084017856482e7 0x5d66e981e514d2 0x76646a81f91105 0x3b62114c26d1749) (w 0x7340e585350bb6 0xf8e3228ba486b7 0x30f221dc41b137d 0x13821bcc27f06f2))) (q (q (w 0x5ea21ec55913b6 0x121403084ff0aee 0x2bbc2e285e30bca 0x1bb43d789ed03a6) (w 0x9541c444418b5a 0xa2c1f882f10722 0xd343a887590782 0xf9c2328206890b)) (q (w 0x204c2ca801f0a0e 0x6545d38ad1167a 0x2ce20cacd410f5e 0x1e4426684b3090e) (w 0x69446a44659a82 0xfa4181448791de 0x25042598023086a 0x12ce1fe819f0b1a)))) (q (q (q (w 0x14f4474857307ad 0x13fe6a086ed07fa 0xf2c1e6826b062d 0x141e27089f913a2) (w 0x2ad2289c57f02f1 0x3aa18ec31d0636 0xc9c18e8bb3106e 0xc760f28e0907ea)) (q (w 0x14560af80471e25 0x35ea298cd971105 0x281a299c11b1342 0x79407785358c3a) (w 0x3be0f98ca10a66 0x15960f2811b1d91 0x14ca077c34901de 0x7fc1a480ef18aa))) (q (q (w 0xe7c3a7834881df 0x163628b84bc8a67 0x377c30887191129 0x2f9402d45cb964a) (w 0x1ace1a68b968d0b 0x4b236dc1e51865 0x21540e4805b064e 0x21041a48dd31086)) (q (w 0x22fc42c412d81de 0xce4741805b0ec6 0x374c0d2812d10b6 0xcf442983491082) (w 0xe8c44c412d81de 0xc1c68e412d825a 0xd2409680ef0aca 0xfa42fd86dc81df))))) (q (q (q (q (w 0xd3414682930d16 0x377a096cbd1045e 0xa4c2ba41c9873e 0x1bbc1de8693051a) (w 0x101c3c0430780b2 0xe8e0af8b18867b 0x3dc03d85c10381 0x4d40ac8eaf030e)) (q (w 0x61c28981c481ef 0x3dc122801300f2 0x3de1d381350746 0x16c1c8856d11c1) (w 0x104c6198aa9078e 0xd2461083ed16b2 0x30f2122c0ef03ca 0x2d645b68d8303da))) (q (q (w 0x91607781e5048a 0xe8e34486451901 0x3bc12283a719c9 0x2ecc61080ee848b) (w 0x4c44b43bd848a 0x9145d980ef02b2 0x104e12288908027 0x15962bf815f189d)) (q (w 0xfd444b82d30d89 0x61422485610a2e 0x15fc2b2801308a6 0x3bc0f281770b76) (w 0x5de20982451766 0x222c28f82d708a9 0x11242b081bb0692 0x5e4204840b0afe)))) (q (q (q (w 0x9145d980ef03ca 0x4c0bb8413077a 0x5dc289818482ef 0x2ecc07781e50026) (w 0x5e2009c413048a 0x79420980130aca 0x4e1228bb301de 0xcbc65681f71b95)) (q (w 0x3c44b4177866a 0xfbc1d482d38016 0xef40bb81e501b2 0x2ecc0778013025e) (w 0x349444540d9848a 0x3641d4831d07ea 0x2ecc1f98137077a 0x3bc00981e5048a))) (q (q (w 0x35b2009c0ef16c6 0x78405880131546 0x3882058c16303ca 0x2c400981e516a6) (w 0x36657c805a8163 0x1d400584291579 0xeaa005c08100fe 0x14540c5810704fe)) (q (w 0x57c00981e5008e 0x36ec0588013156a 0x36ea077c0b10026 0x91605881778026) (w 0x62c0c281370015 0x57c55a80470a2a 0x4c0f280ef048a 0x2c40098d910162)))))) (q (q (q (q (q (w 0xbe4519805a8017 0x3fc08380890166 0x364455a80470102 0x2c400981e500f6) (w 0x2c40098dbb0016 0x3be0098ab48017 0x11c6dd40ff8162 0x11e058801301fe)) (q (w 0x256c02d8a170075 0x145426583ab04fe 0x61409b84f90316 0x36ec02381e502be) (w 0x4c0588ab51b22 0x59477040478016 0x11c00580ff80f6 0x2e00980b11b76))) (q (q (w 0x11e00985171925 0x2c60098c0b1b21 0x3f413f855d0315 0x1ec03a800f009a) (w 0x167c09a81371aa2 0x1e443a807108e2 0x7940238e2f0b7a 0x2ad46c88dbb0016)) (q (w 0x2a82023c0b10026 0x280c105855117de 0x7945f0800b0026 0x5746914071808e) (w 0x284471040b183ca 0x4c03880b103ca 0x2ac3634071808e 0x5c46b6815d03b6)))) (q (q (q (w 0x2f84005801300e2 0x1a6a023c04703ca 0x4c0b8807182ba 0x2fac12f8ed68163) (w 0x1a6c6d9801302ba 0x388207ec0b1008e 0x1c607e801300e2 0x126c24f84510a3d)) (q (w 0x2c21640fd881a 0x3fc6dd41078886 0x2aea07fc0710026 0x95412e805b015a) (w 0xd3402c858b13a2 0x57e0098ab50692 0xe6c2b0813d0e9d 0x11c1a484ef0a3e))) (q (q (w 0x3fc0058e2f02be 0x1c400981d9020e 0x144407e807482bf 0x39e42b0804d0692) (w 0x41c07f815f02b2 0x36446dd804703ca 0x3f60098071156a 0x3e403a849b0379)) (q (w 0x5640f28e79144e 0x127c0e240f9825e 0x4bc07c807b02ca 0x2ad46c88dbb03ca) (w 0x16da07cc0710026 0x7940df86cf026a 0x4c0388dbb1b22 0x1ec24e81650692))))) (q (q (q (q (w 0x3fe00980711b76 0xa2c02d80ad04ed 0x147c4af803b0ac2 0x38bc07f81070692) (w 0x76455a800b01f2 0x3f44428047090e 0x6ea056c0710026 0x2ad46c881e500f2)) (q (w 0x33a07cc0710026 0x10b407c8e2f0a22 0x4dc206840b0016 0x1c40098d911b76) (w 0x5e40df40ad815a 0x139409b84e903ca 0x2b46dd8ab51b22 0x33da056c01300e2))) (q (q (w 0x33e05d85ff198e 0x61c2888371024d 0x38bc236813500ea 0x2f5469f87ff0cea) (w 0x79417a82f70646 0x2ec0098d910016 0x954056807101de 0x1054067890114de)) (q (w 0x1e1405d84c5098e 0x1c405680ef102a 0x2ffc1a440cf8026 0x4bc0c3839104ba) (w 0x79443580f982b2 0x1642c58d910016 0x3e207ec05b0026 0x39ba07cc05b03ca)))) (q (q (q (w 0x1e45aa81030262 0x16c07e80f91c5e 0x16451a858b019e 0x2b4077800b03ca) (w 0x4c03881d91b22 0x359447c8e2e819f 0x36440678409009a 0x3bc005801303ca)) (q (w 0x305a067c071015a 0x1ce4307828b0bd6 0x25645ad8089082a 0x3e612e88150f0a) (w 0x39bc7008d8f15c1 0x16451a825d01f2 0x2040ec81e500b6 0x3bc2bf857d00ea))) (q (q (w 0x33c0098d91015a 0x16fc0e040f980e2 0x2040f280f90176 0x3bc2bf857d00ea) (w 0x4c0678d91015a 0x1c40098dbb00e2 0x33e0388176815b 0x1a9435186e507cd)) (q (w 0x105c1a68a7d0d16 0x17b432386491622 0x20543c28613128a 0x7ec71740ef8bf2) (w 0x79431e8b3308e6 0x4c55a8d910016 0x117c077862c81f3 0x191456f40ef8bda)))))))) (q (q (q (q (q (q (w 0x184c0778e6f01f2 0x353c3f18e690bbe 0x38b46458add0252 0x2b4067801303b2) (w 0x4c480804700e2 0x117c33940ef80e2 0x1d045a88e6f0bda 0x4a473485df016a)) (q (w 0x70207cce2d1916 0x364455a808103ca 0x3bc2bf807b02f2 0x11c0098d9101f2) (w 0xd2406780ad00e2 0x1c6195805a808f 0x1fc78782a71c5d 0x36ec023800b03ca))) (q (q (w 0x2b60098ab51b22 0x16a067c3c7008d 0xa2c1558a9b1c6e 0x3b3c007804b019e) (w 0x36446dd804703ca 0x3e0568013156a 0x12c757827f0aad 0x4bc76781bd0022)) (q (w 0x7940078e2f02b2 0x2ad46c88dbb0016 0x1ba2007c0ad0026 0x12c03a801106a6) (w 0x23e40ac812f144e 0x1e40408e2f00f6 0x364455a80ad001e 0x2c00981e51b76)))) (q (q (q (w 0x3e058800b808e 0x1544710820b0905 0x4c005800f1546 0x2f84715400b83ca) (w 0x36cc75c81630426 0x4f42998a04801f 0x84c5a98be117de 0x3c10981dd1b66)) (q (w 0x4e1cc838c801f 0x11e3968a631029 0x30fc0ee81571ce9 0x39cc736820510ee) (w 0x12e0f288f51cde 0x2d6403f8c211259 0x4d471440798096 0x12c5ac8ddb125a))) (q (q (w 0xfb4496407980f2 0x12c5ac8079074e 0x26e41a0877a80f3 0x13ec66e81450722) (w 0x224c6a087a701a2 0x1e442c8ca303e6 0x1e6005804b1b92 0x20e40fb8cdd1125)) (q (w 0x1b3a03dc04b00f2 0x17842d38a391a1a 0x29a4350893709be 0xe9c496856b0d82) (w 0x1ff403d83910752 0x35046a7885913da 0x79403c88390412 0x1e6005804b1b92))))) (q (q (q (q (w 0x2db43628df31259 0x7fc42c807b96d2 0x79402582031072 0x1eca025c07910ee) (w 0x30fc025807f9492 0x80c41c81ff10b2 0x1e443b81e50eae 0x1fc10c807a8097)) (q (w 0x24b203cc219187e 0x8640178b690cba 0x262426f893700f7 0x1fe03c88390096) (w 0xa5a040c56b1235 0x24dc49580ad8aee 0x24dc26f80e30a52 0x1fc3da87e300f6))) (q (q (w 0x1e441c804b1a9e 0x1cc438f829c80f3 0xf4c29e81fd0dba 0x257c0f884a500be) (w 0x3ac40c9814d028e 0x24b203dc34d10ca 0xe441d48d9f14d2 0x1a8437e407f843e)) (q (w 0xfd41d4807f125a 0x1fe10f8c211552 0x290c06f84f507e1 0x2c625083c705a2) (w 0xe9402d8329126d 0x88c17c883907b2 0x2c41d38b6907e2 0x1fc43b807b11c6)))) (q (q (q (w 0x224c025892b1166 0x162c4d48a3500f2 0x353c3fe80590dde 0x1fe75684fe80f7) (w 0x2c66a787b51602 0xd22067c4ff15a1 0x3be100807b80f6 0x12c0778b0111c5)) (q (w 0x224c03d891b02a2 0x1f2a077c92500f2 0x1e444981510096 0x1e603d891b01de) (w 0x1e603c807b0101 0x162c0448e0d071d 0xad203dc059150e 0x2063b580e919f2))) (q (q (w 0x1e442c804b0b45 0x1c8c6a2811880f3 0x1ddc1d085990b56 0x1a2a074c23f0dca) (w 0x3a41a289d10c0a 0x22cc59886bf04e2 0x2b746a787fd1256 0x15dc02c858b1916)) (q (w 0x15ac03c88f50ae6 0x19a44e440e9858a 0x132c17c86bf0c22 0x2744341860a81df) (w 0x20543c280590b16 0x3e635a807911ea 0xa0426c825d062d 0x1a943cf80f904d6)))))) (q (q (q (q (w 0x3a459c80ef0d6a 0x23d440b81b3058a 0x24ac45980790ae6 0x3a66a787fd0ece) (w 0x2652077c19f15a1 0x3d2010c0210046 0x3ad207cc06300ca 0x151c22640fd84de)) (q (w 0x18ec54340ff8292 0x4662658982820f 0x18a2093ca3100b5 0x4c622d8207199e) (w 0x27d43d1837f0a99 0x1bfc5bb413792c2 0x16b4764883e8293 0x229421941598b4e))) (q (q (w 0x41c52689891216 0x2b44543805d0046 0x1db46a087a70a9a 0x57e18d82a4820f) (w 0x5963d181371695 0x16d20b8c1511dcd 0x101444a417785f2 0x38a0bcc885164e)) (q (w 0x6161f480a90606 0x30920c3c31f0541 0x1aaa07fc0ff08ae 0x62e6458add1dba) (w 0xba20ddc4db1311 0xb4a0dec22f045a 0x15ac2d740118022 0x7ee21f8c8e838b)))) (q (q (q (w 0x41a0ffc4d10c69 0x15ac39542038ad6 0x1f12122cb270413 0x13fa12fc253040e) (w 0x3ab446f827795a6 0x24aa13fcd4113da 0x14f43ec85f50212 0x27b47568ad30162)) (q (w 0x1bb456883fd1912 0xd2402142819a82 0x17c2152c1510543 0x5341e6826b0532) (w 0x10f44fc895f17fe 0x243c77d8b010ba2 0x242c45288d91b02 0x1642c581c711d6))) (q (q (w 0x1da446d8136854f 0x10c46a822502a2 0x33cc30e88e0826f 0xb5e29e86dc85a7) (w 0x2c6058857711d1 0xba618a84df1399 0x2c0218bc8a90809 0x31c1e840b18162)) (q (w 0x1a042aa8dec863b 0x1cc218fc35f1df6 0xa7614e832f83fa 0x2f6219ac0891291) (w 0x544083437f80fa 0x1078ad6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,118210050777247),(1,131957100290162),(2,1805962143481282566),(5,1761313),(7,118208171581585),(8,6641602578040927420449),(9,1396151621163098134),(10,8670956108524597166144),(11,247615513059546820616768421913),(12,1753174),(13,113259898847289),(14,14764671032),(16,63229099368455),(21,130868802688602808906743815),(22,8670956121173276352647),(23,1085473624411078809),(24,1368201),(27,26391433527310),(28,62128246087712),(29,118210385412143),(32,311),(33,14362820694),(34,1058466322848464928),(35,282282369328659665476162732066),(36,188022327468054),(37,15704342561),(39,131956093378672),(40,355801964828901393),(41,4381532844222440022505737640083539),(42,8892267506061763010702),(44,432),(45,1425454),(52,14698537099),(53,65893320069440623654330390),(54,1085473624813707417),(56,132503030603822),(58,14228750536),(59,72846451538350338552758387),(60,15705055338),(61,579412159893151998946272600086),(62,14832853192),(63,7139655795999222371358739127328791),(64,596757829693147370788943691951),(65,2398342472748729884694),(70,131952066846832),(72,72543149947066435747659798),(75,43433930907665),(81,14351922699557398528015),(84,193132550029904561722414415878),(86,911158024979604150322366939216),(87,579412159856285568130745622554),(88,30226503153603952943300639),(90,132505983500321),(94,129204361617547),(96,986405429940125810),(103,2028466289331406148370753837588506),(104,188022327492633),(108,8633913987295756763182),(111,1080992565510373491),(112,102813599318130),(113,1585329197415661585),(114,16175169712),(115,132506923507916),(116,8633594198733307183136),(117,7121231429258632699934),(118,129754922918058),(119,409845160357314579),(122,58830449360938),(123,4361195964350697503561645760389265),(124,58830448975883),(126,1360118426701742121),(127,32156760399552265818107080191831995882249927254039),(128,6493907013966452818001),(131,113255536394271),(132,901329760518984575620118863948),(133,247603725516224686323537100806),(134,12953452577),(139,282277532998097303723300872214),(140,72846487891345500476473376),(141,121506236358689),(142,932332544308986001),(144,409868250168680467),(145,1080984320984899696),(147,15772114990),(148,3416427),(149,856757880895007686586643243027),(150,503637011892219260677503533414140478570502),(152,267897818497446787568979445450241267932067633679122438),(153,11142702703216763035695),(155,4888642610983132437740211965001759),(156,8043645193032022056987),(157,34155401386890355515187232),(159,39880612679051971493007942666588078086),(161,1080951332012187760),(164,53881908879407),(172,58336574470665354613579800),(175,129205569708205),(178,1042411407431530406659052199958),(180,120960977657970),(182,995382389537398817),(183,264949393471234821048244518918),(184,11437499287489785151519),(185,797233351043711040),(186,8892199925128042250273),(187,1085415892466409504),(188,8855301933376364347422),(189,247613398103517339262421909510),(190,120410215088242),(191,7505387883296789250697935456788507),(192,8634058125027579355278),(193,6287836681397192059610607181250570),(194,32154296149511649499722228245633590960677097390086),(195,132503701938349),(196,113812742193227),(197,72544183235006625546657904),(198,120410617757896),(199,579421832738865784026249150598),(200,792729752825872427),(202,156547669236544085281509733718415139659805),(213,222846737750257574251306500102),(217,35738154893344),(218,279804675123404139547209375778),(219,14765465781),(220,14698561736),(221,62128313147424),(222,166029410197518),(225,284758551490926707518287921181),(226,513472486638805024),(228,7584022553),(232,1288047087694594070),(233,1288047087694594062),(234,1288047087694561294),(235,1288046537603203086),(236,864793393640194081),(243,1787947744971800582),(244,7584014392),(245,106394327545113238834118744),(247,1085469777194246313),(248,63225945612314),(250,87421711753363),(253,132506923212914),(254,1823976541990764550),(255,508965587872571471),(256,14362878139),(257,927789354141868054),(259,1841990940500246534),(260,5838929952),(274,1441284387680821280),(276,284758551490980750714017726498),(277,8080606254972510920768),(282,6899870500373311791134),(283,94018043199622),(284,98416089710726),(285,124806650757288),(287,14905419600110310195234),(288,92918531571846),(289,95117554827398),(290,864777995712462878),(293,8892393613450479476850),(295,11878801440),(296,132505849626805),(297,194621209395299),(299,170430141087769),(301,132504104591520),(303,34458297014635613919461382),(306,170981038243878),(307,11275657350),(308,56220806644775441016283158),(310,2332747007690961654941349126127650),(313,196825936961574),(314,1558295503815794717),(315,7139655795999222389373137636810775),(317,481935193277063238),(318,83567246057496),(319,460541200591404486194540830743),(320,7342811666313570863885398088867866),(321,132505379938511),(323,106115422871711),(324,104576326593708772664172570),(331,911158024979604150322031362120),(333,17531121683048928624328710),(334,262457192598933338477446643718),(335,10994736881380184383498),(336,12483182678),(337,810744701695393960),(338,102262232047639),(339,38884340952091716834213711882920132639),(343,869293696008708238),(345,837765199746654346),(346,8634040110628264575147),(347,1053937981860438154),(348,1053944578930204810),(349,113643233369846693596069960),(355,50033148035101),(358,48383813427217),(361,8892321537711881994298),(362,96217939026065),(363,247603725516224686324409622538),(364,106394327428013047157358624),(372,1855545173245952017),(374,50346538806645740581320580097047085062),(375,1585317102519705677),(382,120407261945996),(385,1747451637243011144),(387,30225359365392793736527878),(389,32945368614000418885812230),(390,30226576990133590396829724),(392,1441187617638187025),(395,58035302039252761106137120),(398,8855369496720516964464),(399,4888642608565280609332280804245535),(406,8855306445776917561488),(407,1346594981489491974),(408,7084265876919166050368),(410,113813010128911),(411,11437850608396652732454),(414,1472695771055865862),(420,1761394),(421,8670987648569691291822),(424,11289920815357093109778),(426,1080947480969535511),(427,5387097863744825597983),(428,1787984033285242952),(429,103367400738063144695619599),(430,98968060182643),(431,35737886392352),(437,8855306451825036828784),(439,986406529451417742),(443,170427658133526),(444,9039737859367066910750),(446,963857191877074974),(447,129207314800840),(451,117658348617751),(457,170430141161497),(464,1824012830304206920),(465,1657424176325992496),(470,3481963),(479,1414190210337841178),(484,113810125013038),(491,1747451636638908488),(497,130299846287402),(498,35738154893360),(499,1837523629186318408),(500,1751918947952836614),(508,1288077324331507726),(509,1072108970650359255324858507286),(510,10551947481160811274251),(511,7084067697090454093866),(512,1085497266796888209),(514,508955140767023136),(515,1769933346462318598),(519,8892384605701536342214),(520,14698602709),(526,34759864332734713458589718),(529,12027664488512367419398),(530,63229100097574),(535,106393515609144219029667872),(541,47834058014734),(544,4783666391590798088225187120981504646386434054),(549,8855279426928939196531),(551,13208949726246301384768),(554,4482917660280064795871778228568211),(558,1085496717980942542),(561,13355924648407215857675),(562,43435876941838),(563,16376488109),(564,12175328519691929477130),(565,72845861093901949281116299),(567,129207784661197),(571,63227824889881),(572,1062978718568669323),(573,1058470171944280203),(574,102816082624626),(575,119860794843279),(576,747788327911460538984306098190),(578,129362183934707522983125018),(579,8043645209524696244251),(580,1085481322602963049),(581,170428060811311),(585,932351236409368715),(586,8670951612623363326067),(588,111611974221965),(592,15839166579),(593,130302598029450),(597,14026465312),(599,71032730817082912069263535),(600,8276050094276348140966677433647114),(601,3724613747799608054975243769990684050920300571),(602,1504246261309030414),(603,15089702383366206349318),(605,16443531378),(606,129207314825423),(609,856717076402198422209696505882),(622,986336702744494111),(624,175926223011872),(625,132506923425997),(626,116562259992721),(630,3874194599632636837922),(632,411077715827796721407849408258558233034758),(633,7600923300078620508177),(634,1085473625149415595),(635,932325396946477086),(636,132505379938449),(640,8855301933380122443806),(643,435612939515515381987260193317015376887824),(644,12470404365078758055954),(645,113812004266123),(646,106394142807449922663874590),(647,2213875032561390182426),(652,120410684416114),(653,14942074387581001416719),(654,963886882650996851),(657,7505377983709173423882154294394930),(663,8782530966035846037480816169443342),(664,837756402578964513),(666,990898031632253042),(668,1396179110363332655),(669,355810211233259546),(670,1751918948825358346),(671,3758481430),(672,132505983983792),(677,1080969473349779504),(678,1540279456911474710),(679,864774697177587735),(682,16175161437),(684,1414193508939948058),(685,810744151738220686),(691,3858483555697685082973386129193243811514564614),(692,13208949722947766501434),(698,30225322435874200030887942),(700,14351832620417824284678),(704,132506923442376),(705,1067467474789310662),(706,963229180482502800010052812884),(708,510089633534891659451424956431),(709,3547447),(710,1058466323385409683),(712,1558296054712647754),(713,8855364976076176875535),(714,1558296054712582170),(715,1558295504352788506),(716,1837523629790265373),(717,34456525915544701768908806),(718,5905842201),(721,262169),(727,513472486638813216),(729,1837523629521862681),(730,1085464273125572640),(732,16175030477),(737,842271545871089778),(738,1558295504352665629),(739,1504250109599539217),(740,1504245711217238030),(741,62569032319917973301559326),(742,56826525286097205461726639515913764870),(743,12765628834750780792858),(744,409860003831472142),(745,1504250109666910222),(746,16443416690),(747,14161436786),(750,134704335839346),(751,1859699),(753,193520221224992),(754,193520221159456),(755,193519952724000),(756,932333094467477639),(759,129757070663794),(761,1859799),(766,837755302262030369),(767,132506990543048),(768,130304208887976),(769,129757137756339),(772,1585317651671523360),(778,202317723697225),(782,14765432946),(784,1837523629521952844),(785,13577794536283472535632),(786,106114953076896),(789,102816753533043),(791,8633913959253377761318),(794,481935193746833487),(795,10671472673),(800,995382389268963358),(805,118208171483271),(806,247614304096815708939424555018),(807,15772000371),(809,1085496717980852429),(810,1085496717980590253),(812,837732206746263575),(813,8892389113697733558387),(814,1974445),(815,120960977641586),(816,1080994218401956012),(827,1058466323385409678),(832,105562780409872),(834,869295893890867246),(835,1099006964422500490),(836,15839174770),(840,70730241085243671257890931),(842,134702188085363),(843,916146359275373158947109847090),(844,8633940981403917746226),(845,10671538209),(846,8633787859016587034654),(847,284758551491075350497931313166),(851,1675403390463148084),(852,986405979695497331),(855,102816082346098),(856,14295474290),(857,869282696730730518),(861,981886975428763675),(862,25233760344),(872,981886983817388059),(873,424),(874,8633913992795529773191),(875,7084207329024163233825),(876,270248416054075421),(877,106114617319457),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,7084387457061372788762),(881,13577884589031881564190),(882,15089887040847405711394),(883,986406529585987784),(885,111230030553349177867632670),(886,3514655),(887,3547451),(889,1085496717511106767),(890,8634058125026035843231),(891,896334482500707629042877595690),(893,896339316432751875460639875102),(896,62129386946608),(899,3186967),(904,1612351896101412902),(905,108207494769468566795665455),(907,8633940981403917746235),(908,1085495067438227601),(910,113810192195723),(911,170427658133545),(913,247606446115881701997610811420),(914,767614100101202774585883484187),(915,936862535235395729),(916,8043618171435868438560),(917,5906038816),(921,108207494796490164559937583),(922,515045622238861879591110434838),(924,3154460686),(925,8855364999164310536224),(926,34155991687194967395319822),(933,481918149437308975),(934,1080969473349263407),(938,132506923581610),(941,106114348982425),(944,206715971575864),(945,517972784979501082),(946,711649014735487006),(951,3547457),(952,12064621012759039246370),(953,196818420490275),(957,8634040112276994457656),(959,1080944184179867760),(962,3449191),(966,10551893412126692425745),(967,8782565635006406930356951771693062),(968,3514703),(969,1753203),(971,517963990832963606),(973,72542633411197030824820783),(975,2292159901028889030869387816869922),(976,18777373906752778862311267744736485410),(977,3449175),(978,35365286531787805273161780),(979,3514711),(980,8855369462080464085024),(981,3383643),(982,14353179240691906969638),(983,3514715),(984,1085496717980950733),(985,1053922586415644778),(987,48384350740502),(988,100953939995950404038418446),(989,113810192195630),(990,1288077324331507738),(992,48384350666783),(993,1728663),(995,5839126560),(996,936862535503962271),(997,986336702744494102),(998,113808983597127),(1000,1085485721589465289),(1002,15839404232),(1003,657603620183785518),(1007,7583694865),(1008,1085495067505197165),(1011,123323641982917586045755399),(1012,32438948806682),(1013,132505379864733),(1014,10738720791),(1015,62128245973024),(1016,96218677321870),(1018,129207314800733),(1019,1085496716772851885),(1021,11806208973589243494429),(1028,1080977164629041184),(1030,2028466291749516060052333485178886),(1031,15839207605),(1032,1085466478256726191),(1033,50032946708506),(1034,420),(1036,517963990832963663),(1037,864793393505976353),(1038,720663361822449710),(1042,1085496716370075823),(1046,72543150100189374042202144),(1048,465522895143708307142464802077541291606022),(1054,933974),(1059,6980124710),(1062,869295890736218144),(1064,132506923311279),(1067,11878653966),(1070,1585329197416120397),(1073,11585037196439035723823),(1079,11806208973589243486237),(1085,99516406693921),(1087,196820165476390),(1088,47834259308566),(1091,282276625491981290011659337759),(1100,837756402310529057),(1101,869290946491195534),(1103,129207314800782),(1105,120958292951208),(1107,34155991687204313848217632),(1108,105565598990393),(1109,981871590386647073),(1111,1053947873639292992),(1112,106114885968032),(1114,8634058125577939419334),(1116,1053937981860438159),(1117,106113409425465),(1118,62126769430560),(1119,16175161520),(1120,8855301933373612883998),(1121,963141228583150859204239286295),(1122,981870490875043929),(1123,8855419042361449373723),(1124,8633913992795529773222),(1126,159271257541904052171242936908313052569627),(1127,788217356501590155),(1128,12953542770),(1129,58827831894030),(1131,206715770044472),(1133,117660227149882),(1136,837768498281513018),(1140,247615514166455047830838173719),(1145,916146359275120907338318757918),(1149,117269752556261899925921871),(1151,1058462474557333643),(1152,1080969474289303585),(1155,72542633564357355064721440),(1158,927840490828922958),(1162,108207716256548272279437342),(1163,15772115083),(1164,932341891634372743),(1169,981883686357368922),(1174,1053941280395296874),(1176,1080962878159519856),(1183,1085496716772778129),(1185,16174653555),(1186,24025825315),(1190,3383655),(1191,1639371844329545772),(1192,508942496047685664),(1193,131951596798041),(1194,86446239720617418101612566),(1195,6420237140058287759494),(1196,1058459725644046478),(1197,792729753027223687),(1198,16174678189),(1199,63225878364186),(1200,3449209),(1201,4169360513163453653024),(1202,11142342363015744405542),(1203,1058466322915647623),(1206,83572547854352),(1207,8634062628074900676755),(1208,3088737),(1210,522465940655767584),(1212,206715971575895),(1214,1058470171138973835),(1218,7785349176),(1219,1080977170467880992),(1220,5906235424),(1221,468422744456232998),(1222,3383611),(1223,1080950781651853342),(1225,3481959),(1226,63229099819046),(1228,7785554008),(1229,1058466873409683663),(1230,8855220860884946976800),(1232,1802357),(1235,1085481323139809415),(1236,3547423),(1238,166029477404714),(1241,11806425149669892284448),(1242,1080983767806247005),(1243,134156593750109),(1244,3758506006),(1245,33853944681719847509622818),(1248,542280306423910036403689472138),(1256,170428664791078),(1257,508950742720438304),(1262,132506923630800),(1263,132506923581642),(1264,106114684551225),(1265,118208238706841),(1266,122105197422654854925770786),(1267,113811198836895),(1270,3514721),(1271,2892097),(1272,1441187618040840209),(1273,3210093800229582528526),(1274,3449143),(1276,4362469408),(1279,12987435652987310800928),(1281,864771402066083904),(1282,837749804301860922),(1285,14698537165),(1286,3288653839),(1289,3481903),(1293,16175161564),(1294,1585329197147226129),(1295,1058466322915647686),(1296,3383607),(1297,175926222913568),(1298,65289410679054060817121415),(1305,3221610510),(1306,3547439),(1307,26599578134329822517215302),(1308,106114617548960),(1309,132506923434153),(1311,932341891634380959),(1315,96218006151307),(1316,87971601784979),(1318,6174736416),(1323,132504104665263),(1326,2892111),(1328,968388282987126926),(1331,2941271),(1335,196820165247014),(1336,13208949707552724402206),(1337,87421443268750),(1338,927821796849270862),(1340,1053929181941620766),(1342,24025776169),(1347,17594266599438),(1349,3481969),(1354,134156593750236),(1356,3449203),(1358,132502963200105),(1361,118208171581593),(1362,1053962723422486666),(1364,106115221397657),(1367,856725236208822013031818412063),(1370,105563720646689),(1371,10551803340134145040406),(1372,968387732895285383),(1373,1085463728604979342),(1375,202317723197457),(1376,94904624852840169098043423),(1379,129207784562893),(1380,12550873269),(1381,247606446115877198397983440924),(1383,1085481872358973600),(1384,17594266632214),(1385,193519348686880),(1388,6862832853051513225232),(1389,25233883161),(1390,3416435),(1391,1657386792527921231),(1392,11142315338119445266446),(1393,14765433011),(1396,117657945956491),(1399,12765561280205473407007),(1401,468422743516561430),(1403,14765744211),(1404,8633913992245169733770),(1406,12953321521),(1407,936862535235526815),(1408,409860003831472150),(1409,121510666248348),(1412,166029410254862),(1414,14698561693),(1416,196820165476422),(1417,196819158614063),(1421,129207784259693),(1422,1058466322848465038),(1423,16376365165),(1424,1058470167984726155),(1426,6980042808),(1427,105563719933982),(1428,1396163716999168031),(1429,12618090910408099094550),(1430,8634058125027579117706),(1435,6862972516324592582815),(1436,6174670880),(1437,72543482209186732198461582),(1441,12953321529),(1442,1504264403787833418),(1443,4362567712),(1446,8670987648019868237962),(1447,1504264403250921486),(1449,968361891486376071),(1450,1058460275534078091),(1451,87971601694743),(1452,106114214731921),(1454,124526480584157326647951440),(1455,14765744203),(1457,118210453299353),(1460,106115020095641),(1461,1933405),(1462,106114483224721),(1463,1504253408134668358),(1466,111834272372428192889913394),(1467,1612342548507516975),(1468,132506990485703),(1469,932341891634348177),(1473,7637861857213501554830),(1475,8117432170432009691169),(1476,1085495067505336465),(1478,15637733510),(1480,103375480398456633684475911),(1481,1085473625417654417),(1482,1085473625417687185),(1485,130305953980587),(1486,10738720783),(1487,1080977167783485511),(1489,1630361895557636173),(1490,63229167231018),(1493,1666452816124461106),(1494,15772385453),(1495,106115221422129),(1496,63779392733266),(1497,86871888756769),(1498,131955220938833),(1499,968388282986668167),(1500,960671696029296940649682370594),(1504,113810125070481),(1505,113810192195729),(1506,12550668447),(1507,8670987639222433071242),(1508,8043708243432174190624),(1510,12550594707),(1511,120410080764051),(1512,29922832695026112912244742),(1514,114363102224523),(1515,98416425255046),(1516,129207382008015),(1518,4362469401),(1520,118208238706835),(1521,7261360159862230810430224095346760),(1524,788210208669253766),(1527,968361341193633816),(1528,188022327394329),(1531,8855274904080005603375),(1532,11031603344631304355874),(1533,12886147129),(1534,26391433527334),(1535,1396179110363332646),(1540,11409670183),(1541,14698496157),(1544,128107467563142),(1546,1540347076943732806),(1548,927828394320977935),(1549,355810211233259542),(1551,1540279456911474719),(1552,106115020071065),(1553,8855274911783164182555),(1554,1585329197416046624),(1555,981870490338172944),(1556,86871619854359),(1561,106114617442449),(1562,788217906391597191),(1563,788217906391621767),(1566,810742502202261534),(1567,87421443252359),(1569,864790096045736000),(1571,6862977013326344765498),(1573,10551893420373096783894),(1576,96217938993287),(1578,85772108242972),(1579,119856968712281),(1580,8855364980476371124280),(1581,981886983817895994),(1583,833262699832230047),(1585,7084337941660231131169),(1586,118209245339783),(1589,193520221216800),(1590,193519885615136),(1592,134156526633132),(1594,62870636635070971071570062),(1596,10133897266),(1598,96768768532615),(1599,1080994218401956011),(1600,202317723697200),(1601,8892141388778314014750),(1603,65289410719586457463455889),(1605,416),(1606,321),(1607,16376537323),(1611,13355929156955920621615),(1612,11326751249810657181730),(1613,1058466322915647630),(1614,86446239720617418101612558),(1615,14362542169),(1616,86871619870750),(1619,106115221545133),(1620,96768768434215),(1621,1067432284041068560),(1622,8892199937224012447774),(1625,1657386791521091632),(1626,102815008710798),(1629,13356040359),(1631,1612351895698735142),(1636,1612345847042400303),(1637,96768767614991),(1638,132506923434160),(1641,579421832738865784024302960774),(1642,8634040110627459268779),(1644,936862535235526801),(1645,8707921672960638042284),(1646,106115221414045),(1647,1085481323139948679),(1651,1058466322848489614),(1653,1058463574068936843),(1654,1080977173152145472),(1657,16175038637),(1661,8855148803289835233310),(1662,14698561611),(1663,927828390495969310),(1664,57180443426841),(1665,1396179110363332630),(1666,13577884622017230749743),(1675,981902372550991895),(1677,5756041755717075517473),(1678,85772108693537),(1680,7600923335263932358715),(1683,1630433370859986986),(1684,1085495067438088337),(1686,1396163716999069727),(1688,12987588805061992218656),(1689,14026506327),(1691,9596952618),(1693,1396163717200396307),(1694,96768432914478),(1695,968367938397724810),(1696,428),(1702,1085496716705669265),(1703,413),(1705,747805852612901954708832616486),(1706,1842027227001487394),(1707,8670956117324985655441),(1709,96218006151313),(1710,30226429398163303676043270),(1716,981868287690530839),(1718,105563586428961),(1719,206715166056513),(1720,869290946961055897),(1726,1085473625216540847),(1728,8043708259925788049435),(1730,15839486109),(1731,113259898937422),(1733,13651108582384393183291),(1736,105563720744993),(1737,981890282352779328),(1740,1612351895698735151),(1741,1396207701423775800),(1742,12322906976431257542670),(1744,13873032509602518220856),(1745,1612350794844725295),(1747,134156526633141),(1750,1080963428250927248),(1751,7600896314764337471503),(1752,8855364976073895190575),(1754,927828394321231905),(1756,1080969473886650401),(1757,105563720712225),(1761,62128313196576),(1762,106114483216529),(1763,1000289707918863523600560095266),(1764,14362001441),(1765,810742502202146832),(1767,102264782659642),(1769,86871620321313),(1773,869295894763380881),(1775,7584022584),(1776,8892389113697733558444),(1777,1058470171608998027),(1778,708167595791243854139286085654),(1781,8855094756801476493368),(1782,50582836731921),(1787,1080949682140225564),(1788,1080972771884908625),(1789,963872585039945786),(1790,3221610538),(1791,113810125013131),(1792,1360145915297792047),(1794,963869287847886937),(1795,131955757547609),(1796,869290946692645017),(1797,124526480584157326647951439),(1798,8633913992243559088167),(1799,981871590654828571),(1800,1585329197147217937),(1801,7637740263871517638790),(1802,1504264403787833358),(1805,87421443268753),(1806,788217356233130129),(1807,1058463574068961419),(1808,105563317993505),(1813,102814136221830),(1814,927847086958428193),(1819,11878653994),(1820,131954281152569),(1823,963883582840430656),(1826,13355960682152842616874),(1831,1396217599444803643),(1833,62125561339921),(1834,1396179110765961254),(1835,968370137823649937),(1837,927825092095434830),(1840,113810125013127),(1841,118211392823431),(1844,981890282486972449),(1845,927847086018904097),(1847,1053947876525031457),(1848,8892195431967533416464),(1851,105563317223446),(1854,1080977170870444062),(1855,11806425149670160793647),(1858,106114617417873),(1859,1080966170586767418),(1860,7600923336362504347690),(1864,842269349062525062),(1865,8670879544034477555811),(1867,594269252609454745176567570470),(1870,16175161544),(1871,106113409359929),(1873,14905446625006609326090),(1876,1855545174051389472),(1878,1585317101915709472),(1880,10551803340134145040398),(1887,17044175241230),(1889,6174728272),(1890,481917599077490714),(1892,8117436675131887034520),(1899,7932964730244871307328),(1901,132503030800430),(1902,1080966172868739123),(1903,12618500774807896514642),(1905,864774697177841687),(1910,105563317542976),(1911,1540279456911474767),(1914,196825936887846),(1915,369),(1917,113262583201849),(1922,1085497266461343889),(1923,62870636662092568835793031),(1928,13208386732862774894671),(1931,981890282084319289),(1932,70730204092622452745166912),(1933,13577312604387119996975),(1934,85772107980828),(1935,43434669105163),(1936,124825907931286051821649942),(1937,1630361895557537869),(1938,196819158507561),(1940,1053944575104409658),(1942,129207046324394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236447284d11671 0x17dc2fc8ade874b 0x2adc04d853c874f 0xeae18683d71d62) (w 0x64c1e7850f10dd 0x7521decd4f0ece 0xee41c743d1829a 0xf662b584dc87a7)) (q (w 0x5a402143ed8086 0x237455788d882d3 0xf3e1e786d88813 0x892205c0950b91) (w 0xcac18f440d991a 0x177c32d88bf05f2 0x21c443980b0863f 0x257c1de8d21045e))) (q (q (w 0x1ebc36884090ab2 0x2c602c86ef1a82 0x29f44dc82bf1595 0x9fc4fc84e11c8a) (w 0x236447188a91e52 0x1d9c46e88df113a 0x4a440a87851a9e 0x2c605881ad1916)) (q (w 0xeaa13fc1a50501 0x1a8c04a8ded08ca 0x24845ba850715a6 0x1ed43b3827f115a) (w 0x27d46a086ed1a9e 0x2561a688151532 0x234a140c2a71211 0x9fc04a8925014a)))) (q (q (q (w 0x322c09480b10502 0xe842cc8608812b 0x2c61ea823f0dca 0x1c8c35283650d15) (w 0xb142b980b104ff 0x1384569872b14fa 0x23644548f2913f2 0x1ed43b388df113a)) (q (w 0x205454c87851a9e 0x118c0a3810a8503 0xf2c1e6825904c2 0x13844e885ed0106) (w 0x21dc43088730736 0x20544fa8d4f0ece 0x1a32085c3bd069a 0x2a642cf84fb1342))) (q (q (w 0x42c43642a7902a 0xd341de82a70b7a 0x322c09480950502 0x165204ac663063e) (w 0x42e46e86d118b6 0x203c09a80530b21 0x21242ad8d3f0aaa 0x5c192832b05d6)) (q (w 0x1eac08581ad117e 0x22a409b82250ece 0x1d5446e88df113a 0x116432d84790caa) (w 0x11d4329865101ce 0x5e04a85df13be 0x1d643d7855515dd 0x1d5414581a50782))))) (q (q (q (q (w 0xd342ef89df08b2 0x9842bc8bb880a7 0xf041dd836104b2 0x28844c6855b13a2) (w 0x22fc3b3832505d6 0x14c4568921044a 0xa2c23a8017069a 0x196c3aa865513be)) (q (w 0x219a00bc0950bbe 0x227446f8c5b032a 0x6b413f405391ba 0x16d42b9857700a6) (w 0x29f427082f9058a 0x227446f88a913f2 0x1643b78f2911c6 0x5c40a8a990f0a))) (q (q (w 0x39e3e886e680a7 0x394322862d08b2 0x27e439582f911b6 0x4a402985b91152) (w 0x2544718f291916 0x64402d4053802e 0x2b044af8089026b 0x1bbc1a681a50ba2)) (q (w 0x1ad4291413780b2 0x4dc5ba85ed0323 0x10c12a856301d2 0x4f40a889d10b6a) (w 0x27d43c28a9905f2 0xd3440a89f90106 0x4de02980170736 0x18b4318829917a1)))) (q (q (q (w 0x10c32280e708b2 0x9ac07280e9028e 0x1cac0418b29004a 0x274417c83cb079a) (w 0xd344fc84e10736 0x322c3b389f50252 0x4dc2dc8d4f102a 0x5e04a801700a6)) (q (w 0x1e82029c4fb02fd 0x13846d085730d4a 0x1ff4454831713f2 0x239446e8d4f0ece) (w 0x5c04ac8df113a 0x15e449086dc826f 0xb7c09a417f834a 0x5fc0e9895f0112))) (q (q (w 0x954116802504d6 0xbe404183cb079a 0x27e41cd84e113a2 0x1bb46a78767069a) (w 0x4dc40a89f51a82 0x1f8c2b980ac826b 0x353c1d28dc3015b 0x239446c84d111be)) (q (w 0x65600b8627026f 0x19ac41484cb1aad 0x19146a787e305d2 0x6541a584750c7a) (w 0x4d42ef88e50c26 0x68409f4195802e 0xf340a682590f1a 0x13840418bff0a0e)))))) (q (q (q (q (q (w 0x24bc4048e391dba 0x353c3b38911116e 0x20544fa8d410dda 0x2b4c2b98296845b) (w 0xe9c2688dc3184a 0x1e7c0da829684d7 0x10141e585730aee 0x242c77d89f909c2)) (q (w 0x8b4309894504d6 0x1ed43b380170c4e 0x20543c28d4f0fc6 0x381c60a41b5832a) (w 0x2ae40c684150086 0xc743bf8ce7163a 0x63623a80690246 0x2f6405d85bd1bed))) (q (q (w 0x184c33584cb1936 0x191414583cf031a 0xd2c23a863d0c86 0x35043f187a7036a) (w 0x4d42ef81951a9e 0xc7444f418d802e 0x2c418641958246 0x138453e8573061e)) (q (w 0x1cec5698ba313f2 0x239479488d9074a 0x1d9c46f889d11c6 0x20543c28d4f0f6a) (w 0x5341e6813e8163 0x20c0d98a7d08c6 0x244449b8e390bda 0x322c09488150f0a)))) (q (q (q (w 0x3a42f68522827f 0x1014021813d0ac6 0xe6c3f7838b036b 0x2c409f8613069a) (w 0x205454c878513ea 0x5c0c68c8b0252 0x108a058c1350b0e 0xa4187836d0ee2)) (q (w 0x13843f78da10aee 0x15a43888a7d13f2 0x239479488a9062e 0x1d9c46f889d11c6) (w 0x20543c28d4f0ffa 0x2ffc0638e0c827f 0x1ea471c877f00b6 0x1a440a89f50246))) (q (q (w 0x1fbc0da80828247 0x48c309834d0736 0x1e1405884a7027e 0x5c0c688151532) (w 0xb45024017826a 0x19aa016c0690b1a 0x23ba058cf230c8e 0x20ac57784f3095e)) (q (w 0x3a7436681730b4e 0x11643288663117e 0x23542ef865b13be 0x48e00b8d410f5e) (w 0xedc16082d715a1 0x3c943168ba500ce 0x4d61b488150f0a 0x26ec79184911671))))) (q (q (q (q (w 0x22841b481350596 0x322c09488d511e2 0x5c40a87851e4a 0xffc5af8486826b) (w 0x63635c8716827f 0x121a0dac8d5149a 0x169c370822d8b42 0x18b422c81b504ff)) (q (w 0x23d44578c8b0252 0xb0c09f83be8503 0xd1c34c413f91aa 0x2e8c09f89bb0d4a) (w 0x4d414081b50b4e 0x48c45788f51e4a 0x1e1433188d51142 0x4a402c86ef102a))) (q (q (w 0x8fa09ac0171916 0x1a9408981fd14fa 0x74c34c868f003e 0xedc16083b315a2) (w 0x22843168ba500ce 0x350437688d511e2 0x4a440a8a990f0a 0xa0647a88af1916)) (q (w 0x253c2b983a10fb9 0x2ce45268f230872 0xb2c16bcb6b054f 0x198c47882810c8a) (w 0x23d44578c8b0252 0xf5c29e8d028503 0x293479184390ae6 0x27d447888a11672)))) (q (q (q (w 0x18b403388d5102a 0x9fc5d28c8b0252 0x322c094862d08b2 0x21a213fc8f5115e) (w 0x4fc24381930b7a 0x191416b88d5077e 0x198c478828104fe 0x322c09480590dde)) (q (w 0x48c47a88af026a 0x17444774123802e 0x4d62638a1f0112 0x262433584911ab9) (w 0x4d426587c71672 0x113c30584150052 0x1f8c47b861311e2 0x23ac40a87851a9e))) (q (q (w 0x227c05d834a827f 0x16a41ac427f890e 0x121c14487e88503 0x116423a828b11de) (w 0x1ebc46a863d0c7e 0x28340e942899a82 0x20ac20a827f14de 0x19ac26584df026a)) (q (w 0x4fc14486451902 0x23542ef826b11d6 0x1f8c3da88f70c26 0x1e146a086ed1a9e) (w 0x5c3138123102a 0x2c34029822c826b 0x121c0c988690b7a 0x4a440a8a9911aa))))))) (q (q (q (q (q (q (w 0x9dc47540539916 0x353c3da88f11142 0x2a42bb8e10827f 0xa5414c83e90606) (w 0x22841ff812115de 0x1ebc6a787b511e2 0x4fc25381891a82 0x4a447a80b111aa)) (q (w 0x10546a787e31916 0x184c457860b0052 0xa604488150f0a 0x309456985730755) (w 0x23c445088eb1b86 0x6241ff413f91aa 0xa5406c41898112 0x23bc09f80690312))) (q (q (w 0x2c43da88d50052 0x353c3f18c8b0252 0x182c12a844f082a 0x20543c288f70c26) (w 0x14c0e9808915a2 0x350437688af11ea 0x5e00b8123026a 0x1cac014c34911b5)) (q (w 0x3092029c0171152 0x2742058c4d10966 0xed40a6817f04b2 0x138404182c50796) (w 0x69445689f90736 0x20544fa8d4f0ece 0xd241f6405380a6 0x14e02980170107)))) (q (q (q (w 0x48e26f8315114d 0x4d62728a6100e9 0x10a09fc4470bfd 0x6261a4817f8f7a) (w 0x2772116cd410dda 0xd2209fc651027e 0x1bb4029817f002e 0x1fd463540539a82)) (q (w 0x2ce059805a82ff 0x2c0213bc5d51529 0x14c46a88ef054a 0x7141504053802e) (w 0x370c0568b3884ff 0x20c02940ad9a9e 0x53c2b34017802e 0x206420d812b1656))) (q (q (w 0x1ebc3d387910dda 0x15bc40640539a82 0x734050809b0f6e 0x2c6e485970876) (w 0x173c22f8b6f0257 0xa260058dc90836 0xa5e201848d052d 0x105458880bb1d25)) (q (w 0x19aa165c4c1098a 0x5a16bc647091a 0x4c42e942df83f2 0x1edc23081cd029e) (w 0x1ebc3c887730512 0x141440a87851a82 0x13e2098c00b1b92 0x53e3288a3b0bde))))) (q (q (q (q (w 0xbbc77781310255 0x2c6e4856b00a6 0x1ebc3d38d4f0f6a 0x130c76140539a82) (w 0x13ac0b9867c8257 0x184c04c890100b6 0x16ac15d85cd0c22 0x106421084fd0256)) (q (w 0x1f0460f8089082a 0x38b40a881651d7e 0x1ff43d387af00a6 0x121c6a78d41102a) (w 0x2ad447888a111de 0x372416f856b038e 0x1f02029c0170016 0x38fc6e4812b8ad6))) (q (q (w 0x53c62141318016 0x53e2de8cf30c3a 0x4c600b82df0261 0x97402d80bb1381) (w 0x2ad446a817104aa 0x1a40058dc9038e 0x59620a82df002e 0x16c044825d15c1)) (q (w 0x287c66c84c711ea 0xb5c47a417389d6 0x16f415d899b10ba 0x23dc30989990a4e) (w 0x307c27d816502e6 0x27d451a84150832 0x1ed43f187fd0f4e 0x350440a80590f82)))) (q (q (q (w 0x2ad46c888d51a9e 0x2c6e4856b038e 0xb7c00b813100a6 0x28d40de852e802f) (w 0x4c618983ea80a7 0x4c20b2ce8711b1 0x2841e84131872e 0x4841fe83e88143)) (q (w 0x117c37688fb083e 0x35044c4827b1672 0x227446c816511c6 0xd2468b417391be) (w 0x378416788be839b 0x3fc6e1427b8eaa 0x23940b2841b022e 0x1e446a787b511be))) (q (q (w 0x20543c287731a82 0x2184036884281ff 0x15ac3e54117916e 0x7945a18d028513) (w 0x372440a89f502a2 0x21ec00842cf8016 0xfdc19083270636 0x16f40b642d783ca)) (q (w 0x4419382a282db 0x79451c8c211c12 0xa8e4f089b88023 0x238216fc4fb0ef5) (w 0x160c45a430d96b2 0x1c92189c4eb1e0a 0xa541a6876304ba 0x20544fa8079063b)))))) (q (q (q (q (q (w 0xc7218fc059146a 0x16451a881513ea 0x372412e8170863b 0x349c2d041718016) (w 0x15d2192c5bd1b0a 0x308c195c30505fe 0x21cc700825d071e 0x2adc0d0809f064a)) (q (w 0x71c0a887bd07f2 0xd240218079052a 0x3504376805b063e 0x16451a881513ea) (w 0xe321a3cc8b0252 0x97417c835993c2 0x7940a883659c02 0x1644fa8a35068e))) (q (q (w 0x1e41a48043102a 0xcaa1a3c05b063e 0x1ce44908725013e 0x6844638e0104ba) (w 0x20544fa8295034a 0x1bb40c48059146a 0x16c18f80791a82 0x28d41b2431f868e)) (q (w 0xd1e40a805913ea 0x7940058dc902a2 0xc7e03c805b063e 0x1a3c34585270a11) (w 0x19940c18be286cb 0x2ce46128291091e 0x11642d386330c5a 0x16942cf88610862)))) (q (q (q (w 0x17ec2938b0d0372 0x17b4347868b09f6 0x27d46a787b5069a 0x4a440a8a990f0a) (w 0x6740d080831916 0x35c41d741838326 0x19841268247194e 0x16f46c285a1092e)) (q (w 0x60e0e381831846 0x188c35083910ec1 0x137c07185a70d96 0x231c3688e851066) (w 0x1f8c3da81a50306 0xd920c1cd4f0ffa 0x11041b241b98bda 0xdb43ae879907b6))) (q (q (w 0x1a2c29e80050bf6 0x17b4160822f0532 0x2a640f8834d12be 0x350437687bd102a) (w 0x91e568814d028e 0xd22148ce091219 0x60c3de8043048e 0x1e41ee8d410dda)) (q (w 0x28e41b54183863e 0x91e16b81e510b6 0xb5c123839103d1 0x60c0058dc903e6) (w 0x29ba0c1c1c7063e 0x5341308a870046 0x2ce2011c8150f0a 0xf5c123c4d7052e))))) (q (q (q (q (w 0xe0c3b08ddf0a56 0x108c1b28a6f0bea 0x14f425b87830f3a 0x534309826b128a) (w 0x1ed40ce81a1034a 0x1e146a787fd0fc6 0xa5e1a688151532 0xbd41938bb51099)) (q (w 0x2241c88255113e 0xa5c5438d03071e 0xd3440a89f50c4e 0x32ac22c840a852f) (w 0x36144888e850b42 0xa5c61181950b7a 0x10c20880750862 0x35043c88627038e))) (q (q (w 0xf640c185df08de 0x248c1d48d68832b 0x169c1c881b71a06 0x20cc26f80e3109a) (w 0x65446386d11d0a 0x353c3da81a502be 0x6560c1881513ea 0x20c46389210389)) (q (w 0x6940ca83490086 0x17c160829c8107 0x7c44af8147045e 0x2b4437681d3003e) (w 0x60c16d86271a82 0x20e041822d0106 0xa34137839517a1 0x97439c8a3317fe)))) (q (q (q (w 0x6f425b879d06ca 0x2a640d0819d039e 0x5342c38059146a 0x27d41a6837702a2) (w 0x656041805b102a 0x2ffc1b4871f0db9 0x97404c828d0a7a 0x7c44af88a51216)) (q (w 0xddc0ca853b03a6 0x1bb402d81830696 0x20c40a89f51a82 0x28ca0cac34d0bbe) (w 0x35a41c88223175e 0xe3c5ff8833039e 0x694463825d1ca6 0xd3440a89f500b6))) (q (q (w 0xda438f812c836f 0x26414682e117fe 0x7c44af8147029a 0x6540db8ad103a6) (w 0x3504376805b069a 0x20c40a8a9913ea 0xee419589ac825b 0xddc4858911032b)) (q (w 0x306c044809f113e 0x27d40d082a5150e 0x62402c8a35102a 0x7320dbcd410dda) (w 0x27c0ca41cd834a 0x24840e68a87071e 0x6940d088c704ba 0x16451a881513ea)))))))) (q (q (q (q (q (q (q (w 0x736119825e832b 0x4b40db81950311 0x3504376805b0306 0x15dc0dd40838106) (w 0x139427480c0825b 0x5fc3da894d0596 0x5c2060c06908ea 0x21b2020c05b0082)) (q (w 0x372470a884f0022 0x5c66a087910016 0x5c470387b71221 0x7b46e48151038e) (w 0x5c60e5800b03e6 0x31c05d851906ad 0x5c4034889f097a 0x372474f81e882e3))) (q (q (w 0x36d443689110016 0x1e9c0f681c70092 0x2c6e481511a82 0x5c475f8089113e) (w 0xb3c0058dc902a2 0x1ce20b8c1830106 0x72c0bfc25d07a6 0x16c0cacdc902a2)) (q (w 0x2c0b8881513ea 0x73443f41b78106 0x71c048825d1a76 0x27c40a878513ea) (w 0x227c0a88ebf0132 0x16c0db8ebf0112 0x60c31382cf02e2 0x20c0058dc902a2)))) (q (q (q (w 0x5c600581948123 0x16a0cac2cf0105 0x1b440bf88ab0022 0x5440e381cb034a) (w 0x20544fa80911b92 0xd62048c0830016 0x20544fa82f504aa 0xabc5b48dd2836f)) (q (w 0x7940e381b7064e 0x37240a88ebf0112 0xb1427841b78016 0x3c942fb83070aea) (w 0x8c41a181cd108e 0x9741c7838d1a76 0x16c0ddc09f0132 0x6540488ebf036e))) (q (q (w 0x1644fa8785146a 0x5440c18627102a 0x20e041800b1b92 0x45c25b879d0371) (w 0x198c0a8814d0282 0x6740d28193069a 0x1ec654838e8123 0x20544fa8a990122)) (q (w 0x20c03c834d0652 0xbcc14587e88123 0x121437681d30112 0x20c194834d0122) (w 0xe341c88a568123 0x2a1c04482f504aa 0x45e194881513ea 0x2460418091054a))))) (q (q (q (q (w 0x3c720c1ca9d1749 0xe341c88b951726 0x27d40448abb04aa 0x1520c9c815150e) (w 0x37920cac4eb0176 0xa541528269064a 0x322c0948d410dda 0x10a0dbc05b063a)) (q (w 0x36040dcc3490512 0x35043768c4b038e 0x1cd20f6c31d054a 0x7b42758f050c8a) (w 0xce418e8295054a 0x1bb418e81b70312 0x1e4048805b1a82 0x214404140918106))) (q (q (w 0x332c1c741898122 0x6de40a89f5150e 0x39e3d8847501cd 0x20c0f6c5df04f5) (w 0x182a0f9c0910312 0x360412e88330912 0x10c44f8202845b 0x7341168a870112)) (q (w 0x2a1c3c2809f0126 0x306c31381c7102a 0x6940d0819d0692 0x6240f982a500b6) (w 0xa9456880830122 0xca4151409183e6 0x2c6e4815103ca 0x244041834d0082)))) (q (q (q (w 0x6260f2825a8083 0x5c640a89f502e1 0x1e40c4834700b5 0x37240a881e50106) (w 0x16a0cec0910016 0x244041818902e2 0x1e1451a81ba82e3 0x205402c8ebf13ea)) (q (w 0x5c40058dc902a2 0x674313818900b6 0x10604880830082 0x6ac25a84350b31) (w 0x5cc0b2873b184a 0x353c3da88df11b2 0x73c4728d410f22 0x3e40a3814d040e))) (q (q (w 0x20e44e88e31e52 0x18bc65f84370845 0xa6c07a409191c6 0xd94466858f047a) (w 0x2441c2868b0d1e 0x1e643c08083094e 0x5340a38005080e 0x1e1444e88df02a2)) (q (w 0x3ca407c88151532 0xd3c185400591c6 0x116434780f50c5a 0x169c2cf85a109f6) (w 0x23640b98c2511ba 0x205454c8d4f0f6a 0x3ca44728c8b0252 0x1044718a870042)))))) (q (q (q (q (q (w 0x38c21b85988107 0x81c0d5862f197e 0x2be41a782550152 0x237c2c3806900f6) (w 0x1e146a787b5113a 0x3ca407c82db102a 0x238c54380210112 0x15dc181407b894e)) (q (w 0x2a41f48e1101c6 0x129c03d88dd01de 0x1454380210106 0x227446f8f2901f2) (w 0x23946a787b511c6 0x5a2002c2db0082 0x2c42d388dd01fe 0x237c46c8dc3184a))) (q (q (w 0x1bb46a787b5113a 0x864728d410f22 0x239446f800504fd 0x1c4447140058082) (w 0x2e940fe8dc680f7 0xabc145805706c2 0x96417a82f715f2 0x227446f807b04aa)) (q (w 0x239440a878511c6 0x2245688147029a 0x3504376800503a6 0x1ef402183490082) (w 0x166a086ed000a 0x5340a3833d0845 0xd140b7405782a2 0x2a1c1c7809f069e)))) (q (q (q (w 0x1ea041c81513ea 0x1ee12e88150f0a 0x88c0018b6d0619 0x394c41481411092) (w 0x2394002805b00f6 0xd8c2cd40918082 0xe3404f809901ff 0x5a65688a87071e)) (q (w 0x16c12e807b0122 0x239440a89f5000a 0x10840b740058082 0x185c1a783450452) (w 0x974389838f0c5e 0x27d4471889d11be 0x7a203dc8150f0a 0x372429888991176))) (q (q (w 0x71c47280050016 0x10432c40058082 0x27d412e81690123 0xe320b4c041102a) (w 0x95404780ff81fe 0x1740c982f51052 0x6e40db86bb0112 0xca40488ad1150e)) (q (w 0x20544fa816900b6 0x2ba047c0050082 0x129c38c80570346 0x17646ce4169913a) (w 0x23646d788e90d3e 0x227446f81c702d2 0x146a0879111c6 0x18bc21b861105b6))))) (q (q (q (q (w 0x20543c2871304ba 0x2ba0b4c041011e 0x129c38c805701f2 0xb6c79488e3113a) (w 0x97431784370c22 0x2be40a87850e26 0x1cfc18c85991bd9 0x230c13881ab040e)) (q (w 0x1ce451980f9051e 0x2bc46c8daf0a76 0x1c4c317843702d2 0x237c0e383dd04ba) (w 0x20543c288e3113a 0x23c79480050cc6 0x2be0208147029a 0x81a07cc65d1191))) (q (q (w 0x2e94316859900ce 0x19e426586451672 0x32fc21b86110cfa 0x219c07c82550c5e) (w 0x2bc02d832900da 0x5340a081471092 0x1e14471889d11be 0x146458129102a)) (q (w 0x19e020808f1e52 0x24c30887191051 0x2be0e387131b5e 0x9541458183197d) (w 0x16c19482f505e6 0x19c5438089015e 0x20543c288e3011e 0xd62033c0050082)))) (q (q (q (w 0x20a402d833904ba 0x37240fb818902a2 0x1403381e50016 0x16020881513ea) (w 0x97404f80ff071d 0x4b40c2406780ba 0x237407780670046 0x22402e84a7113e)) (q (w 0x2445688a870042 0x353c40a87b513ea 0x10444e88df11ca 0x10843e04021800a) (w 0x95402188db0f1e 0x16c19482f50692 0x2a1c4fa808900ce 0x10440a805915a2))) (q (q (w 0x3262010c0910042 0x28cc1a882bf060a 0x8e0e581150e72 0x173420c87a510b9) (w 0x236c46e8a6f12f2 0x26404f8daf113e 0xd8c0118ebf0112 0x237c12e838f071a)) (q (w 0x5440e38005113a 0x2394010800b1b92 0x1e9c6a787fd0f6a 0x20543c289f51a82) (w 0x1b6c02d40238082 0x840fb88290046 0x27d41ac40238082 0xce402d825d102a))))))) (q (q (q (q (q (q (w 0x54441480230312 0x7940058dc903ee 0x3a8a010c0410042 0x28cc03182bf03fa) (w 0x51c0a681cf0e72 0x204c09683d68047 0xd2c09a88dd0a42 0x2646d789590a7a)) (q (w 0x20a401181d30112 0x237c0e382db1ca6 0x177c0028627113a 0x350437688e50042) (w 0x18e02081510086 0x1e14096805714dd 0xb446e4057902a 0x129c02b802d8346))) (q (q (w 0x54402188e5113a 0x14031805b0082 0x19410384b0811f 0x2d3c23280b10a52) (w 0x23c46c873b184a 0x189c44e88df039e 0x353c3da88e5000a 0x5346a087910dda)) (q (w 0xc32047c041028e 0x2c74414810b1842 0x15c20a808b00c2 0x239444e84a714de) (w 0x212440a87850f5e 0x18c02d815f0282 0x23c0e98089000a 0x4dc0208d410dda)))) (q (q (q (w 0x15e02080050c4e 0x23e6a787e3048d 0x24617a83271051 0xb40e980890116) (w 0x14ac04783d70a7a 0x237c6d0812d1bbe 0x1ff44728627113a 0x10c6a086ed1a9e)) (q (w 0x14031805b02a2 0x10402b838304aa 0x74c0328b4e805b 0x119423440658136) (w 0x1ed40e780b1169e 0x1bb43c880651a9e 0x224048408b9a82 0x1e1c04581d300a2))) (q (q (w 0x236439d806503ce 0x16c02b8255005a 0x237c0a6814700c6 0x23940028627113a) (w 0x1046a087910dda 0x16cc3ad8848805b 0x2a41038ea91c22 0x9541308a0d05ee)) (q (w 0x1ed4020889d11be 0xe32028c2db0112 0x237407780511176 0x227c6a086ed12aa) (w 0x17425380050112 0x23946a78a8715a2 0xb4020881513ea 0x18e1cf884880af))))) (q (q (q (q (w 0x2394028838d00ae 0x17440a89f51a9e 0x35043768955094e 0x1444f88dd01de) (w 0x104543808915a2 0x18840214051805a 0x2ce447084d701ee 0xc0c5ac83ef149a)) (q (w 0x237c66d86450c2a 0x8846a787e311ca 0x81c1c880631bb6 0x1ac04f838d07d2) (w 0x3bc028805b04ba 0x71c44f88dd12aa 0x842ef8005113a 0x20544fa8d410dda))) (q (q (w 0x2b44543805d0112 0x189c09b8041005a 0x14c2016c041000a 0x1642028c8990022) (w 0x11643cb85030bb6 0x1441a58bc711ba 0x842ef80051bc6 0x37240a88d410f5e)) (q (w 0x1040e3802d0016 0x236446d87b680a3 0x2c6e4815100a2 0x3272016c041005a) (w 0x2f6462d405181ce 0x1542658b390b4e 0xca403680510112 0x1401680210bbe)))) (q (q (q (w 0x5440218d410dda 0x9ec02081411092 0xb401085df000a 0xb4428800480a3) (w 0x16c011853a80af 0x227402888d900ae 0x14600286270082 0x131a02bc02d022e)) (q (w 0x1c6427586111dea 0x9746d780931052 0x2a1c044805700b6 0x71c40a878500a2) (w 0x9ea028c02d0082 0x14429888990022 0x1401085df005a 0x752002c041038e))) (q (q (w 0x26a42c581d100ce 0x6c72d88d68023 0xe7c36140219222 0x97412b8848805b) (w 0x23940e488488083 0x14642ef8bc680a3 0x12f444f84f70176 0xe2202bc06908ea)) (q (w 0x1ce417c83b913c2 0x97402c858b1466 0x29c20386f880c7 0x18c033c01f00cb) (w 0x22340d48c3300b6 0x43c0ee887d1106 0x3542538005027a 0xcac37287e680c7)))))) (q (q (q (q (q (w 0xee44d680fd05fe 0xe341c78363069a 0x6a402d817f04ba 0x220c44688951866) (w 0x145e0888f10fa 0x1e1402c858b146a 0x2b640ef406b902a 0x1aa036c0051106)) (q (w 0x383c03186271a9a 0x354036800500ae 0x19a02bcbc3094e 0xbe41ac805d021e) (w 0xa5412e8e010e72 0x162c51a8c3300b6 0x129c06a806d00b2 0x1402b889310fa))) (q (q (w 0x9e465d40579786 0xc9c5bd8685163a 0x2c4a031c2db0176 0x1e1402d834b0bd6) (w 0x18c035c415102a 0x18541404063808a 0x1164322875f0b2a 0x2254321863f07b6)) (q (w 0x9ec145828d06d2 0x177c0f8895f17fe 0x974441888f07ba 0x1d92036c00500b6) (w 0x11142138c87025e 0x4d42638075070e 0x23fc272813d12b2 0xcac0a9804280eb)))) (q (q (q (w 0xfbc1c883890692 0x28cc39c82f90526 0x24fc44a80750112 0x6b403686b109ca) (w 0x1642c58d410f5e 0x220c4478d4f0fc6 0x14619805b04ba 0x10c2f98bc680db)) (q (w 0x2934265854516aa 0x17142d682c708b2 0x1ebc036885f04ea 0x30cc40988831a82) (w 0x15c031888d000a 0xe8c61e4057800a 0xbe419c8333112a 0x29c2036cddb07de))) (q (q (w 0x132c260893f082a 0x217c13a82c708b2 0x1f8c6a087af00da 0xe4440a87851a9e) (w 0x15c1c7838d069a 0x220c02c858b04ba 0x30cc02d8063111a 0x16a02bcbc3000a)) (q (w 0x4cc44140639866 0x1e402c8a35000a 0x15e02b8bc300c6 0x138c15184551851) (w 0x47c194834d0086 0x1d9406585190a2e 0x132c4c789670fee 0x16843e185a71672))))) (q (q (q (q (w 0x220c03484bd113e 0x19ea036c475000a 0x1914265898f0652 0x11642d3862d1672) (w 0x1a3c27d85a50b3e 0x322c09488151532 0x220c1a6805b14f2 0x36c59c4075800a)) (q (w 0x70c0d88ae105c6 0xa54431832510be 0x1643778a3500ea 0x21f44478c8b0252) (w 0x14441834d1042 0x54c103407580f2 0x16643e58199032e 0xbf4635856b10be))) (q (q (w 0x28e41a480850086 0x1a46a089ed00b6 0x14441887d111e 0x1f1c021408b9416) (w 0x380439c834901b6 0x1444182951042 0x5f4218808b0123 0x1d402c8a351416)) (q (w 0x1d602b806d00f2 0x30f44c48b691941 0xca418d8321131e 0x22e3b1805b07ea) (w 0x132c19480810cf9 0x10c0e287c7112a 0x14447805b0692 0x20602c8a350122)))) (q (q (q (w 0x1b403c80750116 0x1b602b80051106 0x77c0448afd1465 0x1b603689e700b6) (w 0x1d60ee8e4f07e5 0x1407586410381 0xb1c428898e8123 0x242049c88d10be)) (q (w 0x177c563897d010a 0x16c049805b1472 0x32cc59c4085800a 0x1f8c4c7889519f6) (w 0xb6c00281ed1a9e 0x21602b806d010a 0x141a4850d0085 0x15c6a089ed010a))) (q (q (w 0x1bac3208b1e810b 0xfcc17c832906f2 0x16c51c80eb07ea 0x9b45894091800a) (w 0x1e1437d85ed04ba 0x223c6458129102a 0x220c049c29510fa 0x22c7078091000a)) (q (w 0x144418d4f0fc6 0x36c39c408b80f2 0x202048c2951c02 0x15c04280790116) (w 0x2c6c337408580da 0x23944d684df0516 0x16c2ef827b17ee 0x1f8c02c8a351052))))))))) (q (q (q (q (q (q (q (q (w 0x2afc40f408b9a9e 0x2ffc1c88cdd10f2 0x1164682827504ba 0x193c3c98b371e5a) (w 0x1ebc2ef827b00b6 0x1f8c02c858b1a82 0x15c4f3808b1a9e 0x373a045c06d010a)) (q (w 0x26243c9809b96c6 0x1c44472840f0996 0x1c4c5898607082a 0x1d440a87851e52) (w 0x1e402c858b00b6 0x214036808b13ce 0x2eb41b58aa88117 0x16bc2d38159136a))) (q (q (w 0x15ac63583930d7a 0x1642c58d4113da 0x1f8c6828d4f0ffa 0x12ec36440a79a9e) (w 0x2be13d80a98ca2 0x16c1a48043014e 0x214036805713ce 0x2e74240406d8116)) (q (w 0x24416940a784ba 0x132c30e8acf1b96 0x197463587c70b4e 0x16451a8d4113da) (w 0x16451a80a700b6 0x10c4f3805b00f2 0x1b404280570692 0x2bf45fe40578116)))) (q (q (q (w 0x2de450f406d852a 0x216379837f0ca2 0x2b2045c25b0cb5 0x222444a8e7d111e) (w 0x2ed2053c627000a 0x32e4c38b391cae 0x29d40ee815b1b0d 0x30d4135877e81b7)) (q (w 0x27b406d857b17de 0x36e6a787e31a82 0x2ed405b8b5317d1 0x1e4c5f080db1312) (w 0x1dfc61b885a81b7 0x11ec06d404f809e 0x36e02b85df0c4e 0xcdc06d825d00b5))) (q (q (w 0x189c02c858b026e 0x177c0458057014e 0x2d345f082368117 0x36e2ef80bd18ca) (w 0x39e312824d166d 0x1252075cdcf0e75 0x177c06d80e71642 0x2dc44d40db814e)) (q (w 0x15c04580da81cf 0x15c045845d0f26 0x1924372408b8bbe 0x14a456f83e70d4a) (w 0x4b453e8ba30d16 0x29e46e18c250c26 0x220c4448895069a 0x35044f6888f10fa))))) (q (q (q (q (w 0x2a643c28d4f0fc6 0x36e6458129102a 0x162c03a89e301d5 0x22c03c80db00b2) (w 0x3be3c9800500ae 0x3de0ee813d0d65 0x1642c5807511b1 0x3f612d805a81f3)) (q (w 0x1e400288830126 0x42e5f08c4681ff 0x1ad45d1858507ad 0x2a644c48b390a52) (w 0x4566458129102a 0x20a431683390fc1 0x45426584d30952 0x16c3898b130c22))) (q (q (w 0x20543c285870216 0x3ca446f8c8b0252 0x150c6a089ed15a6 0xca462f83f68217) (w 0x26e04d8988822b 0x132c25688570cfd 0x1c4c58986110136 0xa2c322811500b6)) (q (w 0x237422f8e450c5a 0x20543c280790216 0x236407f8c8b0252 0x1fb4024409b9e52) (w 0x1e9c46c809b0086 0x3fc03a80ff1a82 0x22c02b80590b16 0x15c053407581de)))) (q (q (q (w 0x2e4c1c885b48117 0xdf426988210672 0xd24021856b1312 0x15c00288890116) (w 0x1d413f408b80ea 0x26e02b89111216 0x16bc2b9808f07ad 0x38741aa40ef825a)) (q (w 0x1246e18bb5027a 0x35043d3856b0f8e 0x42e02b82a101ff 0x54c2928f1f02f5) (w 0x3bbc0b284cd0296 0x31ac02487730d7a 0x1ff43d3856b0f8e 0x2b4c40a87851a9e))) (q (q (w 0xa8408acd4113da 0x1d402b810b00b6 0xa42045c09b0116 0x954073409b96d2) (w 0x213c00d8d0118b2 0x2444309815f0136 0x22c42880ae81cf 0x1f1c150408b80ea)) (q (w 0x2442057c0051cfa 0x16a085c90b038a 0x10c08580ff022a 0x1d402b80af0692) (w 0xbc5b48c3c80af 0x2be002888906fa 0x16c07fc25d00d9 0xbc5b4825b11c2)))))) (q (q (q (q (q (w 0x3fc46c402f8cba 0x4566e787288217 0x327c52685a70a69 0x15c03c802f0692) (w 0x39202bc0750116 0x1aa03ac689195a 0x339c41080450176 0x2f642d3807d01c6)) (q (w 0x22540028d4113da 0x168c4204045800a 0x88c650406b843e 0xb1c2d6898f149a) (w 0x15c002806b10be 0x1160228005111a 0x1e4c1a580c90ced 0x1f6022806b8bbe))) (q (q (w 0x257c22c828b1e59 0x315462b819b04ea 0x22e6a087af193e 0x45205dc42f03d5) (w 0x35044f680bb0116 0x15c10a821b0432 0x2f8a022c04500fa 0x14a42d88a790c26)) (q (w 0x217c0718a1d18da 0x88c10f8821131e 0x35044f6888f094e 0x225409688150f0a) (w 0x32840e4407d800a 0x1444a807d1082 0x287203ec057008a 0x22e47288291b9e)))) (q (q (q (w 0x38e06482af147d 0x325c6cc86671c01 0x369c34380e300b6 0x28d42f6868b0d42) (w 0x205454c878500b2 0xd340348c8b0252 0x1a1c6048bfe81c7 0x1dfc350839f018a)) (q (w 0x38c345808d10b6 0x1642c580790bda 0xd3403488151532 0x1146a089ed0116) (w 0x15c03e82190436 0x11643e4805a8117 0x66c13a84cb0ec6 0x45462b8c55058e))) (q (q (w 0x2ec062cd410f5e 0x1e46a089ed0116 0x85410d8219008a 0x29c022c05700fa) (w 0x1f406d807880fb 0x254a03ec005008a 0x27b43138d8704d6 0x26246a787e31a82)) (q (w 0x1f410d8219176a 0x2b6a045c04500ae 0x213c00d81451e42 0xd342f68baa8037) (w 0x1e410c80eb014f 0x2ce42d388151532 0x1f410d8bb50116 0x172a022c04500ae))))) (q (q (q (q (w 0xd2464f407d873e 0x223c022827e8117 0x16ba05dc005112a 0x353c3fe808b0d7a) (w 0x11402b80bb0432 0x216c4a9859c808b 0x15c05d8219008a 0x2ee428827a808b)) (q (w 0xb442440db8bbe 0x2ec2ef80a8805b 0x2ffa05dc0450153 0x232412a8cbf0d6e) (w 0xd3402d868b0652 0x162c441809314f2 0x205454c878500b2 0x204049c0050cba))) (q (q (w 0x20602280bb00f2 0x88c4208ca100f9 0x1f600280570102 0x28fa040c5a31091) (w 0x33f407a40e38652 0x205454c868f09f6 0x38c02d82950bda 0xd3432e80690572)) (q (w 0xca4064805481d7 0x454048805a822b 0x178c2f38c270996 0x28d404080eb018a) (w 0x1e46a0805913da 0x1f410a821b0432 0x31605d804500ae 0x2444d6896d02ed)))) (q (q (q (w 0x16451a8989052a 0x327c071805b0102 0x19740628349056a 0x86402280bb00f2) (w 0x1f602b807d0436 0x36645d282f91539 0xd22040c2951c02 0x134c3e380430126)) (q (w 0x1e402b82231042 0x1403e88890176 0x18445c440c5808a 0xb3459284cb1042) (w 0x2104650839f1312 0x144448045018a 0x373c16640c580fa 0x38e424882911b2))) (q (q (w 0x1b5413381ef14ad 0x11432e83291192 0x20402d40eb8176 0x16451a807901d6) (w 0x11407188150f0a 0x15c06282190436 0x213a022c07d0176 0x10c57b80d11dde)) (q (w 0x1140458bc90692 0x1e9c4f689ff0b4e 0x86c10c807d1a82 0x10e02b80c5042a) (w 0xd34681813d0a45 0x1e1402c858b14f2 0x11da022c8151532 0x184c38940578ae2))))))) (q (q (q (q (q (q (w 0x1e1407b807d91ca 0x135431a408b902a 0x24b44988dcb1246 0x26e51c8e090136) (w 0x2eaa028cdfb00a1 0x368c46c40bb869a 0xa4c6fe40c591ca 0x211c2108db1039a)) (q (w 0x1e143098a6f1992 0x162c12e8d3b102a 0x54c01540d180b2 0x174c51981cd01ba) (w 0x164c41d8f1f16ee 0x97469d8911173e 0x1e4402c80d10b16 0xae40a87851a82))) (q (q (w 0x216a068c1530399 0x1eca06ec3930c26 0x30dc0278a751e22 0x1e14045805b148e) (w 0x22e524816b102a 0x25a071c32700b5 0x25e46c882917ee 0x24e00280931125)) (q (w 0x1edc01781451091 0x2162075c8d911c6 0x974020806d0726 0x16a020c0590b16) (w 0x31c02d406d855a 0x3de131805a818f 0x332061c0c300b5 0xb6c4ab40cd85b6)))) (q (q (q (w 0x45e178805a822b 0x16a08fc2f500b5 0xb6c15941338652 0x50616d82b6826f) (w 0x16a0a2c2db0675 0x2dc02d41598556 0x34e16d80d2816f 0x16a064c0c900b5)) (q (w 0xc8c02d415f85d6 0x5c616d833e82d3 0x16a0b9c7f100b5 0x2bfc02d417b98fa) (w 0x5fe36a805a82fb 0x36b20c1cd7d00b5 0xb6c45c418585b6 0x64e16d865a8313))) (q (q (w 0x16a0cbc2db04f5 0x11ac02d41999472 0x67623e805a8337 0x33520d0cd5b00b5) (w 0x156c02d41a385b6 0x6ae51f805a834b 0x16a0d8ce0900b5 0x209402d41b79e0e)) (q (w 0x6ee72b805a8373 0x16a0e0c44b00b5 0x314402d41c39c3a 0x72648c805a838f) (w 0x16a0e5c23500b5 0x204402d41cd8456 0x7464ad805a839f 0x1da0eac2db1339))))) (q (q (q (q (w 0x1bd402d407785b6 0x7ae285805a83cf 0xcb20f6ca4700b5 0x15402d41ef85b6) (w 0x7c6357805a80ab 0x16a0f9ce9100b5 0x61c02d41f7919e 0x2f605e805a830f)) (q (w 0x16a0fece1300b5 0x318c02d40018002 0x81e143805a8407 0x16a10ac8c900b5) (w 0xb5402d421987f6 0x88e61a805a843f 0x16a073c0e700b5 0x32c02d4195832a))) (q (q (w 0x13e027805a8197 0x16a115c2d700b5 0x2c6e4405b8136 0x8b600587928137) (w 0x18fc3228baf0cd9 0x211c70f85eb026e 0x119c12e86e3122a 0x1e141c886a10456)) (q (w 0x20540f489990fc6 0x79444a86131a9e 0x26c002856b0016 0x36c03a41378086) (w 0x1d600281370ca2 0xe441158baf1c01 0x224c0f2889503d2 0x10c04d8059146a)))) (q (q (q (w 0x36e002888300ea 0x3f414a8b5f0c61 0x220c0f2824b0c8a 0x30f464581291126) (w 0x2bc32e80050c3a 0x2c0f2865d016a 0x10c03a80db0126 0x18c0ba8bb28127)) (q (w 0x79407e40af83ca 0x4140198c10826f 0x13ac18987190067 0xbe404480d71042) (w 0x2bc12e8e0115c2 0x28d4449800b03ca 0x14441807500b2 0x2be04980db0086))) (q (q (w 0x4dc267809d1061 0xbbc31a843b1722 0x2bc4448cff08be 0x15ac06d8093111a) (w 0x1ed4449888f10fa 0x1e4440a87a31a9e 0x1d4021809b1a82 0x7943dd4005800a)) (q (w 0x24e002804300eb 0x904121817107e9 0x2762f481f50926 0x33ac0f081571a35) (w 0x43417c8a330112 0x7942f48bc3013a 0x2f0c0f281ef0016 0x10c0f280050126)))))) (q (q (q (q (q (w 0x2be05f8cea8127 0x78409e856b0f6d 0x26c0f285d30112 0x1e440318bb501b7) (w 0x1402181e51a82 0x34742de8ec8821b 0x434073413783ca 0x14021809b03ca)) (q (w 0x3c7c06840e78126 0xcdc01540d196ee 0x97402c80970b16 0x184c6a78e0a8057) (w 0x2d647028931121a 0x10c00581e516d2 0x332204bc0051b8a 0x162c3c2802101ba))) (q (q (w 0x353c02c88150ffa 0x8404b802a8043 0x39c021809b03ca 0x8605480930c4e) (w 0x22c028811b014d 0x79440a8a990016 0x2dc69e402b8136 0x184c5ae405181c6)) (q (w 0x5ac0d8804f1c0a 0xc0288137176a 0x3f415c8d4f0056 0x1eec03c800b0332) (w 0x79400281ed0042 0x3c4407c402b8086 0x13e40a87850316 0xc02d8ec91a39)))) (q (q (q (w 0x2ed476185a7009e 0x1e404d800b00c6 0x79407e802b0f76 0xe00280210086) (w 0x79400180ff00f1 0x3aa015c0430042 0x1e1401580c511b6 0x2c0f28bc3102a)) (q (w 0xc00280430136 0xbc020402b8042 0x171c07f8828805f 0x17f2027cd410f22) (w 0x79402080ff013a 0xc5e1802f0136 0x26c002802100f2 0x13a002c04303ca))) (q (q (w 0x794002810b0056 0x1e400180430136 0x25bc34840038042 0x3b140d7874a800b) (w 0xc3c1b6823e8043 0x1afc270808f0742 0x15cc2bb83eb0262 0x377c3b387fd0136)) (q (w 0x223c43e8d4f03d2 0x22543098003110a 0x189c0018017164e 0x7a404d80ac8057) (w 0x22fc0388ab4805f 0x64c6a78767044a 0xc00b88850bbe 0x320c20040418056))))) (q (q (q (q (w 0x9dc3288ab503f6 0x353c3b38225016a 0x5c442802b0082 0x974139402b8006) (w 0xbe441581ab0e4e 0x19ac33684cb09be 0x106309863f0c8a 0xf24108813d1ced)) (q (w 0x19c1c740438f76 0x10c12e8abf0e72 0x257c0d481a70272 0x162c3c280410516) (w 0x353c02c88150fc6 0x228447b88ef069a 0xac001801711aa 0x252020c4a70bbe))) (q (q (w 0x32408f40438006 0xbe44e8825504ba 0xd3402c89f90b16 0x37e44a985e6809f) (w 0x78401f82110426 0xfac17c817b023e 0x10a01fc7670f6a 0x2392021c02b009e)) (q (w 0x4f434d404f83d2 0xd341cd80519372 0x10c04d804f00b7 0xac03580410736) (w 0x95417c811e8083 0x1642c58bff06be 0x3854030864c8087 0xe541648b450092)))) (q (q (q (w 0x1e443d38adf0136 0x2b4380802f0fc6 0x23ac6a78d410c26 0x228447888f719da) (w 0xbc46c40618006 0xe6c46f88e502ca 0x292436b402f80c2 0x18e0f282230386)) (q (w 0xc542fd80ad105d 0x8dc5da808d0ec2 0x10c08b80c3016e 0x20244fc80bd05f2) (w 0x353c3fe839b0c4e 0x1642c589d104aa 0x184017805b069a 0xbe020802b0c4e))) (q (q (w 0x3b5c45f815f03c5 0x1e4c3aa80bd0006 0x1032020c5df0326 0xbc02087930016) (w 0x6ec414402f8056 0xba46e788bd0083 0x353c6ef809b0032 0x22a446a88e5009e)) (q (w 0x30400c40438006 0x25c42f1404f8692 0x6ec62d8dcf005a 0xc4082400f801e) (w 0x316c265811f0426 0xfac2f18c6d05f2 0x201c402876f13da 0x3c00c88db1ade)))))))) (q (q (q (q (w 0xbc0918829009e 0x184c00188a911aa 0xac03a802b0192 0x23540148962801f) (w 0x19c2014c0031152 0x105454584c70996 0x35bc56c898b1006 0x2c04d820d11b6)) (q (w 0x3c12e83090052 0x239446a88a90c26 0x129c0178003002e 0xa61a488ec801f) (w 0x23c43dd81e5038a 0x1e143d6402d8006 0xc6309881501de 0x13e00188f10c4e))) (q (q (w 0x28d414682ff05c5 0x9743098059008e 0x974027809b008f 0x228447888f7005a) (w 0xac01786270006 0x1fbc41e400f801e 0x241c01f81fc805b 0xc6a7802d011a)) (q (w 0x3c01780c90736 0xac03a802b017a 0x2e41098b56809f 0x22f40ea89070a7e) (w 0x3c015839b0006 0x17a43bf404f809e 0x26c0f281e9011a 0x2bc1cd820b04fa)))) (q (w 0x3c015804f0016 0x33b405688ea801f 0x189c00188f111ee 0xbc007802d009f) (w 0x5b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118210050646062),(1,1581242),(2,579422134970316162642633375859),(5,1761313),(7,131957167612090),(8,130870426092167032998191126),(9,1396151621163098134),(10,8670956108524597166144),(11,12886425631),(12,1753174),(13,1022652119077511050948619460686),(14,14764671032),(16,3947868971642803986461),(17,32038674253788099702382615),(20,105560767381568),(21,15772106910),(22,1080993115668357152),(23,15772106867),(24,4206366613844498104352),(25,576944743513078438520620720270),(27,26391433527310),(28,62128246087712),(29,118210385412143),(31,560825220750872018338627395731427135176736),(32,64986625709238195377782800),(33,131953878884410),(34,4746618702337054656867159293493278),(35,282284485022630967373063381026),(36,188022327468054),(37,15704342561),(39,8855495614555197276192),(40,87414932914209),(41,1072086299564922611997035716622),(42,8892267506061762740270),(43,7718232089),(44,432),(49,58034306095250855644479521),(50,193128923104871765245213884422),(52,14698537099),(54,129205167022126),(56,132503030603822),(58,113810124161057),(59,72846451538350336539254831),(60,15705055338),(61,579412157679430140453152219158),(62,108207716346609266825052207),(63,7139655795999222371358739127328791),(64,108210003774360571001397295),(65,19109822904837970723784270937030123542),(66,132506923524303),(70,131952066846832),(72,11142315350214878552081),(77,704545),(80,1288072926284996615),(81,14351922699557398528015),(88,3925385819705789055908942782879184890057973787),(89,79724190687278),(90,132505983500321),(91,87420906364974),(93,1666452816124461115),(94,129203287711790),(97,87420772081710),(99,113809051148334),(100,113810124955694),(101,72543482204658386176688160),(102,7600707155339020124207),(103,2028466289331406148370753837588506),(104,7261384920475999387549100862005266),(105,7600770205733803311151),(108,8633913987295756763182),(109,1504289692085510177),(111,1080992565510373491),(112,102813599318130),(114,16175169712),(116,8633594198733307183136),(118,129754922918058),(122,58830449360938),(123,92919940833326),(126,132504104468526),(128,6493907013966452818001),(131,113255536394271),(132,901329760518984575620118863948),(138,6309498121124226056239),(140,72846487891345500476473376),(142,932332544308986001),(144,409868250168680467),(147,15772114990),(148,3416427),(149,5839044639),(150,7583899680),(153,132504104607790),(154,7933054828629254611086),(157,34155401386890355515187232),(159,132506923434183),(160,1053936882281431087),(161,1080951332012187760),(162,7084346956007787855919),(164,53881908879407),(167,596758131407994333700025106496),(172,102815813951534),(180,97318121644078),(182,995415924776263713),(183,264949393471234821048244518918),(185,93469830922286),(187,1085415892466409504),(188,8855301933376364347422),(190,936862535235395630),(191,8633913992795328143406),(192,8634058125027579355278),(193,1085473625216540718),(194,1080963428250681391),(195,132503701921838),(196,1053936882281472047),(198,70729244515143000898625593),(199,579421832738865784026249150598),(200,61484056442545548688451621226252279858),(202,1085481321462112302),(203,1085496717980680239),(205,72845861012834956428271662),(206,102815612420142),(208,87971601719342),(209,8634040110627325042735),(210,810742502202130478),(217,35738154893344),(218,579413973687606230812107153440),(219,62870636594534725597585454),(220,1085496716370075694),(221,968361341327908910),(222,166029410197518),(224,8855279426928670302254),(226,513472486638805024),(227,87421443170350),(228,932341891231440942),(229,6899793932026177134622),(230,8080606254971436400686),(231,1085466478256726062),(232,792726452881645614),(233,1288047087694594062),(234,8855085709464812511264),(235,1288046537603203086),(236,864793393640194081),(243,8634058125025700208686),(244,7584014392),(245,113812003971118),(246,87971601670190),(248,102813330718766),(249,842267148361449518),(250,87421711753363),(251,716158662683484206),(255,508965587872571471),(256,14362878139),(257,7084265876919165501473),(259,106115422740526),(260,5838929952),(266,8633913992795328397358),(268,1072106246840982281625681518614),(271,87421711687726),(274,1441284387680821280),(276,284758551490980750714017726498),(278,942113),(283,94018043199622),(284,98416089710726),(285,124806650757288),(287,14905419600110310195234),(290,864777995712462878),(295,11878801440),(296,132505849626805),(297,194621209395299),(306,170981038243878),(309,13578388967448585560096),(318,83567246057496),(320,14647165205621519253576),(321,132505379938511),(333,17531121683048928624328710),(335,10994736881380184383498),(339,7342509608037881256794746205339680),(349,113643233369846693596069960),(358,48383813427217),(364,106394327428013047157358624),(367,8634040094678768574520),(372,1855545173245952017),(374,50346538806645740581320580097047085062),(387,30225359365392793736527878),(392,1441187617638187025),(395,58035302039252761106137120),(407,1346594981489491974),(408,7084265876919166050368),(410,113813010128911),(420,1761394),(429,103367400738063144695619599),(430,98968060182643),(431,35737886392352),(439,986406529451417742),(443,170427658133526),(457,170430141161497),(470,3481963),(484,113810125013038),(492,120402361974815),(497,130299846287402),(498,35738154893360),(499,1837523629186318408),(510,10551947481160811274251),(511,7084067697090454093866),(518,132506922262560),(526,34759864332734713458589718),(530,63229100097574),(575,119860794843279),(581,170428060811311),(588,111611974221965),(592,15839166579),(593,130302598029450),(597,14026465312),(624,175926223011872),(630,3874194599632636837922),(634,1085473625149415595),(636,132505379938449),(640,8855301933380122443806),(653,14942074387581001416719),(654,963886882650996851),(668,1396179110363332655),(671,3758481430),(672,132505983983792),(677,1080969473349779504),(678,1540279456911474710),(679,864774697177587735),(704,132506923442376),(708,510089633534891659451424956431),(709,3547447),(716,1837523629790265373),(727,513472486638813216),(730,1085464273125572640),(732,16175030477),(737,842271545871089778),(739,1504250109599539217),(746,16443416690),(747,14161436786),(750,134704335839346),(751,1859699),(754,193520221159456),(767,132506990543048),(768,130304208887976),(769,129757137756339),(782,14765432946),(789,102816753533043),(791,8633913959253377761318),(794,481935193746833487),(795,10671472673),(805,118208171483271),(814,1974445),(815,120960977641586),(832,105562780409872),(840,70730241085243671257890931),(842,134702188085363),(843,916146359275373158947109847090),(844,8633940981403917746226),(846,8633787859016587034654),(851,1675403390463148084),(852,986405979695497331),(856,14295474290),(862,25233760344),(873,424),(875,7084207329024163233825),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(882,15089887040847405711394),(886,3514655),(891,896334482500707629042877595690),(899,3186967),(905,108207494769468566795665455),(910,113810192195723),(913,247606446115881701997610811420),(915,936862535235395729),(917,5906038816),(921,108207494796490164559937583),(924,3154460686),(926,34155991687194967395319822),(933,481918149437308975),(934,1080969473349263407),(938,132506923581610),(945,517972784979501082),(959,1080944184179867760),(962,3449191),(968,3514703),(969,1753203),(971,517963990832963606),(973,72542633411197030824820783),(977,3449175),(979,3514711),(980,8855369462080464085024),(987,48384350740502),(988,100953939995950404038418446),(989,113810192195630),(995,5839126560),(998,113808983597127),(1000,1085485721589465289),(1002,15839404232),(1003,657603620183785518),(1007,7583694865),(1013,132505379864733),(1015,62128245973024),(1021,11806208973589243494429),(1028,1080977164629041184),(1030,2028466291749516060052333485178886),(1034,420),(1037,864793393505976353),(1038,720663361822449710),(1046,72543150100189374042202144),(1054,933974),(1059,6980124710),(1088,47834259308566),(1091,282276625491981290011659337759),(1103,129207314800782),(1105,120958292951208),(1108,105565598990393),(1111,1053947873639292992),(1112,106114885968032),(1118,62126769430560),(1119,16175161520),(1120,8855301933373612883998),(1122,981870490875043929),(1128,12953542770),(1133,117660227149882),(1145,916146359275120907338318757918),(1152,1080969474289303585),(1155,72542633564357355064721440),(1163,15772115083),(1185,16174653555),(1192,508942496047685664),(1198,16174678189),(1200,3449209),(1202,11142342363015744405542),(1210,522465940655767584),(1212,206715971575895),(1218,7785349176),(1220,5906235424),(1221,468422744456232998),(1225,3481959),(1226,63229099819046),(1235,1085481323139809415),(1236,3547423),(1238,166029477404714),(1241,11806425149669892284448),(1242,1080983767806247005),(1243,134156593750109),(1244,3758506006),(1256,170428664791078),(1257,508950742720438304),(1262,132506923630800),(1266,122105197422654854925770786),(1270,3514721),(1271,2892097),(1272,1441187618040840209),(1273,3210093800229582528526),(1274,3449143),(1276,4362469408),(1279,12987435652987310800928),(1281,864771402066083904),(1285,14698537165),(1289,3481903),(1293,16175161564),(1297,175926222913568),(1298,65289410679054060817121415),(1305,3221610510),(1306,3547439),(1307,26599578134329822517215302),(1309,132506923434153),(1316,87971601784979),(1318,6174736416),(1326,2892111),(1331,2941271),(1335,196820165247014),(1337,87421443268750),(1338,927821796849270862),(1340,1053929181941620766),(1347,17594266599438),(1354,134156593750236),(1356,3449203),(1361,118208171581593),(1362,1053962723422486666),(1370,105563720646689),(1379,129207784562893),(1380,12550873269),(1385,193519348686880),(1390,3416435),(1393,14765433011),(1396,117657945956491),(1401,468422743516561430),(1409,121510666248348),(1412,166029410254862),(1414,14698561693),(1417,196819158614063),(1426,6980042808),(1427,105563719933982),(1429,12618090910408099094550),(1430,8634058125027579117706),(1436,6174670880),(1437,72543482209186732198461582),(1443,4362567712),(1452,106114214731921),(1457,118210453299353),(1467,1612342548507516975),(1473,7637861857213501554830),(1475,8117432170432009691169),(1478,15637733510),(1485,130305953980587),(1486,10738720783),(1490,63229167231018),(1493,1666452816124461106),(1496,63779392733266),(1498,131955220938833),(1499,968388282986668167),(1506,12550668447),(1508,8043708243432174190624),(1510,12550594707),(1511,120410080764051),(1512,29922832695026112912244742),(1514,114363102224523),(1515,98416425255046),(1518,4362469401),(1520,118208238706835),(1528,188022327394329),(1532,11031603344631304355874),(1533,12886147129),(1534,26391433527334),(1535,1396179110363332646),(1541,14698496157),(1548,927828394320977935),(1551,1540279456911474719),(1554,1585329197416046624),(1567,87421443252359),(1569,864790096045736000),(1589,193520221216800),(1590,193519885615136),(1592,134156526633132),(1594,62870636635070971071570062),(1596,10133897266),(1599,1080994218401956011),(1600,202317723697200),(1605,416),(1607,16376537323),(1611,13355929156955920621615),(1615,14362542169),(1616,86871619870750),(1626,102815008710798),(1638,132506923434160),(1641,579421832738865784024302960774),(1647,1085481323139948679),(1654,1080977173152145472),(1665,1396179110363332630),(1684,1085495067438088337),(1686,1396163716999069727),(1688,12987588805061992218656),(1689,14026506327),(1691,9596952618),(1693,1396163717200396307),(1696,428),(1703,413),(1705,747805852612901954708832616486),(1706,1842027227001487394),(1718,105563586428961),(1719,206715166056513),(1733,13651108582384393183291),(1736,105563720744993),(1737,981890282352779328),(1741,1396207701423775800),(1747,134156526633141),(1756,1080969473886650401),(1757,105563720712225),(1761,62128313196576),(1767,102264782659642),(1781,8855094756801476493368),(1790,3221610538),(1791,113810125013131),(1792,1360145915297792047),(1795,131955757547609),(1805,87421443268753),(1808,105563317993505),(1813,102814136221830),(1814,927847086958428193),(1819,11878653994),(1820,131954281152569),(1823,963883582840430656),(1826,13355960682152842616874),(1834,1396179110765961254),(1840,113810125013127),(1841,118211392823431),(1844,981890282486972449),(1845,927847086018904097),(1847,1053947876525031457),(1848,8892195431967533416464),(1851,105563317223446),(1855,11806425149670160793647),(1860,7600923336362504347690),(1867,594269252609454745176567570470),(1870,16175161544),(1878,1585317101915709472),(1889,6174728272),(1890,481917599077490714),(1901,132503030800430),(1903,12618500774807896514642),(1905,864774697177841687),(1910,105563317542976),(1911,1540279456911474767),(1915,369),(1931,981890282084319289),(1932,70730204092622452745166912),(1933,13577312604387119996975),(1936,124825907931286051821649942),(1940,1053944575104409658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc6a7803f120d 0xb4046877f0186 0x2f4007804f0736 0x1e4406d402d8056) (w 0xc67688eb1a82 0x20745248dea807f 0x18610187d680b7 0x82c2b5805b04f9)) (q (w 0xfc1cd809b03ca 0xac05e800f005a 0x3c404804e805b 0x11c47b403f805a) (w 0xc46a88a111e2 0x14fc69d80d0808f 0x1e140f4825d1222 0x10c02c88150b16))) (q (q (w 0x26c023802b0736 0xbc007802d007e 0x4fc0be400f8c4e 0xb427387d4805b) (w 0xb6015800f0ca2 0x132c2698e711999 0xc475856b1312 0x15ac08c8c6c807f)) (q (w 0xb4206803e808f 0xbc00783490032 0x4f4031854e805b 0x2f4475856b0f6e) (w 0x1d401783490032 0xfe001802b005a 0x9f440e8a4900c1 0xb401f81e50416)))) (q (q (q (w 0xae01580bd0006 0x27742658c6d0051 0x27b43c2860b0c22 0x65c2f58d41102a) (w 0xac017800304ba 0xa6007840d001e 0xa0c76185d5136d 0x211c30889dd0996)) (q (w 0xb40a488ea805b 0x17ac017800304ba 0x26c007802b032e 0x169c699402b8052) (w 0x1a843088a9513ba 0xe6c2b58985164a 0xac014809b001e 0xee469b81da801f))) (q (q (w 0xe3409e8153060e 0x1642c5825d13a2 0xa61cd83e50602 0x151c015c03b11d9) (w 0x1642c58b25071a 0x1e14309825d14de 0x55c501402d902a 0x2fc2017c81d03ba)) (q (w 0x20743bf403f8c0e 0x17ec2fa868a809f 0xa7c088832e80b7 0x17c00f822f0582) (w 0x26b45ff8389071a 0xc2473f825d1466 0x83410f8828803f 0x18600188d51036))))) (q (q (q (q (w 0x682031c0710329 0x2ddc46c4067842e 0x1d60e6888480d7 0xba045c56b02f1) (w 0x23aa017c1f70422 0x11a01cc8f70072 0x286a023c22513de 0xd34028408f816a)) (q (w 0x24e275872680a3 0x76204ac21715d1 0x112030c00300c2 0x225400c85630c26) (w 0x220c593808b02f2 0x1160078003002e 0x362c734816d1755 0x39bc03085ed069a))) (q (q (w 0x2a6400180450136 0x10c022c00f102a 0xe3c09e83c88087 0x162c03480d904aa) (w 0x3241a6800f00b2 0xf42af818e812f 0x25c0f381810792 0x243a01ec00f0192)) (q (w 0x1f8c3da893704d6 0x31ac00c40979a9e 0x2a6405d409d8196 0x169c04e40a7902a) (w 0x1ed404b85ed014e 0x114021803d1a9e 0x7b4002403d801e 0x1ee2002c00b03ca)))) (q (q (q (w 0x18dc04480b7176a 0x2a646a087910d2e 0x141a6800b102a 0xf40f280610f76) (w 0x1f2002c00f008a 0x1400788150f0a 0x38043338c96807b 0x23dc47a88af0e66)) (q (w 0x10c45e89368087 0x322c0948005007a 0x16451a88150f0a 0x2ffa022c003001e) (w 0x1d2c12e8e0107be 0x10c022807d869a 0x162c51a8003007a 0x4a440a878500b2))) (q (q (w 0xf6002800f1916 0x28d4001804311a9 0x4a440a878500b2 0x10e002800f1916) (w 0x5bc34783671761 0x54c0a589650a92 0x1ec12e8b130c2e 0x3ca438988e311ca)) (q (w 0x1e1402c8a3511be 0x1400788151532 0xe6c00f40458086 0x28d46a78767126e) (w 0x1400780590b16 0x26c022807d0086 0x1642c58a35007a 0x3882002c043000a)))))) (q (q (q (q (q (w 0x2dc0f282031492 0x147201ec637003f 0x2c340df8537025e 0x1046e740438b7a) (w 0xc5c44182e911b6 0x353c00188d5002e 0x235447288bd11ca 0x11603080418006)) (q (w 0x1ee39182bd18e1 0x261430f86a106da 0x22a446d8d6f07ca 0xc2400588df113a) (w 0x235410288e5008a 0x3c0018d4f0ffa 0x20f2020c0410136 0x11600188f1038a))) (q (q (w 0x1143f780051079 0x141a44045800a 0x123429684ec80fb 0x31ac6368d6f130a) (w 0xf2c03e80191c0e 0x38e44fc84e1058a 0x10402288b711ee 0x353c3fe87b50ece)) (q (w 0x4f402440458006 0x7c3dd81e111d6 0x7940018017110a 0x2c9c0f440498136) (w 0x7c0ef407d8136 0x5c01e807c803f 0x13a04bc0450006 0x22540468db903da)))) (q (q (q (w 0x7940018017012e 0x1f444a404f808a 0xe04293854c812f 0x1743fc8ec50d4e) (w 0xbfc2108bd11aaa 0x34ec423839d072a 0x380439c856b14de 0x974016861312f2)) (q (w 0x353c3fe88a111e2 0x1e9c02c858b146a 0xa5440a87851a82 0xb41cd81e8805b) (w 0x13c04d8003000a 0x3c022804b0082 0xb61f08e00800b 0x1449788f70052))) (q (q (w 0x26c025804f012e 0x16451a804503ca 0x3c00180170082 0x8545fd8d9a800b) (w 0x2354007807100ce 0xc00b8885000a 0x1a6445781908083 0x31b44c480190ac6)) (q (w 0x4f41e488eb09a6 0x353c3da834d1a06 0x1e1402c858b11aa 0xc00788151532) (w 0x1d46c981b4808b 0x6344c4404f8006 0x11402788eb09a6 0x20ac46a8017110a))))) (q (q (q (q (w 0x3c02c858b0082 0x11600180050cba 0x4f416683c911d5 0xbc4258e770af6) (w 0x162c020882b008a 0x5c442865d00b2 0xc46a834d000a 0xc00b8885007a)) (q (w 0x134c03a88ea8083 0x19c017882b1b26 0xfc1c6402f910a 0x2fec4258ee3164a) (w 0x1243e38a4d005e 0x1646a0858b0f4e 0x1041a480190ad6 0x202017c003002e))) (q (q (w 0x20543c28059146a 0x23d401788d5000a 0xd2401fc003001e 0x20ac0448c748083) (w 0x3804048873905f2 0x187462184cb052a 0x643e38c6b0b4e 0x235432e82110082)) (q (w 0x35044f68017110a 0x23d40178059146a 0xc01f800f000a 0x40c24c85a0807f) (w 0xbe44158089042e 0xa5470080910e72 0x31ac2d38d930996 0xfc02080190f8e)))) (q (q (q (w 0x5c44288d50cba 0x16451a8d4113da 0x3c00288f5005e 0xcc393403f8006) (w 0x23ac019cd2909d6 0x20ac10787210146 0x34ec17c808901ae 0x228412e8e010e72)) (q (w 0x2c0f28295110a 0x162c51a81ad0136 0xe0416f404180b2 0xcc47587b71dde) (w 0x380439c82f90112 0x841a088f5052a 0x15ac0208d6d10d2 0xfc0f2800b0136))) (q (q (w 0x235400b888502d6 0x16451a8d410f4e 0x3c00288f5005e 0xe4c01540218006) (w 0x8442580590b16 0x2ce2010c003005e 0x1b942cc83e709b2 0xd1441488670622)) (q (w 0x15dc4e881bb1546 0x95446d8dcf0ae6 0xbe416282150b6a 0x27e40d987670b16) (w 0x8432e8d4f00b2 0x237c44e800f000a 0xc00b88831152 0x15ac0aa402b80c2))))))) (q (q (q (q (q (q (w 0xbe436e85b50e0e 0x5c5a389f9079a 0x162c4e880250006 0x141a689b900b2) (w 0x2d42cf88f2804b 0x13ec08980250136 0x1a942f682590d1e 0x223c43e88930d3a)) (q (w 0x205454c8b271372 0x1402c858b13a2 0x840018017001e 0x5da017c02b069a) (w 0xbc1058bdd0af6 0x5c59380050042 0xbe410a402f8006 0x3c4e889f904aa))) (q (q (w 0x1642c580210cba 0xf4002802b069a 0x20f2015c02f0006 0xbe593872b0ad6) (w 0x2e3433e84cb18d9 0x1ed417c821502fe 0x19740078d4f13f2 0x1401583490032)) (q (w 0x15ac2da40338042 0xe6c00289f905f2 0xf61a480210032 0x13e432f86351cd1) (w 0x2c94308867d0996 0x15ac03880631c5a 0x26c5938ab5016a 0xcc0f2801f0096)))) (q (q (q (w 0x140018017001e 0x15ec012401f8056 0x1d8c681810f0b6a 0x1642c5888f10fa) (w 0xbe444181b30796 0x224c593835f0602 0x3c0018017000a 0x412012c021003e)) (q (w 0x13439c821d0112 0x1cac3f584f91942 0x217c17c80250d62 0x27c43fd835f1042) (w 0x220c14a8b270042 0x7c4498d4f0ece 0x3c0018017000a 0x2d42b5801c804b))) (q (q (w 0x1459380250136 0x3952001c003002e 0x227446f872304ba 0x162c1cd81b30a72) (w 0x27e418082fb00b2 0x5e0d68021003e 0x16640b782a71749 0xd143728619004e)) (q (w 0x219c389862f0222 0x227446f88e31e52 0x9745ff838d13a2 0xe6c0028663001e) (w 0x20543c280590b16 0xc0417d8c8b0252 0x8400f801713f2 0x10540494017807a))))) (q (q (q (q (w 0x834589806b1052 0x26c00280511e52 0xbec5fe4005801e 0x4440a986df02de) (w 0x186c4e8838d06ce 0x236c6b7825d130a 0x1ff41cd889d11be 0x7602c858b1a9e)) (q (w 0x26c0f286bd0051 0x26c2b58d4f0ffa 0x12c02c8a35005a 0x20543c28005003a) (w 0x12c04d800b0006 0xe6c00f800f002e 0x334c59640038042 0x3e66f8e9c800b))) (q (q (w 0xa00bc3b10005 0xf1c001401d824e 0x864688002803f 0xf1c00181c10789) (w 0x2e6c30140258006 0x302c1e285bd161a 0xd4c00140298006 0xb615480028057)) (q (w 0xa019c2b10005 0x170c001403d80da 0x1061e18002807f 0xa022c3c50005) (w 0x5c14d404982b2 0x13e5e28002809b 0xa028c62b0005 0x2f34001405d9592)))) (q (q (q (w 0x19e5e7800280c3 0xa035c0171aa5 0x674001406d9c56 0x206070800280eb) (w 0xa048c0ed0005 0x245c00140938372 0x27665a8002812f 0xa051c0170dbd)) (q (w 0x7ac00140a78396 0x2b610080028153 0xa057c1f10005 0x61c00140b783e6) (w 0x600080028177 0x221a001c2070005 0x5c01140bd802e 0x4600b80108047))) (q (q (w 0x69200bc01700f5 0x1774367407b82e6 0x16f45058b0d18fe 0xf6404540c1808a) (w 0x5a40e8408b8032 0xd24056808a818b 0x30400f408b804a 0x7400580ad1b22)) (q (w 0x3642060c08b004a 0x22c00580ad0052 0x722045c01f0182 0x15ac76f40c19db6) (w 0x12e402a40c98032 0x1e4c2a08561097e 0x19c2cf8aa5039e 0x2dc5eb81250056)))))) (q (q (q (q (q (w 0xf402280490116 0xd744d3825080ab 0x11402a80c70012 0x2cc08140b78116) (w 0x2ce411389ff0996 0x21c2d3824f144a 0x16e412885530aba 0x92402880291146)) (q (w 0x2a941ae83730306 0x1ed402480090d22 0x1a3c457803d1a9e 0x2a9427d88151532) (w 0x241ae8183016e 0xf404580bb00aa 0xa602283410092 0x1d406085d71549))) (q (q (w 0x1240228029007e 0xa600f808b007a 0x2a9420d84fb1101 0x29c0a880631c5a) (w 0x36ec6c88ab50336 0x79404d801d01fa 0x6200ec08b0052 0x140420a842b0256)) (q (w 0x1d406380c5165a 0xf401080a9015e 0x2bc06280748053 0xa201fc021156a) (w 0x7c012803f003a 0x2c475680ce8053 0x23bc45088850b5e 0x1644d488f111d6)))) (q (q (q (w 0x35043c88d4f0f6a 0x1fc10c403f825a 0x208c4198835105e 0x16406285010736) (w 0xba407b8d4f0f6a 0x4b40578075007e 0x32201fcd4f0042 0x2845698019101a)) (q (w 0x24441a483fd1d5a 0x22dc4978895124e 0x26a4012801d007e 0x1e9c6a787b500b2) (w 0x240201fc0291a82 0x12c7168e6903fe 0x74010803f0136 0x7c01e8029004a))) (q (q (w 0xa61a08044804b 0x8ec03d847f1475 0x1d5432880930122 0x7401280bb007a) (w 0x19141458ba4807b 0xfe03c80e5003e 0x9401e81330042 0x1561f180e48093)) (q (w 0x19143e887d50bfd 0x23d41ff8ba508b2 0xbe402a80e880f3 0x1e41cd89f90e56) (w 0x15600f828b0f26 0x15203cc28b003d 0x156012803d0092 0x1d203dc39b0411))))) (q (q (q (q (w 0x2a1c04480050182 0x6412281510692 0x2a400e80550692 0x16012803d0092) (w 0x140f280fd1569 0x23ba002c02500c6 0x132024c01d0092 0xff405081210586)) (q (w 0x22bc22f8f191c8a 0x26a402488eb11ea 0x7436983ad00b2 0x1caa024c03d000a) (w 0x3943228ba501d2 0x1241cd801f0516 0xfe01e8025007e 0xbe409989f90091))) (q (q (w 0xa9a01fc025007e 0x42416187db0502 0x2b4c22f8ead0c5a 0x22344448a791c8a) (w 0xeb401f888f1126 0x746a786d30f6a 0xf400280250cc6 0xd240838018807f)) (q (w 0x841a48019048a 0x2ba01fc005007e 0x5443d381b71656 0x1c40538d410996) (w 0x36ec55a8e2d0c6a 0x26c02580fd1cd2 0xf4002803f03ca 0x1e4a002c01d004a)))) (q (q (q (w 0x31e2000c0050002 0x71c0f18bfb0052 0xc00080af0186 0x1bdc47a4001800a) (w 0xd741b883f08007 0x76132838e800b 0x9659c88c51311 0x131401ec0891611)) (q (w 0x2d6411080250996 0x1b4c50980ad0016 0x45459d403f8002 0x2b41458001007e) (w 0x40201fc0670012 0x128c1f88025050a 0x2c5ac82210666 0x30645844025815a))) (q (q (w 0x34c01286d31426 0x18e432b8067007e 0x128430082d10282 0x34004828b0002) (w 0x7c02288b106ba 0x3c6c19a8052804b 0x1e4c01d83091012 0x16425086450c72)) (q (w 0xd0402d8d4f0fc6 0x23046458add008a 0x202201fc0250002 0x401f88f70f52) (w 0x5441bb403f804a 0x27d4022807d0682 0x26c0008025102a 0x38e46964049807e)))))))) (q (q (q (q (q (q (q (w 0x124025c89504ba 0x20544fa803f0136 0x37a012c0250002 0x9601284a105a2) (w 0x23da01fc8091d11 0x8c0e940498f52 0x18343e6866a8047 0x1ce4309825d0112)) (q (w 0x1b4c4c98d4f0fc6 0x2a1a024c6450092 0x9400f40238046 0x211c3418978804b) (w 0x54412e8613071e 0x27d46a787fd110a 0x102026c001102a 0x2fe403540538682))) (q (q (w 0xd6c39c40558582 0xe3c1a080410516 0x35043d3809b02a2 0x39a412e881513ea) (w 0x36ec0058d910086 0x1e44b2404383ca 0x284c4808043110a 0x502021c25d0da6)) (q (w 0x13d41ae88bf001a 0x16e00f80451286 0x94031c6510941 0xd14352869880cf) (w 0x20c0a3814d02de 0x97430d89950452 0x228447888f50e66 0x1ae3698993110a)))) (q (q (q (w 0x146a038c25d0001 0x24ac4f289d1069e 0x132445240759166 0x10542fb84590452) (w 0x17b44ca842501ea 0x26b404480a500ea 0x39543698a130e72 0x5ba03ac81513ea)) (q (w 0x53418084250bee 0x2a1c5198023028e 0x27d472a8d410dda 0x27e203ec22f102a) (w 0x1d603a807d05ba 0x1282038c00100e2 0x14a03ecba50c8a 0x97403e83890516))) (q (q (w 0x1ac0388893164e 0x16c033881513ea 0x8a012c001004a 0x284c6a086ed037a) (w 0x8b401240238da6 0x3ec5db8588804b 0xbe40c283f305ca 0x8e414580ad07e2)) (q (w 0x17402280330056 0x1b4c5098025003e 0x124364402b8002 0xfc56381350d5a) (w 0x224000874d05ba 0xcc03c8bfc8067 0x974012802b0bbe 0x8e00086270046))))) (q (q (q (q (w 0x6402588bd0099 0x440a89f50046 0x1544b240238056 0xc244a889b3072e) (w 0x223c44a888504ba 0xd84015802310fa 0x284c6a78767004a 0x8e31380010da6)) (q (w 0x8c02283751b4d 0xdd46474023804a 0x8e0118025008a 0x37f2015c05d07e1) (w 0x9c0b7403380f2 0x27441c68229069e 0x223c4498b27132a 0x1ac180807510fa))) (q (q (w 0x97401982f90056 0x20544fa802506c2 0x502011c0010046 0x1b2c020837b170e) (w 0x2b405a8a1b15c6 0x2c012824d0002 0x10c00040258046 0x8c00580ad004a)) (q (w 0x9604480368047 0x1b2013c0b50d95 0x3092015c1df0156 0x78a019c8eb1b26) (w 0xde00080cd17ae 0x7c04e828b0049 0xdc02240258612 0xcc47b40378046)))) (q (q (q (w 0x78c04a81de8067 0x9340a0403f8156 0x106022801f06ba 0x13a021c33111ed) (w 0x27b4698404983ca 0x78c6a085a702ba 0x1cc03786a90b42 0x12e011806d003e)) (q (w 0xcc6e18aa31dd9 0x8c40488eb11ee 0x40258d4113da 0x262401f8bb48067) (w 0xe44168e070efe 0x8c00080330032 0x2fec79089748067 0x1ed401b8e1b1dc6))) (q (q (w 0x8c6768c6d0ad6 0x258400d4037801a 0x288c09d87670ed2 0x6e184856b17f6) (w 0x3470d80cd14e5 0x23400d80368073 0x6e00080230072 0x6c00c882d0075)) (q (w 0x8c0008033011a 0x327c5fd841c8037 0x4f40b1815b0032 0x23dc676833103c6) (w 0x400d88090012 0xec000401b8046 0x212c70d82d88067 0x1b46a0805713da)))))) (q (q (q (q (q (w 0x15ac00d802300d2 0xb6201bc0330032 0x27b4425813d023a 0x23bc6a080570f2e) (w 0xcc00c856b006e 0x14fa019c01b0046 0x37fc09e815d17f6 0x1b4012808c806f)) (q (w 0x8c0008037004b 0x38e201bc0330036 0xfc3a6835f117a 0x40198037004a) (w 0xa43cd40258046 0x398c0ad801917f6 0x400d80251cc2 0x26d42f2401b8046))) (q (q (w 0x966a089ed13a6 0x1aa200dc22d0035 0x1b4039806f06de 0x213a019c023003e) (w 0x2162009c25d0026 0xe3478b83991c8a 0x1642c5801304ba 0x112009cc8b0252)) (q (w 0x25c036403797ae 0x4f40ae80128073 0xa2c037800303c6 0x8c000801f00da) (w 0xcc64581290072 0x8442b58bc88007 0xfc0f181df02ce 0x8c00f806d00de)))) (q (q (q (w 0xe00180190066 0x2574009c141003d 0x2f8407980f1199a 0x5840f1800d019a) (w 0x8c001801b0f26 0x9240a240038002 0x192c00088bf00c6 0x1e4c011801f005a)) (q (w 0x4020801b0006 0xe0018009000e 0x2e403b84e70b01 0xe4000806103c6) (w 0x3c011801b0006 0x3e00d80030046 0x37fc039855f0991 0x250c00f81410312))) (q (q (w 0x6c00180230002 0x12ac5ea402d801e 0x640018037003e 0x250c009402d805a) (w 0x8c000802d1bfe 0xe007801b0006 0xc00380090081 0xe1168001001e)) (q (w 0x35b471081f50dad 0x7740ef80350172 0x38da007c1e50e3a 0x11400f80050516) (w 0x332002c0030002 0x5845f081e30436 0x8c0008005001a 0x1600180ad0006))))) (q (q (q (q (w 0x1441f8818506b9 0x4004864b008a 0x360018023000a 0x194402286950d91) (w 0x1c0008041001a 0xc05680050012 0x2fc0398b82800b 0x1e00f82371bfe)) (q (w 0xa2c003803d0139 0x28d40028023003e 0x2d8c731800100b2 0x2b400280030046) (w 0x161a480038006 0x77a003c01100b1 0xd0424540098086 0x1642c58001008a))) (q (q (w 0x463288046801b 0x82006cbfb0019 0x3600680138006 0x1e00180070001) (w 0xc478825d0061 0x445e80010c4e 0x38e405e80188037 0xc44a88f70692)) (q (w 0x1a00dc01b0002 0x1e002801902a2 0x2c9c00880050031 0x4600d8007110a) (w 0x6e47b86131d2d 0x38b46768e3f146d 0x53c44f84fb08b2 0x542de859f1816)))) (q (q (q (w 0x26c2b58ab50016 0x5600880031b22 0x28c4d4819f03ad 0x94c305801d0f9e) (w 0xe541ce8d550f8a 0xaec2938c1e803b 0x1cdc4b087a312f2 0x1cf417384db09ae)) (q (w 0x2bcc001801d05fe 0x15ac000825d0c26 0x299c60f401d82a2 0x146c12985050c16) (w 0xc6aa823f0f8a 0x9745798395073a 0x26b2010c1510002 0x19c4161848f05da))) (q (q (w 0x8417f8ef71902 0x184c00e809f0132 0x39a4000856b02a2 0x189c45088f1002a) (w 0x4404789010136 0x19200ac01103f2 0x28d417389ad00be 0x201c0a9814b0836)) (q (w 0x184c6b78af31316 0x2c9c184856b04ba 0x240400a887d110a 0x2ad406a8001011e) (w 0xba008c0110136 0xe3a003c003000e 0x27d40a8825d0052 0x1c04d8001102a))))))) (q (q (q (q (w 0x187c1b68016802b 0x36440d689011cfe 0x1d9c442888f10fa 0x2c944c286a11a9e) (w 0x15ac0088001164e 0x9c003809b002a 0x15ac59389850d42 0x1e003809b002a)) (q (w 0x1a4040815b1cc1 0x30fc01f877e8023 0xc00840158286 0x13444f94011801a) (w 0xfc0ef8a750112 0x386c61f82170002 0x6a00bc019001a 0x13a00dc8eb04ba))) (q (q (w 0x6a00ec00d0422 0x386c015401b9012 0x1c0068217187e 0x6e000801b0043) (w 0x1d3447b87df1055 0x1a0426f854a8047 0x4401181d5004a 0x74010874d0036)) (q (w 0x52008c001000e 0x5600680030692 0x540048309002d 0x2924007800b0002) (w 0x1c006801103ca 0x2ed45ce89f28013 0x3c004874d1cd6 0x400881e50136)))) (q (q (w 0x29746364009800e 0x20ac47584d30b8e 0x84002801900f6 0x2c0c74e40058002) (w 0x1400e80851436 0x7a005c0070012 0xc1a4865d0346 0x24002800b0002)) (w 0x980070092 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h27 h31 h48 h51 h55 h59 h60 h61 h77 h91 h94 h95 h97 h112 h123 h124 h125 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u115 := (R u51 Z2594 51)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,Z791,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z288,Z3963,Z288,Z288⟩,(R u82 Z1008 82),(R Z1901 u97 97),Z2912⟩,⟨⟨Z402,Z4093,Z402,Z402⟩,Z1187,Z2074,Z3399⟩,⟨Z607,(R u27 Z1344 27),(R (R Z2270 u112 112) u124 124),Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3897,(R u1 Z100 1),(R u1 Z100 1)⟩,Z817,(R u51 Z1766 51),Z2692⟩,⟨⟨Z318,Z3987,Z318,Z318⟩,Z1051,(R u98 Z1948 98),Z2965⟩,⟨⟨(R u65 Z446 65),Z4125,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,Z2117,Z3469⟩,⟨Z632,Z1406,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3718⟩⟩,⟨⟨⟨Z139,Z3919,Z139,Z139⟩,(R u82 Z901 82),(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z342,Z4019,Z342,Z342⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨(R u27 Z518 27),Z1235,Z2166,Z3546⟩,⟨(R (R Z721 u77 77) u94 94),(R (R Z1473 u31 31) u61 61),(R u126 Z2375 126),Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3941,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u51 (R u27 Z937 27) 51),Z1867,Z2802⟩,⟨⟨Z376,Z4058,Z376,Z376⟩,Z1141,Z2034,Z3325⟩,⟨Z551,Z1288,(R Z2218 u111 111),Z3602⟩,⟨(R (R Z775 u95 95) u111 111),Z1620,(R (R u48 Z2456 48) u64 64),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u48 Z795 48),(R u98 Z1735 98),(R (R (R u51 Z2615 51) u55 55) u59 59)⟩,⟨⟨Z300,Z3969,Z300,Z300⟩,Z1021,(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,Z1191,Z2086,Z3428⟩,⟨Z615,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2281,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z827 u112 112),Z1781,Z2710⟩,⟨⟨Z323,Z3995,Z323,Z323⟩,Z1058,Z1959,(R u126 Z2997 126)⟩,⟨⟨Z460,Z4130,Z460,Z460⟩,Z1217,(R u34 Z2128 34),Z3495⟩,⟨Z638,Z1437,(R u48 Z2330 48),Z3724⟩⟩,⟨⟨⟨Z176,Z3924,Z176,Z176⟩,(R u82 Z907 82),(R u98 Z1829 98),Z2757⟩,⟨⟨Z346,Z4024,Z346,Z346⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z525,Z1245,Z2185,Z3572⟩,⟨Z725,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3787⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3946,(R u65 Z221 65),(R u65 Z221 65)⟩,Z970,Z1877,Z2878⟩,⟨⟨Z380,Z4065,Z380,Z380⟩,(R (R Z1155 u31 31) u55 55),Z2044,Z3333⟩,⟨(R Z564 u91 91),(R u18 Z1299 18),(R u48 Z2228 48),Z3616⟩,⟨Z779,(R (R Z1630 u31 31) u64 64),(R (R u48 Z2461 48) u64 64),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,(R u98 Z1742 98),Z2647⟩,⟨⟨Z306,Z3974,Z306,Z306⟩,Z1032,(R u34 Z1922 34),(R u123 Z2940 123)⟩,⟨⟨(R u1 Z420 1),Z4110,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,Z2094,Z3445⟩,⟨Z620,Z1394,(R Z2297 u61 61),Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3907,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),Z1799,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z331,Z4004,Z331,Z331⟩,Z1069,(R Z1979 u55 55),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z489,Z4146,Z489,Z489⟩,Z1224,(R u34 Z2137 34),Z3524⟩,⟨Z681,Z1447,(R u48 Z2344 48),Z3745⟩⟩,⟨⟨⟨Z187,Z3929,Z187,Z187⟩,(R u82 Z914 82),(R u98 Z1839 98),(R u126 Z2781 126)⟩,⟨⟨Z351,Z4030,Z351,Z351⟩,(R u82 Z1109 82),(R u48 Z2019 48),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨(R u27 Z531 27),Z1260,(R Z2196 u59 59),Z3578⟩,⟨(R Z747 u31 31),Z1506,(R u63 Z2398 63),Z3801⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3951,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z983 18),Z1887,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z387,Z4071,Z387,Z387⟩,(R (R Z1177 u95 95) u119 119),(R Z2058 u112 112),Z3341⟩,⟨Z584,(R u82 Z1316 82),(R u60 Z2233 60),Z3620⟩,⟨Z783,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2537 u97 97) u115 115),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,Z809,(R u51 Z1754 51),(R u60 (R u51 Z2655 51) 60)⟩,⟨⟨Z314,Z3981,Z314,Z314⟩,Z1043,(R u98 Z1938 98),(R u123 Z2952 123)⟩,⟨⟨(R u1 Z426 1),Z4117,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1208,Z2109,Z3463⟩,⟨Z626,(R u27 Z1400 27),Z2307,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3913,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2736⟩,⟨⟨Z335,Z4010,Z335,Z335⟩,Z1074,Z1985,(R u60 Z3087 60)⟩,⟨⟨(R Z509 u66 66),Z4159,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1228,(R u98 Z2154 98),Z3540⟩,⟨Z715,Z1464,(R u126 Z2363 126),Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3935,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u51 (R u27 Z926 27) 51),Z1852,(R u126 Z2788 126)⟩,⟨⟨Z362,Z4053,Z362,Z362⟩,(R Z1126 u94 94),(R u48 Z2026 48),Z3319⟩,⟨Z542,Z1280,(R u123 Z2210 123),Z3595⟩,⟨(R (R Z771 u77 77) u95 95),(R Z1525 u62 62),(R u48 Z2446 48),Z3810⟩⟩,⟨⟨⟨Z275,Z3957,Z275,Z275⟩,(R u82 Z998 82),Z1894,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z392,Z4076,Z392,Z392⟩,Z1182,(R Z2063 u112 112),Z3384⟩,⟨Z594,(R u82 Z1329 82),(R u48 Z2241 48),Z3637⟩,⟨(R u48 Z787 48),(R (R Z1658 u94 94) u128 128),(R u34 (R u18 Z2560 18) 34),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u48 Z792 48),(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z293,Z3965,Z293,Z293⟩,(R u82 Z1009 82),(R Z1903 u97 97),Z2921⟩,⟨⟨Z403,Z4095,Z403,Z403⟩,Z1188,Z2076,Z3412⟩,⟨Z612,(R u27 Z1349 27),(R (R Z2274 u112 112) u124 124),Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3898,(R u1 Z101 1),(R u1 Z101 1)⟩,Z820,Z1768,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z319,Z3988,Z319,Z319⟩,Z1052,(R u98 Z1950 98),(R u60 Z2968 60)⟩,⟨⟨(R u65 Z447 65),Z4126,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R u34 Z2119 34),Z3488⟩,⟨Z633,Z1411,(R (R Z2327 u77 77) u125 125),Z3719⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R u82 Z902 82),(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z343,Z4020,Z343,Z343⟩,(R u18 Z1083 18),(R Z2006 u111 111),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨Z519,(R u27 Z1236 27),Z2170,Z3553⟩,⟨(R (R Z722 u77 77) u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2377 u112 112),Z3773⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3942,(R u1 Z211 1),(R u1 Z211 1)⟩,Z949,Z1868,Z2859⟩,⟨⟨Z377,Z4060,Z377,Z377⟩,(R (R Z1151 u31 31) u55 55),Z2040,Z3327⟩,⟨Z556,(R u18 Z1290 18),Z2223,Z3603⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),Z1623,(R (R u48 Z2458 48) u64 64),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u48 Z796 48),(R u98 Z1736 98),(R (R (R u51 Z2616 51) u55 55) u59 59)⟩,⟨⟨Z302,Z3970,Z302,Z302⟩,Z1023,(R u34 Z1912 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4106,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,Z2088,Z3432⟩,⟨Z616,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2283,Z3680⟩⟩,⟨⟨⟨Z113,Z3903,Z113,Z113⟩,(R Z829 u112 112),Z1790,Z2719⟩,⟨⟨Z328,Z3996,Z328,Z328⟩,Z1063,Z1962,(R u126 Z2998 126)⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,Z1218,(R u34 Z2131 34),Z3496⟩,⟨Z643,(R (R Z1442 u91 91) u124 124),(R u48 Z2331 48),Z3733⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,(R u82 Z909 82),(R u98 Z1836 98),Z2763⟩,⟨⟨Z347,Z4026,Z347,Z347⟩,(R u18 Z1094 18),Z2011,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨(R u27 Z528 27),(R u27 Z1247 27),(R Z2191 u59 59),Z3574⟩,⟨Z726,Z1501,(R u63 (R u48 Z2392 48) 63),Z3789⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3947,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z971 18),Z1880,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z382,Z4067,Z382,Z382⟩,Z1158,Z2047,Z3335⟩,⟨Z565,(R u18 Z1303 18),(R u60 (R u48 Z2229 48) 60),Z3617⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),Z2488,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3882,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z805,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 (R u51 Z2652 51) 60)⟩,⟨⟨Z308,Z3976,Z308,Z308⟩,Z1037,(R u98 Z1932 98),(R u123 Z2941 123)⟩,⟨⟨(R u1 Z421 1),Z4111,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,Z2096,Z3456⟩,⟨Z621,(R u27 Z1395 27),(R Z2299 u61 61),Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z332,Z4007,Z332,Z332⟩,Z1070,(R Z1982 u55 55),(R (R u123 (R (R Z3068 u91 91) u115 115) 123) u124 124)⟩,⟨⟨Z492,Z4147,Z492,Z492⟩,Z1225,(R u98 Z2148 98),Z3536⟩,⟨Z695,Z1452,(R Z2354 u62 62),Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3930,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2782⟩,⟨⟨Z352,Z4031,Z352,Z352⟩,(R u82 Z1114 82),(R u48 Z2020 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u27 Z532 27),Z1267,(R u123 Z2199 123),Z3579⟩,⟨(R Z748 u31 31),Z1508,(R u63 Z2399 63),Z3803⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3953,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z985 18),Z1888,(R Z2885 u64 64)⟩,⟨⟨Z388,Z4072,Z388,Z388⟩,(R (R Z1179 u95 95) u119 119),(R Z2059 u112 112),Z3349⟩,⟨Z588,(R u82 Z1322 82),(R u60 (R u48 Z2235 48) 60),Z3632⟩,⟨(R u48 Z784 48),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2538 u97 97) u115 115),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,Z811,(R u51 Z1763 51),(R u60 (R u51 Z2656 51) 60)⟩,⟨⟨Z315,Z3982,Z315,Z315⟩,Z1044,(R u98 Z1942 98),(R u123 Z2953 123)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,(R Z2112 u97 97),Z3464⟩,⟨Z628,(R u60 (R u27 Z1401 27) 60),(R (R Z2323 u111 111) u125 125),Z3704⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3914,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2745⟩,⟨⟨Z336,Z4011,Z336,Z336⟩,Z1075,Z1988,(R u60 Z3091 60)⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1229,(R u98 Z2157 98),Z3542⟩,⟨(R (R Z718 u77 77) u94 94),(R (R Z1469 u31 31) u61 61),Z2364,Z3762⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3936,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u27 Z934 27),Z1854,(R u126 Z2793 126)⟩,⟨⟨Z363,Z4054,Z363,Z363⟩,Z1129,(R u48 Z2028 48),Z3321⟩,⟨Z543,(R Z1283 u91 91),Z2211,Z3596⟩,⟨(R (R Z772 u77 77) u111 111),(R Z1526 u62 62),(R u48 Z2448 48),Z3813⟩⟩,⟨⟨⟨Z281,Z3958,Z281,Z281⟩,(R u82 Z999 82),Z1898,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z399,Z4079,Z399,Z399⟩,Z1184,Z2064,Z3385⟩,⟨Z595,(R u82 Z1334 82),(R u60 (R u48 Z2242 48) 60),Z3639⟩,⟨Z788,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3863,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u48 Z793 48),(R u34 Z1723 34),(R u51 Z2598 51)⟩,⟨⟨(R Z296 u66 66),Z3966,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1010 82),(R u34 Z1906 34),Z2922⟩,⟨⟨Z404,Z4097,Z404,Z404⟩,Z1189,Z2077,Z3417⟩,⟨Z613,(R u27 Z1355 27),(R (R Z2275 u112 112) u124 124),Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3899,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z825 u112 112),Z1777,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z320,Z3993,Z320,Z320⟩,Z1053,Z1955,(R u60 Z2969 60)⟩,⟨⟨(R u65 Z452 65),Z4128,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1215,(R u34 Z2122 34),Z3489⟩,⟨Z634,(R u60 Z1413 60),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3721⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3921,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z903 82),(R u98 Z1827 98),Z2753⟩,⟨⟨Z344,Z4022,Z344,Z344⟩,(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),(R u126 Z3220 126)⟩,⟨(R u27 Z522 27),(R u27 Z1239 27),Z2174,Z3559⟩,⟨(R Z723 u94 94),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3774⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3943,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z965 u91 91) u115 115),Z1872,Z2871⟩,⟨⟨Z378,Z4061,Z378,Z378⟩,(R (R Z1153 u31 31) u55 55),Z2041,Z3328⟩,⟨(R Z559 u91 91),(R u18 Z1293 18),(R u48 Z2224 48),Z3613⟩,⟨Z777,(R (R Z1628 u31 31) u64 64),(R (R u48 Z2459 48) u64 64),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u48 Z797 48),(R u98 Z1739 98),(R (R (R u51 Z2619 51) u55 55) u59 59)⟩,⟨⟨Z303,Z3971,Z303,Z303⟩,Z1025,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4107,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,Z2089,Z3437⟩,⟨Z617,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2285,Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3904,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1795 u97 97) u115 115),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z329,Z3997,Z329,Z329⟩,Z1064,Z1965,(R u126 Z3010 126)⟩,⟨⟨(R Z484 u2 2),Z4144,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1222,(R u34 Z2134 34),Z3517⟩,⟨Z671,(R (R Z1443 u91 91) u124 124),(R u48 Z2333 48),Z3735⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,(R u82 Z910 82),(R u98 Z1837 98),(R Z2778 u62 62)⟩,⟨⟨Z349,Z4027,Z349,Z349⟩,(R u18 Z1095 18),(R u48 Z2013 48),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨(R u27 Z529 27),(R u27 Z1248 27),(R Z2193 u59 59),Z3575⟩,⟨Z729,Z1502,(R u63 Z2394 63),Z3791⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3949,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z972 18),Z1881,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z383,Z4068,Z383,Z383⟩,Z1167,Z2053,Z3337⟩,⟨Z574,(R u18 Z1306 18),(R u48 Z2230 48),Z3618⟩,⟨(R u48 Z781 48),Z1649,(R u51 Z2499 51),Z3832⟩⟩⟩,⟨⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z806,Z1746,(R u51 Z2653 51)⟩,⟨⟨Z309,Z3977,Z309,Z309⟩,Z1038,(R u98 Z1936 98),(R u123 Z2942 123)⟩,⟨⟨(R u1 Z423 1),Z4114,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,Z2102,Z3460⟩,⟨Z622,(R u60 (R u27 Z1398 27) 60),(R Z2300 u61 61),Z3690⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3910,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2732⟩,⟨⟨Z333,Z4008,Z333,Z333⟩,Z1071,(R Z1983 u55 55),(R u60 Z3085 60)⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,Z1226,(R u98 Z2151 98),Z3538⟩,⟨Z697,Z1453,(R u126 Z2361 126),Z3758⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3932,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R u98 Z1841 98),Z2783⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,(R u82 Z1115 82),Z2021,Z3317⟩,⟨Z534,Z1268,(R u123 Z2204 123),Z3589⟩,⟨(R Z749 u31 31),Z1512,(R u63 Z2401 63),Z3805⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3954,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u18 Z986 18),Z1892,Z2901⟩,⟨⟨Z389,Z4074,Z389,Z389⟩,(R (R Z1180 u95 95) u119 119),(R Z2061 u112 112),Z3359⟩,⟨Z590,(R u82 Z1323 82),(R u48 Z2236 48),Z3633⟩,⟨Z785,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z814,Z1764,(R u60 Z2664 60)⟩,⟨⟨Z316,Z3985,Z316,Z316⟩,Z1046,(R u98 Z1943 98),(R u123 Z2954 123)⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1211,(R Z2114 u97 97),Z3465⟩,⟨Z630,(R u60 (R u27 Z1403 27) 60),(R (R Z2324 u77 77) u111 111),Z3706⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3915,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z894 18),(R u34 Z1812 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z340,Z4012,Z340,Z340⟩,Z1076,Z1991,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨Z512,Z1230,(R u98 Z2160 98),Z3543⟩,⟨(R Z719 u77 77),(R (R Z1470 u31 31) u61 61),(R u126 Z2365 126),Z3763⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3937,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u51 (R u27 Z935 27) 51),Z1855,(R u126 Z2794 126)⟩,⟨⟨Z372,Z4055,Z372,Z372⟩,Z1132,(R u48 Z2029 48),Z3323⟩,⟨Z545,(R Z1285 u91 91),(R u123 Z2212 123),Z3598⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1606,(R u48 Z2450 48),Z3816⟩⟩,⟨⟨⟨Z282,Z3961,Z282,Z282⟩,(R u82 Z1000 82),(R Z1899 u97 97),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,Z1185,Z2065,Z3392⟩,⟨Z599,(R Z1337 u94 94),Z2253,Z3641⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,Z794,(R u34 (R Z1729 u2 2) 34),(R u51 Z2604 51)⟩,⟨⟨(R Z298 u66 66),Z3967,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1011 82),(R u34 Z1910 34),Z2932⟩,⟨⟨Z405,Z4103,Z405,Z405⟩,Z1190,Z2083,Z3422⟩,⟨Z614,(R (R u27 Z1362 27) u31 31),Z2276,Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3900,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z826 u112 112),Z1779,Z2700⟩,⟨⟨Z322,Z3994,Z322,Z322⟩,Z1057,Z1958,(R Z2990 u62 62)⟩,⟨⟨(R Z455 u77 77),Z4129,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1216,(R u34 Z2125 34),Z3493⟩,⟨Z637,Z1432,Z2329,Z3722⟩⟩,⟨⟨⟨Z172,Z3922,Z172,Z172⟩,(R u82 Z906 82),(R u98 Z1828 98),Z2756⟩,⟨⟨Z345,Z4023,Z345,Z345⟩,(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u27 Z524 27),Z1242,Z2179,Z3560⟩,⟨Z724,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3784⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3945,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z967 u91 91) u115 115),Z1875,Z2872⟩,⟨⟨Z379,Z4062,Z379,Z379⟩,(R (R Z1154 u31 31) u55 55),Z2043,Z3331⟩,⟨(R Z562 u91 91),(R u18 Z1297 18),(R u60 Z2226 60),Z3614⟩,⟨Z778,(R (R Z1629 u31 31) u64 64),(R (R u48 Z2460 48) u64 64),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,Z798,(R u98 Z1740 98),(R (R (R u51 Z2620 51) u55 55) u59 59)⟩,⟨⟨Z305,Z3973,Z305,Z305⟩,Z1027,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4109,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,Z2091,Z3439⟩,⟨Z619,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2294,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3906,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1796 u97 97) u115 115),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z330,Z3998,Z330,Z330⟩,Z1065,Z1971,(R Z3015 u124 124)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,Z1223,(R u34 Z2135 34),Z3522⟩,⟨Z674,(R (R Z1444 u91 91) u124 124),(R u48 Z2342 48),Z3739⟩⟩,⟨⟨⟨Z186,Z3928,Z186,Z186⟩,(R u82 Z912 82),(R u98 Z1838 98),(R Z2779 u62 62)⟩,⟨⟨Z350,Z4029,Z350,Z350⟩,(R u82 Z1103 82),(R u48 Z2016 48),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z530,(R u27 Z1251 27),(R Z2195 u59 59),Z3577⟩,⟨Z735,Z1503,(R u63 Z2396 63),Z3792⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3950,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z981 18),Z1886,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z384,Z4069,Z384,Z384⟩,(R Z1176 u95 95),Z2056,Z3339⟩,⟨Z575,(R u18 Z1308 18),(R u60 Z2231 60),Z3619⟩,⟨Z782,(R (R Z1653 u94 94) u95 95),Z2513,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,Z808,(R u51 Z1752 51),(R u51 Z2654 51)⟩,⟨⟨Z310,Z3978,Z310,Z310⟩,Z1039,(R u98 Z1937 98),Z2948⟩,⟨⟨(R u1 Z424 1),Z4116,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1205,Z2103,Z3462⟩,⟨Z624,(R u27 Z1399 27),(R Z2302 u61 61),Z3697⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z2733⟩,⟨⟨Z334,Z4009,Z334,Z334⟩,Z1072,(R Z1984 u55 55),(R u60 Z3086 60)⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,Z1227,(R u98 Z2152 98),Z3539⟩,⟨Z710,Z1455,Z2362,Z3760⟩⟩,⟨⟨⟨Z194,Z3933,Z194,Z194⟩,(R u27 Z922 27),Z1850,(R u126 Z2787 126)⟩,⟨⟨Z361,Z4051,Z361,Z361⟩,(R u82 Z1121 82),(R u48 Z2025 48),Z3318⟩,⟨Z539,Z1271,Z2205,Z3591⟩,⟨(R Z750 u31 31),Z1514,(R u63 Z2402 63),Z3806⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3956,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z997 82),Z1893,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z391,Z4075,Z391,Z391⟩,(R (R Z1181 u95 95) u119 119),(R Z2062 u112 112),Z3372⟩,⟨Z593,(R u82 Z1328 82),(R u60 (R u48 Z2240 48) 60),Z3635⟩,⟨(R u48 Z786 48),(R (R Z1657 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,Z815,(R u51 Z1765 51),(R u60 Z2665 60)⟩,⟨⟨Z317,Z3986,Z317,Z317⟩,Z1048,(R u98 Z1944 98),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z441 65),Z4121,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1212,(R Z2115 u97 97),Z3467⟩,⟨Z631,(R u60 (R u27 Z1404 27) 60),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z341,Z4018,Z341,Z341⟩,(R u18 Z1077 18),Z1997,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨(R u27 Z515 27),Z1231,(R u98 Z2161 98),Z3545⟩,⟨(R (R Z720 u77 77) u94 94),(R (R Z1471 u31 31) u61 61),(R u126 Z2374 126),Z3764⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3940,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u51 Z936 51),Z1866,Z2795⟩,⟨⟨Z374,Z4057,Z374,Z374⟩,Z1135,(R u48 Z2031 48),Z3324⟩,⟨Z547,(R Z1287 u91 91),(R u123 Z2216 123),Z3601⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1617,(R u48 Z2453 48),Z3817⟩⟩,⟨⟨⟨Z287,Z3962,Z287,Z287⟩,(R u82 Z1007 82),(R Z1900 u97 97),(R Z2911 u128 128)⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,Z1186,Z2070,Z3397⟩,⟨Z606,(R u27 Z1343 27),Z2258,Z3642⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
