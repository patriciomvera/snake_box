import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288703019) (lf 12396576851988690042896) (lf 3350935)) (node (lf 792721505079361672) (lf 1089973376486105234) (lf 118211594469526) (lf 3473785)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 860261) (lf 14362001438)) (node (lf 10805813401) (lf 14564270279) (lf 7852499005) (lf 15704342629))) (node (node (lf 11208417415) (lf 26941189349415) (lf 102158438002440724053245970) (lf 3342663)) (node (lf 12013723795) (lf 9002857885867424759956) (lf 51133398278219) (lf 83572547584016)) (node (lf 102814874558611) (lf 103916332482716) (lf 1925227) (lf 102266258800686)) (node (lf 56628540137479) (lf 99740291233316286277107722) (lf 3449251) (lf 56628540137479))) (node (node (lf 614411) (lf 401455) (lf 5973385299) (lf 3359067)) (node (lf 47830836387863) (lf 3825655861) (lf 6241869909) (lf 10200793112)) (node (lf 121506572230797) (lf 1745097) (lf 7315726385) (lf 128655075131446)) (node (lf 3825541159) (lf 6241755211) (lf 3326241) (lf 3825541159))) (node (node (lf 2080514059) (lf 63225610002451) (lf 48934106587159) (lf 3457387)) (node (lf 118209782145159) (lf 33539064487963) (lf 6376087583) (lf 100066027552796)) (node (lf 6375612447) (lf 113812943986823) (lf 7852679221) (lf 117661569302606)) (node (lf 58827831894059) (lf 44535523139655) (lf 3440943) (lf 58827831894059)))) (node (node (node (lf 1204359) (lf 7315267629) (lf 14027448465) (lf 3473729)) (node (lf 7674638256168252833928) (lf 4094107701) (lf 5973401625) (lf 3219847)) (node (lf 1269787) (lf 4094124085) (lf 196819561537606) (lf 15704342558)) (node (lf 352291) (lf 15638077641) (lf 208914457788476) (lf 133056611369066))) (node (node (lf 84122371432583) (lf 1360113478899417126) (lf 118211795902611) (lf 3408207)) (node (lf 14161436819) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 95667175669776)) (node (lf 120409073885339) (lf 4094042145) (lf 199018785882154) (lf 119858445107246)) (node (lf 100617059377319) (lf 129207314784459) (lf 3383707) (lf 100617059377319))) (node (node (lf 11476770955) (lf 401449) (lf 7852499029) (lf 3539291)) (node (lf 47832446984211) (lf 3825655833) (lf 6241755165) (lf 102264782405656)) (node (lf 121508719730829) (lf 47834058006599) (lf 202317387923504) (lf 117660227125306)) (node (lf 12416524455) (lf 7315628109) (lf 3260709) (lf 12416524455))) (node (node (lf 5301854225) (lf 92487031319405306755432466) (lf 47834326425623) (lf 3457393)) (node (lf 963870386017198214) (lf 1414163272302936090) (lf 14832836817) (lf 117658213859356)) (node (lf 18144022470681) (lf 127008023109831) (lf 16443654324) (lf 128656685744206)) (node (lf 102816082665643) (lf 5302214727) (lf 3277107) (lf 102816082665643)))) (node (node (node (lf 188423) (lf 12685025453) (lf 1728595) (lf 3195205)) (node (lf 3422773267) (lf 12685058227) (lf 14564384969) (lf 3539325)) (node (lf 50029725442059) (lf 499765) (lf 15503777959) (lf 12482723875)) (node (lf 1482921) (lf 15638012041) (lf 3195139) (lf 1482921))) (node (node (lf 92919001391241) (lf 96768768688294) (lf 120410953375891) (lf 3162451)) (node (lf 117108525670547) (lf 100617327796375) (lf 121510733439131) (lf 113259361976336)) (node (lf 981870491076804746) (lf 175925887369248) (lf 893035) (lf 133052584837166)) (node (lf 127005875314855) (lf 129206509461643) (lf 3359007) (lf 127005875314855))) (node (node (lf 13624500363) (lf 97318457409704) (lf 14832836821) (lf 3514795)) (node (lf 47832446984199) (lf 466985) (lf 14832853149) (lf 119856968712216)) (node (lf 8117414157133615939724) (lf 47834057990151) (lf 203417436708914) (lf 128655343566906)) (node (lf 11879653513) (lf 14832771277) (lf 3211559) (lf 11879653513))) (node (node (lf 3154370567) (lf 102816485367955) (lf 12617996332616565440534) (lf 3391859)) (node (lf 101715094462613) (lf 102816351084699) (lf 1777873) (lf 128653330300956)) (node (lf 2214846489) (lf 1035941177416278150) (lf 7852466233) (lf 126458199326806)) (node (lf 129205167038635) (lf 114363102478534) (lf 3424567) (lf 129205167038635)))) (node (node (node (lf 4765048839) (lf 15906349229) (lf 63228026216531) (lf 3342661)) (node (lf 10403094675) (lf 12416622741) (lf 14564270233) (lf 3441023)) (node (lf 32437673615371) (lf 103916399665309) (lf 7047274537) (lf 15435874339)) (node (lf 30239724216359) (lf 58829979623499) (lf 3293443) (lf 30239724216359))) (node (node (lf 900812294652502150) (lf 1450033) (lf 1089988771796639890) (lf 3408215)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 120960977617050) (lf 126453501706256)) (node (lf 1286173) (lf 680003) (lf 15906717900) (lf 117659958689846)) (node (lf 127005875298439) (lf 1053962173263995018) (lf 3522847) (lf 127005875298439))) (node (node (lf 112710479126669) (lf 63225610018867) (lf 9003002018649834406036) (lf 3539303)) (node (lf 100615582834823) (lf 101717107875993) (lf 14832738461) (lf 133051108442136)) (node (lf 2214846491) (lf 98531217785703672605851654) (lf 134156727763122) (lf 14630469699)) (node (lf 15637749897) (lf 14832738445) (lf 3244331) (lf 15637749897))) (node (node (lf 1187857) (lf 133603213631667) (lf 118211661586583) (lf 3252619)) (node (lf 119309428007061) (lf 103366643761306) (lf 16309379303) (lf 12214255646)) (node (lf 2214830097) (lf 5973286983) (lf 206715971371064) (lf 126458467762266)) (node (lf 129205167022219) (lf 1712209) (lf 3359035) (lf 129205167022219))))) (node (node (node (node (lf 155659) (lf 4094009387) (lf 14027448525) (lf 3375425)) (node (lf 936836693155217544) (lf 1482805) (lf 1777753) (lf 3506553)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 893029) (lf 14630469662)) (node (lf 10805813393) (lf 15638012103) (lf 208914994790492) (lf 16241279077))) (node (node (lf 13355901063) (lf 3288719403) (lf 102158438020455122562727954) (lf 3162443)) (node (lf 14161207443) (lf 1499191) (lf 51133398278171) (lf 85771570872336)) (node (lf 120407060603027) (lf 103915929829532) (lf 199018853261386) (lf 11677491246)) (node (lf 88858040197222780681601030) (lf 120410416455883) (lf 3482023) (lf 88858040197222780681601030))) (node (node (lf 2885902347) (lf 3288719377) (lf 6241820755) (lf 3391835)) (node (lf 47832447000599) (lf 3825655833) (lf 6241869901) (lf 10200834072)) (node (lf 121508719730843) (lf 1745101) (lf 7047094321) (lf 133053121708086)) (node (lf 3825606697) (lf 7315497035) (lf 3178789) (lf 3825606697))) (node (node (lf 2080514055) (lf 63225878437907) (lf 52232775720983) (lf 3539307)) (node (lf 819738705199775878) (lf 33539064422427) (lf 6376054863) (lf 102265050841116)) (node (lf 2080595991) (lf 127008023060679) (lf 958549) (lf 119860592590926)) (node (lf 58827026554891) (lf 52232238784587) (lf 3457327) (lf 58827026554891)))) (node (node (node (lf 1204363) (lf 7315365933) (lf 14027432081) (lf 3522881)) (node (lf 1204243) (lf 7852204085) (lf 5973385241) (lf 3375485)) (node (lf 32437673631771) (lf 4094124077) (lf 196819561537574) (lf 16241279006)) (node (lf 417827) (lf 14027399305) (lf 3129438) (lf 417827))) (node (node (lf 92918464454791) (lf 97318524510375) (lf 133605361361107) (lf 3457359)) (node (lf 7748434236364146507923) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 100065222246416)) (node (lf 120409073868947) (lf 3825606689) (lf 15772246187) (lf 11677769774)) (node (lf 96218610196615) (lf 120410282221707) (lf 3244303) (lf 96218610196615))) (node (node (lf 13624254603) (lf 401425) (lf 14564368595) (lf 3244381)) (node (lf 30238650327047) (lf 3825639449) (lf 12839352759550854397980) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 202317119488048) (lf 119859250413626)) (node (lf 11342766217) (lf 14027432139) (lf 3309861) (lf 11342766217))) (node (node (lf 5301985297) (lf 102816619602099) (lf 12617996333166656897094) (lf 3482023)) (node (lf 963870385950048390) (lf 1414162721943142426) (lf 1810649) (lf 119857237147676)) (node (lf 18144022470673) (lf 118211393151111) (lf 16443408564) (lf 133054732320846)) (node (lf 96218878664843) (lf 12322848423588720623686) (lf 3309875) (lf 96218878664843)))) (node (node (node (lf 319495) (lf 11879686285) (lf 50033618231379) (lf 3227973)) (node (lf 5570256915) (lf 12148170901) (lf 14564384921) (lf 3359103)) (node (lf 50031738724379) (lf 4094009373) (lf 127558852591782) (lf 13825064995)) (node (lf 1482925) (lf 8560262142083443769480) (lf 3227907) (lf 1482925))) (node (node (lf 110511187435657) (lf 11812593834) (lf 133605092909203) (lf 3277139)) (node (lf 99516339658901) (lf 828762948696850582) (lf 121510733373595) (lf 117657408552976)) (node (lf 981886983818403986) (lf 175925618933792) (lf 893005) (lf 102266795671606)) (node (lf 100617059360903) (lf 129207314768011) (lf 3408159) (lf 100617059360903))) (node (node (lf 86321394720907) (lf 97318323159184) (lf 16443449557) (lf 3359079)) (node (lf 84023517546404981246148614) (lf 466969) (lf 121510733455517) (lf 10201374744)) (node (lf 8117414155484147122316) (lf 56630151012359) (lf 1666395641519685682) (lf 133053390143546)) (node (lf 15637815465) (lf 15906513101) (lf 3309863) (lf 15637815465))) (node (node (lf 5301854215) (lf 133603213615283) (lf 119311441748167) (lf 3424627)) (node (lf 101715094462601) (lf 846779546229620890) (lf 1777825) (lf 133051376877596)) (node (lf 2214846481) (lf 1035945575462789254) (lf 7047159865) (lf 128657222615126)) (node (lf 102816082649227) (lf 13960339658) (lf 3473719) (lf 102816082649227)))) (node (node (node (lf 10134560903) (lf 15906218125) (lf 50033618214931) (lf 3162439)) (node (lf 12013707411) (lf 16443187381) (lf 1794139) (lf 3473791)) (node (lf 50029859659787) (lf 103916399599773) (lf 860233) (lf 15704342563)) (node (lf 56628003282983) (lf 58829979639883) (lf 3326211) (lf 56628003282983))) (node (node (lf 1138699) (lf 3288719405) (lf 1089990970819895442) (lf 3424599)) (node (lf 954862087519248530) (lf 101167352037526) (lf 120960977551514) (lf 128652524994576)) (node (lf 103914654638235) (lf 630857) (lf 15906717868) (lf 119858981978166)) (node (lf 1035923583082487942) (lf 1053962173398212746) (lf 3178785) (lf 1035923583082487942))) (node (node (lf 112711552868493) (lf 63225878454323) (lf 1761367) (lf 3359083)) (node (lf 118207768879239) (lf 101717040857256) (lf 995415378645057692) (lf 10469228572)) (node (lf 52229017165851) (lf 98531217821732469624815622) (lf 2007157) (lf 15435874371)) (node (lf 1400875) (lf 15906480269) (lf 3309867) (lf 1400875))) (node (node (lf 114908697043081) (lf 133602945163411) (lf 118761685926086) (lf 3375481)) (node (lf 119309428007049) (lf 846779546229620890) (lf 1917158) (lf 12482723870)) (node (lf 2214797329) (lf 7047028807) (lf 206715166064696) (lf 128657491050586)) (node (lf 1053937981860438154) (lf 5436465229) (lf 3391803) (lf 1053937981860438154))))) (node (node (node (node (lf 9518817198302440800262) (lf 7315234859) (lf 114912858316945) (lf 3408193)) (node (lf 936845490254913676) (lf 3825639475) (lf 5973401685) (lf 3539321)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 958565) (lf 827422)) (node (lf 10805780625) (lf 13490512009) (lf 208914994790460) (lf 128658296356966))) (node (node (lf 13356032135) (lf 3288719399) (lf 120410953392339) (lf 3293515)) (node (lf 12013756563) (lf 31339772796951) (lf 51133398212635) (lf 9663922192)) (node (lf 102814874558603) (lf 4094107697) (lf 199018853261354) (lf 113261375242286)) (node (lf 88859811084653856798556166) (lf 129206509478091) (lf 3514795) (lf 88859811084653856798556166))) (node (node (lf 5033517067) (lf 401453) (lf 6241853525) (lf 3440987)) (node (lf 30238650327059) (lf 466999) (lf 6241869853) (lf 95667712540696)) (node (lf 121506572181645) (lf 14228750536) (lf 202317388120144) (lf 12482797626)) (node (lf 7046897705) (lf 6241787981) (lf 3195173) (lf 7046897705))) (node (node (lf 5301739527) (lf 92484965266054652776169490) (lf 48934106488855) (lf 3285391)) (node (lf 963853893275631750) (lf 1414163272303001642) (lf 6376054815) (lf 10469531676)) (node (lf 10551960966121102983190) (lf 118210990497927) (lf 958517) (lf 13825253454)) (node (lf 90067113590792198824411146) (lf 52232238784583) (lf 3522863) (lf 90067113590792198824411146)))) (node (node (node (lf 9799024774) (lf 11879686315) (lf 14027399313) (lf 3547567)) (node (lf 3422740499) (lf 7852236853) (lf 14564384981) (lf 3391869)) (node (lf 50029859676187) (lf 4094124061) (lf 1612345848116068390) (lf 11677319203)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 3162371) (lf 10773348927599370633250))) (node (node (lf 110510650499207) (lf 96768768688294) (lf 120410819158163) (lf 3490127)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 102264245534736)) (node (lf 120409073868939) (lf 175925887434800) (lf 129758144315562) (lf 126455514972206)) (node (lf 127005338443943) (lf 129207314800843) (lf 3211543) (lf 127005338443943))) (node (node (lf 11476885643) (lf 97318524526737) (lf 14832804051) (lf 3293533)) (node (lf 47830836371463) (lf 466997) (lf 14832853205) (lf 113259898847256)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 1990771) (lf 12483076154)) (node (lf 15637749927) (lf 14832738507) (lf 3326245) (lf 15637749927))) (node (node (lf 3154370571) (lf 100617462112403) (lf 12617996333166656897046) (lf 3539313)) (node (lf 1253401) (lf 103916399648939) (lf 1810641) (lf 10469810204)) (node (lf 2214846493) (lf 127007486173319) (lf 7852597337) (lf 119861129461846)) (node (lf 129204361732267) (lf 114912858300615) (lf 3359031) (lf 129204361732267)))) (node (node (node (lf 581639) (lf 15906250925) (lf 63227757764691) (lf 3260741)) (node (lf 5570453523) (lf 16443154611) (lf 119311441666201) (lf 3383707)) (node (lf 32437673615379) (lf 499757) (lf 1908841) (lf 14362001443)) (node (lf 12081004712) (lf 1663051) (lf 3260675) (lf 12081004712))) (node (node (lf 110512261243017) (lf 11812593830) (lf 133605361344659) (lf 3342675)) (node (lf 117108525703317) (lf 101167352135846) (lf 120410684874907) (lf 119856431841296)) (node (lf 981886983818403978) (lf 581699) (lf 892973) (lf 12214362166)) (node (lf 127005875364007) (lf 981897982156300426) (lf 3440927) (lf 127005875364007))) (node (node (lf 95117487743115) (lf 1466419) (lf 16443482325) (lf 3424615)) (node (lf 100615582834835) (lf 3825541145) (lf 121510733389981) (lf 126454038577176)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 203417369329714) (lf 13825065027)) (node (lf 12416524425) (lf 14027432077) (lf 3326247) (lf 12416524425))) (node (node (lf 5301985311) (lf 133602810945683) (lf 119311441748119) (lf 3473779)) (node (lf 119307280507017) (lf 103366643826858) (lf 1712289) (lf 286750)) (node (lf 18143888220177) (lf 1646665) (lf 206715971502168) (lf 133055269191766)) (node (lf 129205167055019) (lf 13960339654) (lf 3506487) (lf 129205167055019)))) (node (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 63228026183699) (lf 3211591)) (node (lf 14161191059) (lf 12685058197) (lf 52233044189267) (lf 3506559)) (node (lf 50031738740763) (lf 103916332548268) (lf 860201) (lf 16241279011)) (node (lf 56628540153895) (lf 50033081278475) (lf 3350935) (lf 56628540153895))) (node (node (lf 221195) (lf 3288719401) (lf 1089990970954113170) (lf 3490135)) (node (lf 1237015) (lf 100617260679318) (lf 120410617757850) (lf 133050571571216)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 15906472108) (lf 12214640694)) (node (lf 1035927981128999046) (lf 1679437) (lf 3244321) (lf 1035927981128999046))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 52232775721043) (lf 3391851)) (node (lf 118209782161559) (lf 101716906541208) (lf 6376087639) (lf 10469269532)) (node (lf 2214846487) (lf 118211393167559) (lf 958579) (lf 15704342595)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 3359023) (lf 58827026571307))) (node (node (lf 114910844559501) (lf 133603213598867) (lf 118761685926038) (lf 3424633)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 1982694) (lf 548894)) (node (lf 10625473221738958618640) (lf 5973352521) (lf 7852630109) (lf 133055537627226)) (node (lf 1053944578930204810) (lf 5436465225) (lf 3473723) (lf 1053944578930204810))))) (node (node (node (node (lf 1138823) (lf 4094042157) (lf 14027448521) (lf 3440961)) (node (lf 936845490254913672) (lf 4094074931) (lf 5973401673) (lf 3187075)) (node (lf 7969822190145161560200) (lf 499771) (lf 1892455) (lf 15435874334)) (node (lf 319523) (lf 14564335817) (lf 208914994659388) (lf 133056342933606))) (node (node (lf 891803995751907463) (lf 3154468903) (lf 133605092925651) (lf 3342667)) (node (lf 14161240211) (lf 1396146674501828646) (lf 50033349713947) (lf 9663963152)) (node (lf 120407060603019) (lf 4094107681) (lf 1630362445917274154) (lf 117659421818926)) (node (lf 88859811120682653817520134) (lf 113813212455051) (lf 3547567) (lf 88859811120682653817520134))) (node (node (lf 10403029131) (lf 3288670225) (lf 7852466261) (lf 3490139)) (node (lf 47830836371475) (lf 3825655849) (lf 6241820701) (lf 100065759117336)) (node (lf 121508719730837) (lf 1630279) (lf 202317388120112) (lf 113262180548666)) (node (lf 11879653543) (lf 7315529805) (lf 3227941) (lf 11879653543))) (node (node (lf 3154370577) (lf 92487031301390908245950482) (lf 52232641470487) (lf 3375473)) (node (lf 963870386017198226) (lf 1414163272303001626) (lf 6375989279) (lf 113260167282716)) (node (lf 1318945) (lf 127007083520135) (lf 134706483601589) (lf 126457662455886)) (node (lf 90068884478223274941366282) (lf 5436465223) (lf 3162419) (lf 90068884478223274941366282)))) (node (node (node (lf 1105927) (lf 12684992683) (lf 941365585509941392) (lf 3178821)) (node (lf 5570224147) (lf 12416622771) (lf 119311441764505) (lf 3416479)) (node (lf 50029725442067) (lf 4094074909) (lf 196819494158374) (lf 12214255651)) (node (lf 1417385) (lf 14564270217) (lf 3187075) (lf 1417385))) (node (node (lf 110511187370119) (lf 96768768688294) (lf 133605361377491) (lf 3244369)) (node (lf 99516071190675) (lf 101717107859607) (lf 12765570287405265141786) (lf 9664225296)) (node (lf 837755303000948874) (lf 175925887434784) (lf 1941613) (lf 128654538260526)) (node (lf 100616656707719) (lf 120410416439435) (lf 3244315) (lf 100616656707719))) (node (node (lf 13624369291) (lf 97318524493969) (lf 14295916693) (lf 3318163)) (node (lf 47832447049751) (lf 3825541145) (lf 14832853197) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 203417436708946) (lf 126456320278586)) (node (lf 12416589993) (lf 13758980237) (lf 3162407) (lf 12416589993))) (node (node (lf 5301854219) (lf 133602945179827) (lf 12617996333166656798742) (lf 3359091)) (node (lf 48930482233367) (lf 103916399583387) (lf 1810593) (lf 126454307012636)) (node (lf 18144022437905) (lf 127008023044231) (lf 7852597305) (lf 14362124374)) (node (lf 102815948431499) (lf 114363102478534) (lf 3408183) (lf 102815948431499)))) (node (node (node (lf 2617434119) (lf 12684992653) (lf 63228026200147) (lf 3293509)) (node (lf 10134659219) (lf 12685090997) (lf 14564368537) (lf 3408255)) (node (lf 50029859659795) (lf 499741) (lf 860263) (lf 14630469667)) (node (lf 1368103) (lf 50033081294923) (lf 3285391) (lf 1368103))) (node (node (lf 900812294115631238) (lf 11745444006) (lf 981902380739747986) (lf 3359063)) (node (lf 117110136316053) (lf 101167352135830) (lf 120960977617098) (lf 9664503824)) (node (lf 981886983751221386) (lf 614467) (lf 130307900154029) (lf 113261912113206)) (node (lf 127005338427527) (lf 1053955576194228362) (lf 3490079) (lf 127005338427527))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 14832803989) (lf 3457383)) (node (lf 118207768879251) (lf 101717107974297) (lf 14832803997) (lf 128653061865496)) (node (lf 18144022454295) (lf 98530627489893313900199942) (lf 16309182643) (lf 14362001475)) (node (lf 15637881001) (lf 15906611405) (lf 3162411) (lf 15637881001))) (node (node (lf 9961593105863934033926) (lf 102816619585683) (lf 119311441649815) (lf 3539315)) (node (lf 119307280490633) (lf 103366643826842) (lf 120960776274080) (lf 11677319198)) (node (lf 2214830105) (lf 5436416071) (lf 206715971502136) (lf 14630559834)) (node (lf 129204361715851) (lf 13893189830) (lf 3522871) (lf 129204361715851)))) (node (node (node (lf 13355786375) (lf 1433647) (lf 102157552558725185994768402) (lf 3293511)) (node (lf 10403111059) (lf 16443220149) (lf 52233044189259) (lf 3539327)) (node (lf 85232590957988797898440714) (lf 103916332548252) (lf 15638003880) (lf 100067235512366)) (node (lf 56628540203047) (lf 99739700883462732043010058) (lf 3416479) (lf 56628540203047))) (node (node (lf 352267) (lf 3288719401) (lf 1744981) (lf 3539287)) (node (lf 30238650343447) (lf 1515577) (lf 1810525) (lf 85772107743256)) (node (lf 103914386186381) (lf 1679561) (lf 7315726417) (lf 126456051843126)) (node (lf 1384489) (lf 5436448843) (lf 3293473) (lf 1384489))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 48934106587207) (lf 3441003)) (node (lf 118209782145171) (lf 1531963) (lf 6376087631) (lf 95667980976156)) (node (lf 52229017165847) (lf 127007486189767) (lf 7852679253) (lf 16241279043)) (node (lf 58827831877675) (lf 1695823) (lf 3408175) (lf 58827831877675))) (node (node (lf 114910844559497) (lf 1089971177462849682) (lf 118761685827734) (lf 3449251)) (node (lf 7969714099905612644488) (lf 1548349) (lf 1982698) (lf 13825064990)) (node (lf 88521223381137) (lf 14027399367) (lf 7852630077) (lf 15435874405)) (node (lf 1417261) (lf 5436465169) (lf 3522875) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aa23c5c42f08f5 0x14223c6c24b0482 0x61c285478f866a 0x1e4e1c383448f23) (w 0x1e561fb837f07e5 0x194a3cbc78d0a95 0x1e6e30187998d2a 0x180c2d8c6950b61)) (q (w 0x178633f85e08f3b 0x1a54301479f8caa 0x1e8e08e81648f43 0x1a023d2c40507e5) (w 0x1e9e32b85770b46 0xccc305c5a70c15 0x1eae08482f68f53 0x181c33ec67f0cf9))) (q (q (w 0x1ebe12583328f5b 0x15d23d8c4950689 0x4743a747b38a2e 0x1a4c2c547b58ef2) (w 0x1a5433d47b78b52 0x1eee34a86928f73 0x14243dec7990cf5 0x17e23dfc5170f66)) (q (w 0x193c2e545f98d2a 0x1f0619e818d0c2e 0x15e43e1c7b70cf5 0x15e43d683328f8b) (w 0x1f262d186568f8f 0x1eec33d47cb8a1e 0x1f363e187b28f77 0x17723e7c67b0aed)))) (q (q (q (w 0x1ee42f645dd8f42 0x1f461d684b68f73 0x1e4a3e9c42f096d 0x1f5e1fa87d58796) (w 0x199a3ecc3cb07e9 0x1f7634987db8d2a 0x1f7e28b858b0a96 0x1f8606a827b056d)) (q (w 0x1f8e13d85110579 0x16e2341c5a50d05 0x7d411b45b98b4e 0x8a23f3c1b30fcb) (w 0x76c17c47e9833e 0x1fb613c82b68fd7 0xbd23f7c3f907e9 0x90419947f184f2))) (q (q (w 0x1fd634e858a8fe7 0xfd23fbc5b70b4a 0xc1437547f9868e 0x7d437d47fb865e) (w 0x2f415b47fd8dee 0x143c0cb82bc8fff 0x200e06d847e9003 0xfda3ebc7d707ed)) (q (w 0x75c15a4805875e 0x1e5a403c1b10a26 0x15cc2a547978a2e 0x202e0db85129013) (w 0xfd2406c27d0019 0x1a1c2f3480f8812 0x63413385c30bcf 0x204e16282a69023))))) (q (q (q (q (w 0x15aa40ac3070659 0xc242c248178536 0x14742a343098aca 0x7401c423f847e) (w 0xdfc1c3847e9033 0x194e3ed86529037 0xbfc3d5481d8a8a 0x207e2fc86028f57)) (q (w 0x192c410c6790c25 0x1a2a325c4cb067a 0x19ac31548238b52 0x18b6328862c8c57) (w 0x18122d0c5a10be1 0xcc4412c68d0d1e 0x20a626e8702904f 0x20ae09181270019))) (q (q (w 0x17ea416c6950c81 0x20ac3a5482f8d1e 0x484092800c9057 0x1a2a415c82b1063) (w 0x167430c4833905a 0x20de2038344906b 0x20da41cc36907dd 0x1a642c54837899e)) (q (w 0x1ec624787b09077 0x4ca2f1c5a30bc5 0xd12099c1350016 0x13943b041358806) (w 0x138c380483d8dfe 0x17b241ec83d09ce 0x1a0c2bc45ed8d2a 0x20fe3d685788d07)))) (q (q (q (w 0xaac420c5ed0c05 0x211612a82e69087 0x16dc15585a50be9 0x18ee33f863a8beb) (w 0x16d2423c6950c6d 0x19ac34d45b58b42 0x17962d385e49093 0x8ca341c6830c79)) (q (w 0xb1439c41eb83d6 0x21360da82bc9097 0x16da427c68f0d19 0x1e8431b45a58b4a) (w 0x9a42cb85e88b6f 0x183c19e45978b92 0x6342ce85cc8b93 0xbdc02682f48b3b))) (q (q (w 0x18de218847c8b9b 0x8d2428c1f50a59 0x1a3c3214853836a 0xfd242bc63910ab) (w 0x17842f8485986d2 0x1bdc27287268bc3 0x1c9427386f68be3 0x20a6414870090b7)) (q (w 0x20a427284e10ed9 0x217620183f29053 0x144a42fc3af096d 0x6d411b4861836a) (w 0xcc43d0869290c7 0x219618b87a18b16 0x1432433c3170dbd 0xa4c05d48698a2e)))))) (q (q (q (q (q (w 0x21b60f9823290d7 0x123c437c42908f9 0x1c1c08586ee90e3 0x194434e48738e9e) (w 0x35413b82b68d3b 0x21de2d1866890eb 0x21e6027852d09fd 0x196a43dc3d30a79)) (q (w 0xdb41fa487d8d2a 0xc340f082e890ff 0x220e11c82349103 0x202339c67f0ce5) (w 0x1f6c32d48858092 0x19ba3edc5470cb7 0x222630188878d2a 0xb6a445c36b07e9))) (q (q (w 0xcba446c18f0326 0x22462c3888f904a 0x224e39d819f0ef1 0x2256291887d0d15) (w 0x225e338868f0bdd 0x15ea411c8230cdd 0xa5c17b48998cf6 0x7a4119489b851e)) (q (w 0xcbc40f82e6913b 0x2286343858c913f 0x228e0c680050b86 0xbda0eec1dd03c6) (w 0x1a3c33841e385fe 0x154444b82a8914b 0x15e423182a8912f 0x16a42cf867b0bde)))) (q (q (q (w 0x15e2231c66f0ce2 0x119c22e82a90f72 0x3f222ec4630aa6 0xe3c01b4463827a) (w 0xace12a82b2871f 0x119e2c7858d0009 0xfd22c6c37f06e5 0x15742a9458f8046)) (q (w 0xfdc2c683f28b3f 0x7f610681fc8b1b 0x1c7a2efc68f0bbd 0x14417e45ef858a) (w 0x169e2d385fe8ce3 0x1a2a3dcc19f0a1d 0x168c2f948a78bf2 0x22ae1d883f69153))) (q (q (w 0x1172456c3ad07ed 0x145c2bd48af8aba 0x168e2d186089163 0x8ca459c1db046d) (w 0x168c33448b583ea 0x19a62a483330b47 0x22de19788410551 0x198245cc12b0971)) (q (w 0x17f62fe86618cd6 0x83c335c2110465 0x22f60e382329177 0xb9a454c8a90cad) (w 0x17f417448bf84be 0x1a3c32e45fd8a4e 0x230e2d382e49183 0x18c22efc5df0cb9))))) (q (q (q (q (w 0xcf420f860f0d0e 0x183c34386228c63 0x20da311c33d073e 0xeb425e465d899a) (w 0x23162988588906f 0xfd2463c4f507e9 0x12341a248c986be 0x232e240847d06ba)) (q (w 0x2336248835d08fd 0x1522467c42f0979 0x19fc32a48d18a62 0x23561b483f691a7) (w 0xd1246bc4cf0975 0x133c25b48d9899e 0x84012848091b7 0x237e228834491bb))) (q (q (w 0x94a470c04d0465 0x123423f48e38326 0x1234248834491cb 0x23a61b5848091cf) (w 0x178615585e10451 0x153a16ec18f05b9 0xd12337c5a90cde 0x133446c48eb889a)) (q (w 0x23be244857891db 0xaaa478c04f07e5 0x8da286c50d1152 0x22542c448a983ee) (w 0x23ce3308526912b 0x6ea09ac4070269 0x23de15b88f58392 0x1a2c2c448f9857a)))) (q (q (q (w 0x228430745a98b52 0x228a307c33d000a 0xaf212ec25704ba 0x9e417e48a184f2) (w 0x15942b187c091f7 0x1c94271872691fb 0x1c9c26e872889c7 0x2406217847c91ff)) (q (w 0xfba401c7b11005 0x1c9409a8903875a 0xd1c27c872d069e 0x12041c0847c920b) (w 0x165e2cb818c920f 0x37c484c0e10019 0x8e4119878c9217 0x12f41e684b8921b))) (q (q (w 0x13940608164921f 0x244e28884fc9223 0x16ca136c26d056d 0x15743e249158d1e) (w 0x246642a8696922f 0x183a48dc58b0952 0x144a1cbc397073a 0xeda48ec38906fe)) (q (w 0x247e25c84b7009e 0xcba490c317065d 0x16a4320483f907e 0x148a320c4a90b53) (w 0xe1401c49238a62 0x24543214925803e 0xcf4410862e8c87 0xdf422088218802))))))) (q (q (q (q (q (q (w 0x106c209860e922b 0x126424b8344924f 0xe6c08684ac9253 0xa5414f82f49257) (w 0x24b60858164852b 0x5ae350816b0d7d 0x8da497c3690901 0x1a5c2c548bd917a)) (q (w 0x24ce1ca83f29263 0xcca49ac1d5006d 0x13dc30184090f1a 0x245c34984830d2a) (w 0xb4c2bd49378b16 0xe8c3d249398d8a 0x24f612485469277 0x193c2e5818d0a32))) (q (q (w 0xa3418a833d0c2e 0x1a2c2c18589088e 0x147449e45198cce 0x24fe12a8558927b) (w 0xbfc17c49418ab6 0x16d62da82a89287 0x6ea4a2c1f911f5 0x1a7431e4947838e)) (q (w 0x2526237869d8b16 0xaea3fbc7f70f45 0x1a5a4a5c1af05b2 0x162c346c68d0d1e) (w 0x40a4a6c5830d2f 0x186419e40b7816e 0x186608086c48207 0x195a4a7c68b0b09)))) (q (q (q (w 0x142432bc58b1092 0x1b124a8c5171093 0x1ef42bd495381ba 0x1ef639685170a12) (w 0x162a4aac8250b11 0x2544396469b8d36 0x207640e850892a3 0x252231ec6510c79)) (q (w 0x1a342c44949819e 0x169c34f49578b16 0x24c2175c58b05d6 0x18342fb468f8d1e) (w 0x162c154869f12b3 0x257606182c912b7 0x257e23d802308f9 0x13da3eec7dd0b15))) (q (q (w 0x1a342c24961830a 0xfcc392468d8b16 0x259617a872092c7 0x11ea4b3c9590559) (w 0x1bda4b4c95f06e2 0x25924b5c2e7023a 0x5924b2c2ff060e 0x1f0c2bd496d819e)) (q (w 0x25be0c286c48f87 0x15124b8c78d05a6 0x145c28449738fba 0x25de0c286a892eb) (w 0xada4bcc1cf0575 0x184c19e497b8146 0x17ee34785fa8c27 0xec41f9468f85d2))))) (q (q (q (q (w 0x25fe1d283f292fb 0xa40414981826a 0x26064c083449307 0x1ca446dc3a911b5) (w 0x261e08e84ac930b 0x1b1230bc6170679 0x13842c5498985a6 0x21761d2885c9317)) (q (w 0xb244c587bb0af5 0x1ef616987bc8f77 0x68c19e88350ba9 0x15ec285856305aa) (w 0x19fc33d86550f66 0x262c34986990d2a 0x1c3439186f70f76 0xd2c1a985170e56))) (q (q (w 0x1b144c2872d0f7a 0x1c944b484830926 0xb561a283bd10ba 0x2604392834f1091) (w 0x1c9c396851709ba 0xb561a2898505aa 0x17561698177065d 0x12f2323c6510c8d)) (q (w 0x33c1544651825a 0x1ef63e6872c8f77 0x25a241ac0b508b1 0x26162718849891a) (w 0x17bc15484650af5 0xc1c4b544658e3e 0x17fc23282790e42 0x1a54306867b0bee)))) (q (q (q (w 0x145c2c586930d3e 0x119612a872d12a2 0xad22fbc5590e4e 0x142c15f85ef032e) (w 0x19fc33d86550aee 0x162c34986990d2a 0x156c396851708ca 0xb9a232c7270bee)) (q (w 0xd1c4a845f78bf6 0x119416a848d08f6 0x17bc169895288cb 0x17fe1a789508bf7) (w 0x13343e8860d8e4a 0x119439482d50e5a 0x25dc27b46558e4e 0x25a233fc3f907fe))) (q (q (w 0x1a6624684cd0fa2 0xb5423287290caa 0x195626687d088cb 0x138437b495391fe) (w 0x1a644bbc72912d7 0xb54232898512a6 0x119608484aa85ab 0x1a662c589190955)) (q (w 0xb5248cc34f07d5 0xda423d42d589f2 0x26160cb850a92a7 0x1cb24c5c2c30665) (w 0x10243cb45ff8bfe 0xd1c33383f507f2 0x162c34989510d2a 0x1cb439385ff0e4a)))))) (q (q (q (q (q (w 0x72c40c469391fe 0x206604d886a8d2b 0xd6a0f3c18903cd 0xcdc1d0435b866a) (w 0xe7e19b839e8743 0x99a134c18b04d1 0x62c13242678316 0x68e0c381a284cb)) (q (w 0x107a211c3390845 0xce4210441f8672 0x7960c481e48843 0x6920d3c187034d) (w 0xcd41ac41a5830e 0xd5e19a835686b3 0x1e8a435c0d710e1 0x3644a547a389c2))) (q (q (w 0x20460c5881090e3 0x77248ac3391229 0xcdc1cb41dd8312 0x249e19c8926872f) (w 0x122ccc5990009 0x1644002459b8b36 0x164e2c980048b23 0x632002c5950009)) (q (w 0x17140c645958b86 0x17162e3818c8b87 0xcf20c6c5cb0319 0x185419e45c78c22) (w 0x162e34f858a867b 0x173a2e5c6870c35 0x1a1c2eb45cf8d0e 0x164634485908baf)))) (q (q (q (w 0x171a2e1c6890b85 0x19e42c945c78d12 0x171633c85c48b27 0x12308c6790c25) (w 0x199419e40058cca 0x16fe32785be867b 0x1892309c64f0c3d 0x193c32646158c9e)) (q (w 0x166632785988c37 0x170230bc64f0c2d 0x18042cd45c18c02 0x1806272896c8b37) (w 0x252230fc04d10f1 0x10ac349462589ca 0x193616a8345084e 0x193e24384850c2d))) (q (q (w 0x23fc39389810c19 0x183632683430e5a 0x199626f885d0e49 0x19e61fc840b0f2d) (w 0x12ac36f810f072d 0x1cac25f84d90952 0x160428c410f8e1a 0x13dc0b3832f0afe)) (q (w 0x15ec2bb8447021e 0xd2c1a9847f0bf6 0x1c8c3958951068e 0x145c1de84110e1a) (w 0x182c49888550f6e 0x19e441d867d0b16 0x1cb4332869b10ee 0x120c2498938821f))))) (q (q (q (q (w 0x16061a383ee86a7 0x43c39283a512a2 0x145c41d867d06a6 0x1cb434d88770cf2) (w 0x183432682d50cca 0x138c4a8410f8e52 0x10bc3938981120a 0x19341a182d5021e)) (q (w 0xe6c48c410f89f2 0xd4e298854485ab 0x1614306c3250aed 0x21dc427867b0a8e) (w 0x193634d89310f6e 0xcba0ddc01d0375 0xb4c4904665860a 0x1aa403487248cf3))) (q (q (w 0xdf43e046878dee 0x1a4e16983328d13 0x1a7e00480a311f1 0xbf417b820f03f5) (w 0x21e600580a710bb 0x12aa47cc7b70c05 0x1a2c42a85870f56 0x152248cc7b71262)) (q (w 0x168c2a449398fba 0x252e2cc85ea9293 0x13ea4b6c3a307e5 0x2564154498d821e) (w 0x248c330869a931f 0x247c39449918e5e 0x1c9427184df084e 0x10ac21388fe9327)))) (q (q (q (w 0x219c1cd8894932b 0x12fc26684d70e52 0xe6c4c849978a62 0x247c4cdc7291333) (w 0x1cbc1a28725132e 0x10ac4cd499d821e 0x2674087872f0e4a 0x219c4ab499b868a)) (q (w 0x10243c68548933b 0x1edc333893307f2 0xc542ce499f8a62 0x1cbc4cf89909343) (w 0x1e344338330933f 0x43c4cf899a9347 0x1c944cb89929337 0x12344a949938e5e))) (q (q (w 0x266c4ca89930be2 0x264e1a2898d021e 0x265618385a30661 0x265e28e851b0f81) (w 0x148a4cdc4c51255 0x1e342a4866710fa 0xfca4cfc3f90816 0x219c44a49a5879a)) (q (w 0x24aa4d3c4bf09b2 0x1b7c43384c50b52 0xb4c1ff86688b53 0x60c36286a90f1a) (w 0x1bda334c1670302 0x269c27b86690b52 0x264c1cd8531133e 0x26722d4c10f0e5e)))))))) (q (q (q (q (q (q (q (w 0x255a334c4bf09b2 0x24ae36f8867098a 0xb4c4cec8f90665 0x6040c186c50f1a) (w 0x24ae0b3892b133f 0x13da4d3c9550661 0x100c29886691256 0x1cbc4c985a90e4a)) (q (w 0x6e415d45a9821e 0x24ae4a483308cd3 0x248c1ca839b12c5 0x16a427889311182) (w 0x15ea2d4c10f0e5e 0x18d23d6c3330f5a 0x10442ac49498b36 0x14540cb851292c7))) (q (q (w 0xb4445149a9868e 0x184063830f0626 0x59419883330022 0x1fd43db85a50c06) (w 0x14c44ab430f8f1a 0x24e24abc72f0627 0x102c3c689398a62 0x264c087872f07f2)) (q (w 0x1494022839e9357 0x189c08183fd0a46 0x15bc12285450b3a 0xcc416882cd098e) (w 0x219c49085890b0a 0x1c34391872b0dbe 0x23f42c2439f8a62 0x15244b28249048a)))) (q (q (q (w 0x148c29283e103b6 0xfbc39285570692 0x12dc208846b068e 0x14c438687230e56) (w 0x23f61ca89908693 0x213c46087270692 0x18f43db86671262 0xe7a1a4c72f0fea)) (q (w 0x13dc36281670302 0x199c1a484830912 0x1edc460884f0c06 0x133c1de87271262) (w 0x26ac4c985a90e52 0x1c821a4c10f0e5e 0xcbc36f83070252 0x5c437b439f9242))) (q (q (w 0x12da1cfc2d3073e 0x43c1a4842f11fa 0x264c2d48729099e 0x1c942018858821f) (w 0xd2639488ff09be 0x100c25b842f09c5 0x138a2d4c4cf0796 0xdbc24044e392da)) (q (w 0x12dc1d1885a91fb 0x133c2d484e3085e 0x26344c9810f0692 0x1fd42d28164821f) (w 0x138e42785868693 0x12ac256841d072d 0xd1c1f5441d89be 0x23fe34b85868b53))))) (q (q (q (q (w 0x135c25f896590ce 0x43c1a287310aba 0xd14266872912d6 0x2636305832e92d7) (w 0x1902419c8330955 0xcba320c5310736 0x20cc2c3499391f2 0x15da419c30d0226)) (q (w 0xdcc1fa49ab8592 0x9542a949ad800e 0x24664988919114a 0x30423685b70665) (w 0x1b1437b848905a6 0x59c0c181810f1a 0x24c4452854e8b6f 0x26c62ae8419135f))) (q (q (w 0x11c24d9c10f0e62 0x180c42383f7068e 0x1c7c2f780cf0666 0x26de3378602936b) (w 0x131418b88270b0d 0x16a423d48278aba 0x15da2d4c4110942 0xc4418a8533132e)) (q (w 0x11f42c385830bf6 0x18b42a784110b52 0x1fd433d868b114a 0x1cac39287b71262) (w 0xd1421f870d0e46 0xfe408787310aba 0x13f22d4c96b09ee 0xb4c30c49b992a6)))) (q (q (q (w 0x1bda30cc2bf0bf6 0x186447c833302e6 0x1aa43c689b9089e 0xd1427b85a90812) (w 0x43c4d9872712d6 0x182c33c86c48b53 0x161c3c68691030a 0x15742628317104e)) (q (w 0x267c36f461982ce 0x1cc42d481670c32 0x9543ff45a9821e 0x19e616989168c33) (w 0x211c23680c10ded 0xb4c2ae85790cf6 0x106424b86c50906 0xd142d4848d0e4e))) (q (q (w 0x12ea2d4c10f0e62 0x23e41cf47ff875a 0x1bdc18786de904f 0x1c34391872b0302) (w 0x32187c6a902ce 0xadc04f899f81b2 0x95448b82bf0bde 0x1b142a7855108be)) (q (w 0xe54027882707d6 0x19cc2ae84b70972 0x17be3fa862d1076 0x17bc4d9c4110a9d) (w 0x1574392883b0ce6 0x1f4427f49b987f2 0x24dc33388089377 0xa0415a49bd8f6e)))))) (q (q (q (q (q (w 0x340c881cb025a 0x40408380d9006e 0x1bdc0b989bc937f 0x1aa41fc810f0e62) (w 0x25ac27b84090f1a 0x27061d684fe937b 0x1b144df82bf126d 0x1bdc33c8173136a)) (q (w 0x10b44e084bb137a 0x1e344dd8411089e 0xd144dc84090d52 0x25ac27b810f0e62) (w 0x3237bc5a90e52 0x12dc25c809f009e 0x24de212847d12be 0x17bc413867f0d89))) (q (q (w 0x17be08787310972 0x1b7c490897110c9 0x180c2f784110b6e 0xc3a2f7c1670f6e) (w 0x42441386c5030a 0x12d41f9430f8972 0x1cbc298868c8cff 0x19fc25d83ad0d1b)) (q (w 0xc3c20885b710ce 0x1bdc27a85ef0e4a 0xd142ae89370e4e 0x1ca4087873112d6) (w 0x209c25c430f8b52 0xc3c22584970d8a 0x25ac1a285a90e52 0x25dc49b85f0861f)))) (q (q (q (w 0x16a424685f08b53 0xc3e4b58345061e 0x1f022d4c4c51065 0x1c9a2dbc5350a66) (w 0x104423e45ef8832 0xccc2d1854a8def 0x43426284aa8f83 0x1a7e054869e904f)) (q (w 0x6043c686930d89 0xbda349c18302ce 0x1912419c10904aa 0x26405c49378ce6) (w 0x246a4b5c15502a2 0x541ad491b8736 0x152c0e1857686b7 0x14c42c149718a3a))) (q (q (w 0x11ec051843a936b 0xb5c15b49b988fe 0xd6e1ad83ea9377 0xfaa4dec0dd08fd) (w 0x6324dfc3c50782 0xecc25d49c185a2 0x9924e2c1271387 0x81c2c249c7854a)) (q (w 0xa140c685350a92 0x15d428d86170aa2 0x19cc2ae891712e2 0x24c4427883b0cfa) (w 0x107a4e4c69b10ee 0x272e2a8854f012a 0xe861f580410741 0x11fa4e6c0e111f9))))) (q (q (q (q (w 0xf0429149cf868e 0xd8c23d49d18792 0x27562ae89b493a7 0x270a4ebc127119d) (w 0xa7c2b549c3825a 0x276e1b7847e93b3 0xbf417c829104fd 0x27761b2847e84ff)) (q (w 0xaa24efc3650689 0x49417c49e184aa 0xcca4f2c1f913c7 0x29c21c49e78c06) (w 0xea446d89e98976 0x1ca24f5c343099e 0x161a4d8c7271362 0x213c2a984ab05c2))) (q (q (w 0x20ec498867310aa 0x1564084884493db 0xb4440a48458972 0xc1c3d049ef8492) (w 0x17fe27c85fe93e3 0x11aa4f9c0cd072d 0x2a443c49f5869e 0x13fc4f589b090f3)) (q (w 0x245a4d8c731061e 0x120c24c89899312 0xe5422f83ea93ef 0x104420a84b71392) (w 0x1e342a485330a9e 0x1c8c39583f9081a 0x20ec33987270e1a 0x1a6c43b87f50c5a)))) (q (q (q (w 0x1e3443249c98aba 0x59c0c081850dbe 0x19e6244867893f3 0x27e44fb89c909ed) (w 0x19e639386790d8a 0x12fc26888670b0d 0x1574498884f0cf2 0x153a33cc9b10e62)) (q (w 0x19e439489b18832 0x19cc39387310aba 0x219c2ea46799076 0x5e44d145d58dbe) (w 0x25ba4d1c6a90dbe 0x1cba2eac9a30baa 0x145c39684f91332 0x126436282d30af6))) (q (q (w 0x43c41d867d0906 0x2666298872e92df 0xe5439684f91321 0xe7c2bd84bb0a2e) (w 0x120c24c86c505a6 0x13e44cc439f821e 0x1e5c3c6872d0a92 0x1e5e08783f9081a)) (q (w 0x13dc1cf896f0e51 0x20ec33e858b0c16 0x25be124832c873f 0x15942b185b705a2) (w 0x248a4c8c5890b0e 0x24c446089998736 0x268c2ff872e9347 0x264443384d10e52))))))) (q (q (q (q (q (q (w 0x1c34391872b097e 0x213c2c5860b0e4e 0x19e408783751262 0x175634985d48bff) (w 0x19e43cb85ff073e 0x1a6c43b858b0c16 0x157420c8918873f 0xfec29985448bff)) (q (w 0x24664d988da8cf3 0x272641d86730aba 0x13dc1bf89b308f5 0x17544e4830f11ce) (w 0x162c41d860b0ce6 0x26ce398855d073e 0x262624184931311 0x184c25d839506b5))) (q (q (w 0xfe4390818d0252 0xc4428b851d0a36 0x13dc1838867062a 0x14c42ea85850c9a) (w 0x182c427862d1312 0x1cbc2c589310fea 0x116c386872b1366 0x184e398855d073e)) (q (w 0x184c25f84d112c9 0x1072309c7310aba 0x19420b84a70942 0x152c1f5851b0a9e) (w 0x26e4354878d068e 0x1c3439583430816 0x1961fc87290e62 0x10761a0837f1371)))) (q (q (q (w 0x13dc20e8065061d 0x215431688770baa 0x1a6c4c4860b0ce6 0x162c41d89310fea) (w 0x184c398855d073e 0xd041b189b880cb 0x136418784fd083b 0x2624427858710ce)) (q (w 0x184c03284bf1262 0x1961cf87310aba 0x1752253c7dd0f2d 0x129c309c4f711f2) (w 0xe7c032810f0922 0xd1c1b18950894f 0x1e5e08784910f16 0x11fc21983650019))) (q (q (w 0x15fc28c47dd88fa 0x1f742fd857b0aee 0x1c8428b89e50cf2 0x13e417f83070e5a) (w 0x213c43b872f1322 0x1edc4d1860b0cfa 0x162c41d89310d36 0xdd438687230e56)) (q (w 0xcfc1a084db097e 0x43c24887970e52 0x1961cf8065094e 0xad21cfc2790b99) (w 0x134c1a244a784f2 0x17640f344d389aa 0xa3c14044d58b8a 0x1f5228cc2bd0576))))) (q (q (q (q (w 0x3844ed45fb8896 0x11441e887928f2f 0x1f564f484b68f27 0x12e23eec307065d) (w 0xc1c19849658246 0x16542eb81e49367 0x175e13b82bc83cb 0x4124e4c1e705d1)) (q (w 0xd0c18749e98062 0x26542a549f78682 0x1a7420c89f4932b 0x9e40f882f493eb) (w 0x27ee23a82b693f3 0xd12334c0d90cd1 0x9e417b49fd87a2 0x28061ca858093ff))) (q (q (w 0x211c416846b0952 0x280e1d683f2905b 0x28163e8844b0fa9 0x1f52503c44b0fa1) (w 0xe541fb4a098746 0x28261a18a089417 0x26e2506c4d30975 0x281a507c34106ba)) (q (w 0xd7c1f74a0788a2 0x1f4433f84ba9423 0x15742c3467f875a 0x171e2e3861c9427) (w 0x187612282490b39 0x2042416c4191059 0xf3446f4a15850a 0x286628a8512942f)))) (q (q (q (w 0x286e3fa86470959 0x287621980df08f9 0xfba3d2c3a50f49 0x10cc23e4a1f874a) (w 0x288e1c087d69443 0x23aa512c27d05f9 0x27b43904a27879a 0x17a413245ff8bfe)) (q (w 0x27b60ed85288e43 0x22da514c36d07ed 0x10d44b248b784be 0x6e41b685129457) (w 0x28be1b488aa945b 0xda423f80a312a5 0x28ce46483449463 0x11b251ac36107e9))) (q (q (w 0x17bc2574a378832 0xfcc1fa839506d2 0x128c23587268bdf 0xfd42f7834706d2) (w 0x11aa251c6470c7a 0x275439745ef8832 0xc3c41683a50d16 0xfcc1b483810e4e)) (q (w 0x120c4fb8135101e 0x13dc241855d0f7a 0x1c940c189f7026a 0xe04407472f80ca) (w 0x13dc3978731021e 0x1c940c189f7026a 0x1fd2397c72900ca 0x1cc42ae87bd0946)))))) (q (q (q (q (q (w 0x4d44078381021e 0x120c032872513ee 0x20b62ae883e8947 0x13dc39484a30e5d) (w 0x1c940c189f7026a 0xe0418744a380ca 0x13dc251880f1276 0x1c940c189f7026a)) (q (w 0x10cc23d44a380ca 0x203417b472f86ba 0x15fc48a87bc9473 0x151c4c884a90a66) (w 0x199c34586470a96 0x1edc3fa82390c06 0xe5439680870a2e 0x203c1f9835f070a))) (q (q (w 0x4d438687230e56 0x1e4032872513ee 0x1344187872906ea 0x60c25184bf09b2) (w 0x12a442b84708947 0xfbc1d284fe8e1b 0xd1c34e85ee8e47 0x1f1a34ec54d0e46)) (q (w 0x24a4362817b05a6 0x120c4c487270d3a 0x19439289f7026a 0x4d41fa469d8aba) (w 0x1c8e032872513ee 0x1c9c20c855d0bfd 0x12fc26c830f141e 0x4d42a6869d09ee)))) (q (q (q (w 0x1aa4032872513ee 0x288a2ffc7290f1a 0x43c032872513ee 0xd1c1af89508d3b) (w 0x17fc398810f0e46 0x17fe25180650e4a 0x17fc349c8f90d25 0x1c8e2a684fe8bff)) (q (w 0x1edc0bd82d313cd 0x13da395c4990d8a 0x1cc4087872b0d26 0x17fc268867f0e46) (w 0x4d425186a90f1a 0x128e032872513ee 0x1b7c39484c511fd 0x17fe2ae84a310ce))) (q (q (w 0xc3c349c35f09f9 0x19fc1d684cf07de 0x219c2ae85ff0d1a 0x1c944fb81350a9a) (w 0x2542187c4a300ca 0x1cc22ffc4f9120a 0x184a33fc30f0d3a 0x1c944fb813509b6)) (q (w 0x1cc4087833f00ca 0x184e33f84a3061e 0x17fa346c35d0f15 0x184c346872713ee) (w 0xc3c398810f0cfe 0x13da187c0650e4a 0x162c25f860b0baa 0x4d433f830f12ae))))) (q (q (q (q (w 0x219c032872513ee 0xd7423d40658946 0x128e12a82b4861f 0x14922eac9a50689) (w 0x158c2db45ff83b6 0x28c00646138aca 0x13ea34ec0210cff 0x1aa60fa8235036e)) (q (w 0x14b2392c36b08fd 0x7cc17c472983ee 0x1cb6249847e8e57 0xbf23c6c3170dc1) (w 0xc342c447bd83ea 0x219e0ed82328f8f 0x14742db48f985d2 0x1d439b48ff8a36))) (q (q (w 0x245603a86f8920b 0x25461668311065d 0x255e08b811b0b31 0x262626c84d70689) (w 0x269618082cb065d 0x283e11d823d0319 0x28ee17c829105f9 0x1be251ec4d90f19)) (q (w 0x1a439b4a3f80d2 0x290e0fa82f89483 0x8da522c44b086d 0x8da0dec8bd037a) (w 0x15344894a47804a 0x236622888d89493 0x7f611a81fd046d 0x292e25d80a7096d)))) (q (q (q (w 0x2262526c3b907e5 0xf2c1dc4847908e 0x12bc42b846a9133 0x1e6e3cd850a90af) (w 0x20c04281d11249 0x90428b87ac949f 0xbe405282f48f5b 0x53c10b805c94a3)) (q (w 0x65c11b4a53829a 0x220445388c494ab 0x234c28548a7861a 0x296612f855094af) (w 0x11fa52dc52f0a91 0x12e252ec47b0d3a 0x1984491445188a2 0x1146228834494bf))) (q (q (w 0x32421c8430665 0x11344fe4a618142 0xfcc1bf84bd0976 0x22641fa49fd87ee) (w 0x17ec23f489987ee 0x23a41fb85fb87ea 0xe041b8436b86d6 0x10c4531c48108fa)) (q (w 0x299e33e857694cb 0x8ca228c90f08a1 0x29ae1998a698472 0xaea536c1b303f9) (w 0xbdc3a44a6f836a 0x15aa538c2ff060e 0x1440de4a7388a6 0x29d61fa83f306d2))))))))) (q (q (q (q (q (q (q (q (w 0x144a421c2c31085 0xd8c1a24a77871a 0x29ee208855494f3 0xd5a53ec25f0aa5) (w 0x154a1abc3350b8e 0x179411445c7914a 0x2a0612f82a694ff 0x24ba4c5c2411315)) (q (w 0x17ee1b488d50bf6 0x144a2eec5dd0451 0x120c4e7492f86d2 0x2a0e12a859e939f) (w 0x12ea542c4bf1189 0x2a1e3288439089a 0x128a544c25f115d 0x169c11482e5032e))) (q (q (w 0x28c2ac4a8b8bca 0x2a3e1af8a76951b 0xdca548c55d0ef9 0x10241f94a938702) (w 0x1ac03a86a4952b 0x1bfc03386b0952f 0x216c0324a97952e 0x2a6e067846c9533)) (q (w 0x162a46bc3a911ad 0x8ca461c3071186 0x113421d4a9d85de 0x8da550c4b1153f) (w 0x36415e4aa38366 0x72411a4aa58366 0xbe2554c1cf154f 0x2a425e4aab9176)))) (q (q (q (w 0x2abe14b82f4955b 0x2ac60e781c9045d 0x3fa559c44d086d 0x7b40fe402f805e) (w 0x7a45554ab5846e 0x2abe1478aae9557 0xaf255bc1b30469 0xe6c1f54ab9851e)) (q (w 0x2af62198a629577 0x12f625e890f076d 0xd1255fc1b30579 0x221c2a94ac18852) (w 0x2b0e2ae876a8aa7 0x1af2562c55d0f11 0xf5402f4ac78aba 0x8d2564c081010e))) (q (q (w 0x6dc11b41ab8356 0x2b360d581949597 0x258a567c0210fc9 0xd0426d49638ab6) (w 0x14c43844ad1867e 0x11f44af80e295a7 0x2b5e0db823495ab 0x7a40f98acd0019)) (q (w 0x10341a24acd8466 0x8411a4ad98816 0x19ae33582f495b7 0x70c14483c50d11) (w 0x16142c18545040e 0x145c2a342078a8e 0x271a56ec2410d13 0x20f24e3c285011a))))) (q (q (q (q (w 0x23042924adf8902 0xe6c2564ae19262 0x1ea611c87a895c7 0xdc2572c1290971) (w 0x2b9e21d89b90012 0x147a4b9c53112e5 0x2bae0eb8ae9871a 0x204a576c1e10a49)) (q (w 0x2bc64ac8aef832e 0xc82579c5e70b29 0x1a6a18fc31f0326 0x106438643218f96) (w 0x1f2e0898a1a8e1b 0x103a50dc3890a3d 0x11f2207c3410686 0x208c2c24af5814e))) (q (q (w 0xa0257bc54f1047 0x2be615d82b50142 0xfca57dc1db0459 0xe2c01b4afd826a) (w 0x2c060f6823295ff 0x1c2a581c1f70465 0x73411a4b0589f2 0x6b40ca41cd83a6)) (q (w 0x7cc5304b0789f6 0x17a584c2f705f2 0x2cc0834b0b8096 0x290652086aa961b) (w 0x2a8246cc49111b1 0x13844c34aa1814e 0x2a6e2728a9a930f 0x2afa51bc4dd146d)))) (q (q (q (w 0x137c16a4abf81c2 0x209e270882685ab 0x27d24cdc4df1335 0x1c53a49f589be) (w 0x16de28185b694eb 0x23fa42bc4dd10ad 0x140c30948ff8a02 0x39c00480e88c27)) (q (w 0x3a626e85ee81cf 0x1c322f7c4df1235 0x16ac03b44dd89ba 0x12cc1dc40778b26) (w 0x6cc28c45ab809e 0x1c004812e8e1b 0x246e1d68a94825f 0x1a0e074855d0d05))) (q (q (w 0x1492587c0230a25 0xeb44fe4b1190ce 0x68e00c81a29627 0x8d258ac31f0541) (w 0xdc423f4b17832e 0x2c6e2ab84fc9633 0x1e1a58eca610569 0x145c3c24b1f8a2e)) (q (w 0x1c1d8858c8f0b 0x296e43b8a5a9643 0x14a2591c55d0ee9 0x27c0984b258736) (w 0x2ca604f80e2964f 0x1a1a595c09f05ed 0x37415b4687952e 0x129c0d884fa965b)))))) (q (q (q (q (q (w 0x2cc626c88e6965f 0x1df2599c26b0329 0x79259ac6f3098a 0x13c09842038406) (w 0x15da59bca5105f2 0x2ab417b4b398a2e 0x6dc27e4aad8256 0x2cf601283f49677)) (q (w 0x12ea59fc42f12bd 0xc5c4624b418252 0x2d162ac870a9687 0xbf25a3c3b30ca1) (w 0x8415b4b49813e 0x40a5a5c279094e 0xe0446f4b4d8c3a 0x1b6a46fc47d0902))) (q (q (w 0xbfc17a4b4f8252 0x2d4e1b7851296a3 0xfc259bc4b3166d 0x37436043f186c2) (w 0x2d5e12186a496ab 0xada5acc1a90469 0x6d415a4b5b81be 0x2d7e02883f296bb)) (q (w 0xadc15d81b11665 0x2d8e34b8a1296c3 0x258e25589630b0d 0x1fd43db86470d16) (w 0x2d9e1a786fe96cb 0x1c225b4c7fd0465 0x2db63858b6b89f2 0x16dc47f84870ae9)))) (q (q (q (w 0x2dc612f82a896df 0x652411c8230aa1 0x208a5b9caaf1562 0x233a411c30704be) (w 0x28ca5bac04d00a2 0x15625bbc4cd099e 0x7a45284b7990f2 0x1d9c0cf873696f7)) (q (w 0x1e7e3cf850a96fb 0x17f25bfc10b0dd5 0x4745bf45fd83c2 0x23ae475895e96ff) (w 0x2e0606780bf0d9d 0x1b6a286c19f0a19 0x1bfa5c1c113023a 0x1b8a5c2c4df09c2))) (q (q (w 0x30439c4b87821a 0x149a060cb810d8e 0xe542934b899182 0x29fe53f858a9717) (w 0x2e3635e80670e15 0x10bc48788df0971 0xe0c1c6878a921f 0x2e3e06782aa8707)) (q (w 0x4b40fc8b1b05f9 0x7d445e46518ca2 0x1e6e3cd832c9637 0x2e465b98211045d) (w 0x2e4e21788dd0fc9 0xada5cac2410661 0x2a325cbc27b151a 0xf6c29e4a8d94c2))))) (q (q (q (q (w 0x35c06d800c87b7 0x29f620c8a7c9733 0x9424aac9551029 0x14c45764b9b839e) (w 0x20c0e8825095db 0x5c43834b9d810a 0xb144ce4b9f8daa 0x2e8613c8558933b)) (q (w 0x2a45d1c0a108f9 0xb760c982dc974b 0x2125d3c3ff1271 0x5425d4c21b042a) (w 0x19c3804bab897e 0xc444d04bad8d66 0x56e0ad87009343 0xb925d7c25505ce))) (q (q (w 0x2e2a5d8c30710ce 0x2e2e11983f303b6 0x20f234fc69f086d 0x6644094bb387e6) (w 0x2ede2a68af8976b 0x69a0b0c1610e01 0xbda5dcc2290026 0x6925ddc12104e2)) (q (w 0x65c3f24bbd802e 0x22ce4598524977f 0x265a335c1f30cd5 0xc242a381df0ac6) (w 0x21dc29289d10b0a 0x1814304887d109e 0xc1c40a89550c06 0x146c31149558a62)))) (q (q (q (w 0x127c1e0856307c6 0x16144688547008a 0x21dc4918525118a 0x182443e87b7109e) (w 0x14c419686030c0a 0xbe4094882887c7 0x21f43db852503b6 0x188e2b78584893f)) (q (w 0x4a43ff49978a8e 0x1ffe414883d09a2 0x2f062bb857f0a8d 0xbfc18b849f0dd1) (w 0x14c431183e2893f 0x16542e78bb88c47 0x145c0cf850a9773 0x23fa5e2c7711787))) (q (q (w 0x2f1e2c285770886 0x181c427867d1426 0xad415f832d0c0a 0x153c2a8825504b6) (w 0x13e40da87751646 0x2f2618387150eae 0xfe41f283f50ec1 0x2ebc15a4bcb868e)) (q (w 0x182c5d7c32d057e 0x2f2c4ca854b0cda 0x145c4ba850b032e 0xc1c3db8bc90ee2) (w 0x265644387990bf2 0x142a5e4c1b50fc9 0x2f243b88517177e 0x1dcc4ca87490f32))))))) (q (q (q (q (q (q (w 0x2c8c52c49958e4e 0x2f2c2a54a598eea 0x13e43b8851712ea 0x2054304887714b2) (w 0x221c3cc87b71096 0x4a43744bbf8e72 0x19f45e385869793 0xcb43028607109e)) (q (w 0x95412c82f505fe 0x1dd4591854f0aa2 0x1ba25e3c7150eae 0xcb43ffc3170ffe) (w 0x2f2c2a5866d0c16 0x13e43b8851712ea 0x221c3cc87b7178e 0x2efc3a4884b03ea))) (q (q (w 0x1dcc39389950e72 0x1d841fe833c932b 0x23fc3e886330a96 0x1274221876d083e) (w 0x16142c38533097e 0x1814304884f10ee 0x104438a876f0eae 0xcf40b089b2867b)) (q (w 0x153c2a8809504b6 0x1edc44387751646 0x11142c34161860e 0xf9430983570aea) (w 0x2b742a5853306ee 0x1824427867d10ee 0x1dbc3ab86050c0e 0x26ca1f2c5170e2a)))) (q (q (q (w 0x65c0cd83e5175e 0x145c4ba850b0032 0xc1c0b084f90ee2 0x5863db87990bf2) (w 0x107e24e84430c61 0x284c1888af304c9 0x146c2998535083e 0x2542a5854912e2)) (q (w 0x181c33e8605109e 0x16da132c60910ee 0x11041be82cd05a2 0x12762ba85770a8e) (w 0x14fc2c183c5083d 0x21dc132849d0a36 0x181c304884f0cfa 0x20a2132c0950c0a))) (q (q (w 0x6e406a800d168e 0xb4c15a82b70d9e 0x954132832d057e 0x2c8c2a785510822) (w 0x1dbc3ab877509fa 0x1d243ff82a30e2a 0xf9415f832c84cb 0x640cb819b094e)) (q (w 0x1dc428b89750a16 0x1d243ff826509f2 0x221c3cc87b702c2 0xc5c5e48a7082c3) (w 0x1ffc19e832c8337 0x15443a4809504b2 0x1dd45918a590a9e 0x99427c8bc484cb))))) (q (q (q (q (w 0x221c3cc87b71096 0x1dcc4ca81610e72 0x2d2c595800c82c3 0xbfc15f85cd0fda) (w 0x99613c83310666 0x25541f1849f0e91 0x14c438a876f0eae 0x340968828867b)) (q (w 0x1d2413c887505fa 0x218c334872715da 0xafc42582d30d9e 0x1edc29281db067a) (w 0x13ec27f887d0a62 0x22e20b0c1610a42 0x19c41f9433d886a 0x22a458e43e391e2))) (q (q (w 0x20f21f2c1b514de 0x1db44d787d5075a 0x1dd421f84c10886 0xdf42ba441f897e) (w 0x107c47f81030a96 0x16141e485350b3a 0x13e43ba8b231426 0x107e38a876f0eae)) (q (w 0x115c00680d90201 0xfcc4c08b970762 0x26442c383750ab6 0x25fc49484f7097e) (w 0x13f438a876f0eae 0x16dc22287b2893b 0x1d841fe89910c26 0x152c2a383f9093a)))) (q (q (q (w 0x1b3c20f87710a2e 0x212c4f782d3059a 0x199c38a876f0eae 0x59c183868b0cf6) (w 0x180c40a82bf1366 0x11044d7449f82c2 0x15e418887ff11fe 0x17e638a8757065a)) (q (w 0x1db417f84c11425 0x7e430f8b4705f2 0x19a443a800d0872 0x212c21f84f90eea) (w 0xb4c16686cf11fe 0x152c29785f9057e 0x180c38a87570a92 0x584345867b0cce))) (q (q (w 0x2c8c3ba849f0e92 0x12fc4a6443989f2 0x59c29f848309ee 0xccc2bb85790ffe) (w 0x107a29fc3f9065a 0x107e16882cd064e 0xbfc18b89e50dd1 0x21d4006841f0662)) (q (w 0xb4c36782bf0cd2 0x2c8c21c853f1096 0x19ec333860309f2 0x127c3a481610d16) (w 0x195c285441f8ee6 0x1b3c0cb849d107a 0xafc42582d3094e 0x145c2a583f9065a)))))) (q (q (q (q (q (w 0x1dc4301868b09fa 0x2f0221cc1610cce 0x19ec0b38439064e 0x1dc40b086670a2e) (w 0xccc132884a8873 0x1d2420f84fd0872 0x1dcc0b08603093e 0x76c4148ae084cb)) (q (w 0xbfc13c87f10336 0x1db220fc3070e92 0xbe420081290736 0x149449181db077e) (w 0x27840cd44018a62 0x2564498882902be 0x5cc20086631182 0xc1c3a482ff064e))) (q (q (w 0x57e38083170dd2 0x1ce40af884b0665 0xc542e2862f083e 0x1474311851b0622) (w 0x1d5c29888d10a8e 0x199c30187150ede 0x148427f81610d16 0x15043e7415f84ca)) (q (w 0x212c52c8823110e 0x58659187750e72 0x145c4ba81a30a15 0x17442b285c28337) (w 0x1f2433e819b0aee 0x68e28b869b1076 0x204404880031391 0x66c32c85a71762)))) (q (q (q (w 0x17142ca85d90b9e 0x92418387270472 0x1c540af82450482 0x2bec17440038ede) (w 0xcbc285815b032e 0x19ec30585a70f32 0xc2b285770d0a 0x8e438a876f0346)) (q (w 0x9043938249048a 0xe28b830702be 0x1a6c41e891b1051 0x16542e7819b0f92) (w 0x13f42a68003059a 0x1dbc15188530ee2 0x92412282390e2a 0x92c35982410e4e))) (q (q (w 0xe3a4877302be 0x40c0cdc3c50a89 0xde430e86131322 0x15dc2bd85650ac6) (w 0x182c427867d12ea 0x24c441d88770f92 0xc1c124869b0b16 0x184c2a241a38a2e)) (q (w 0x25d44588bcb06f2 0x18243cc867d10ee 0x1c543ab86030c0e 0x2c5c28542658a2e) (w 0x169c47c44018a2e 0x56c11c84010cb2 0xc1c1248265065e 0x1d5c3b787150346))))) (q (q (q (q (w 0x1dc40af82410e4e 0x212c3b9816109f2 0x56e0af87490006 0x15dc33d87990801) (w 0x13e43b8851702b6 0x1d24001884b02c2 0x57c12087270472 0x1c9c11c88b50ee6)) (q (w 0xe3b9815f0482 0x8e434d86611621 0x14c40af82410e4e 0x203c41e415b8006) (w 0x8e40ad82350a22 0x92c35982410e4e 0xc29084fb02be 0x56e1d68a4a8007))) (q (q (w 0x128a0afc3b30ca1 0x68e0da8161857e 0x119a132c2391169 0x14c457044018232) (w 0x20f41d68828883f 0x213c42a89628873 0x127e201896c893b 0x119a116c1970459)) (q (w 0x100c49444a38196 0x171601989888a7f 0x2122ecc033010d 0x45420045f987b2) (w 0x188e29885468803 0x128a317c4010b29 0x180c19640c5818a 0x6342b085508947)))) (q (q (q (w 0x1c403685988c63 0x194606087008c67 0x218a32bc0c50b29 0x24450a467183b6) (w 0xad2367c2e905ca 0x27c238ac291052e 0x10ac3e847278482 0x18343444757826a)) (q (w 0x6a457c460d8a2e 0x1f3e49985268ee3 0x20a3ffc0f50105 0x15743794823828a) (w 0x22c616286e09097 0x65247cc94b04d1 0x278a499c3190636 0x93444e494b83e6))) (q (q (w 0xbf4107832292ab 0x16bc08f496385ee 0x8d4032411f8b26 0x164e11c8197044a) (w 0x16be0c5809111f1 0x16d606785b50c01 0x8ca29bc5370a59 0xc5c37348f9849a)) (q (w 0x272603a8768932b 0x47e0378073023d 0x14da4f1c0750db5 0x241437c453783e2) (w 0xb1416986c6920b 0x30406186c0942b 0x93c5ac4a5988b6 0x2b8612087a094e3)))))))) (q (q (q (q (q (q (q (w 0x1bea579c2c50d55 0x1ab257cc74700ea 0x1d43a34afb80ce 0x2c5e12a85f69623) (w 0xc1c4f882230d1d 0xb144c94b1d823a 0x33c39d4b598df2 0x164041476d8eda)) (q (w 0x2ec60ed8b50975f 0x2efe00380090261 0x2f16096812b0019 0x2f1e0038009026d) (w 0x20a5e4c11d0e65 0x1640a64bcb8066 0x2f3e05a814c979b 0x27a25e8c1cb0575))) (q (q (w 0x16b406949e985b2 0x16b6120899c81a7 0x2b725e9c0530105 0x97c2fb4bd58a5e) (w 0x2f6606a800c97af 0x2f6e27d81b90019 0x6525eec34f0a1d 0x14c43b44bdf8632)) (q (w 0x2f8e5ef86e697c3 0xcb25f2c2c50e6d 0x2d40834be78c16 0x2fae02c808497d3) (w 0x5320ddc1cb0375 0x5f25f6c31d042e 0x2f44082406b80d6 0x6525f7c2d917a3)))) (q (q (q (w 0x1d43844bf1841a 0x2ce43a74bf38ed2 0x2fde01080fe97eb 0x27825fcc10b1101) (w 0x2f842c449e1819e 0x152c47f854897f7 0x2ffe03a876697fb 0xfd2600c5110901)) (q (w 0x4743564c039436 0x30160b280670d6a 0x1f0a603c36908fd 0xda43eb4c098a2e) (w 0x30364fc84fa9817 0x2062136c0d504d9 0x2cb423e8101089e 0x14c4562481981ba))) (q (q (w 0x24b43d186ea958b 0x3046298894c981f 0x2ea25d5c0531755 0x14e629d853907a6) (w 0x14ee0828bd1006d 0x204042838b0071 0x16ae1e685aa8717 0x2eea10dc21b07b5)) (q (w 0x9340f543db8632 0x29661518a5883d7 0x2caa55dc4df1575 0x245464b2b8142) (w 0x7960c481e4951b 0x2de2101c1890405 0x62c12e4b7984fa 0x2cde59b82f884bb))))) (q (q (q (q (w 0x1c1a26fc4df15c5 0x12243504ae396ce 0x2bee0858afa96cf 0x1b020b7c16f0d45) (w 0x5a40b7416b82d6 0xd3c3bc416982d6 0x229a0b7c46f146e 0x9dc00648a78226)) (q (w 0x1c8600287209777 0x212a5e8c84b0b09 0x2a442c48585098a 0x158c0814a918b0a) (w 0x142c00c83569827 0xd5e25285268033 0x10bc46d88e712d1 0x1dc60c88770982b))) (q (q (w 0xb9a103c5b7040d 0x229a60bc30d0216 0x1c2436d8703098a 0x274c1a248a78df6) (w 0x1d4c5fc878893a7 0x5d43524bf98de6 0x5a60b4816b0db6 0x1c0a0b5c0690d59)) (q (w 0x2d6a0bacb8316fe 0x27c0064c1984ee 0x307617b85cd1837 0x8ca60fc1e90329) (w 0x18da610c3f300a2 0xb4c3d6463781be 0x308e12082288f5b 0x2282612c94509f5)))) (q (q (q (w 0x21ea47bc27911ee 0x8cc29683f3042a 0x146210ac1f70762 0x163243dc2bd0152) (w 0x14c0424c27875a 0x26164c282369853 0xbf2615c2b1046d 0x2eec17b4c2d94c2)) (q (w 0x30c609286da985f 0x15622eec5dd0661 0xe3c07e4c33884e 0x112c58c438f8202) (w 0x155258cc43b0682 0x2c645314c358832 0x1bfc2f787089633 0x1cae3958c2e986f))) (q (q (w 0x324bdc0a912f5 0x8044084c25984a 0x1c2426f86fe9873 0x30f621581349877) (w 0x1dce38484e50ee5 0x1f6e57685310fb5 0x2e1438184e70ec5 0x1d5e3ab8a02970b)) (q (w 0x4bc61fcb1309f5 0x1d5c27d4c41907a 0x1d5e41e8c4109a2 0x13e428a87db0ee5) (w 0x1d5c0dc836d0a26 0x1bec2f8883d0482 0x13f23abc00309ca 0x13fc3edc8ad06da)))))) (q (q (q (q (q (w 0x25e23abc83d0eae 0x246c45682530046 0x6cc11a8ab503fa 0x1d5e41e80070eae) (w 0x286c48dc279100d 0xdb4289887f09fe 0x20f43ab84fb0372 0x1f4421587da8eaf)) (q (w 0xeb41f9865d026a 0x216a3abc83d0eae 0x10944ef47db952e 0x25e6473895f08fe) (w 0x277e38384e70ecd 0xfd2620c1710d99 0xdaa621c47f09e2 0x73c60f4c4581c2))) (q (q (w 0x1b32623c235046e 0x20b2624c6c109ce 0x312e38586db062e 0x13fa626c3170dc5) (w 0x13ec4e68c4f885e 0x236c4bc49cd8eae 0x273427e8c51885e 0xa02629c75701c2)) (q (w 0x6440c782b916c2 0x1244575c51f15d6 0x6e43cb836f0a26 0x3844e68c5118a6) (w 0x20a43abc0090eae 0x1de42708706939b 0x2e1462289cc96c3 0x22242cf47578eae)))) (q (q (q (w 0x27360f982fc9113 0x20f427d8757184d 0x64c29e852c984f 0x13345ba85590ad6) (w 0x287400683b3096e 0x13ec46d88e70eae 0x14b2628cc27085e 0x2f561ae89df17aa)) (q (w 0x199c5ea82371531 0x314415889750f32 0xd744ef8b75068e 0xecc25b84cd068a) (w 0x1e2c3ab8a1d001a 0x13ec46d88e708fa 0xfba54ccc27085e 0x123423b8bd5826a))) (q (q (w 0x1b4427086c088ef 0x109c23c8bd4984f 0x31465e0832c97ab 0x1e6430586670cf6) (w 0xb4c4ba8c538cb2 0x8544bb82410a2e 0x1f0262acb8516c2 0x315262bc51705a6)) (q (w 0x11dc5ea847b068e 0x345c284fb0762 0x374613875701be 0x1efa23bca991052) (w 0x1204241855b068e 0x9ec2198a1d0ab2 0x4d421388ca8f7f 0x25f427d4bd58806))))) (q (q (q (q (w 0x2d843ab87bf001a 0x2a64414847717aa 0x2a1a23bca99170a 0x232a3dfc00b025a) (w 0x1ad2465c8cd1582 0xeac25b4a8789c2 0x2b06273876a9533 0x315638484e70ed1)) (q (w 0x3fa560cac10e15 0x13843854c59889e 0x11dc27e4c5b8efa 0x148c32d854488ef) (w 0x90c5438b568cb7 0x317652d852c950f 0x12ea532c0df14c9 0x1d1a62fc3ab025a))) (q (q (w 0x20b4625830709ce 0x12ea416cac105a6 0x17c2625c3af11e2 0xc1c15e85fd036a) (w 0x1bec084809f014a 0xe5423b88b90972 0x20a452584390ee6 0x31842168a3298c3)) (q (w 0x10e41d187730a62 0x312c272800d1496 0x20f441487570006 0x20f44148b7708ee) (w 0x28c40064a3388ee 0x28cc42c847698c3 0x3421888b898c7 0x139c37d4c6598be)))) (q (q (q (w 0x2a6448f4c678e8e 0x18dc0068c4f1533 0x318c3ab8a3309e6 0x944042816898d3) (w 0xb740d881b5105a 0x2b7c15b82bd0fc6 0x3406f80a50246 0x12e425b8a99079e)) (q (w 0x239c6248c4f18ca 0x31a427b84830926 0x1d5c6318a3308ee 0x26cc62683308247) (w 0x216c33b82410c16 0x2b04431855d0a9e 0x10442178127009a 0xecc4e184b70976))) (q (q (w 0x59c2798637001a 0x318c51984770eae 0x20b4041816885bb 0x21ec09380470d2a) (w 0x292c23a842f001a 0x31941d488d711b6 0x124c24888e71892 0x48c16e84f70906)) (q (w 0x48e3ab8c631466 0x23fa0b4c2410a8d 0xc5c18886dd0dca 0x15dc2c185870916) (w 0x221c33d868b0af2 0x31242ae82d30a9e 0x11ec06e8ac10822 0xd141b1847f0f16))))))) (q (q (q (q (q (q (w 0x133c26684d111ce 0x28cc23b8123097e 0x48e6318b8518c6 0xb7635884e70d49) (w 0x122e48f83b3096d 0xc1c296852f15ed 0x12ec6338411009a 0x13fc1d989c3096e)) (q (w 0x13c431b855d001a 0x2e1441e81230eae 0x239c31b44f39582 0x12dc02783cb001a) (w 0x48c279842f0972 0x13b43ab8b85107a 0x109409a44f38246 0x2d5c27286b28c6f))) (q (q (w 0x139437d42438486 0x28bc27f47498e92 0x100c3ab88e718c2 0x20b623b84f30246) (w 0x153c30f8a5b0ce9 0x292c25d8411001a 0x157427f84390fa2 0x1394352870b0496)) (q (w 0x10241fc87570006 0x20b4414812309e6 0x254c32e8a9e8ceb 0x48c27484771462) (w 0x1d5c32e88288eaf 0x19d633a84f30246 0x4d4473842712a5 0x48c279840308ee)))) (q (q (q (w 0x90c46847578cea 0x21f443086670be2 0x14c432d85230a2a 0x12dc3b9839507da) (w 0x4d432e842b0caa 0x102433a87571052 0x48c1fc847709e6 0x1be427387368247)) (q (w 0x223c2c242438246 0x19ec208855288ef 0x120c473857911b6 0x11f44438a7a89cf) (w 0x22dc19780bd0c06 0xc1c27384f702ce 0x139e162855d04be 0x236c33d84110cdd))) (q (q (w 0x20f424188e70af2 0x257c45c800c89e7 0x26dc4c54553907a 0x8462487e510b6) (w 0x10c400689db01b6 0x13dc0b385530822 0x90c41e82c509e6 0x139c63384fd1386)) (q (w 0x2b0441e855d09fe 0x182c40a44e78486 0x12e42458c1a89e7 0x20f44af847d11b6) (w 0x17c642887da8aa7 0xb1412f88891029 0xf2c1e985f08cab 0x277c0bd8c568797))))) (q (q (q (q (w 0x1a7406d85131892 0xd144bc838906fe 0x319c4e1800d0796 0x2b6416e824b0caa) (w 0x154c2088431084a 0x90c560883d09e2 0xb7627f84e707f2 0x2a221c4c3a311cd)) (q (w 0x48c27286f9058a 0x240c23987d08797 0x2b521e9c2dd09fe 0x48c25c847d013e) (w 0x12e460d847c88e7 0x222c63084fc89cf 0xf4e16e83d31896 0x48c37c84e50e71))) (q (q (w 0x1956272870a8be3 0x1d2427283cb0e15 0x10e450243cb8006 0x196e1e984ff05ba) (w 0xbfc18b8b4f05ed 0x181c47f8a668cdf 0x11dc41f832f090a 0x22bc12a82590cde)) (q (w 0x1bf437a870b0aba 0x59c27283cb058a 0x17c432d84f70006 0x18dc3e8425987a6) (w 0xf2e16e825909fe 0xf4e591855d0ca9 0x2f9a23bc3af0f7d 0x9543a486770cde)))) (q (q (q (w 0x1174544854f0496 0x1394162870b0d4a 0x13fc3e884110006 0x9642f8840907a6) (w 0x1a9212cc3cb05ba 0x1cea16ec6b309ca 0xf2e09186f909c2 0x31821e9c3a511cd)) (q (w 0x20e41d883d31116 0xf4e1e983f288bb 0x1bea303cb851052 0xc1c45a874b09c2) (w 0x1fcc197823912ee 0x15dc342860b0666 0x181c27b8167058a 0x20a422e8b610a2e))) (q (q (w 0x316c2ae83cb170a 0x20a2303c25909fe 0x14544d5465591ce 0x29744018513184e) (w 0x28c41b483cb001a 0x28bc32a8829170a 0x10442a788870cf6 0x2e1462d882912a6)) (q (w 0xf2a32dc2590caa 0x1384352466f858a 0x152c12584e18d6a 0xb142bb868110ee) (w 0x100c32d8b610a2e 0x13fc30383f90812 0xf2c62d8b850aba 0x76c62e425984b2)))))) (q (q (q (q (q (w 0x2a1c15585e10be6 0x17865b083cb033e 0xaa400680bd11f9 0x156c2ac8255014a) (w 0x197c4ac867d0af2 0x312416484830cc6 0xe5449182430926 0x10bc25c84b7009e)) (q (w 0x35c006457984b2 0x15e459f847308fa 0x12dc0278c5509f6 0x11ce12c842f0972) (w 0x11cc1c48b3f09cd 0x10bc25c84b7009e 0x263c331447384b2 0x114c2ac852304aa))) (q (q (w 0x288c1a245798856 0xe8c4948a590af2 0x14c41628bb3072a 0x17c441e82590006) (w 0x15e627884730ee6 0x248416e81830db5 0x248a2f9c1670f5e 0xe542f9860310fa)) (q (w 0xc27284f71766 0x1b6a2f9c5f1058a 0x20540bc874915ca 0x2344336860b0f5e) (w 0x4d416e842b0496 0xb142f983f90812 0x1dcc2bc800309ca 0x964239883d0be2)))) (q (q (q (w 0x11ce52c865085bb 0x15e60ed8b510b09 0x1f4446d88e70aa5 0x154e16e8259085e) (w 0x10e43e88c3d1765 0x96416e8553107a 0x2e1442c84fa85bb 0x154e16e84399052)) (q (w 0x239c213895309f5 0x2e142a98403026a 0x154e12c82dd1052 0xb744148b8507a6) (w 0x20e41d88c608be3 0xfcc5c245f39116 0x6f44bb460785ba 0x11ec1a3852b0a1a))) (q (q (w 0x344658433017a 0x145c30383b1074a 0x222c33785f316c2 0x20a41e581230be2) (w 0xb745c2855304b2 0x181e16e866e8be3 0x2e142f8840909c1 0x5ec3e044e185ba)) (q (w 0x8545cc824b184e 0x181c2f0897709c2 0x254c1f68b610a2e 0x195421380bd08f6) (w 0x1024201813517aa 0x2e142a985f107f2 0x96612c82dd1052 0x284a16ec2c50485))))) (q (q (q (q (w 0x97c3458c6703c6 0x153c44b888704aa 0x11fc20884b1017a 0x239c12184bf08f6) (w 0x12c612c855d099e 0xb74258836309f9 0x13342678ac1068a 0x17cc27f42dd84b2)) (q (w 0x96416e84eb09fa 0xaa44a0857685bb 0x19643cc89590cf6 0x277c16285170a12) (w 0xd143c5834706c6 0x2f4266824311ce 0x10bc12c84cf11be 0x1a341a2424385ba))) (q (q (w 0x133c16e824311ce 0x962121c259099a 0x1b6a121c24309da 0x96426886e909ca) (w 0x13ac12c42dd8486 0xe5418b88948963 0x197425f835f07de 0x13342678345107a)) (q (w 0x964121853105ba 0xb76121877309f6 0x133416e83ad15f9 0x90e121883d04b2) (w 0x2e1427f845d09f9 0x96427682431052 0x13b4121843885bb 0x67c4bb43ef84b2)))) (q (q (q (w 0x904629850a8873 0x11761628517033e 0xd1c2ad87a712e9 0x10cc5d2847b0ab2) (w 0x11744bb8a75001a 0x145c258888b058a 0xf2c09184f916c2 0x2e141f782dd1052)) (q (w 0x7dc21c41238486 0x14bc4ac852d055a 0x145c4ba881d0cb2 0xd1c1f6825514c2) (w 0x13e423d855916c2 0x23ac2138455017a 0x13a4203813517aa 0xfbc09183f90806))) (q (q (w 0x2e14414825905ba 0x247a091c2430796 0x2482121c3430856 0x84c02f4259942a) (w 0xf2e041808705bb 0x1d421f6ca790f15 0x1afa1f7c6e31686 0x7cc0de4439862e)) (q (w 0x13861dc83f68963 0xcb2272c37f08f5 0xa6405d44e98b46 0x1dea05dc0ff020a) (w 0x21542558553918a 0x2d622d1c123109e 0x5b435145e18246 0x30dc38145f182e6)))))))))) (q (q (q (w 0x48c08e84aa8be7 0x5ae0c1816a8c0f 0x168e05e86f70b45 0x1946381816d0dd5) (w 0x231232ac1710d7d 0x1a2c29384df05c6 0x1fd43db86610c8e 0xb8e09185310d36)) (q (w 0x2d9232cc3070aa5 0x27c232dc123162e 0xc1c5fd465f8246 0x19be183865a8cdb) (w 0x19b4384839b05c5 0x48c25f8931109e 0x1906091864085c7 0x12fc171811d0cdd))) (w 0x26241ba899085c7 0xb8c34b86588cdb 0x171c123097e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1753174),(2,14794586003383372562438),(12,59485062437019639497666484753062756423),(23,65289410570967669760229511),(50,11677712430),(53,87045573809504273129766936),(59,193138595101796551330933850118),(91,65289853400927223210492040),(93,534854175943384603354314457224),(96,963870386016215063),(98,117570471175457090184601610),(105,118477903405421912725274630),(115,117659959230615),(116,12618090910408166268998),(129,15052993570294320398402),(135,133604085973038),(143,1825612478804273427332050008104978),(145,95),(151,102265051635847),(153,119859250954395),(154,14228791503),(173,1058466873409659027),(175,1058472370967634059),(176,100616454479923),(180,202317388120111),(181,6862913961276924706847),(183,6937153602757642903437406078885910),(186,119857236893723),(198,14905419600110310195234),(205,1657384043480326221),(209,1040432130981044275),(210,10847144907794660253702),(211,10847144912192706764806),(213,96768768680071),(221,126455515504777),(222,1035927981598785670),(230,15637799081),(238,2170465435547780508135207559380998),(241,102816283836477),(242,247605539200129040543652315146),(243,10994736874783114616842),(245,96218878451851),(254,1053944579131490442),(257,247606446115881703097323814922),(259,34714767381633774185717547384786136761868587696162),(266,129206509232267),(269,1941645),(278,96768768688167),(287,202317387653161),(289,8966171583096624423118),(300,1441251946517495837),(302,2028404386284037923462673126735878),(306,129205167054897),(307,11289920813158069854226),(308,11289920815357093109778),(310,828762948898070675),(319,8929066404872709161106),(330,134702725243050),(345,828762947891413043),(362,100949254004974105169363023),(366,918831641232777354),(369,8966171583646313070651),(373,423370803921633306),(388,208914457518133),(391,972895731106570441),(393,58830181072956),(399,12685099164),(400,56631157637158),(414,1094495670428459155),(420,423355959239458838),(425,202317321011280),(427,109411771653780155100643355),(428,12027736546106405347334),(429,6775131975356348764950071230414920),(437,118211392749703),(449,1094502817254269129),(452,986407629835854027),(453,53198934889711963091337350),(455,455612715245090992391564951686),(459,2028466290842674116885172300431366),(463,1094478076094898315),(464,6775141880085588885621298107613254),(485,62871669612204502599942280),(489,1058465223873790159),(493,102816485187731),(497,936862534497353867),(498,8671010147324763955334),(502,73450766923757856256327884),(503,14020579440597115043898),(504,936862535504175239),(512,117570471193471488694116358),(519,117112015798416),(526,8929264583050610270409),(527,7181418538),(528,12470512451469814947858),(529,12470512453668838203410),(540,85772108013592),(552,986407629500252314),(558,6912663599),(561,467996951341241270804879163528),(562,12765845008632473411666),(563,14351864145614343323654),(569,963870386016411671),(571,8929210537655454359691),(581,8117553796213143863435),(590,1032515441575013017177448480794),(591,14698537165),(593,226503422312496),(595,1094477526137757862),(600,8486344547104015343750),(606,8634062630277010899082),(617,121510733349021),(618,2150183021712667094620374800023562),(622,34760011924705551143452694),(623,12765628834750780792858),(624,8634058125027982229642),(625,229255959773244),(626,972895731106586825),(627,66499000725604620498452614),(628,202863922315312),(633,238048227295280),(646,31435871654542306642878486),(652,8929061901822569136274),(667,1058458625931436205),(668,130307832676497),(669,4381495706021814894946548746158214),(671,119311039062169),(681,14020579458185006104636),(700,14020367767013897895979),(704,114363102478407),(709,3539038),(710,1035945575932575878),(711,114363102060679),(712,14499438098204019736582),(713,6308634663),(714,14315123789751604543522),(715,2312442300355490579888528234397714),(716,14942159955973048975366),(717,15089733908562725388294),(718,15089887040847405711394),(719,203417369329714),(720,3449143),(721,8458344226555559255516290570469399),(722,3514655),(723,3547451),(724,4280068013498871275549),(725,128657693171867),(726,51680737878048),(727,282270278373146871828672757766),(728,3383583),(730,26296202859679909463449626),(731,32946327961798488759795746),(732,3547423),(735,3318049),(736,3350817),(737,14499591230488700059682),(738,995381839580504201),(739,1878064824006098994),(740,14315123807345938333762),(741,3187015),(742,103366643826827),(743,3186983),(746,995412079841763528),(747,842273746773524627),(748,7674750854956036858001),(750,2213825487468602114080),(751,2973999),(752,100059584921630),(753,3481903),(754,3547439),(755,3186995),(758,3383607),(759,481935743771099215),(760,85771570913311),(761,8634058124470709272606),(762,1292563883072208918),(763,423371354281492506),(764,8154397742013869195409),(765,127008023109782),(766,32644945066126123295170586),(767,199023081128043),(768,10551929453568162258970),(771,12765561280206010277919),(773,3547457),(774,13873608931871378169917),(775,2028448957264014187361744988487686),(776,14647165200672710262850),(777,4317029045194266574882),(778,3318091),(779,14942313105852063088706),(780,101167351095319),(781,3318109),(782,1842027226665984034),(783,133056745922699),(785,202317321011248),(786,396364600662482975),(789,3481935),(790,3514703),(791,16616688732437931716369072554770653190),(792,1000367381624103139723830427682),(793,14942159963120948469778),(795,986406530055807183),(797,3449175),(798,3514711),(800,3948017612972844769340),(801,2842911),(803,3514715),(805,247616118703174372530829410332),(806,63778923020382),(807,14942313108601580388418),(808,119857237147681),(809,3023207),(810,702645106968354844),(811,16616688722534411402086030355577626634),(813,8965532001020366250010),(814,121510733422799),(815,3959816224),(816,3481963),(818,1441184320109936669),(820,1040432681274515591),(821,842270998598623371),(822,7708107997811721666233842331516962),(824,127005875363883),(825,3449203),(828,202317119479885),(830,3449209),(831,116008611299462),(833,4243161012903638253624),(835,13825851536),(836,202317388111920),(838,8966104026902922125513),(839,423371354281426970),(841,133054800142535),(842,109962371203209),(843,3121246),(844,423388948615282714),(845,3473502),(846,116009685147786),(847,69521278372144197561409710),(852,842269899086979207),(871,52174511276858908223245567086349860904),(902,73146875099735434166681735),(906,103916131229862),(912,1338782651207984607975840436797446),(913,1917043),(914,972895730904776839),(915,51681006313504),(916,1062978718233125003),(917,6936818045462168944774),(918,118210788794518),(919,8966090515553747280019),(950,8043744286519219970071),(952,8929061902373466005673),(962,128658296356969),(965,1094495120471548102),(966,100066027610166),(967,196819561537603),(968,196819561537571),(969,14832836817),(970,13893189833),(971,1040450275608289415),(972,3383655),(973,3837386671082313220134),(974,2629919),(975,166582991773734),(976,51681073430560),(977,10551947470165694996502),(978,129206509478033),(980,238056146141216),(981,102816283074587),(982,463919143285162009),(984,119311441690777),(985,206715971493976),(986,8486484160886587252763),(987,3383390),(988,1612345296145539119),(989,11437373169657520209951),(990,1058448728716075162),(991,8929210537655118815371),(993,57180913598520),(994,63777983365176),(995,1711427238203187229),(996,3481959),(997,3468402267055859392541),(998,63778587394136),(999,13356379571894910541866),(1000,1058466873409683663),(1001,1094495670428688586),(1002,8929215044004330766538),(1003,119311240388806),(1004,113813212455110),(1006,175925820325920),(1007,56631157719088),(1008,1094475876802961555),(1009,8966158060750453784723),(1010,129205167055014),(1011,1058448729051619463),(1012,11142297321521979711530),(1013,103366643630123),(1014,1094477526137757846),(1015,13893156945),(1016,1094478076094898346),(1017,175925618925600),(1018,3506270),(1019,3468397745861227175958),(1020,13960339527),(1021,96722109052197495193927712),(1022,1058439924568932382),(1023,65591900280288359054712972),(1024,13208693013374449803334),(1025,968386083359498375),(1026,120410416398475),(1027,1040440377856114857),(1028,1657373596508954672),(1029,1044962120431952007),(1030,1094477525801844870),(1031,13893157009),(1032,282280554095039643588122443794),(1033,170427993702438),(1034,175925820325936),(1035,16443408569),(1036,65289927187904618030137497),(1037,118211527385238),(1039,2629947),(1040,247613398288011824690650169360),(1041,66800826099905187118456968),(1042,3121473),(1043,1558295504352436253),(1045,707150362641645626),(1047,3416379),(1048,102814874558598),(1049,103366642786331),(1050,73752592536779443454320793),(1051,1058466323049865370),(1053,3440734),(1055,522465939313590304),(1056,2629943),(1057,2029358041783033077782),(1058,777500098112323837167787278395),(1059,188573224206392),(1060,8486470664938361307336),(1061,133051376902172),(1062,1040432131183337622),(1063,3416445),(1064,1062978718233223343),(1065,127005875372207),(1066,3416411),(1067,27506309415048039130251290),(1068,127008023118031),(1070,8633918497494601515146),(1071,990912328639307915),(1072,1044962120432017583),(1073,127005875364010),(1074,51680267993117),(1075,11812593707),(1076,196819494158374),(1077,118211795427475),(1078,102816149790859),(1079,972895731307430035),(1080,100616656593031),(1081,1035930179346415643),(1082,842274297670213779),(1083,3481969),(1084,1053958323832209555),(1085,8929174493463661822102),(1086,3383659),(1087,127007553347719),(1088,11585037195888474431514),(1089,11745411121),(1090,6494024117452704669832),(1093,118211460325511),(1094,12416630957),(1096,522468138336845856),(1097,8486484158686758821927),(1100,1053962173465280650),(1101,102816753819802),(1102,102816149790893),(1103,2213875032012842336282),(1104,1094477526070509718),(1105,2028404384168011861222355525255174),(1106,3416435),(1107,8634058113479887675422),(1108,129204361674891),(1109,129206509420683),(1110,129207314800838),(1112,100066027577372),(1113,1630399283516506219),(1114,129205167063215),(1117,12685009069),(1118,11745444009),(1119,11585073225236054728730),(1120,3416427),(1121,51681006338090),(1122,208914390679612),(1123,13893157025),(1124,127007553347785),(1126,118211393167510),(1127,1094495120404332698),(1128,202317320814640),(1129,3449191),(1130,127008023109834),(1131,129207314784410),(1132,121510733488343),(1133,129207314825421),(1134,118211594215559),(1135,995413729243398294),(1136,96768768565387),(1137,99517681959056),(1138,118211795796118),(1139,14564384972),(1140,968389382498336903),(1142,14832853192),(1143,1693417237404647449),(1144,114363102093451),(1145,1914089222441615402),(1146,1035929630799093894),(1147,73450729886136376067539078),(1148,96218878656657),(1149,1094477526070542490),(1151,4021863132213474132002),(1152,1094495120471548054),(1153,1058466322915647686),(1154,113261911916591),(1155,118211594494102),(1156,968374535333232778),(1157,118209782145162),(1158,11409686577),(1159,1094495120403939478),(1160,10551929440923711389721),(1161,16241975463),(1162,100060860170287),(1163,63228227551288),(1164,13651649080867781771379),(1165,8966158060200966676649),(1166,127007620407462),(1167,8634067138824709456076),(1168,175925618802717),(1169,24294285386),(1170,109412682498185),(1171,2028466291749516060052333485178886),(1172,14564294809),(1173,486432744248049696),(1174,86441664356061815668711446),(1175,1044962121573064870),(1176,3407966),(1177,103916399558813),(1178,900821639964467334),(1179,3039579),(1180,58830180974640),(1181,120410416455825),(1182,24696946729),(1183,134156727762995),(1185,102815746965565),(1186,8966176068551893532811),(1187,1035925232752582790),(1188,12507189738243388162054),(1189,846779546028187787),(1190,63778922938460),(1191,226507180834876),(1192,21475270688),(1193,1040450275608510671),(1194,102816082665617),(1195,122407096840658888262115334),(1196,3547447),(1197,423369154989801494),(1198,423386197420032025),(1199,118761685926023),(1200,990910679237206161),(1201,842272098311438490),(1202,990912328638898323),(1203,1950088878576943126),(1204,8486475169637500305608),(1205,544757697290793403921059741836),(1206,120410483581133),(1207,175925887434793),(1208,1693555777816100905),(1209,58830852178000),(1210,24025817158),(1213,116010826260627),(1214,129206576603275),(1215,129206576603341),(1216,129206845038792),(1217,7674566194725924208775),(1218,1612384885275426919),(1219,12765561280205473407007),(1220,14832697501),(1222,238048294404128),(1224,940931147612221364751787589666),(1225,51681073496096),(1226,113260167282749),(1227,14021182880059786469424),(1228,199018786021455),(1229,12765628834200219279389),(1230,51680737886240),(1231,824242854582960266),(1232,1842027227269890082),(1233,58830181064783),(1234,1441184319908610073),(1235,486439341317816352),(1236,127000640020519),(1238,8486466158589753491595),(1239,63779392700498),(1240,1666395641519759447),(1241,175925820260384),(1242,208914994782300),(1243,176479401828434),(1244,8929206035155875692742),(1245,824258249557745814),(1246,972895730301067417),(1247,12322848430735546228806),(1248,14905419602859626168354),(1250,1058466873409249419),(1251,1378133375638200343),(1252,1053955569616281631),(1253,111838108835827811051290708),(1254,842270998598467723),(1255,118207567044679),(1256,199018786037837),(1257,8523368657785053659340),(1258,208914927673436),(1259,8966104026352293486731),(1260,16443408573),(1261,1040450275608019079),(1262,972895730502123655),(1264,11437787517865735675935),(1265,85767208951836),(1266,1058449279075721355),(1267,226503153811488),(1268,65288746528717261354746001),(1269,1090000317138518221),(1270,199023081119818),(1271,21475319849),(1273,136128068501605072126751667825461470355474),(1274,4243215057748501389391),(1275,14295613486),(1276,8966176069101918019757),(1277,8006855317920656318642),(1278,120410416431258),(1279,1094478076094898330),(1280,114363101438023),(1281,129207314809039),(1283,1058466323519676623),(1284,8929215044004330725581),(1285,13893156939),(1286,986399382491603098),(1287,14905419600110645796898),(1288,1040445877025063113),(1289,208914927550524),(1290,12215058489),(1291,121510599155912),(1292,127006881923177),(1293,15638077608),(1294,1094493471136735379),(1295,1058460275534569670),(1296,1094493471136465043),(1298,1094477525197996179),(1299,121510196502728),(1300,127007486197895),(1301,1094495670428213395),(1302,1044962121035997319),(1306,114363102470279),(1307,12618090910408166268950),(1308,8965964399367460831366),(1309,102816485294234),(1310,995408229805039670),(1311,100060860170257),(1312,927841588460568607),(1313,1058449279075868826),(1314,981904030141407378),(1315,109413152407687),(1316,13356032115),(1317,120960977551507),(1318,8634058125577939419274),(1319,7674741838960152158348),(1320,103366643761299),(1321,544755278406032920444406988938),(1322,11745443879),(1323,231454177812518),(1326,972895730300936330),(1327,28522143818),(1328,98416425255046),(1329,8486470663288824971398),(1330,69521315270132644193656966),(1332,11745443889),(1333,1441248099434954784),(1334,8633913996643820191879),(1335,1040432681274695830),(1336,100617059377297),(1337,16443449524),(1338,7933036814229268979851),(1339,1040450824424702118),(1341,203423812050994),(1342,111829918476942290041921591),(1343,423364756406353958),(1344,11437499272096421175334),(1345,203421664567378),(1346,208922041212988),(1349,1072111691360620170398830813226),(1350,1099011909875818634),(1351,1040450824827379878),(1352,14020615486986320183356),(1353,1035947225669755014),(1354,13893189777),(1355,13825605679),(1357,12617969311018801094687),(1358,851283145722814619),(1360,133055739748507),(1361,100617059385479),(1362,824256600088977543),(1363,101716638163113),(1364,12416573609),(1365,102816082665626),(1366,986399381686542483),(1367,102816753819818),(1368,101716571013289),(1369,995415378779332754),(1370,837765749569536138),(1371,100617126535303),(1372,833266548525547670),(1373,12322906976431257542726),(1374,73450730012249808406995078),(1375,968374537145409671),(1377,133054732345422),(1378,133056611393645),(1379,133050571595792),(1380,53199082463666751790989448),(1381,127005338452103),(1382,842272098177376402),(1383,1058448728514551943),(1384,121510666248348),(1385,15704367134),(1386,7969961829223346929810),(1387,127005405601927),(1388,14228791441),(1389,96768768532615),(1390,202317388111919),(1392,51681073422368),(1393,1035941169831927838),(1394,990912328639144093),(1395,4908912642396202648349303235002568),(1396,15638143144),(1397,4908920073965484100296704517128338),(1398,199018785759279),(1399,170435509936178),(1400,238055475044402),(1401,100065222270992),(1402,972895727415115923),(1404,113262180384815),(1405,6862837339606898417691),(1406,14228775114),(1407,941344690761965702),(1408,129204428857517),(1409,129204428857483),(1410,129208119345182),(1411,1053941280596656295),(1412,6936818041062713122950),(1413,918845935957803149),(1414,65288783476248604570755208),(1415,1044962118284271751),(1416,927843781712404511),(1417,129207314800794),(1418,73751338014049648795418772),(1420,599232500292500697545736077446),(1421,129205167055017),(1422,3468397745862233817119),(1423,133056342933609),(1424,1058472370632253579),(1426,1630361895087759402),(1427,981870491076845706),(1428,819740354534367366),(1429,103366643605651),(1430,968375087236792473),(1431,8966171564952333508777),(1432,121510599254173),(1433,842273747646120104),(1434,1089990967061004381),(1435,8154375214670621786268),(1436,206715971493944),(1437,133052652380295),(1438,114363102191751),(1439,1094495120471548039),(1440,990912328102273181),(1441,208914390679581),(1442,1098993769745629214),(1443,1058466323049701515),(1444,842270998262898835),(1445,1094477526137757831),(1446,247613398103517356856889974818),(1449,1044962121572728967),(1450,968374535332282392),(1453,968375087236792467),(1454,1040432681274720431),(1455,114363102224523),(1457,63228227584060),(1458,73448811005867911578877978),(1459,684626314170916880),(1460,8670762444389066588190),(1461,133606165790750),(1462,127001244287006),(1463,7626473246008580983934069625913378),(1464,11437499272096421175318),(1465,842274846889312426),(1466,1094495120404078731),(1467,1040453024655999183),(1468,9003105611335123452051),(1469,846779546028318867),(1470,8486430115490425069607),(1471,981870484633411611),(1472,963853886832238615),(1473,85768014356507),(1475,6862891406993494630427),(1476,1878060425422651434),(1477,109415461453000495118254187),(1478,133050571571247),(1479,11437373169657520111647),(1480,6973711534709099806886),(1481,73450914497709894297575559),(1482,175925887361056),(1483,1099011912090706067),(1484,118207768879242),(1485,101716705263788),(1486,7674629255567074533516),(1487,126454038577185),(1488,1099011913835569335),(1489,972895731106341011),(1490,118761685672083),(1491,481936842477142033),(1492,1067467472507240593),(1493,56825417187140971892138077),(1494,117657408553007),(1495,7674768860558251925640),(1496,102816283074603),(1498,1396146124410445865),(1499,6863017558368784269427),(1500,411078048925814595148352666896638757109794),(1501,842273747645841542),(1502,10847144907794660253719),(1503,119857237680263),(1504,13873608925271153901616),(1505,196819494035503),(1506,120409073868934),(1507,119859250946183),(1508,6863008500583537827867),(1509,7674750846159474008204),(1510,66498483964537087903039633),(1511,66498779112442267255906444),(1512,14020615452898238103580),(1513,7674566196924947456136),(1514,1094492920978464918),(1515,4243174508307478405146),(1516,824242854582894726),(1517,1053942929327014026),(1518,1612345297286586406),(1519,851283145454321821),(1520,128656685768782),(1521,62266653421680964301078556),(1522,113261912113209),(1524,65289853400915678606860424),(1525,7674768869354546372753),(1526,544750745893543643508466991252),(1527,7969817691493806317718),(1528,98967926169768),(1529,128656685744175),(1530,13872987473606244515896),(1531,65288156192370657376403591),(1532,777499493317219479498038566943),(1533,14020579451587936239676),(1534,111224274817874524841050146),(1535,1035941170838364191),(1536,1040449725516800150),(1537,128106997792936),(1538,5801308944721869864786460504481814),(1539,1040450275608486038),(1540,56631157784632),(1541,1040450825364340943),(1542,8966153551103781167277),(1543,708167594684214036332414230550),(1544,63778855829596),(1545,15053070140284078719042),(1546,73450914547251691101208776),(1547,1414162721943052317),(1548,968376736571383955),(1550,846779546229465222),(1551,842272098110234792),(1552,936862533759131787),(1553,166029410254886),(1554,73450729886136374725329030),(1556,7674638256169058181259),(1557,824257149844930711),(1558,6899847980176555196550),(1559,6936818045460759527558),(1560,842258351797813276),(1561,1099011914171326642),(1562,1666395090153300018),(1564,2312442299146564760276648040136722),(1565,104580717400684026562592794),(1567,126458535731354),(1568,927825091356794911),(1569,118211393142934),(1570,118211393020039),(1571,842274847224881318),(1573,990912328505090187),(1574,102265050865722),(1576,13873609044021295382576),(1577,197369316966448),(1580,65289853522512868277403784),(1583,990912328303599755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44e18681130cb5 0x182c427866d0dcd 0x12fc2c589310226 0xc1c38987550eca) (w 0x2e0c32d46598246 0x16da32dc4bf060e 0x1d6c38c898906ea 0x26441a589748cdb)) (q (w 0x19b428b87910f1e 0x13e428184bf13de 0x16242c385650ac6 0x213c2c5860b097e) (w 0x48c41d88d31262 0x196c1718659060e 0xb1c0ce82aa8cb3 0x18541a583a0858f))) (q (q (w 0x159427c818d0ef2 0x161c19d83fd0a6a 0x18b44f789910b12 0x24c43fa860b109e) (w 0x1d6429084bf0b16 0xc1c3b187170eee 0xb8e32c82e30246 0x1ac219dc16d0ca9)) (q (w 0x200a1a5c6ff02e6 0x134431461586ca 0x48c2fa81648cab 0x2b406b80fe8beb) (w 0x196e07089dc8cb3 0x1c1a336c2410659 0x2e0c173466f92ea 0x1a0650a83328ceb)))) (q (q (q (w 0x1a16091899d1479 0xfbc345887d1331 0x264a1f7c7470ea2 0x28f2359c123142a) (w 0x2b4a37bc1230b5a 0x213c5fd858900ea 0x1ce612083310c0a 0xcec36081770db5)) (q (w 0x1b9c2f786f082ef 0x24c442a84ab021a 0x24c22f9c1230be6 0x1bc41cd85311712) (w 0x8cc0ed8995062e 0x1a1437b823900ca 0xc8a342c1230d66 0x17340da866b0e2a))) (q (q (w 0x1bdc39c810e8def 0x9e400685cd05fe 0x2b443428a1d0f2e 0x12fc17183ef09b6) (w 0x1a160bb84fb09d6 0x1bde091869717f5 0x48c49885a30691 0x43418986f08b47)) (q (w 0xc4e09185e10b46 0xc5c2d1c9a30de1 0x48c25f8313132a 0xaf4288847e8e73) (w 0x124c39c827901ba 0x25a420885f28e73 0x1a142498ad10e72 0x17ce25f82e307de))))) (q (q (q (q (w 0x5b438486971685 0x168c37346858246 0x17cc2d1c1230d0a 0x256c37045f3897e) (w 0x48c18983171162 0x9541f78ba10b46 0x123446f8559017a 0x17cc1a1844d08aa)) (q (w 0x1ab2189c2e3097e 0x1e840348239010a 0x1b8c18b87470df6 0x5b437d43ef8246) (w 0xf441ec83ef0b47 0xfbe17186e309b6 0xfba2f9c44d1091 0xc4c27c85f309de))) (q (q (w 0x2e7454b43ef95a2 0x43c1ec83d10a6e 0xf341f7885109de 0x13e42f984db07ae) (w 0x1c0a189c31315a2 0x1a5c2a943d982da 0xc4c3758317097e 0xf6457043ef8246)) (q (w 0xf5c1e68851021e 0xfbc27c85f309b6 0xc4c3a586eb062e 0x43e0918ad105c6) (w 0xc4e37388270dfd 0x1aaa1ecc8251729 0x307a1f7c6b9033e 0x2e8c56a453784e6)))) (q (q (q (w 0x1a5e56d89da8d0b 0xbda39cc94b1471 0x3229bc2f90a6e 0x2be403247498242) (w 0x1dce406885c8eaf 0x1fc44ff804d0e91 0x1e9e33089988f1f 0x135c26c8b3113a5)) (q (w 0x1d442f784110f5f 0x11923e0c4bf0e8e 0xbfc49882f710aa 0x2642232c1230dee) (w 0x213c30184ab0f56 0x1e0449887b710aa 0x11942f7875d0e36 0x12fc2ab898906ea))) (q (q (w 0x1f043d781230822 0x202a232c2e3021e 0x2f8429246f786de 0x1d2439c47818ed2) (w 0xf6446247399296 0x14945d8855287b3 0x155c49888c1109e 0x1ebc3bd8531097e)) (q (w 0xb8c232874b0246 0x2b743b34465821e 0x119427d455397c2 0x1d260f9800c88cb) (w 0x2afc3c7814305fa 0x19e4081478f84f2 0x15fc28b86890c3a 0x2fd43a7828d0ac6)))))) (q (q (q (q (q (w 0x199c33d84f91322 0x24c43db884f0c06 0x1d343888733058a 0x2612146c1230e8a) (w 0x145c41d874591a6 0x340fb84f90e9e 0xdd4146865b143a 0x43c25f8b311312)) (q (w 0x48c171874708ca 0xa341718756851b 0x155c4af428d8246 0xb8e0fa873905ea) (w 0x155c3428035020d 0xbf40ca8b730f1e 0xc640a3831b144a 0xd1427782e30286))) (q (q (w 0x43c26b84d911ce 0x214201ac46503ea 0xa320a1c3d7079a 0x145c5e04035806a) (w 0x1d9c5f289910482 0x213c3b287550e26 0x19ec33386031262 0x1c1a0a3c1230f6e)) (q (w 0x1962171c6b902e6 0x185435c800d0066 0x2f0c3838b9f02e6 0x16b419682ff13ca) (w 0x180c232810f058a 0x90441d88d30f6e 0x12fc0a389150246 0xdd459884d9051a)))) (q (q (q (w 0xd427c80651312 0x13bc091810f08ca 0x196c4188c24806b 0x13e45988989143a) (w 0xa34232810f006a 0x113422a8ba0806b 0x1b6c0bc86a4821f 0x5e60918698828f)) (q (w 0x2b9a0a3c5f1028d 0xa3601a89690be6 0xf5e4c48b310839 0xaf455f80df0019) (w 0xafc12a889e88cb 0x13be0da8a6f057a 0x11aa0b2c12302c9 0x48c256446b8246))) (q (q (w 0x12ae09184aa895b 0x11ba254c1230951 0x48c238446f8246 0x11b6091846c88e3) (w 0xfaa257c123095d 0x48c43243eb8246 0x1a6609189168be7 0x256a3abc1231259)) (q (w 0x48c4ae478f8246 0x1ebe09187b68f57 0x1f122d4c1230b51 0x48c32647b78246) (w 0x162e091858a8c9b 0x24c23e0c1231075 0x48c3fa47c58246 0x1a6e091869a8fb7))))) (q (q (q (q (w 0xd6a1d0c1230741 0x48c175435b8246 0xd26091834885d7 0x1923fac123137d) (w 0x48c46140658246 0x1f2e09187ca9007 0xc8240ec12312e5 0x48c4d743218246)) (q (w 0x1f3609187cc904f 0x2d8a414c1231299 0x48c2fb482d8246 0x20e60918b648bef) (w 0x2e9a41dc1231339 0x48c20f483d8246 0x21260918938883f 0x1e82393c1230e4d))) (q (q (w 0x48c24e47a18246 0x216e0918a7e893b 0x1a3a2c9c1230b25 0x48c58e468f8246) (w 0x16b609185ac90cb 0x2f5a443c12315c1 0x48c60448898246 0x22560918c10911f)) (q (w 0x303a0b7c12302dd 0x48c60248978246 0x1f0e09187c2913f 0x1fda3efc1230fbd) (w 0x191c3ed41238246 0xa36476828c8fef 0x1cc2457c23300c9 0x18f423748b780ea)))) (q (q (q (w 0x30423986f89173 0x230e11a806488e7 0x2e1a465c07500c9 0x12a246fc1650f46) (w 0x19c03248eb872a 0x8c6118806491fb 0xf5a48ac0530299 0x214c03243d789a2)) (q (w 0xcc45ca89178472 0x8bc0f684fe925b 0x37c4374931849a 0x1c96070872490df) (w 0x24e6003800b01c9 0x7065dc81c10451 0x20a114c793020d 0x16fc0c6479380be))) (q (q (w 0x182c34589908b7f 0x2506183858b0f5e 0x1af635e81730e15 0x298417b89410ea5) (w 0x20c1b081490282 0x1c743af878307ea 0x2f4c4c48375097e 0x208c07f494d82ce)) (q (w 0x13ac2768167129a 0x5b437989890066 0x3fa411c6bd0e16 0x48405682f70142) (w 0x26643c489e5001a 0x145458f839306ce 0xbfc19483271782 0x1a2c33087531322))))))) (q (q (q (q (q (q (w 0x250430586670cf6 0x1dac2c587af0d36 0xdd4019877d1046 0x262426884ed09d6) (w 0x1e0c385816d0de6 0x12fc0b3871d0ebe 0x1ebc30148238d7a 0x55407b8082929b)) (q (w 0xcb417f83170de6 0x8445ce495b929a 0x3d407b8a6f02aa 0x5b4385495d8106) (w 0x13dc4ae89738de6 0xb143a182bf02ce 0xff43b5495d9046 0x151c5628613074a))) (q (q (w 0x1f343d786670a96 0x256c168871d0ebe 0x25de28b89290906 0x256c4bb895d0f0d) (w 0x59c27b892907ba 0x1644b947879046 0x13dc494878712b7 0x24a23c3c1671046)) (q (w 0x1e1c4adc08512b6 0x1e1e411816709ee 0x1d0c4aec2c50659 0x25de42787c492e7) (w 0xbfc30582b712e5 0x6540aa858b0522 0x2ea401880fb01ee 0x5b437987ff0106)))) (q (q (q (w 0x13dc3c3821b0e16 0x199a3c3c82302ce 0x14bc2a487ff8f5e 0x1bcc0298bce92e7) (w 0x187c0b3870b02da 0x1e1c56c83f912e6 0xc1c34749739046 0x144c0eb8a1a92f3)) (q (w 0x34010802309fa 0x261608380ff013e 0x40422c82970ad1 0x340aa809f014e) (w 0x2d44c2802900f6 0x7243f288b6930b 0x41c14b8195063a 0x53c0a6821700f6))) (q (q (w 0x8640aa4217816a 0x85a10cc53d0436 0x21243798789130a 0x1dac4b9870b02da) (w 0xfe42788ad90812 0x85e41181670f0e 0x1c2c0b689850de5 0x23840b384f115b2)) (q (w 0x85c11c824100ca 0x25645c747879046 0x1e1c4ad84f6916f 0x85c411823902ce) (w 0x53407b80888f0f 0x256e27b892900b2 0x41c14b8aa70329 0x5340a7807b00ae))))) (q (q (q (q (w 0x256c2788ad9016a 0x1e1c385816d0de6 0x85c11c824100ca 0x128a10bc82302ce) (w 0x85c35e44a38f5e 0x1b640b8870a842f 0x8e43d04217842e 0x55404282ff0d7b)) (q (w 0x25ce0f082ea8f0f 0x7d411b891307e9 0xe1c1c089029227 0x261613b8b48870f) (w 0x12f24c5caa301c9 0x30aa4c7c12b0146 0x6cc5dd499383e6 0x6f24cec2bb056e))) (q (q (w 0x157447749a383ea 0x26be20c81789357 0xfaa47ec23511f9 0x106425749bf87f2) (w 0x190e32184ae9387 0xba24e9cb5f1499 0x12aa102c20b040a 0x23042ff420b926e)) (q (w 0x24de55480648bff 0x12aa4eec7af13cd 0x13743a544ab8832 0x106423849df8ea6) (w 0x225c46f874a93cf 0x2fc0b88842912f 0x237e0fa8a6a9087 0x20224f8c31111fd)))) (q (q (q (w 0x202634d89dd10ee 0x1272089c4c50225 0x7b447c4a05898a 0x24460b8891091f3) (w 0x1a442bcc5790f01 0x15e2331cbe10cc6 0x2f843e288c1109e 0x1a4606783488af3)) (q (w 0x11c22e3c5c70f89 0x2cea511c4af07d2 0x162a512c7e504e6 0x22d4032498d931a) (w 0x28c611c8241145f 0x1a6a519c029010d 0x13645e648f391e6 0x28f63ce81649473))) (q (q (w 0x29360c8819304a1 0x253a52cc6610d35 0x165a4a7c5310f5e 0xaac1888a5b811a) (w 0x182c4ac832f054e 0x27742c58249048a 0x165e143859694cf 0x1f6a53ccb3d046d)) (q (w 0xe6c4794a7f8c5a 0x2a261cd84ae950f 0x2a6c5b8857114f9 0x18ec3248959019e) (w 0x15c620c86450ce6 0x228a322c9770b11 0xba401f801103be 0x19263e2882f0692)))))) (q (q (q (q (q (w 0x40a16aca7f05a9 0xfda451c3fd07f6 0x15742d44a7d80a2 0xd3c45c87da8b53) (w 0x191618386449173 0x285a54cc55d1051 0x2a7e1f983f50702 0x2ac2332c16d0cc9)) (q (w 0x28f41974aa783e6 0x129c0da84fa947b 0x5b42f94aa983ea 0x2b162e280869583) (w 0x1ddc38b87591281 0x2a3441189df09ba 0xc05e889b0536 0x3fc5868bd3001a))) (q (q (w 0xdd4019836106ba 0x13dc25f898909a2 0x6540598a391252 0xfd41a38a95072a) (w 0xebc3c944dd8812 0x1e4e1e68ad10066 0x2b7e080828f0155 0x2b7c0798a610541)) (q (w 0xdcc27c8913063e 0x7c1dc800d10d6 0xbf458a42a187ea 0xac453a80ea863f) (w 0xc7e0058101063e 0x194420c87f70951 0x29d42ac80031046 0x8dc18f82d7051e)))) (q (q (q (w 0x20c00f82a100a2 0x115422b81951616 0x1e4c4768a27068a 0xe5425f83cd153e) (w 0x137420483f5152a 0x244e31e87da9047 0x9d410b4a7588d6 0x29d420884190156)) (q (w 0x7c07b80f5001a 0xf3c0ca86510106 0x24a4001893b074e 0x208c27b84830926) (w 0xfd41a38a9509ba 0x131437840f58812 0x137652c852884eb 0x7d44948aaf0201))) (q (q (w 0x27b414a45298f4a 0x12b410b82750ab2 0x215c32386610832 0x124c00187db0d36) (w 0x14a42d584f70906 0x6540528099014e 0x4c43288133164e 0xfd41a38a95072a)) (q (w 0x9d620488f10212 0xe8c14ac92909ed 0x1db438147a58966 0x244c411c0e908de) (w 0x9b40538559042e 0x3ec148829f001a 0x1640418155003e 0x13ac24989290006))))) (q (q (q (q (w 0x23c41fa83470906 0x2cc2048a950f4a 0x24ee5e5898890af 0x215c27b89ed8282) (w 0x3d43d28275032a 0x14a207aca950812 0x4c40998b270132 0x13dc2d5819513da)) (q (w 0x26620488f1152a 0x20ec3d087870f19 0x3dc0ca800d04da 0xf3c041801f01f6) (w 0x23c404c8929153e 0x3d420483f5152a 0x20ec2f986e08133 0x341368a3904eb))) (q (q (w 0x7c07d80f7032a 0x24a41d383cf0106 0x3d420483f5152a 0xafc4ee45298132) (w 0x115422b831f0b57 0x20c0198989068a 0x274c003804b046e 0xf3404c80f50772)) (q (w 0x65454a840909ee 0x93c12682390a52 0x115c1508082863f 0x136c5858a2708aa) (w 0x2c32150c3cd0f26 0xa844c480330b56 0x13dc0ca831f12fa 0x102454a80990a52)))) (q (q (q (w 0x8e4127824d01ea 0x13443c988ec8133 0x10241d1892909ee 0x26654a824d0132) (w 0x189413a816d0dc1 0x3a437540f58906 0x18f42d38bf91582 0x3d45cb87db0b16)) (q (w 0x3dc0aa8a51114e 0x834108800d01f6 0x2e740418347003e 0xc241823907ea) (w 0x29342b584930812 0xe941e78065092e 0x26424c8929142e 0x84c4c4805e81eb))) (q (q (w 0xa41fa808306c2 0xc14196405f8812 0x261c37140fb93be 0x1df213ac6db0dd6) (w 0x1fea150c5550952 0x1d4a18fc74b0ca2 0x118418f80e90f96 0x2ac12a80fb0542)) (q (w 0x18f409982bf01e6 0x1ebc30187c10ce6 0x3ce3ed864704ea 0xc143e586510f41) (w 0x3cc08080bd13be 0x2cdc3ed864704ea 0x2e74041820d0422 0xc1b984f905ba)))))))) (q (q (q (q (q (q (q (w 0x289c1a2845710d6 0x12fc1ca82391312 0xd1c27b83cd0772 0x41c1098b9a81e7) (w 0x2b4401980ad0106 0x17c006809901e6 0x102407a84f7079a 0x12b202fc40907ea)) (q (w 0xc7c13a80f3821a 0x162c3e2860b10aa 0x194207ac8a7057e 0x215444b827501e6) (w 0x2f42c587c50b72 0x2cdc45380f50202 0x115c4fb8b9d0422 0x13dc4c48345097e))) (q (q (w 0xec404189290066 0x17c028804b074e 0x17e1ca80990812 0x134447682dd1795) (w 0xe8c1d7892909ee 0x17e54a840900be 0x19204cc7bd00c9 0x259c2c540f3910e)) (q (w 0x3ee12f82ea81eb 0x9d65b888410fb9 0x11bc23884410845 0xb7624487ac8543) (w 0xbae16c82d70329 0x20a18fc5170a19 0x9044614361805a 0x295c3e043cd8472)))) (q (q (q (w 0x136e12088d0892f 0x279a286cad30a8d 0xf3c5854529869e 0x1e364bb88c48f0f) (w 0xe2e00380550715 0x1e4e0e4889b0329 0x11ba3d2c3951245 0x28d44c047ad8186)) (q (w 0x1f641fb47cb826a 0x1fee19f83b88fb3 0x21060338b671759 0x215e1a486190bed) (w 0x229e1a3841108d5 0xda421980df0901 0x2e5c3c982bc92cf 0x23ec1078279151a))) (q (q (w 0x261e5d080a713fe 0x274e01280231141 0x201c289891d0a3d 0x65418d8bbe93bf) (w 0x27b613c82bd035e 0x1944fbc2410945 0xbfc4f680d91316 0x14ac3f882fd155e)) (q (w 0x274c0048279115a 0x277a4c5cb4b057e 0x1c944c584fb0372 0x9e41fa83f709e2) (w 0x12243e1498b93a6 0xafc27d85130a2a 0x1d9a4efc6cd0ec2 0x83c0ca880705ba))))) (q (q (q (q (w 0x42447d89ff1136 0x1fcc30185b11222 0x5c44ef87e500ca 0x38436687610dfe) (w 0x274c13c88a101b2 0x308a16ecb4b057e 0x1e7e55781db0f3e 0x65460682ff0f35)) (q (w 0x1d9c15f85170f3e 0x6bc0cb8b4b0482 0xb740dc81b300ca 0x145c24b41af9316) (w 0x128a16ec1970ece 0x341cf879b85fe 0xafc5d084f910f2 0x9e442680650482))) (q (q (w 0x182c331479f855e 0xe7c17f84f9065a 0x198e2ad82bf04f2 0x1b9c37f816d13b9) (w 0x19412087731062 0x13e40d78279109a 0x194120879f0cc6 0xafc15782dd109a)) (q (w 0x2caa16ec1af04f2 0x15e2331c985041e 0x15e62ad827909f2 0x177e61185df0f01) (w 0x1bfc262816d07b1 0xbf41eccbc50ec6 0x1da45f185df03b6 0xf6437345df85fe)))) (q (q (q (w 0x177c0f7831b05fa 0x1a743b4839f05fe 0x65c13c8ba109f2 0x15e40da80650362) (w 0x9e416e82b7035e 0xcc4534806483df 0x5942d88603172a 0x20c437386ff02da)) (q (w 0x2f413c82fd0212 0x59c442834a87b3 0x177e62086fe8af3 0x17742bc800d0fc2) (w 0x1940dd89470482 0xbfc1ec81db1552 0xb7415b8197035e 0x320f7c1ef04f2))) (q (q (w 0x7bc60e47739656 0x6bc13c82dd056e 0x5c4244883e83df 0x37c37f855b0ec2) (w 0x307417f800d130e 0x255c3b142dd84f2 0x1bfc49c816516ea 0x174c05e87130eaa)) (q (w 0x4c28385b1034e 0x9042ee84fb0c06 0x7e42bc8065172a 0x75436682dd154e) (w 0x6540df82d9039e 0xa5c1ec81db041e 0x129c15f8c1d05fe 0x9e415181ef1142)))))) (q (q (q (q (q (w 0xb640ca41a7835e 0x13ec46a893883df 0x83c0fc805103de 0x7be1cf8715094e) (w 0x17c416ec84916d5 0x102406e824106e6 0x1c0a1ecc3f902ee 0x16c40b28c31140a)) (q (w 0x4b43f986030c0a 0x2f4084839f05fe 0x9e417e823700ca 0x1941ec84a7057e) (w 0x13c1fb8795046e 0xf8c0f782fd024a 0x90403241ef84f2 0xf66198823911c2))) (q (q (w 0xb741b945798c06 0x102459685f1121a 0x181216ec3f902ee 0x30c438183d9140a) (w 0xb742bc85b102ca 0x4241cf82ff04f2 0x1e540968125009a 0xf8c02783f7009e)) (q (w 0x7bc15780bd04f2 0xfdc28884fa85bb 0xb7447d894500a2 0x83c3c941ef83de) (w 0x19ac47a420f91f6 0x13c1fb8511032a 0xadc0e48297041e 0x9e41cf81ef057a)))) (q (q (q (w 0x13e428884e083df 0xa6c0ca88bb11ee 0xaf4107812b0392 0x344c388170686) (w 0xb760f78279056e 0x4ac47b85111131 0xb744ff8b7b13f2 0x344c3829b032a)) (q (w 0xaf415b81c903de 0x14ac2c642dd84f2 0x2aa40d881fb07b3 0x6544c2890b094e) (w 0x344c3829f0cc6 0xf8e0f782dd0ee6 0x311c0fd84f907b1 0x198c14f83e3055e))) (q (q (w 0x242c0068987130a 0x69c0f782dd0ee6 0x83c4ff41a7835e 0x6be13c82b7057a) (w 0x2b642048425123d 0x7ee1cf877283df 0x83e21a842f01c9 0xb762178c0109f5)) (q (w 0x2f621ecc00b1519 0xb5c13643e381b2 0x13860048a6484db 0x122a2bcc1831471) (w 0xcfc30a448b90be 0x1776005898e8ba7 0xe2a02fc18500bd 0x62426a438b831e))))) (q (q (q (q (w 0xbc61788c2a89ab 0x2baa2f8c45b1045 0xd1c238438d871a 0xd9e1b3880a8c0b) (w 0x300a30ac12d1399 0xdb44058ad703a6 0x198e16286f886db 0x2e3a335cad70019)) (q (w 0xe544df47558b26 0x1dce2ad87b68ec3 0x1e4e03a8b0100c9 0x1c043838ae310d1) (w 0x1e7e61a87028f2b 0x202e0b3814f02ed 0x4dc099804702a9 0x205e5f6814e8267))) (q (q (w 0x1d1a411c2d30d91 0x20fe37f8763023a 0x16ba42fc11d1511 0xab41558879850a) (w 0x217e42a885e910b 0x1cca46ac24b1011 0x2ce438348f5858a 0x242e5c1868e91ef)) (q (w 0x1f72488c2bf0209 0x92c352491f858a 0x251e1838c4c928b 0x11aa099c133029d) (w 0x33c3834985869e 0x104423649878e7e 0x263e1d989d69317 0x10bc4af83b309cd)))) (q (q (q (w 0x194c4ba44e78fa6 0x80426a46538d12 0xb9c1728043137f 0x275e16986c0939b) (w 0x6524efc2bf165a 0x3f24f6c24d049e 0x28404d82ed1562 0x724114814e8143)) (q (w 0x2b3411a8121015a 0x2b244f68031010e 0x2b340058031031e 0x15745a2422993da) (w 0x3fc051894f0ab6 0x1ef42bc87091252 0xc8c0508121015a 0x2b34018818f05fe))) (q (q (w 0x2860b3822913da 0x26c54c84bf1015 0x48439c82f70e16 0x26e0048ad302ee) (w 0x27b445a80a1159a 0xc6418d8b068453 0x202e18c89ed116a 0x14542ac88a70a25)) (q (w 0x23bc3e1870b0ab6 0x18f438084891356 0x229e3d7867b0fb6 0x8d2477c3c90c95) (w 0x5dc18c89ed1016 0x8a60c882289017 0xb2415580ef111d 0x8d40cb81b30df2))))))) (q (q (q (q (q (q (w 0x26c00687c10b42 0x202c4a587070d82 0x21b404d800c81df 0x3be40580ef15ae) (w 0x52a04dc80b0135 0x7cc02982f30526 0x9cc27f4293824a 0x13ea4fcc0ef13da)) (q (w 0xfe444548a7914e 0x229c54388490dfe 0x14dc094870305a6 0x76c1158ad309fe) (w 0xa4c00689f905ea 0x3bc11c89ed0136 0x8a436081670e12 0x25642c5409b9016))) (q (q (w 0x65c16182a701df 0x95413587e50df2 0x1ff445a89ed05ea 0x1b0416f821f0136) (w 0x65204dc1771016 0x10445a2422992aa 0xa4e2628641105a 0x12fc25d839511e5)) (q (w 0x2a7417e81db0f1a 0x1c2456982930e06 0x87c5b486ff05fe 0x1e1c042464185be) (w 0x19042048a951017 0x8a40c98291053e 0x202a114c1670db6 0x19062048a9512aa)))) (q (q (q (w 0x1e1c02d8055076d 0x102c43683b680ab 0x22d43208055010a 0x16e2ae894e80ab) (w 0x1c2447682430e16 0x1e321dbcad9081a 0xedc3818787898a 0xede45a8709062e)) (q (w 0x1c0c38483170f0d 0x21b40064787916a 0xedc5198787155a 0x190436d822900aa) (w 0x28202ac1670136 0x1f12050c09b0322 0x1c2c13982f50bfe 0x2b4c4bb85850aba))) (q (q (w 0x1542114c3170e12 0x1c2c3e288a50aba 0x1ff417a825504e6 0x27b416f821f0452) (w 0x1c5433184a28453 0x8ae17f82390456 0x4ac0068acb09f5 0x1c241498703025a)) (q (w 0x17c37f822b05fa 0x27b414f829105fe 0x2b6410d89828457 0x10ac0af8851001a) (w 0x156438184b5014e 0x20b438584f91072 0x3f20afc7bd0212 0x343f280290042))))) (q (q (q (q (w 0x1314381812d0256 0xa5c11587bd02be 0xbfc148829d053e 0x1b6c02a89ed0452) (w 0x15605081670136 0x27b417a8a250019 0x1ff445a89e514a2 0xaa20afc2df043e)) (q (w 0x168407e80bd0cc6 0x1be400687c10052 0x9541358271051e 0x2a5210dc0b302ce) (w 0x1bfc114c527072a 0x1c243e28a871182 0x284499815f15a6 0x76c094870300aa))) (q (q (w 0x252c10d82f505ee 0x26c02a80a11266 0x15c29c821c8137 0x26c4f6819503d2) (w 0x284499815f02ce 0x259c27d409b80aa 0x12fc4bb8b428143 0x2dac0afc9890db6)) (q (w 0x87618b882c8437 0x8ae4c486db097e 0x86e10d826b8e16 0x161a138c1130df5) (w 0x1b6c25f855b062e 0xa4e3d7868b1312 0x23b401a87f912e9 0x1a6c3e4821b0e0e)))) (q (q (q (w 0x29e440643b784d6 0x1bec03287fd0f7a 0xd5423488848bff 0x1be42ff819f10d2) (w 0x2e0c08886fb021e 0xe5425484ad0212 0x1bf44c083f3135a 0x1b6c4768703097e)) (q (w 0x1f6c323854d1312 0x162c4ac821b0e0e 0x1c04135869b0f92 0x43c34f4111876e) (w 0x1ee437c82711742 0x1b6c4768703043e 0x1f2410d87071312 0x9c613582930d36))) (q (q (w 0x1bec0a1810f0689 0x11412e410f8226 0x19d43e38205095a 0x1bec1868b831216) (w 0x65c0ce81a10fca 0x19408786f910d2 0x1c040888ae304e2 0x12fc38286fd076e)) (q (w 0x262436d88ed0e06 0x86c38387db0c8e 0x162c2d387af0d16 0x116135869b0f92) (w 0x13b4022815f0e11 0x43e28b854a808b 0x25d2088c7f709bd 0xa6407f4143869e)))))) (q (q (q (q (q (w 0x2e0c371415f820a 0x86e5bf874b021a 0x1a3a135c1e10ed1 0xfa4257427183c2) (w 0xa660b986aa8527 0x1cea1aac1730d69 0x2b8c4f343b79792 0x1bba1f4c7030e16)) (q (w 0xd4415045ff8f9a 0x1906571866e86a3 0x19be458816d0cc5 0x1522274c4e90a91) (w 0x20cc2e346758482 0x1b0234fc419135e 0x6428447878912 0x14260048abc8033))) (q (q (w 0x148a3dcc2d30d7d 0x1a821dfc3bf078e 0xf1e35281711252 0x1ff613d809f1099) (w 0x123e213848f08f9 0xe1e50383870689 0x1be2405c80d0f79 0x14541b342998532)) (q (w 0xbfc1948bc10e72 0x19ec34586ad1322 0x1ebc4a086030cce 0x2bcc35386af0d6e) (w 0x262425f837502e6 0x26441948bc086cf 0x180c333867b0d16 0x2322419c5170f5e)))) (q (q (q (w 0xd9c0328a97026a 0x26241ba88330d72 0x1adc35786a715e6 0x51c26b84bf02e6) (w 0x126420384f686cf 0x10642b886069067 0x10b426989648ae3 0x181e0148bf6885b)) (q (w 0x2e4442c29d02a1 0x1f4205cc00b00a6 0x2c4c215812f09a6 0x1ffc2a5412f8682) (w 0x1ffe22580fe89a7 0x229e1fc824109a5 0x1f9c032887f0a2a 0xf7c0d38a2d09fe))) (q (q (w 0x1e0c4d8876e8fcf 0x19d23b7c5050eee 0x69c27e48f38a5e 0x1c0a3f3c7e707be) (w 0x157447b490b86aa 0x259e02f80869297 0x23ca4c0c409030a 0x9044ee48f38cce)) (q (w 0xb9a4d6c2bf1307 0x1e743d149b1860e 0x24386479d8fba 0x1ffe22787fe8e1b) (w 0x23a24f3c00714d9 0x1ea411a48e981c2 0x1ca61d887288f53 0x27e61d88b5f0a59))))) (q (q (q (q (w 0x2816051809f106d 0x1b6a258c0070961 0x87636d84c5043a 0x1f6c32380750625) (w 0x340ca81eb00ca 0x194410b801f043a 0x21ac212848f0ffe 0x1024206840b068a)) (q (w 0x10440a389e90e5a 0x37440c82d708fa 0x8760bb849302ce 0x2a44b1821b02f1) (w 0x113425f8aa10876 0x11f440c82d70822 0x13dc06e88ed0ca2 0x59c0bb8493043a))) (q (q (w 0xc4c1f980348627 0x11f427b88ed144e 0x5dc249821d01ba 0x138405d431382ce) (w 0xd741c28ad106c6 0x13dc23e844d0626 0x87406e872d0926 0xf2a189c17702ce)) (q (w 0x126401980bb0016 0x5dc0b3833f0682 0x203c0a3433f828e 0x167c10d820a8797) (w 0x26ba105c25504ee 0x106410580ab0212 0x113422b87e3042e 0x23b432884bf0006)))) (q (q (q (w 0xf2c1b9816709ee 0x17541898009067e 0x82e19f816709ee 0x59c10585f91251) (w 0x51c02f80d50812 0x2a0c15b43cb82ee 0x1a0c31c82bf114a 0x2824328841901d2)) (q (w 0xdcc3f18003042e 0x5dc00480d5068e 0xf2c2418929101e 0x5dc06a820b067e) (w 0x82e0a384090626 0xcfe204802912cd 0x17c042804b07e5 0x1024105833f001a))) (q (q (w 0x82e0a3817702ce 0x9b41378aa50019 0x65412687928797 0x1f8442682d909f6) (w 0x51c552800d01aa 0x5dc1e5820b0dce 0x6cc55a8194849b 0x9ec13c800d10e2)) (q (w 0x9360bb83cb049a 0x1bbc0cb834f0641 0xb5c1378b5d056a 0x9340f58a71032a) (w 0xc4c001814702ee 0x2f72126c20b0dce 0x2d7415a86ef032e 0x16144f78b6e8643))))))))) (q (q (q (q (q (q (q (q (w 0x167c4a386e3082a 0xb5c19082551666 0x7ac53881950506 0x1542141c6e50dba) (w 0x213437742d79096 0x3415f80d51672 0xb5c12a8aa50642 0x1f24305867d0506)) (q (w 0x162c3e088a5109e 0x85c42587c50d36 0x82c00186e7049a 0x9360a381770626) (w 0x26d44cc89d10c95 0x121437784f90de2 0x1bb43db8b39090e 0xa0e3e0867d0dca))) (q (q (w 0x19e4081861d18a1 0x104454d84870ada 0x156c2b285630ab2 0x182c33e863b0506) (w 0x1f142c587c1109e 0x95437286dd0dda 0x21dc3e288c10f76 0xa0e2c589590d36)) (q (w 0x1b8416bc24d1195 0xb5c33742838506 0x9543c742838506 0xb5e22a844d0ab2) (w 0x1b8c34f82ff1059 0x1a4c48143218ae2 0x1bc4190865111da 0x12fc10b884b112a)))) (q (q (q (w 0x82c37081470812 0x23b2190c6e70db6 0xf2e02f84090bb2 0x3449483a31495) (w 0x10241e58c4b09ee 0xf3c04243cb867e 0x17c2048929152a 0xb5c2ea43cf8dce)) (q (w 0xf2c1e784f715a2 0x51c20481670cde 0x82c37080cf0676 0x13da16bc6e70db6) (w 0x102416b8321079e 0x1b6c0b381470676 0x8e444e42d78dce 0x1fcc199894700ca))) (q (q (w 0x1c9c3714321865e 0xf2e56d80648677 0x1bc21e7c1f51595 0x244c23844559092) (w 0x8e412088ae88af 0x26322b8c8490adb 0xf6451045d5928e 0x22c412686da87b3)) (q (w 0x25342ecc32d0662 0x17e44f180648bf3 0x97231cc0510ada 0x65c40982ab0196) (w 0x21b411a86e30db6 0x904124824500ca 0x182c4ac832d0472 0x1bb437088b10b16))))) (q (q (q (q (w 0x149a12ec03b0dca 0x76c298854507c2 0x15b4378851710d2 0x65c0da8b030dde) (w 0x1ebc3338239046a 0x1a6c3e487c51182 0x9742c5860b0bb2 0x14bc1418bd087c3)) (q (w 0x1bc4189852d0dd2 0x2a2c0ed81e10db6 0x182c345832d057e 0x9042c587af0e4e) (w 0x18e412e83e100ca 0xf8603a8c3083c3 0x20b437584c116dd 0x1bcc3df884b1522))) (q (q (w 0x1b6c18986e90506 0x1a2c19682cd05a2 0x1ebc443860b0cf6 0x1b9436e82410b16) (w 0x784371863904ba 0x7cc2b685f884bb 0x784371825d00ca 0x9760c888e283c3)) (q (w 0x13c29687af11e5 0x212437881f905f2 0x9040f082ff128e 0x7041f087ea8507) (w 0x179415186990f66 0x7063d7867b0b16 0x268428e82d11781 0x19ec0e084411146)))) (q (q (q (w 0x212c2e387af0cce 0x1b74376839f0de6 0xc4418a82410dca 0xa0c4a385cd04aa) (w 0x1b6a0e0c1e105fe 0x162c4ac8bb50cae 0x1b9436e86ed0f1e 0x22c42e682550076)) (q (w 0xc5418881c10dc2 0x7060f082ff128e 0x95411b8af10b15 0xbfc4a381f30b9a) (w 0x70436f81e10dc2 0xc4e06e8a6e8507 0x17fc58c84610dd1 0x93443185c70692))) (q (q (w 0xbc412a86f31096 0xe7c36d8109025a 0x251c0f9872b0b9a 0xbfc0e086df0506) (w 0xf7c005800703c2 0x144432986ee8383 0x1ca4454856d0a5e 0xd1c0e086e703ee)) (q (w 0xb34188832c83c3 0x4d4120843f17fa 0x1b743d786030cce 0xa0e1f983f90dca) (w 0x1a8c0f0824b08a9 0x1b7c1f983f90812 0x70437383f70506 0xa0e2b6854a83c3)))))) (q (q (q (q (q (w 0x8dc032853115b9 0xfd41a38869032e 0x199c3e4828307f2 0x1bbc28b87af0d36) (w 0x1e844a186e28507 0x1ba42b682d70cbe 0xa0c02783f910b2 0x78402883b10de2)) (q (w 0x1442b881c10dce 0x1b9c0f083b10de2 0xf3419641c18382 0xe440ec851e83c3) (w 0xafc15d88b083b3 0x25643aa83328507 0x76c2b842d78c16 0x1edc222858285e3))) (q (q (w 0xcb44d081030ac6 0xe463d7868b0c06 0x22c433487e10019 0xe7e0e082bf0f72) (w 0x199c2a3851b0721 0xdf45a643918f5e 0x19343e185630aca 0xbc41df83910a86)) (q (w 0x149437286dd0dda 0x24f4298869b0cc2 0x13ec3d78667073e 0x151a178c5210a62) (w 0x25ba1bec517079a 0x15941be85b70afe 0x223c59c844706f2 0x199c30186e50dba)))) (q (q (q (w 0x267a1bec7af0cf6 0x1ee445882830fc2 0x142c0cb837d057e 0x145c3e088d312ea) (w 0xbc437884f90dde 0x1d436f42f18382 0x26340f185d486fb 0xe7e16b86da83c7)) (q (w 0xf8617f82f7128d 0xa0c223c3cd13b9 0x111a141c47f004a 0xa0c07080211162) (w 0x11f405381e28507 0x2e945ad80df057e 0xf845958af483c7 0x22c42ea898d05fe))) (q (q (w 0xa0c0068ba503c6 0xe7c2c541e38382 0x78c37488b10dc2 0x16dc2c242838906) (w 0x1b74371894713de 0xe7e178884b0dca 0x72415f83210329 0x25441cf85d710ea)) (q (w 0x3543d786030d16 0x1214243828304da 0x78c37484890d7e 0x24444ee42838906) (w 0x1a8c30e81850052 0x1b7437683ff1146 0x1ebc30189510dca 0xa44aa8ac88643))))) (q (q (q (q (w 0x90435186df030a 0x1afc40488d50472 0x120c0f186e90912 0xf860e08283001a) (w 0x111e37088b105ad 0x3643f383210dcd 0x162c36d83e1088e 0x704141800d090a)) (q (w 0x78c37484890d7e 0xb341cf42838906 0x1ebc2ea86030d16 0x1ba424384850506) (w 0x5dc0f1c48303c6 0x11f420888268507 0x212c24181c11732 0xa0e14182f10de6))) (q (q (w 0x2744b1889b0201 0x2bc4b14321814e 0x1612055c3210156 0xc8619680af8a82) (w 0xb341688573040d 0x2a641e28548840f 0xca44d085b70206 0x15dc28e83210622)) (q (w 0x1ba42438485040e 0x199c33d868b0506 0x1bb442587af0c06 0xbc437986e50dba) (w 0x1a6437941e383c6 0x2672141c1e305e2 0xe7e0e08875133e 0x17fa1f0c0d90e19)))) (q (q (q (w 0x35453784479096 0x22c41cf83e1001a 0x70414182bf0f72 0x1b7a06ac1e305e2) (w 0x19a422342838676 0x22c41418875001a 0xbc40e082bf0f72 0x1bcc34c80d503c6)) (q (w 0x1b9a06ac1e305e2 0x22c4105824d06fa 0x1bcc34c80d50db6 0x18c206ac1e305e2) (w 0x1cd432441c1850a 0x62404682a50e7a 0x17dc1a48247050a 0xc1c32f898d0d1e))) (q (q (w 0x91e272896883c7 0x24ca126c1fd00c9 0xa0e0fa8a43117a 0xbc60c48b250e35) (w 0xcee26084130bdd 0x269a1bec9a50c5d 0xc5c385852f02da 0x2f143798b350c3e)) (q (w 0x13f41e78831001a 0x8e40fa82f914a2 0x1e8217cc1f50466 0x5b417c82ff04ca) (w 0xe7e41886f30e16 0xf3e34d86610f9d 0x27721f0c9830e61 0xf82209c23d059e))))))) (q (q (q (q (q (q (w 0x1b6416983e1842e 0x11561208730888f 0xcfc02f8c290019 0x18cc3b5808b0812) (w 0x6043858b8d00ea 0xc5418b818d0de6 0xb4416684550f42 0x1cc43c1875f0e3a)) (q (w 0xf8610b83e1088e 0x12ba223c145020d 0x191c08b8349011e 0x264c13f408f8fb6) (w 0xf840f9800b0f7a 0x298404f87bc84ff 0x9fc1f08acf001a 0x9fe1f08acf073e))) (q (q (w 0x42405e82170691 0x21b41f0439f8e16 0xac4156874288ab 0x13960cb80bd04aa) (w 0x139417982ff0f41 0x256422a8239046e 0xe7c1f081f30b16 0x27c616439f842e)) (q (w 0x231222ac39f001a 0x1a2c17f853106ae 0xd5e34d86610f5e 0xd5c3be8a850971) (w 0x1694345870b02ca 0x2f410b87db0f5e 0x76c051827f0f12 0x27c58482ff08aa)))) (q (q (q (w 0x9fe1f0839f001a 0xb4c3a180d90db1 0x2b6c11c89dd058a 0x9fe13f821707c2) (w 0x1d0a1abc2c90555 0x263411c82c510a6 0x1d4c18383e10cbe 0x115624487ac873f)) (q (w 0x288a244c8111399 0x2132272c41b018e 0x14444c4525851e 0x1f743a9457187ee) (w 0xb1410b83e111be 0x1d0c18986d88ae7 0xafc1f082c505a6 0x74c0e385128627))) (q (q (w 0x74e2018a1e838f 0x8e410b831313b9 0x29f411943138eea 0x4a446b84fe8aff) (w 0xf8445a84fe8b07 0xc4e10b839f0626 0x1c2a1cfc217073d 0x17b43f28197171e)) (q (w 0x1d0c2b982c50c06 0xc4e1cf83e10626 0x29ba2b9c21116e5 0x9fc18981b51722) (w 0xbe41f0839f03ea 0x1e3a13fc3e1073e 0xb861a4898d05c2 0x188a150c6350541))))) (q (q (q (q (w 0x13fa17cc7af0cce 0x263213fc4fd04fe 0x15cc17a43138ade 0xe7e0da822f16ba) (w 0x321e9c3d30d99 0x69c050806513ce 0xddc4348a150442 0x70c100818d0c2e)) (q (w 0x151c293828b0ac6 0x14c43e6888f103a 0x1b4c36586c30a2e 0x1ebc33383bd0906) (w 0x1b5c34d86610f92 0x239c36683a7072a 0x2bf436640a18daa 0x25d2050c0a1091a))) (q (q (w 0x4d434d87c90b02 0x8c2145c48d0d9a 0xddc08782390442 0x142c4ba81db032e) (w 0x199c3e4801909ba 0x1ebc34d855f072a 0x9fc28b87cd0516 0x116c36986d50142)) (q (w 0x1b5c47383bd0906 0xf4c366848d1816 0x6624686cd026a 0x28613f855d0f99) (w 0x43e3f684751741 0xb9c12a89fb0ab1 0x43c364811d060e 0x156c15f8a150d82)))) (q (q (q (w 0x162c3e6888f0b4e 0x120c0508c150da2 0x1b5400c83df0922 0x23fc20b854e8143) (w 0x2684081410f8aba 0xa240878a990982 0x19cc36986cb0d86 0x43e28d81c50f82)) (q (w 0x14d447f86170381 0x43c2c385850982 0x157436986cb0d86 0x1f0433987af0d16) (w 0x1b42087c51b038a 0x19cc2ba810f1232 0x1a643d787c10cf6 0xef4241827f0aba))) (q (q (w 0x28605084f911ce 0x156c0e0c42f1089 0x1f743db8699042e 0xc1c2c585a70c16) (w 0x8863d3869a842f 0x6605086d70032 0x8c6572842f0b05 0x42446e85fd0499)) (q (w 0xe541d58451001a 0x1b5c3e9842f1456 0x16c13f42898d92 0x8c436483070512) (w 0x14c427588e70922 0x6436880a10dae 0xe5452c85228463 0xc5c02d827f0fa6)))))) (q (q (q (q (q (w 0x64368823101aa 0x28436b84eb0a62 0x28612a8b5c8033 0x197a118ca7f1575) (w 0x32144c24b02e6 0x2c0c12a8ab716b6 0x8e44e682bf142a 0x221c3d0898d00ca)) (q (w 0x1b5c18386d312a2 0xcac2a5428b93de 0x43c32543778aee 0x10fc1bb851b0642) (w 0x5b427b83f915b2 0x1614299828b02ce 0x19ec345882f097e 0x20b443b86a10c06))) (q (q (w 0x1a6c14487af0f8a 0x9fc183805b0aba 0x1b0400c86d30d96 0x155c15a410f8d92) (w 0xd1c285847b032e 0x13e436a89750a2e 0x1f2450a82bf0dae 0x25d436a428b8d36)) (q (w 0xf641bc800d0d2e 0x15dc2bd855b0c26 0x8e436586c30a82 0x9546198ad8874f) (w 0x12fc2ad89cd09ee 0xe9c32285850612 0x8e412080651606 0x1b4c36b828b102a)))) (q (q (q (w 0x1a6c3e48307021e 0x19ec3e2884f105e 0x162c30589ef0f5e 0x5cc35081670d92) (w 0x17da145c0190d82 0x2b6408e8427127e 0x12fc0e084f70da2 0xa2c4a788c50ab6)) (q (w 0x43c3e2882f109e 0x5cc350830702ce 0x70636480190d82 0x276c36880bd0245) (w 0x13e436b428b967e 0x21dc11c85470a62 0x24b40da8609046a 0xc2628a83070d66))) (q (q (w 0xe9e364810f0382 0x26641ca87d30da1 0x21f436b86cd1246 0x6d430184f9125e) (w 0xe9c18386b3125a 0xe9e08781c10d92 0x24bc1b188ed0069 0xc2435981b510c2)) (q (w 0x1b2408781c1060e 0x1e8c3684309874e 0x301c4a980bd041e 0x180c2d880750d9a) (w 0xc2436282411366 0x70436486c10516 0x1b22107c019021e 0x32145c1c10e4e))))) (q (q (q (q (w 0x287439284091842 0xa2435982390d42 0x1b2436083070cbe 0x19400c810f0382) (w 0x1874609428b8516 0xc1c4a883fd129e 0x145c32f83530cf2 0x1b2436986cb0d86)) (q (w 0x180c10786d50382 0x1ebc14586cd0cce 0x1bc26a82e88613 0x25444f7882f048a) (w 0x1c9c3e2865f060e 0x1b3430181c10da6 0x1b4408e87af0516 0x43c18486d709ce))) (q (q (w 0x70636486c10032 0xdd426889471321 0x70425f828d006a 0x1ebc301868b0516) (w 0x1b2c361810f041e 0x192087c0190da6 0x2e5419886d704ca 0x16c44278603118a)) (q (w 0x2f40bb81650b66 0x1b0400c890109a2 0x1a120e0c4bf021e 0x69c0bc88390822) (w 0x704368803507be 0x70625f810f0032 0x9fc107c4bf1059 0xfc20e0c1c104cb)))) (q (q (q (w 0x10443ed864711d6 0x23340d3847b01c6 0xf7c1ae84070e5e 0x13444c486d1006a) (w 0x38e25f810f0032 0x287413c86150019 0x1ef42ee428b967e 0x1941458ad50d0a)) (q (w 0x23b41ae86cd00ea 0x1b443c5842f1202 0x43c36086bf021a 0x99407180190212) (w 0x38c35f41c18382 0x2b52071c1c1062e 0xf5c27e42658876 0x70418b86bf01c6))) (q (q (w 0x1b5452e851281c7 0x8c428a8517068e 0x904032886d103a 0x7bc36888490472) (w 0x43c204840b0d9a 0x706290801901c6 0x7be4368abf0019 0x9fc0328a1d04f2)) (q (w 0x1acc02d82390482 0x60c35f83171256 0x14c40e084f702ce 0x70600c80e3021e) (w 0xa2e18b8a310f41 0x43c0b381830d7e 0x13f2146c1c10dae 0x344af8797084e)))))))) (q (q (q (q (q (q (w 0xb3419042e990de 0x152c4f288ff05fe 0x199c34586bf0a92 0x162c3d78ac10c16) (w 0xc2636586c30aba 0x9fc21384f9048d 0x91e21f82e90612 0xcb42a489f10a95)) (q (w 0x162c3d7860b0cce 0x1b2c3618247142a 0x102456c8a31087e 0x70436b828d09ee) (w 0x38c08786c10032 0x21dc18985468383 0xcc44bb86090b0a 0x9040f78064848f))) (q (q (w 0x287413c82470472 0x1b5c298805b04fe 0x1afc18b86b30516 0xfe427b81670306) (w 0x64071810f0382 0x3064484899c81c7 0x277403382bf00ca 0x92c41d86c713ca)) (q (w 0x20f40d341c182e6 0x1b1c0e086d709fe 0x5cc3d082ff1076 0x5cc3d084390496) (w 0x43c07186a10496 0x13e413f40e38d82 0x1a3c194885a821f 0x1f6402c8a4e8383)))) (q (q (q (w 0x198457641ef880a 0x2bec1a4428b8d36 0xba605f80e2851b 0xc2601a838311d9) (w 0x2e02189c47f0005 0x142413f42e985d2 0xd4e0b680d48653 0x76428f81d7020d)) (q (w 0x152c19587c28707 0x1ebc333851b07fa 0xb442db8996874f 0x29d21e9c32d059a) (w 0xea41f9841115c6 0x120c1a984f911b6 0x124c001892909e2 0x18741e943d982ee))) (q (q (w 0xcac28643e18206 0x1a2c1f0851b0f86 0x158c2b286030cce 0xf64384894f0f5e) (w 0x5dc2418929077a 0xc5c37a86fd0e0a 0x15121ecc0d506a6 0x13dc1f083f90a36)) (q (w 0x1a2c46284bf0992 0x158c2b286030cce 0x1c24569894f0f5e 0xc5c37a86fd0e0a) (w 0xe9e24383a687e3 0x139c20480030dfe 0x59c1ba88ed09ee 0xfe42b28376880b))))) (q (q (q (q (w 0x132426384f707c2 0x1a2c2028991097e 0x1ebc33e86030cce 0x1bf438281670f82) (w 0x1c1c28b83170dea 0x59c1ec83f109f2 0xf6606a8353028e 0xcb41fe81a70cdd)) (q (w 0x19428d824109a6 0x180c34580551322 0x131408987af0df6 0x1bd418b83d90ca2) (w 0x3541a987050dfa 0x41a84055828e 0x2b640278bce8227 0xd4620583b50096))) (q (q (w 0x1be21dac1730d71 0x205437d43d99482 0x84c108896a87e3 0x1a940b886a08427) (w 0x5ec0b986c087fb 0x1574413417b87fa 0x26c2202c41907fb 0xf0c4144417823a)) (q (w 0x166c31383a10fea 0x18b41f5804100e6 0x14cc41440418fb6 0x45c27243a18986) (w 0x10e64ba874e8787 0x70c12f82c11399 0x97c11380f48583 0x10bc13f40f581f6)))) (q (q (q (w 0xa062a68280885f 0x9fa137c26f04fd 0x159c13f427384e6 0x13262ac827e88a3) (w 0x9fa269c80d04fd 0x153421d44e58aae 0x109e213827e8877 0x10f2215c42b04fd)) (q (w 0x10d413f443d8a9a 0x10ce219827e886b 0x15a213cc27904fd 0x9f413f44f98a9a) (w 0x9ee13d827e84fb 0x9fa27fc54d0c3d 0x153427e4509919e 0x148e450827e89fb))) (q (q (w 0x10722abc54d1371 0x1e2c13f441d8a9a 0x157e422827e8ab3 0x27aa2b3c54d0fa9) (w 0x1a3413f45698a9a 0x15ee515827e8ae7 0x2b1a28cc54d0a31 0x2cfc13f45818a9a)) (q (w 0x16de5a5827e8b07 0x9fa2ebc7f104fd 0x2cbc13f44a7894e 0x17765ba827e8bb3) (w 0x9fa2f7cb9304fd 0x240413f45f99072 0x17fe487827e8bfb 0x9fa304cb7904fd)))))) (q (q (q (q (q (w 0xcf413f449d893a 0x18563f0827e867b 0x21ea30bc54d0ee1 0x2f5413f461f8a9a) (w 0x189e2a68b188c47 0x11da1c6c54d0719 0xd413f44778a9a 0x18c639c827e806b)) (q (w 0x9fa121c24304fd 0x14dc13f46398fa6 0xfb61f6827e8a6f 0x9fa322c54d1585) (w 0x1534498465391f6 0x19be4ff827e8caf 0x9fa0d3c1a704fd 0x7ec13f41af835e))) (q (q (w 0xb7616e827e83f7 0x9fa33ec9d304fd 0x139c13f46839236 0x1a164c7827e89cf) (w 0x1dba1f4c54d07d1 0x1534386468d8a9a 0x1a5e405827e8d27 0x9fa247c48f04fd)) (q (w 0xd9c13f46a38ffa 0x4be097827e86cf 0x9921ebc54d07ad 0xc2413f42658a9a) (w 0x15602a827e8613 0xdc0e581d111f9 0x2d408081070036 0x44626281108397)))) (q (q (q (w 0x1e3a13fca1513b9 0x1dcc264454d84be 0xc5c0578ac08d7f 0x1a2c2ae85750df2) (w 0x120c37087af0cf6 0x15742348826815f 0x1ccc183894e88d3 0x15a42088ae50e82)) (q (w 0x17c600185f108d6 0x40c32589a11059 0x11a451b846d082a 0x26241de85f106f6) (w 0x124c24c89290006 0x4e439a870f0e7a 0x7143ed863d015e 0x15743d7867b0aea))) (q (q (w 0x1612057c4830d32 0x7162ae8a1311de 0x120c34c80af1429 0xdee4898a36815f) (w 0x11a6370816d0df1 0x164494844709ed 0x111e23481670106 0x111c56c84f117d1)) (q (w 0x652223c46902ce 0x2240aa81cf052e 0x59c56c84d9111a 0x111c07c834308d2) (w 0x16449440899252 0x13da044c4690112 0x2d40a280f995b2 0x65444d873289b3))))) (q (q (q (w 0x1cf404381cf1282 0x5040b387350e1e 0x2b641ba84f7097e 0x11a402b8059068a) (w 0x180c0f0408782ce 0xbfc0ca87af0392 0x27c41a814f053e 0x3fc15f84690146)) (q (w 0x241438f414182ce 0x5040068adb029f 0x135c27b807d0812 0x15c26c80ff010e) (w 0x111c234816700a6 0x73c04040578112 0x22340aa8297032a 0x1f6234816709ae))) (w 0x1f2043c2110639 0x1f622380f100ae 0x1f4078cad90105 0x3ec05702ce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1753174),(2,14794586003383372562438),(12,119311441264664),(23,65289410570967669760229511),(26,995415378846400626),(32,19275956097152655736831734754228559890),(34,14832697374),(42,10469916705),(43,55011770149251653237653537),(45,7718395964),(47,113811332997265),(50,1425454),(53,87045573809504273129766936),(59,193138595101796551330933850118),(62,55011770176275450025132065),(67,103916332548273),(68,65590941018066929712545825),(71,409868250168680467),(76,1058448728715903022),(77,842269347316768798),(80,1040432681274695731),(85,4381463517766556177396218415202451),(87,119309226369078),(91,65289853400927223210492040),(92,4462655047742850250367179798225035),(93,534854175943384603354314457224),(96,963870386016215063),(98,117570471175457090184601610),(105,118477903405421912725274630),(106,1277980),(113,14429650968),(115,117659959230615),(116,12618090910408166268998),(119,311),(120,954851091664699528),(121,11677433888),(122,4243016879570935824406),(124,990910679505698961),(125,517946396431958042),(129,15052993570294320398402),(135,15772475506),(136,481935193209544730),(137,846853145309220564802562342919),(143,1825612478804273427332050008104978),(145,409860003831472150),(151,71032472535644281364340850),(153,544759510679549847462585991314),(154,14228791503),(161,196819494297679),(163,10470162465),(167,113261912899638),(173,1058466873409659027),(175,7969808679346279465096),(176,100616454479923),(178,1288047087694594070),(180,202317388120111),(181,6862913961276924706847),(183,846820508149126327687409426454),(186,119857236893723),(187,10470228001),(188,50583642456090),(189,10201727009),(198,14905419600110310195234),(205,1657384043480326221),(209,1040432130981044275),(210,10847144907794660253702),(211,102816619053134),(213,96768768680071),(215,842273745968218226),(221,126455515504777),(222,1035927981598785670),(224,2176927492972508094490),(226,7707600405823136681204134921601052),(227,127006882013353),(229,35893476534669938579722727144636538897),(230,15637799081),(233,129206509478086),(236,1908873),(238,2170465435547780508135207559380998),(241,55010072661427373574668305),(242,247605539200129040543652315146),(243,10994736874783114616842),(245,96218878451851),(247,7637875372410832879761),(253,6936818045460558168178),(254,1053944579131490442),(257,247606446115881703097323814922),(258,1414190210337841178),(259,63145794013749963321244224533601656866),(261,932345738648887327),(263,14832001084),(265,544757696995631995089851752600),(266,129206509232267),(267,8117553798954002899000),(268,8744747595017273712788),(269,981886983817388059),(270,968388831131959329),(272,7181393999),(276,13356375034210422710314),(277,121509457584158),(278,96768768688167),(280,481935193277063238),(287,202317387653161),(289,8634067138824910782578),(291,59377654824992),(294,1053944578527281198),(300,1441251946517495837),(302,12148154512),(306,539807147055739804713321906291),(307,11289920813158069854226),(308,11289920815357093109778),(309,8634004010904221769771),(310,100617461899411),(311,100617462112370),(312,481918149437284378),(313,102816485367922),(314,4243016880121228558358),(316,102816619585650),(317,100617327632498),(318,102816350888050),(319,100065759068192),(320,837768498751094899),(321,1058448728514601114),(324,3959676945),(325,7181131823),(326,56220363486060261727772694),(329,12765556771658379354138),(330,990906280922316953),(332,100065222246433),(336,1010262439420710375717817466898),(345,828762947891413043),(352,52174531574135881641439197620817240110),(355,1396172513025007638),(362,3948067152569081397327),(363,15975272211790069760031),(366,8634062633023172690034),(368,2176968032515577339926),(369,126453501706273),(372,83566574952471),(373,101717107900569),(376,1630431714076123171),(380,7181500464),(388,1049460223642288242),(391,972895731106570441),(393,118760544583766),(399,3800344561948100517910),(400,14020966711678739120184),(404,8486470661086043594866),(413,481935193746874447),(414,990912327095312498),(415,932333094064758919),(420,17594266632214),(421,113259361976353),(424,4462669917834470966809689838526609),(425,10469253151),(426,981863889644036127),(427,1396146123604959254),(428,12027736546106405347334),(429,827042477460455760500823244872),(432,7674750846158937096327),(435,8154280614884291125279),(437,118211392749703),(438,127007485976711),(443,13873608931871109546017),(445,517963990832963606),(446,3568255355678995814374085643310471410817900550),(449,8597155625830064529556),(451,1058466323519627468),(452,986407629835854027),(453,6494033124652429222027),(454,576949881779781130929118003315),(455,455612715245090992391564951686),(456,267425274435334872676383916066),(459,2028466290842674116885172300431366),(463,8523238035801391882410),(464,7785373773),(467,47834058006561),(474,1035907085977788447),(475,8043618185727237677083),(479,199018785939533),(481,104584701379487241093767187),(483,977393278989377552),(485,96767157788718),(486,1359921),(487,936862529195171882),(489,7708226869973713747452459506597922),(491,1040453024387145843),(492,113261912653878),(493,102816485187731),(496,517290348698251257161121031441038415659042),(497,100615582834826),(498,8671010147324763955334),(500,846820508149536170096906715158),(501,1504246261309063238),(502,69823546729544850863652978),(503,8486322008206566809616),(504,1441254139098431518),(510,942162),(512,117570471193471488694116358),(514,7718264919),(519,117112015798416),(521,25841274978329),(523,1414180314733232159),(526,8523377665534265466995),(527,876586),(528,12470512451469814947858),(529,12470512453668838203410),(531,118211795902578),(533,120410819158130),(534,986405429805555859),(535,120410953375858),(537,118211661160562),(538,120410684416114),(540,1612415122918654010),(541,981901281160478835),(542,981902380672106611),(552,134704470073458),(554,1540278906014588953),(555,47834259308566),(558,6912663599),(561,467996951341241270804879163528),(562,7932924208295196278922),(563,14351864145614343323654),(564,100066027552801),(565,1540279456911474758),(566,1540279456911474710),(567,1540279456911376406),(568,1540278906820018198),(569,117659959230487),(571,8080637788417044865139),(580,28683240919391626156782271801033873548783030435858),(581,990912328639283339),(583,968391028141899890),(587,6980165670),(590,126037084249176273226006554),(591,14698537165),(593,4026990640),(595,842274297670320242),(596,1558296054712647754),(597,12765664863547799822362),(598,1558296054712582170),(599,1558295504352788506),(600,1035930730847658123),(606,8634062630277010899082),(612,134154512908402),(617,842271545871089778),(618,262473513392659557448776220682),(621,202317320814639),(622,7181254698),(623,12765628834750780792858),(624,8486488680436113793171),(625,229255959773244),(626,14161436786),(627,8670960626972531286130),(628,486432744248115248),(631,571983612963129055019895357466),(633,238048227295280),(636,16443146355),(638,1884275),(639,129752775090291),(644,986406529451376754),(646,1657453312712507422),(652,6863013045421294633075),(657,842273746773524594),(658,8523229028602338467990),(660,103367400792108542871592982),(667,6936818041063652671602),(668,130307832676497),(669,4381495706021814894946548746158214),(671,119311039062169),(678,517946396499173398),(681,13577857607020696944687),(683,8043753311868605218931),(684,986407080079966322),(687,777500097263769101223275757627),(691,8117553798412569755763),(692,1058466323318284403),(694,1392689),(696,1053962173465280683),(697,8080646800015688802418),(700,923324245609709713),(701,990912325082046578),(703,932353986329436299),(704,79172689879056),(705,986407080079450226),(709,432),(710,1035945575932575878),(711,114363102060679),(712,14499438098204019736582),(713,401447),(714,14315123789751604543522),(715,2312442301262406305528384630046738),(716,14942159955973048975366),(717,15089733908562725388294),(718,15089887040847405711394),(719,203417369329714),(720,3449143),(721,102258473967645),(722,3514655),(723,3547451),(724,517963990430081053),(725,12415533088),(726,3691372576),(727,282270278373146871828672757766),(728,3383583),(730,26296202859679909463449626),(731,842274297670066290),(732,3547423),(735,10662668463157113323554),(736,3350817),(737,14499591230488700059682),(738,995381839580504201),(739,63779392602162),(740,14315123807345938333762),(741,3187015),(742,103366643826827),(743,3186983),(745,118210990121095),(746,102265050824736),(747,846779546565165170),(748,8633918500793740501106),(750,986406527370879090),(751,113259898847265),(752,100059584921630),(753,3481903),(754,3547439),(755,3186995),(758,3383607),(759,71032472544640484764606578),(761,3221487645),(762,16926990787607296603275286),(763,32989308665882),(764,6567554351181762887706),(765,127008023109782),(766,986407080079573106),(767,986406526230118514),(768,10551929453568162258970),(770,1540340479806816278),(771,65288156192370657376477319),(772,9003065053099081228402),(773,3547457),(774,13873608931871378169917),(775,2028448957264014187361744988487686),(776,14647165200672710262850),(777,4317029045194266574882),(778,828762947018973298),(779,6863017558368448749683),(780,101167351095319),(781,3318109),(782,1842027226665984034),(783,7785363769252576936051),(785,968388832742522994),(786,396364600662482975),(787,569518312461471699435135221875),(789,3481935),(790,3514703),(791,16616688732437931716369072554770653190),(792,6936818041062914310258),(793,14942159963120948469778),(795,986406530055807183),(796,990912328974811250),(797,3449175),(798,3514711),(800,1612415124260970526),(801,1292583126337929242),(802,113257550340174),(803,3514715),(804,1193225992035504769351963476334033625973735442),(805,247616118703174372530829410332),(806,7785513064),(807,14942313108601580388418),(808,119857237147681),(809,842273747041992818),(810,1040432130981847179),(811,788225053686898803),(812,65289927079803932852248712),(813,972895730502393991),(814,121510733422799),(815,3959816224),(816,3481963),(817,12214280222),(818,1441184320109928477),(820,1040432681274515591),(821,1040428282691076234),(822,175925887434799),(823,846779546565034098),(824,127005875363883),(825,3449203),(826,202317387923503),(828,202317119479885),(830,896319142465953906),(831,116008611299462),(832,1441251946517626912),(833,8523287577596651708530),(834,8670956121169920614514),(835,13825851536),(836,202317388111920),(838,1666451723256750181),(839,32989308600346),(840,391843406298734618),(841,6863013050369096867955),(842,109962371203209),(843,71031291772857637833588850),(844,7718240312),(845,424),(846,116009685147786),(847,56826413126651923451830359),(849,8523220017003292156018),(852,842269899086979207),(857,100065759166496),(862,11878760480),(863,945853785933807672),(871,52174511276858908223245567086349860904),(891,1044962121572802695),(906,103916131229862),(912,1338782651207984607975840436797446),(913,1917043),(914,972895730905047175),(915,3959808032),(918,118210788794518),(930,1896111661799768167),(932,842269349062525062),(939,10551803340134145040406),(944,1504317188130594886),(950,8043744286519219970071),(960,1630431721793634346),(962,128658296356969),(963,83568857112606),(966,7181402172),(967,30790016974870),(968,196819561537571),(970,13208904702351903080478),(971,1040450275608289415),(972,3383655),(973,12684034096),(974,3357573164581626568726),(975,13651572462491592441886),(976,4026925088),(977,10551947470165694996502),(978,24295071851),(980,1950154857059385376),(981,47832447205401),(983,413),(984,119311441690777),(985,206715971493976),(986,8486484160886587252763),(987,7785349176),(989,11437373169657520209951),(992,420),(993,6980042808),(994,416),(995,1711427238203187229),(996,3481959),(997,129206845038727),(998,7785472088),(1000,1058466873409683663),(1003,119311240388806),(1004,13893214406),(1005,428),(1006,175925820325920),(1007,6912868400),(1010,129205167055014),(1011,113812004331655),(1012,11142297321521979711530),(1015,13893156945),(1017,175925618925600),(1018,1504253408134668358),(1019,347),(1020,13960339527),(1021,1053962173196869770),(1023,7859263322892843270280),(1024,13208693013374449803334),(1025,3959832618),(1026,120410416398475),(1027,1040440377856114857),(1031,13893157009),(1032,282280554095039643588122443794),(1033,170427993702438),(1034,175925820325936),(1035,66497783078335928956305556),(1037,118211527385238),(1038,7181500496),(1039,2629947),(1040,247613398288011824690650169360),(1041,102264782405689),(1042,3121473),(1043,7785570386),(1045,707150362641645626),(1046,7718273084),(1047,3416379),(1048,102814874558598),(1049,990905730965176473),(1050,73752592536779443454320793),(1051,1058466323049865370),(1053,3691380768),(1054,58829174079505),(1055,981897980947316763),(1056,7895891089861858680863),(1057,247724370334834713),(1059,188573224206392),(1060,7181303856),(1062,1040432131183337622),(1063,3416445),(1064,1062978718233223343),(1065,127005875372207),(1066,3416411),(1067,55617339480852335115362330),(1068,127008023118031),(1070,8633918497494601515146),(1071,126034464707929516676702239),(1073,127005875364010),(1074,409860004838113311),(1075,11812593707),(1076,196819494158374),(1077,118211795427475),(1079,972895731307700371),(1081,1035930179346415643),(1082,842274297670213779),(1083,3481969),(1084,282270278373169389826809610246),(1087,127007553347719),(1088,11585037195888474431514),(1089,11745411121),(1090,66497598520821549844570252),(1091,4026916896),(1092,517946946456313882),(1093,118211460325511),(1094,12416630957),(1095,6912933944),(1096,522468138336845856),(1097,8486484158686758821927),(1098,7785504860),(1099,86446239720617418101612566),(1100,1053962173465280650),(1101,102816753819802),(1103,708167595791243854139286085654),(1105,15052993570294656000066),(1106,3416435),(1107,14026604591),(1109,129206509420683),(1110,129207314800838),(1111,11812552750),(1112,100066027577372),(1113,1630399283516506219),(1114,129205167063215),(1115,15975272211790069809183),(1116,463919145969901590),(1117,12685009069),(1118,11745444009),(1119,11585073225236054728730),(1120,3416427),(1121,11812519982),(1122,208914390679612),(1123,13893157025),(1124,127007553347785),(1125,11677589535),(1126,118211393167510),(1128,202317320814640),(1129,3449191),(1130,48933636407313),(1132,121510733488343),(1133,129207314825421),(1134,118211594215559),(1135,11806974655902626807840),(1136,96768768565387),(1138,118211795796118),(1139,14564384972),(1140,968389382498607239),(1142,14832853192),(1144,114363102093451),(1146,102266795671609),(1147,1693479911513587742),(1148,129204361732241),(1151,4021863132213474132002),(1154,113261911916591),(1155,118211594494102),(1157,119856431841313),(1158,11409686577),(1161,343),(1162,66496823744058005491163275),(1163,127005874331694),(1166,127007620407462),(1167,175925820317728),(1168,175925618802717),(1170,109412682498185),(1171,2028466291749516060052333485178886),(1172,14564294809),(1174,1441278886632980512),(1177,103916399558813),(1178,900821639964467334),(1179,12416524334),(1180,117657945956491),(1181,66800826099905187386892428),(1184,3689763185494476677154),(1186,9664077854),(1187,12483526717),(1188,12507189738243388162054),(1189,1693479911446478878),(1190,321),(1191,7785504828),(1192,21475270688),(1193,1040450275608510671),(1194,102816082665617),(1195,122407096840658888262115334),(1196,3547447),(1197,544756487922161857880839626897),(1198,175925887426608),(1199,118761685926023),(1200,990910679237206161),(1202,990912328638898323),(1204,8486475169637500305608),(1205,544757697290793403921059741836),(1206,120410483581133),(1208,1693555777816100905),(1209,481917599077490714),(1210,24025817158),(1212,3959767066),(1213,116010826260627),(1214,129206576603275),(1215,129206576603341),(1216,113809722318984),(1217,3758481440),(1218,12618036865563303231567),(1219,1035927976699158551),(1220,14832697501),(1221,1540347076943732758),(1222,4026990624),(1226,113260167282749),(1227,14021182880059786469424),(1228,199018786021455),(1229,12765628834200219279389),(1231,824242854582960266),(1232,1842027227269890082),(1233,8671005645374336917638),(1236,127000640020519),(1237,1693416687648833561),(1238,12415524896),(1239,517964540790104090),(1243,176479401828434),(1245,824258249557745814),(1246,972895730301067417),(1247,262473513392673069347169959946),(1248,14905419602859626168354),(1249,12765664862997775466522),(1250,1058466873409249419),(1251,1378133375638200343),(1252,1053955569616281631),(1253,111838108835827811051290708),(1254,52174349017582079009859655311515041832),(1255,118207567044679),(1256,199018786037837),(1258,208914927673436),(1259,10201014302),(1260,16443408573),(1262,3758489632),(1263,968374537144442910),(1264,11437787517865735675935),(1266,1058449279075721355),(1267,1053944579668435079),(1270,98967926202513),(1271,21475319849),(1273,136128068501605072126751667825461470355474),(1274,4243215057748501389391),(1275,4026990639),(1276,1062978718636040331),(1278,120410416431258),(1280,114363101438023),(1281,129207314809039),(1282,1058466322848080019),(1285,13893156939),(1286,986399382491603098),(1287,14905419600110645796898),(1288,1040445877025063113),(1290,12215058489),(1292,127006881923177),(1293,15638077608),(1299,121510196502728),(1300,127007486197895),(1302,1044962121035997319),(1303,129205167063086),(1309,102816485294234),(1310,2213861508018545573910),(1311,100060860170257),(1312,927841588460568607),(1314,981904030141407378),(1315,109413152407687),(1316,13356032115),(1317,120960977551507),(1318,12148154542),(1319,7674741838960152158348),(1320,103366643761299),(1321,544755278406032920444406988938),(1322,11745443879),(1325,2312442300355490579888528234397719),(1327,28522143818),(1328,98416425255046),(1329,8486470663288824971398),(1331,282280554242631612774928891936),(1333,1441248099434954784),(1335,1040432681274695830),(1336,100617059377297),(1337,16443449524),(1339,1040450824424702118),(1341,203423812050994),(1344,11437499272096421175334),(1347,486447589735653418),(1351,1040450824827379878),(1353,1035947225669755014),(1354,13893189777),(1355,13825605679),(1356,7718404188),(1357,12617969311018801094687),(1361,100617059385479),(1365,102816082665626),(1367,102816753819818),(1369,995415378779332754),(1370,837765749569536138),(1372,833266548525547670),(1373,12322906976431257542726),(1375,968374537145409671),(1378,66800826171964430960763025),(1380,53199082463666751790989448),(1381,127005338452103),(1383,1058448728514551943),(1385,15704367134),(1386,7969961829223346929810),(1387,127005405601927),(1388,14228791441),(1389,96768768532615),(1390,202317388111919),(1394,990912328639144093),(1396,15638143144),(1399,170435509936178),(1401,100065222270992),(1404,113262180384815),(1407,941344690761965702),(1409,129204428857483),(1410,129208119345182),(1414,65288783476248604570755208),(1415,1044962118284271751),(1416,927843781712404511),(1421,129205167055017),(1424,1058472370632253579),(1427,981870491076845706),(1428,819740354534367366),(1429,103366643605651),(1430,968375087236792473),(1432,121510599254173),(1436,206715971493944),(1440,990912328102273181),(1443,1058466323049701515),(1449,1044962121572728967),(1450,968374535332282392),(1462,127001244287006),(1463,7626473246008580983934069625913378),(1465,842274846889312426),(1467,1040453024655999183),(1470,8486430115490425069607),(1477,109415461453000495118254187),(1479,11437373169657520111647),(1486,7674629255567074533516),(1487,126454038577185),(1490,118761685672083),(1493,56825417187140971892138077),(1495,7674768860558251925640),(1498,1396146124410445865),(1499,6863017558368784269427),(1501,842273747645841542),(1502,10847144907794660253719),(1503,119857237680263),(1507,119859250946183),(1517,1053942929327014026),(1518,1612345297286586406),(1519,851283145454321821),(1520,128656685768782),(1522,113261912113209),(1525,7674768869354546372753),(1527,7969817691493806317718),(1528,98967926169768),(1529,128656685744175),(1534,111224274817874524841050146),(1535,1035941170838364191),(1539,1040450275608486038),(1547,1414162721943052317),(1548,968376736571383955),(1553,166029410254886),(1559,6936818045460759527558),(1564,2312442299146564760276648040136722),(1565,104580717400684026562592794),(1567,126458535731354),(1569,118211393142934),(1570,118211393020039),(1577,197369316966448),(1580,65289853522512868277403784),(1583,990912328303599755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc05a805701e1 0x11a4044816700fa 0x1f614b82da80af 0x27c00688e1029d) (w 0x21427884090202 0x49c522408982ce 0xa4426480a7001a 0x6540578493053e)) (q (w 0x22403f821109ee 0xc4014813d00fa 0x15c019898902ce 0x3dc07c408988d2) (w 0x3c60198989016a 0x262402c807b0529 0x2240a6407b8066 0x2624078807b02aa))) (q (q (w 0x15c019846902ce 0x2b1427b40338532 0x1b1c0b886f880af 0xc1c4c640338066) (w 0x3de39980330113 0x1cca09ec0670e3d 0x14b442881db12f2 0xe6c3a088f90a7a)) (q (w 0xd1c1894141872a 0x58c0a083eb1386 0x9144244141817a 0x255c141818d0e82) (w 0x48c1a487330212 0x2414039871f0282 0x102c2ae897112a2 0x1c3c39e83f91482)))) (q (q (q (w 0x2bc37c80330e6a 0x199c301873b0e6e 0x191c31687af0cf6 0x1a7c39941418fb6) (w 0x20b400182ff060e 0x13dc25f83d70aba 0x1cec27e80af0306 0x50637c8a410282)) (q (w 0x1aac34c83ff11a9 0x13dc0c08183142a 0x134439b80af0066 0x257c006414f8282) (w 0x1c7a0aac4250916 0x19d44e282390cd6 0xc5b787230a92 0x15744b8895102aa))) (q (q (w 0x1034205843f085a 0x199c33d83d915b2 0x1cd438787af0c06 0x134427e80af0066) (w 0x5060a783f90282 0x92c13f85ab0395 0x2bc37c803309ea 0x101c20486ab026a)) (q (w 0x232427e414f8282 0x26aa0aac141029e 0x13dc0c086c7142a 0x1ebc33d81551312) (w 0x5040a788590006 0xd2057c4fd015e 0x8e45f5414189a2 0x24a4144865f0d56))))) (q (q (q (q (w 0x60437c803309e2 0x102402f8056829f 0xa2435540578302 0x1ccc37c814f00ae) (w 0x1ccc18380330d66 0x53e122881080af 0x197c34781db0ad9 0x9143174155860e)) (q (w 0x197c0aa82d1059a 0x1c3c39e807301ee 0x1ccc37c80330e6a 0x91a02bc0570e6e) (w 0xbfc08787410a62 0x15c019836d0c62 0x28fc39b824b015e 0x72e17c874082ab))) (q (q (w 0x1c7c0fa87450f81 0x92c28b80670396 0x1cfc0aa813c83c3 0x4f602b86f903c2) (w 0x24cc12381ad0799 0x55602b803305fe 0x18c20f0c1b71165 0x1d0429881e102aa)) (q (w 0x1f14460873f021e 0x2120aac0af00ae 0x2604204807b80f6 0x1a04482827f80be) (w 0x180c0aa871f0482 0x1aac0c180330f5e 0x1ec4c04155827a 0x1a041fc890500be)))) (q (q (q (w 0x60c01982410fbe 0x1ebc301813d0d56 0x9cc0ca407b82aa 0xbfc0fa8b1b05ea) (w 0x72e01983310396 0x72c11c88b509f5 0x180c03d871f12aa 0x55428385170f5e)) (q (w 0x4f435580af00ae 0x2e3c54086fa80af 0xaa45de82a680f7 0x5560148ac8827b) (w 0x9620e5c38114ed 0x5942d886030066 0x120405e80db0066 0x18e41d484fb06de))) (q (q (w 0x2b9437084b90212 0x160c473842f0df2 0x1ec450a821684b3 0x12041b784fb0752) (w 0x160c2418639085e 0x1be210bc2590e66 0x85c05e80330692 0x85e21784b90212)) (q (w 0xb7448281fd0e3d 0x114c1a283a30752 0x12042fe84c90702 0x3419e809f014a) (w 0x18e425c804f042e 0x96646c8217885e 0x96410b857311d9 0x16cc42787c68507)))))) (q (q (q (q (q (w 0x1b8429687570a5e 0x1a142ee87330df2 0x12cc04f800d168e 0x160c10b84bf0066) (w 0x10bc12c85fd017a 0xc3427185b28523 0x1c7c34b87330eae 0x156c02b86e100ea)) (q (w 0xecc53084c90df2 0x10bc01982910a12 0x2f42c18217097e 0xa0c39b82590bfa) (w 0x13ec1b188ec8507 0xa0c10b82590ab2 0x10542248826842f 0xa0e162832e84b3))) (q (q (w 0x162a148c4c50955 0xafc42b4295916e 0xa7e2688ae48533 0x1e1a16dc0e10d25) (w 0x251442442dd87c6 0xbe638483f507f2 0xf7c0d384770879 0x11c41a382f8861b)) (q (w 0x1c0459087c10c76 0xd1c40780bd0822 0xf8c3e0863b08e2 0xbe605e84110e02) (w 0xb74189c91308d9 0x104405e82f91272 0x211c23642f98e02 0xb7451689d70a2a)))) (q (q (q (w 0x104405e893901ca 0xb7617c87010146 0xcf603288a707e9 0x1f041fb863b0c09) (w 0x41a1c0c86300a2 0xabc46a803702ce 0x144c22786a50362 0xfe420381350812)) (q (w 0xd1c19e83f50a2a 0x18ec23684710906 0xf8c1c080d90f82 0x104438082f905ba) (w 0x212438441b1817a 0x11e43f783f70762 0x11d40518725001a 0x15fc03242af8362))) (q (q (w 0x11e415782390482 0x6c423a8725001a 0x5340a341b18146 0x47432142af82ce) (w 0x1ad4356889f05bb 0x88c165833285f3 0x1374038860303ba 0x1aec3d78413011e)) (q (w 0x341d783b10d6a 0xe5435b86af0d42 0x3741fb817b00ce 0x28c0d884750e4a) (w 0x1ab416e87a283bb 0x1ad43d082ff05e6 0x54c22781348597 0x12bc254821b097e))))) (q (q (q (q (w 0xdf20a9c7f70822 0xccc0b282cf00c6 0xc0c2c5860b0b72 0x1c5c3bb86d10e96) (w 0xbfc17981530eb2 0x5ec3d0415382f6 0xb2c1fa804b02a6 0x8cc11c82370562)) (q (w 0x341d78051009e 0x19405184750e4a 0xe5406e817b03ba 0x2f420881b107ee) (w 0x10244204153901e 0x1943e0863b08da 0x163c00188ad13ce 0x104405e80e50fce))) (q (q (w 0x267c0a981b10146 0x203c44f41dd8146 0x8ce03287db0b4a 0x534158c9470f41) (w 0x2a52165c05d118e 0x2ad411c82cb0a56 0x8cc11a89e71546 0x2f407287e7178e)) (q (w 0xd0c559869d0362 0x7740518437089e 0x396051899f02a6 0x1c8c48e842b0689) (w 0x776456858f0fb2 0x3944cf880f02f5 0x13c0a640e58146 0x1541fb804f8096)))) (q (q (q (w 0x10dc21e844f02ce 0x13ea119c8051566 0x39402883b110c6 0x1d2c44086ea8597) (w 0x20bc42a84af0ef6 0xb3e44b821b0b66 0x13c0bf806705f1 0xec41658065059e)) (q (w 0x8cc20880bd072a 0x113c55981b11272 0x54c072830d086e 0x39440283f70146) (w 0x54e0bf891481cb 0xa0bfc40912c1 0xd1c05e841108ae 0x2772072c0e508f2))) (q (q (w 0x1024120806715e6 0x226c14688c28363 0x24dc0ca423384ba 0x51c06a82330362) (w 0x13d40838a53111a 0x102409a84b5089e 0xfdc3ec865d0a7e 0x1c07380bd0b1e)) (q (w 0x3ac011801b0042 0x1f7a0d8c0e50146 0xfe42048233928a 0x3ac0d887070b1e) (w 0x840ee80e50146 0x39405180eb0046 0xd0c2268a528363 0x8ce119870683bb))))))) (q (q (q (q (q (q (w 0xabc0838181112d 0x94c09b805d039e 0x2b6c11b8acf041a 0x6c0108007017a) (w 0xfbc57982aa820f 0x41c03280670d56 0x1f6c2c585a512b2 0x163c1fc8233089e)) (q (w 0xfdc1a183b9021e 0x10dc0758023000e 0x28c5228ab3087a 0x2f407280e70362) (w 0x2914559817e8047 0x28c07381b10046 0xa2c35d402381ca 0x18dc1fa40e78d5a))) (q (q (w 0x41e01184791132 0xabc0ee82390561 0x7b402e84f5046a 0x101c5138409046e) (w 0x4dc3f28135089e 0x1f641fb88ad0fca 0x5ec340405d87ea 0x1ebc30184090482)) (q (w 0x19fc06d805d00ca 0x28c34e810707ea 0x176011847901ca 0xfd409a8723084d) (w 0x8c23c805d1156 0x132202ec30f0047 0x2cc0a540e593b2 0x30e0618356820f)))) (q (q (q (w 0x110404989490845 0x1cc1a788b908ae 0xbda049c349007a 0x4de17f832713c2) (w 0x301a0d8c9450661 0xff20eec9530046 0x295428741ed8672 0x94e52f869a841b)) (q (w 0xcd43e088d312e9 0x94c3ae428d8eb6 0x74e0e988e684a7 0xa3419b810f04a5) (w 0xa364f28c2e84a7 0xda40ee848d0fad 0x7b60f68252855f 0x14da129c1910ad5))) (q (q (w 0x84412842b197be 0x63c5ce42cb810a 0x60c02c821f0596 0x25ac5268084831f) (w 0xd0c10f8183031e 0x1f9c54b418380b2 0x73c0ea80650102 0x20c42db819516e6)) (q (w 0x4ec09f83190636 0x5cc4ee40818bae 0x134427b413b8496 0x3e621280f8827f) (w 0x2c6c5558a3b0329 0xf443c418f83ea 0x256430082ad171e 0x15e2165c1ed0b72))))) (q (q (q (q (w 0x189400140b98172 0x239a167c34706d2 0xb7621784e711b6 0xbce1b784e50901) (w 0xb2a17ccbe51305 0x162c4ee8071044a 0x1fd43074071819e 0xe5c25484af007a)) (q (w 0x7b420c8487090a 0x61c5ee8718844b 0x19640ea81008597 0x75605684930302) (w 0xe1c3e883d11405 0x27c2fe832909f6 0x70c367430d814e 0x182c2d38331065e))) (q (q (w 0xca60ed890c861f 0x1cb2199c19f0185 0x19640ea8037070a 0x35c23e403781ae) (w 0xcde0f6864e866b 0x1662002c1ed0009 0x7b42cd433983da 0xd5e0f68610867b)) (q (w 0x40a1bec1ed0b91 0x7b4233410383da 0xe160f685908703 0x23fa1c3c1ed0c95) (w 0x7b44ab439783da 0xea60f686128747 0x18ca1e8c1ed16dd 0x7b406243d983da)))) (q (q (q (w 0xfae0f68400818b 0x47a1f7c1ed0b5d 0x7b45fe411f83da 0x10060f6894087ff) (w 0x2082209c1ed0c91 0x7b4451442383da 0x1de0f68076884b 0xe42103c1ed040d)) (q (w 0x7b4390439183da 0xf860f683e0887b 0x1021e9c1ed07a5 0x7b40e2404183da) (w 0x24e0f68092838b 0xaf2040c0810ca5 0x220c03241ed81c2 0x64e0c98212857b))) (q (q (w 0xae2109c1b90a31 0x286c0c881d70502 0xa061d789fc83af 0x238215cc1730df5) (w 0x3ce4a380f30d7a 0x5dc204805f0109 0x11c0798167028e 0x17e02d8708808f)) (q (w 0xa02079c10b0d1d 0x49c1404047808e 0x4b41404047808e 0x285451e4047808e) (w 0x24d408040c18182 0xa06225844f0ffe 0xebe3a0891f0ea1 0x110652580470019)))))) (q (q (q (q (q (w 0x12e2223c1b50f51 0x273c434444b885e 0x7ec15b444d911e 0xfc20fdc2790b6e) (w 0xb442ca4453928a 0x25443d089dd062a 0x177a233c7af0c06 0xfa4380446980ea)) (q (w 0xaec0e7819487d3 0x1c55a8ab9046a 0x6cc3f282bb0366 0x277432f882288eb) (w 0x11d406c82350472 0x200a23bc1b30fca 0x5c4364881502c2 0xfc20b0c7af0c06))) (q (q (w 0x1ebc301816113ae 0x8e411b81db08ee 0x1f9423a80d9046a 0x15444341618366) (w 0x83223ac16100ca 0x9ec40041f783ee 0xb9a0fbc1f7001a 0xd22021c2e50086)) (q (w 0x1352106c5f7054a 0x8142c4427b807e 0xeb422042a58616 0x86010800c85cf) (w 0x26ba185c2550939 0x124c0754477897e 0x3ae0598b0d01fa 0x2bca23cc52514dd)))) (q (q (q (w 0x207c141406980d2 0x1cc21e448b917e 0x19221ec06f0246 0xe14069449d91f2) (w 0x1bc3d1807301a7 0xa6c14784c88957 0xa6e1b68064851f 0x352259c2c90d31)) (q (w 0x63225ac82d098a 0x3d457c44d987b2 0x2ec62c847c81eb 0x125406d802e8177) (w 0xeae1d58a0c805f 0xb740bd81830499 0x160c003849311ce 0x10bc02a8ae511ba))) (q (q (w 0x60e02a85831662 0x134447685d302ed 0x5ec5d788e6849b 0x13dc249817705bb) (w 0x15e224ac167049a 0xca26ec059110a 0x6c240861f0966 0x65426e8129124a)) (q (w 0xac34a80850326 0x5dc0bd8059092a 0x64246849111ce 0x59c27b84830926) (w 0x262200cc24d0306 0x60e0b384f70ba6 0x5ec27b83611311 0xc220c1c1670306))))) (q (q (q (q (w 0xb41c9888b04ca 0x135c4c4865b06ca 0x240b3817b09ee 0x514017402d8032) (w 0x60c01684f71312 0xa405d402d82ce 0xb40bb814701b6 0x124c016c00902ce)) (q (w 0x59c16e802c805f 0xf720a2c02f02ee 0x2f1c3f283bb0a72 0x64c128819509ba) (w 0x5140158695010a 0x239c59880591116 0x5dc0bd848d0922 0x59c00c802d005e))) (q (q (w 0x1cb40bd4007800e 0x2b6200cc01b003e 0x7c00d801911ca 0xff42134019800e) (w 0x2b64246895f0822 0x2fc200dc00702f6 0x7e11a8237039e 0x41439680250d0e)) (q (w 0x2d456c813502be 0x59c24980db01fe 0x2ec00d80070032 0x59c00d80db0926) (w 0x34003c0190012 0x49c391844a8013 0x2600484d1138a 0xecc25f80f9096d)))) (q (q (q (w 0x3540b6805f105a 0x124c0a3805502ce 0x251c006801982ee 0xcd2004c0070012) (w 0x6e21881770926 0x10c400d84d112c9 0x74401c40098012 0x1bea00dc083010a)) (q (w 0xbfc084888902e2 0x109c2278133029a 0x240b3803315aa 0x13fa015c1770016) (w 0x59c213844f0432 0xc1c4fb402d82ee 0x1940b889d70df6 0x134016896910c6))) (q (q (w 0xc74043838a805b 0xb40a8814d053a 0xac0bb805302ce 0x5dc07184d700a6) (w 0x102c4738ad9081a 0x4241388af88057 0xdc4431806517e6 0xbfc00380dd08fe)) (q (w 0x135c0b380b50266 0xc403e402d8012 0x1c22017c10101fe 0x1d1a018c6fb04e2) (w 0x2724138882b0462 0x109c23d83470062 0xcc084800701ea 0x1fc14b80ea8063)))))))) (q (q (q (q (q (q (q (w 0x2c0f588e1063a 0x2b6426b80b502a6 0xe401880648073 0x14b4016802f017a) (w 0x54c10c82ff009a 0x135c05a83510266 0xfe4004800702ce 0x239c56c800b081a)) (q (w 0x2222015c02b0816 0x168c371402d82ea 0x251c10e8033005a 0x24015802d80aa) (w 0xb6004802c8057 0x5c456c886b01c5 0xbe003800d0df6 0x8b40324031860e))) (q (q (w 0x8e419582411502 0xc417281db12ba 0x162c30189590b4e 0xbe017825f0f5e) (w 0x2b64473886f0019 0x205a018c40b000e 0x1324058809f08a2 0x109c23e8a61001a)) (q (w 0x59c01a8ad911ce 0xb42058009000e 0xbc019402d8056 0xae015802d0062) (w 0x35c32c81d515fd 0xb6249800702ce 0x10ec118810f0d75 0x1cb423e834706e2)))) (q (q (q (w 0x103c24983f9000e 0xca4251402f9036 0x47457983070d1e 0x2448581730d5a) (w 0x114a018c2a30056 0xac0188663129a 0x217c4a240318546 0x14c455d84e90c52)) (q (w 0x5cc35d4039860e 0xae4356407f96da 0x14ec15f807f0072 0xdc4208843b021e) (w 0x206c23f847d068e 0x103c018803301ba 0x242c1a58493005a 0x59c015817b028e))) (q (q (w 0xae1fc8009000e 0x1aea018c2490b29 0x1a3c40e81db0a5a 0x1ab435c811d0a2e) (w 0x77448583f902e6 0x13c20182190926 0x101c4c4813305fe 0x3409a80b502ce)) (q (w 0x5ec0a3802d000e 0x8cc004802b0812 0x5ec24981dd07f2 0x2332015c02b0812) (w 0x13dc4c4802d80ba 0x5ec0a384930073 0x26241a9404f82ce 0x59c27b802d008a))))) (q (q (q (q (w 0xc1c138405d8056 0x176249805c8107 0x5dc0f788e70071 0xac0b3804f00ba) (w 0x16602c801a809f 0x13dc02ec49111ce 0x13c0048007006a 0x5ec0bb81670056)) (q (w 0x124c27b408589fa 0x13c04284fd006a 0x13e015800902ce 0x10741eb83530089) (w 0x240b384f7006a 0x2602781dd0056 0x17400440458926 0xac022817702f6))) (q (q (w 0x52a004c00702ce 0x2aa015c0b30632 0x27427b80ff0b8a 0x11f456c80a70152) (w 0x240b380d710d6 0x116003800d0926 0x1140a380370019 0xde00381670926)) (q (w 0x10a456c820f09ed 0x293a022c47d0866 0x28c23d84f70292 0x2e9417b82ff008a) (w 0x5ec0b380090242 0x15da027c03702ee 0x180c33d805d8642 0x156c3e287af109e)))) (q (q (q (w 0x13c2768ad908b2 0x25c06f80a3142a 0x2e9417b82ff008a 0x5ec0b380090242) (w 0x162022c03702ee 0x11424888e709e2 0xdc0bb817b001a 0x2b6201bc00702ce)) (q (w 0x1160a984f7016a 0x14c02284ed1275 0xdc0048167024a 0x7cc34340458926) (w 0x24343ef82e2809f 0x5ec05a814d0092 0x13dc1fc8409026a 0x8aa024c1671312))) (q (q (w 0x51c06a817f02da 0xb4024805502ee 0x5ea016c03703ba 0x13ac47381770172) (w 0x59c0168493091a 0x10240a3402d806e 0x24016812511e2 0x5cc331402d806e)) (q (w 0x13c17e404995e6 0x124027c78f04aa 0x26f405e80598066 0xdc004837f1036) (w 0x216016817b0926 0x128c05e824b005d 0x2c0198049009e 0x317c485834b02f6)))))) (q (q (q (q (q (w 0xb42078085068a 0xbe01b800909da 0x65401780dd17dd 0xac0a882ff0636) (w 0x103c042834507aa 0x494016816709da 0x5ec24980370012 0x2f406e80588057)) (q (w 0x13dc01a83d70c4e 0x5ec249802b027e 0xb4005800702ce 0x1e01b8009024a) (w 0x2e0a083d709f9 0x904005879b02a1 0x5c4169809b00ca 0x1c022805301c6))) (q (q (w 0xdc0048167024a 0x12d43284007805a 0x15406a83170032 0xd62003c037000e) (w 0x192004c37d0b96 0x2aac032400b83d2 0xae53580648033 0x14da016c18f00c9)) (q (w 0x24b2017c2b10636 0x1c9c0324037860e 0x13e46f8064808b 0x1c1c37f89f50e05) (w 0x11e400f40598e02 0xb02042c1b514de 0xa243a54087864a 0x1f7204bc7030d6a)))) (q (q (q (w 0x1ebc301865f010e 0x1c9c043c7c5105e 0x55c23b84f68137 0x59c07484570906) (w 0x27620c87db0c7a 0x16a424580570dc1 0xc144c640a3860e 0x2ae0348be48153)) (q (w 0x2c61a480bd0109 0x13ba059c73d137d 0x68c20b40b9817a 0x1e8c2d9882f0f3a) (w 0x2e608e83070172 0x2ee3a3891f0e6d 0x19206bc8f50d31 0xfba05cc8650172))) (q (q (w 0x1e3c0308063050e 0x192030c98d0692 0x1542031c0750162 0x18c08b82a3087a) (w 0x18c2ae895102c6 0x162c3e2860b114a 0x36e05c87110e8e 0xd6c54c84a50691)) (q (w 0x150c2a08337018a 0x6342ca86210a36 0xc444d083a10aee 0x19ec03780d70aba) (w 0x263431682450492 0x23d43ed883b0f5e 0x1d3438887470e66 0x222405784b481d3))))) (q (q (q (q (w 0x36c074811d060e 0xdc3a540db8a0e 0x1cea074c58b0c16 0x162c30580e9123e) (w 0x2eda06dc0db0e96 0xafc0da885304ba 0x1ab4033813b00ca 0x3d6295886281d7)) (q (w 0x251a07cca950e46 0x208c092c18504fe 0x3ac07c80651306 0x36c2c5860b125a) (w 0x162c305803681d7 0x74a075c0eb006f 0x18fa093c1dd06d2 0x1064067847105ae))) (q (q (w 0xfd415783470006 0x23d409d86ad0812 0x4ce06d80eb0e66 0xabc00184190145) (w 0x3ac06d8133023a 0xabc3b682748147 0x28c3a5873b058a 0x22051c0db01d6)) (q (w 0xdec1bc8015090a 0x12bc1e0807508ae 0x26bc20c87db0c8e 0x1c20280028013) (w 0x154206dc0a3002b 0x6d432b82eb0142 0x1f14452855d1196 0x36c3b1890b0da2)))) (q (q (q (w 0x1532050c0a302e2 0x543a580eb858a 0xc0508033019e 0x1b2200ac0a3000e) (w 0x1b42050c6ad04fe 0x36c328890b04fe 0x28c0b38171002a 0x33c1578002802b)) (q (w 0xce42f540a38246 0x2243a540db84ce 0x1d42099c73b058a 0x43c031811d1332) (w 0x50405c87468283 0x2e600a87c51182 0x14c411a8239048d 0x1dec3a581b5060e))) (q (q (w 0x2e43b188cb021e 0x26641d740b9802a 0x1f14460858b0c16 0x4ce05c81328283) (w 0x182c09981410175 0x5408780b90b16 0x23441fc83ce8173 0xb4419282030a62)) (q (w 0x2c4223811b059a 0x199c3a8874d043e 0x162c305892d0f5e 0x208c09286ac8267) (w 0x4cc032898300ce 0x43c2c5860b125a 0x1362092c0150172 0x4ce40889730e36))))))) (q (q (q (q (q (q (w 0x4cc28085030a8d 0x199c1578003018e 0x48c16682d10606 0x260c44382410f5e) (w 0x49408e80b100ca 0x2e41518015021e 0x5408740e981d2 0xc2cb87ba824b)) (q (w 0x2a541ca82af011e 0x256412282490d5a 0x162c41d898d0276 0x1d34388873311ea) (w 0x4ce07480b9002a 0x48c18280c70825 0x1c3c02b87410dc2 0xb1416682d10e7a))) (q (q (w 0x2a43704123823a 0xc09180a300ae 0x2e40928133055e 0x17ec3b640a381d2) (w 0x1cec16282e1017a 0x2e407480a30e96 0x43c11087508147 0x1a3a054c0150e8e)) (q (w 0x2e608e83070ce2 0x14c49c8715020d 0x218c04289ed009a 0x1360da823503fa) (w 0x2722029c0b90151 0x43c02980650106 0x14e00a80a9023a 0x242c087804d1195)))) (q (q (q (w 0x1c0b380530ec6 0x14e051801500aa 0x2e3c0cb83cd1029 0x1c00182c50107) (w 0x256430580330152 0x21605180530b16 0x8e411781db083d 0x65c145881500ca)) (q (w 0x1dec3a582c5171e 0x162c3058959010a 0xc0298033024a 0x108a029c0a3000e) (w 0x2132042c487090a 0x19412a84c90046 0x253c13885f70ab6 0x242c35d811d060e))) (q (q (w 0x12c1dc40a982e6 0x7bc1f9835f0036 0x102443f880f04fe 0x49405080a90037) (w 0x5cc00a805502ce 0x12e02980a302e2 0xc01980490105 0x1c2c589590c16)) (q (w 0x1540b380a10036 0x12c092817102e6 0x5600a80a300a6 0x6e0f383390bb5) (w 0x12e03a80f500c9 0x187c28c80a5106d 0x32029c1b5109a 0x11c029836d140a))))) (q (q (q (q (w 0x20e067827480a7 0x20b2051ca290881 0x29625f84d1128e 0x29425d810900c5) (w 0x42c03140a98e8e 0x20942c3406381aa 0x251c0318645125a 0x18e00a84bf09a2)) (q (w 0x1140b086550019 0x2a403184bb1496 0x12c3a34063802a 0x3d402240a980c6) (w 0x2b62022c0630152 0x18d427b89cb087e 0x251c30e86ad02d6 0x157424186730622))) (q (q (w 0x1f044c689dd0276 0x1d1c47a80a501ae 0x5424d874d0e22 0xd22031c45b008a) (w 0x35423f810b017a 0x23b426888d906c6 0x1bc26a40a5802a 0x1a3c1228249059a)) (q (w 0x1d439e865f01ee 0x3544a3810b0916 0x11f4218800c8153 0xba4396849306de) (w 0x2714162854d017a 0x5429080a9015e 0x1cdc17c80868173 0x18c05280b90eca)))) (q (q (q (w 0x47a031c521008a 0xd243c7813904c2 0x1ccc47a80cf0baa 0x21e24d87110e8e) (w 0x2a405780cf01d5 0x1cdc5f28082814b 0x18c0018087014a 0x43c00a8521008a)) (q (w 0x18e16282e0808b 0x20e476865d1421 0x8c501815b03ad 0x11040dc8a2d0fa2) (w 0x28a011c3ad0106 0x5402283ad0106 0x103c0258566808b 0x59c1a583c709ee))) (q (q (w 0x5b406a84d102e6 0x5402280070ad2 0x3406c82128097 0x13dc2068ad9085a) (w 0x134436480879252 0x2a612d83d0814b 0x19ec2ae855104b2 0x16143e086730f5e)) (q (w 0x1ebc301868b13de 0x1b0c183855d105a 0x11400381710006 0x13444e28086815f) (w 0x59c02580a5015e 0x35426889c502e2 0x114003856902da 0x1534356404b802a)))))) (q (q (q (q (q (w 0x102043c0330092 0xfe403d83771352 0x199c33d85a10aba 0x1ebc3e0826109ee) (w 0x23d4364878f1252 0x148424d87110e8e 0x33c2b4817102ce 0x12c00380030066)) (q (w 0x540b680d509a2 0x28542a64041808a 0x181c58780fe814b 0x10b41c1800d0052) (w 0x13dc2068ad9016a 0x29426889c51252 0xcc06780870082 0x5cc00181670096))) (q (q (w 0x1c2b4816d01aa 0x28a014c015008a 0x3542688029075a 0x43c00a804502da) (w 0x218c02881fc8053 0xc1410686648083 0x1163d786030216 0x692025c0cf00c5)) (q (w 0x18d42e781130cda 0x914124861d0b2a 0x18f43d786030946 0x308a028c3070fb6) (w 0x23641f64063830e 0x24b2043c4cd099e 0x1ebc30184d1128e 0x42402084ba8147)))) (q (q (q (w 0x2c42020c1b50162 0x28c02080650e4e 0x702051c0150052 0x2be40ac807504d6) (w 0x2be0148722814b 0x132c0ef861b0319 0x107c4e884490aca 0xc1c4f7894f0f1a)) (q (w 0x1fc35686a70d6e 0x1c0b3849b009a 0x1ebc30180550272 0x2a5a058c7c51182) (w 0xc9c4cb40b595b2 0x136c11f83fb0722 0x1d1c3a885310482 0x1ebc34586670e9a))) (q (q (w 0x1d411387808173 0x19405287c51182 0x5405781730162 0x1aea051c0290146) (w 0xfe420486750a62 0x28c32e8b76814b 0x180c49640d7802a 0x3206cc9470f5e)) (q (w 0xb4c39386c90cd2 0x180c03287f3057e 0x15ec02387af0082 0x28c01480d701b2) (w 0x32020c015015e 0x199c03280a510fe 0x13442bd87af0162 0x1041058173008e))))) (q (q (q (q (w 0xa400a80a3015e 0x69400082688083 0x16542e785e7027a 0x299c4a883150492) (w 0x23d4588883b0506 0x141c3a687110e66 0x180c3e085a1015e 0x104a000c0410f5e)) (q (w 0x1cf43878285011a 0x42c0228c170eae 0x26343d088b10386 0x169c3ed85a5128e) (w 0x124c2fe40458b16 0xb8400180bd05d2 0x11402b82c50096 0x1ebc30183af0002))) (q (q (w 0x1040148015015e 0x4243d284ba8003 0xe2431c404b8692 0x15c02287408147) (w 0x29602080290e66 0x21e0ee80870145 0x4c01e809100ed 0x1c41a480610f1e)) (q (w 0xf7c3a6871114ce 0x33c16282e1019e 0x2bc05280870006 0xeaa000c001002a) (w 0x24a424c800d1056 0x2b64032813f03c2 0x1ab436480b90a62 0x1860b3849b0ea2)))) (q (q (q (w 0xc1a586b700a1 0x94c28f4051800e 0xd1c20885130992 0x120c0e586251536) (w 0x95c0288ad9027e 0x9545c7819700c2 0x18f42d088c10316 0x1f6c3e087c50f1e)) (q (w 0x33c24d85070486 0xb140b881730af6 0xcc057805509a2 0x40b380070006) (w 0x1460148041002a 0x1024073829b0019 0x154268857b09ee 0x5cc0148167015e))) (q (q (w 0x5402880470002 0x13240c88a72802b 0x2a6c28984110a3e 0x2e3c0cb8a8f059e) (w 0x1e3c31e85a104aa 0x120c06787db0f82 0xb14028801500c3 0x1c0018033015e)) (q (w 0x3ca000c0410002 0xafc2264015860a 0x189c30f897b032e 0x1652020c2db14c6) (w 0x14608e83eb0eee 0x65c2c985ab0575 0x234c621834710d2 0x23c03b40718f82))))))))) (q (q (q (q (q (q (q (q (w 0x22641fb803b072a 0xa043c3df043e 0x9ec00a40a3965a 0x44131801a814b) (w 0x6241118201007e 0x169400a8757182e 0x6e2c585a70fb6 0xb9a057c7850a95)) (q (w 0x65c15940b189a2 0xd1c20888690b3e 0xc06e89bd08fa 0x14cc29a818d066e) (w 0xafc47a882305a2 0x19cc2bb864d12a2 0x120c301867b11a6 0x1f343d787c10a2e))) (q (q (w 0x15743a687110e9e 0x63419b80028173 0x1b0c36a80e30f66 0x95419b80a281af) (w 0x15040c689cd0aea 0x140c18387190e4e 0xf4405140d98412 0x27343c8844504aa)) (q (w 0x36439385170f66 0x19ec00d80d500ae 0x162c2d387c111a6 0xb3416282bf0386) (w 0x20b41e48503131a 0xc1c3d7868b0b0a 0x35c298865f0aba 0x161428183c90412)))) (q (q (q (w 0x1a2c0e182cd05a6 0x197c4c6882d0cf6 0x2e4183855d0f5e 0x674409401b8002) (w 0x1b8406782e08147 0x58c04940b99162 0xaec137801e81af 0x36607081b3157e)) (q (w 0x16943ed40e780ca 0x3ae13789ba81d3 0x16341b9803b0ff5 0x87c4f3808700ee) (w 0x1044149403b87be 0x191c06c8a6303ee 0x21e3e088d30fb6 0x366210833d0c69))) (q (q (w 0x10bc18688e90019 0x279c03240f3808e 0x119c2c9850a81eb 0x45c08d80730702) (w 0x1d2c28b87c111a6 0x3de3a687110e9e 0x60427b8ad9012d 0x1b4406e848f0926)) (q (w 0xc1c08e898d05a6 0x86c1ef803501ee 0x8e45818064806b 0x208c00689dd1306) (w 0x311403880dd01be 0xd441f874f01bf 0x91426a830e806b 0x263416682d10e4e))))) (q (q (q (q (w 0x4643bb865f0b16 0x148401a8307023a 0x21c03240358546 0x1d2c1a48075017a) (w 0x2632043c3df0e9e 0x3fe18380f78532 0x400d8035010e 0x1d3c06f8746810f)) (q (w 0x401a808701fe 0x6841d140358036 0xc541248a67031a 0x1d34388874f0e96) (w 0x20ec48f82c50506 0x1ebc3018951076e 0x31418a8030810f 0x1c44399883b0506))) (q (q (w 0x1ebc30189510e9a 0x1a3c16880b28063 0xc1c32f87dd123e 0x148403a806f0062) (w 0xd243d7860312a2 0x401a801b010e 0xe9431183f28063 0x2fc364848f068a)) (q (w 0x2f4621835d0e66 0x23401f80d28167 0x17dc34782d30e1e 0x2cc18387dd123e) (w 0xd2400880310176 0xd43d78603010e 0xc600d800108b6 0x234c3a7834f0871)))) (q (q (q (w 0x273201ac0030f82 0xb4403a80cd01b6 0x1f743bc87770126 0x47408c81150cbe) (w 0x14841658035060e 0x1f0446980030036 0x180c4a8858b0b4e 0xa8c00080310f5e)) (q (w 0xafc30a8822806b 0x2774295856c810f 0x5842c6800d010e 0xf644e040879642) (w 0x1d3404380651306 0x180c4a880878e22 0x1e82059c1170f5e 0x2cc069c245062a))) (q (q (w 0x9fc04b40b38e96 0xb4c36880db8302 0x20fc059811d0fba 0x1ebc301821b006a) (w 0xd600d80010062 0xd3c032816103ed 0x2f43e088d300ea 0x34c04340b38692)) (q (w 0x25443a780b30e8e 0xd2406387af0c06 0x6c01a80ff0006 0xfba01ac0010062) (w 0x2e3c3dd811b0342 0x1d2c39988f50c02 0x21e00d80010e9e 0x17dc34780c71871)))))) (q (q (q (q (q (w 0xb441db873d0692 0xc1c32f87dd123e 0x16844a88035010e 0x1f6c3e086030b4a) (w 0x6c01880030f5e 0x91412481e48063 0x2c442988689150e 0x1d443a7874d07be)) (q (w 0x1ebc30189510cce 0x2e2a01ac74b0236 0x34e11c806507f2 0x145c3448add0a8a) (w 0x1d3c01a883f0a62 0xd63d786670ea2 0x23c25784c101b1 0x191c037839b09be))) (q (q (w 0x23e1a487db0022 0x2f404780710e8d 0x1f1446080350692 0x1c443a7874b0ea2) (w 0x116c00d80310002 0x4140788096806b 0x86c24981810202 0xafc16986d101ba)) (q (w 0x3dc183811d131a 0x109201ac035060e 0xcec0398071867a 0x46c388874d05aa) (w 0x8a43564097822e 0x914124824b03ca 0x20fc2988add0d12 0x1d34333811b012e)))) (q (q (q (w 0x1ebc30189510e96 0x1bc19d8070812f 0x1c6388874d05aa 0x1a24032824b0075) (w 0x1c43a3853115ba 0x25c1a480c7019a 0x1c443a7874b0ea2 0xee3d786670006)) (q (w 0x24c066824500a1 0x1c5c3bc865f0386 0x1ebc30187dd12a2 0x36c41f4051823a) (w 0x47416986d100a2 0x1ebc30187dd0436 0x230401d830701ee 0x401a80030f8a))) (q (q (w 0xaa201ac0310036 0x165201dc2c70b2e 0x32c06283ef0146 0xee08d81170076) (w 0x124c0c086230071 0x2f405f80bb0d92 0xc5401d8349011e 0x23d44a88283128e)) (q (w 0x1c443a7874b0e66 0xebc3e085a10e9a 0xc400087af0c06 0xe600d845b006a) (w 0x1cea01dc91f076d 0xfc00880770956 0x9c4106818b011a 0x78c1a485f70d1e))))) (q (q (q (q (w 0x1f7450a80ed0076 0x169422d8039060e 0x1ebc30183af0fb6 0x21a01cc0350062) (w 0x180402b403f92a2 0xc01f80450076 0x16942d083af0072 0x1ebc3ed87c10c06)) (q (w 0x1752018c031006a 0x17fc06e882309a2 0x126c06b40358896 0x344a384748073) (w 0x20dc25d843509a2 0x1d1c27d8047075a 0x42401a80030072 0x1d3c388801b0062))) (q (q (w 0x2be407340358002 0x241c24080f306e2 0x4d201cc42f0bfe 0xeb4501858d025e) (w 0xc3a780b30e8e 0xee1a480bd0072 0xf641c08a0f08cd 0x1ebc301895100da)) (q (w 0x10945c58746807f 0x158c11c861d07f2 0x145c3268689103a 0x1d4401f80650a62) (w 0xe400180c70076 0xd41a480bd0022 0x180c33388c112a2 0xc400d87af0f8a)))) (q (q (q (w 0x43a787110e9a 0x38c169898c8023 0xd608485ff01ba 0x1d43bf814f1399) (w 0x169c4c681c30126 0x1f0446982cb0b16 0x141428185848073 0xe430c89cc8077)) (q (w 0x162c2d381c30546 0x12a01cc98d057e 0x126c049887309a2 0xfe3e088d30596) (w 0x9bc2ca81ff0329 0xaec15b83eb0352 0xe401f80bd019a 0x126c165807500ca))) (q (q (w 0x234c32f81c3022a 0xafc3e288c10f82 0x1a2c01d898d059a 0x256a01cc3070f5e) (w 0x10ac14486b115b2 0x1b3426881810972 0xb4c01c8c3f0dce 0xc32f898d0472)) (q (w 0x4084810b006a 0x4418380310036 0x80401d8810806b 0x70c34582cd011a) (w 0x26341a485f70d1e 0xc1c151865f0f5e 0x4600d8011006a 0xd1c30187990871))))))) (q (q (q (q (q (q (w 0x23644a385590506 0xc4000844b09a2 0x42400887330036 0x2441638596806b) (w 0x26343c785a1062a 0xd400180cf0f82 0x1d3c388874d0036 0x4447a87330002)) (q (w 0x1b2201cc349006b 0x2f405f85fd0926 0x1ccc018801b0072 0x1a4400140398022) (w 0x1ccc01a8039007f 0x247c10b40358022 0x15a01cc7af0c06 0x180c08580b9123e))) (q (q (w 0xd401c80030f5e 0x4600d80310022 0xd24166808d1871 0x4410685f70d1e) (w 0x26340e1868b0076 0xd4183865f0f5e 0xc1c0e240118036 0x12143da85290e96)) (q (w 0x55c41f816f090e 0x1ebc345816d0006 0x19cc34687db0c7a 0x1de200dc0070f82) (w 0x440038003080a 0x121410340318002 0x2ce401cc487006b 0xc42ae80458f9a)))) (q (q (q (w 0x19ec33380030596 0x1a3446987af0d16 0x4400387c10ce6 0x27bc05440318002) (w 0x167c26085170c9a 0x1c4c20c89af0aba 0xc43a387630ece 0x19ec30180030036)) (q (w 0x1c3e086730f5e 0x21200dc0010022 0x16143e683770a66 0x42018c3070aba) (w 0x280404e404782b2 0xed43bc84091386 0xdda025c0070006 0xfe420485810a2e))) (q (q (w 0x270c1ca817307e6 0x19ec33380070006 0x1463ed86470f5e 0x1443a585170061) (w 0x6c1ef80470096 0x1a2c32386730d1a 0x1f6c3e086670cf6 0x400380030f5e)) (q (w 0x249a00dc01102e6 0x1cc03788b9090e 0x1c00184af02ba 0x115c24389f28063) (w 0x130401884a1130a 0x191c31e83c30986 0x1c001834f0fb6 0x249c00988688063))))) (q (q (q (q (w 0x1a22009c48708be 0x1ecc447857d0656 0x1c1d380028097 0xb342b2805c80a3) (w 0xcac2be854680bb 0x121c28d87c30aea 0x130c260805d07c2 0xc1c20b82550bf2)) (q (w 0x199c33d868b0b4e 0x1ed43d7858b0c06 0x1d3c3bf87190ef2 0x6c00080070006) (w 0x57445c406d8022 0x105a038c0070006 0x1c203bc3070616 0xc33c839d0026))) (q (q (w 0x1e443d78667000e 0x5e43e088d30a2e 0x4e3ed8647095a 0x1f1400980770e8d) (w 0x1b4023858b0b4e 0xf82009c0110036 0x1d1c243830700ba 0x130c26080310096)) (q (w 0x199c30180030026 0x11c3d7868b0cf6 0x234c03685170f22 0x4e00880070f82) (w 0x1414281860d0075 0x19ec33380130063 0x4e03687af0d16 0xd3424386251021)))) (q (q (q (w 0x105c20082a500ba 0x106c050830713de 0x1a2c33d860302f2 0x1e442c585a70f5e) (w 0xee3e088d30a2e 0x108c2a2857d06ed 0x130c260804b090e 0x5cc00181670076)) (q (w 0x1ebc33d866702e2 0xc428b83df000e 0x6c02a80470026 0x1a2c33d866700da) (w 0x12a009c0110f5e 0x19e42008387088a 0x1ebc33d866700a2 0x9fc3b140318a2e))) (q (q (w 0x1ddc48586d10062 0x59c009874b0e2e 0x6c02a817102da 0xa82009c06d0022) (w 0x11c40378095067a 0x13f200dc63d00e6 0xd43e6403b8002 0x2b64241813e806b)) (q (w 0x12e4208842b08da 0xc0b3810902ae 0x1352023c4d1000e 0x20544cb88d1040a) (w 0x6c03783e70ada 0x169c3ed866700ea 0x1a2c02e89ef0b16 0x17dc3d786030cf6)))))) (q (q (q (q (q (w 0x6e183868f03b6 0x204415f82451029 0x261c06780c7056e 0x17dc12a801b017a) (w 0xc1c4f7805d008e 0x1dfc38c83b50ece 0x180c24d80030e9e 0x18f43d7868b0cf6)) (q (w 0x35400080070fb6 0x4c01d801102da 0x4fc3b084b68037 0x11bc23884830822) (w 0x59c1a7815d09a2 0x18f431680070006 0x271401040478fb6 0x2f945f082b5056e))) (q (q (w 0x15b440a8689057e 0x17dc347825503b6 0x5640238747060e 0x180c01d857b0036) (w 0x35426887af0cce 0x6e009801102da 0x10240bf896d1251 0x35426883b5173e)) (q (w 0x156c2af402182da 0xd141fc842b06ee 0x20cc28b8307027e 0x59c0bd86ad078e) (w 0x169c3d7867b0cce 0x231201dc4d10b16 0x1b2436b83070096 0x4fc50184831252)))) (q (q (q (w 0x13f424f803b0812 0x1a2c06a801b0042 0x59c3d786670cf6 0x5c40b681730002) (w 0x652000c0130022 0x2d4a008c8f914e2 0x219c18740138372 0x1c9c11c824500ca)) (q (w 0x1f0a00dc3070cbe 0x6f2010c1971432 0x19201dc3f7148e 0x6dc032404783ea) (w 0x1b611b80648097 0x192038c1f300c9 0x6b40324073836a 0x216127806480ef))) (q (q (w 0x192043c8bb00c9 0x1aa4032408d917a 0x2463f28064811f 0x192049c1cd00c9) (w 0x17bc03240958356 0x28610f8608812f 0x192051c61700c9 0x87c0dd40a9842a)) (q (w 0x2e631880648167 0x217205dc53700c9 0x2b5c03240bf843e 0x31e37b8064818b) (w 0x192065c46500c9 0xf9403240cd9596 0x366258806481af 0x19206dc6a300c9))))) (q (q (q (q (w 0xe7c03240dd959e 0x39e3a4806481bf 0x192078c1e100c9 0xbc03240f38f52) (w 0x3de4d18064805f 0x19200fc01f00c9 0x4403240ff82c2 0x10602080648023)) (q (w 0x19201dc03b00c9 0x14c03240f981f2 0x136026806480a7 0x82032c0070005) (w 0x22437d4021868e 0x22615180010cc6 0x1741d4819b07c1 0x19ec124840111ee))) (q (q (w 0x121c43b884f0c06 0x1f143d784a3090a 0x1bd428b888f0d36 0x40618387070e0a) (w 0x22403282a30cc6 0x167a083c0010df6 0xb0c079411388c2 0x1bec382809a81e7)) (q (w 0x26e08380290a42 0xa6c041c0830881 0xc0c0214115875a 0x6942e883850b86) (w 0x32428e856100f6 0x1edc417895901a2 0x1f142c5878f0f86 0x2294089404384be)))) (q (q (q (w 0x1943e2878f0086 0x1c1437a82a30cc6 0xa428386fb04be 0x3ea021c09b020e) (w 0x6341138339007a 0xc0c1808a81176a 0x128c4ac80d10192 0x97c2c5878f00ca)) (q (w 0x1bd438289830482 0xa415186630df6 0x65201ec043020e 0x57c44680438392) (w 0xf4582407b820a 0x6c2014c1070052 0x110c212403d860e 0x32600086fa8137))) (q (q (w 0x1152031c18900c5 0x146c3e140218042 0x11244e883370206 0x9144a7861d031a) (w 0x27bc183805d118a 0x1c2437a870507e2 0x32415180010cc6 0x180c3e2884f1182)) (q (w 0x22403287af0cf6 0x12fc20040298052 0xc4411e8a5a8113 0xcbc4ee82a70556) (w 0x162c4ac87af0c06 0xb2401080c281a3 0x1f6c31e858b12b2 0x92414280a48043)))))))) (q (q (q (q (q (w 0x1e842fb898d0402 0x14840858305002a 0x15c370873d0e66 0x5601486f90052) (w 0x34008826d13ad 0x3fc054803d1296 0x1ebc33d858b0c16 0x4600a80010df6)) (q (w 0x17412282490911 0x182c2d3867b0d16 0x162c3d783070cbe 0x3437d87050116) (w 0xa400880a90002 0x4600a80ff0a42 0x1ecc2608487040d 0x1064254855d1296))) (q (q (w 0x1941ca83ad0e06 0x19ec33387050dea 0x438387af0d16 0xe3a00ac7db0c8e) (w 0xf8c05682bf0146 0x51c4a2817b07e2 0x1ebc3018015152a 0x2c840b38001001a)) (q (w 0x4401980ff000e 0x18544eb40158052 0x40068101057e 0x2c8407f80c9002a) (w 0x4400380650066 0x437c40118052 0x230406940158052 0x145c32f8ad3103a)))) (q (q (q (w 0x1bec38487070f8a 0x1432045c0110002 0x13da051c517128a 0xdcc54983750112) (w 0x199c0518409101e 0x1c1c37a87050f5e 0xcc07a80c90002 0x440458167000e)) (q (w 0x10644db40118052 0x1bec07c8703007a 0x408780530aba 0x4400a81270006) (w 0xc1c15e8246807b 0x1cc00086fb15a6 0xf601e8011002a 0x153c15f84f30ced))) (q (q (w 0x157420c894501ae 0x43c08a870301f2 0x19407f80c90002 0x44014803d0066) (w 0xc1c4a2899680a7 0x1a2c026845315a6 0x1ebc02a860b0cce 0x32400087230b16)) (q (w 0xf4019800702ce 0x4602980110052 0xf600087270df5 0x2cc15d40538022) (w 0x275c49483e3020a 0x25fc4fc83f1057e 0x1a243ef852f07f2 0x59c00087070482))))) (q (q (q (w 0x14c3d786670c06 0x149a044c0150022 0x145c286408b8732 0x1ebc33387070482) (w 0x22600080110112 0x161441684c107a1 0x1574183805d13de 0x19ec34580230e06)) (q (w 0x1bd437d87af0c06 0x14c03280290df2 0x8e0008089160a 0xfc4183856f129d) (w 0x180c37d82410a1a 0x8c38487af0cce 0x1462008c0010022 0x125c001819709c2))) (q (q (w 0x1c1c28b86ff0286 0x5434d87c90002 0x98c3cf40238022 0x16400b834f044a) (w 0x1041f480030f2a 0x1c1437a80230e06 0x18ac3e288a510aa 0x1f6c31e869b0f92)) (q (w 0x1bec38386ff002a 0x252a00bc0010022 0x50c0018b5505a6 0x1c1c3d7867b0dfe) (w 0x5434d87c90002 0xac0170022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,1753174),(2,1805962143481282566),(3,1761313),(4,2332729674414459505956166010355734),(5,102815948431406),(8,1695930),(9,1044962121572868231),(10,126456320385070),(12,102815948292142),(13,15975393833169533190176),(15,101716906524718),(16,1040379898273128473),(20,1523767),(21,1441245343005392928),(22,129205166882862),(23,6899838974626769027118),(24,255045874559048452434743795740),(25,12214255649),(26,7708226808319198049493507803389986),(27,127005874413600),(28,940945655312388588804866777122),(29,8486434630092149047342),(30,12482633760),(31,963800558974787610),(33,101716906573991),(34,940948082461258896504322187298),(35,129205167022126),(36,100065222271009),(37,127004801294382),(38,4746655840237035087315444272603182),(39,11806974655894640771104),(40,5302198305),(42,10469916705),(43,12215099446),(45,7718395964),(46,1711574588062138421),(47,128650578460702),(48,571993890013025285341912162335),(49,20267261987),(50,704545),(52,819734302320697375),(53,87045573809504273129766936),(54,11409866798),(56,102815813951534),(57,127005875298350),(59,127004935774254),(61,65288709626221914680901768),(62,103916265455784),(63,8634116637182481219617),(64,842273747042017394),(65,1040451924339015814),(66,97318121644078),(67,12684992558),(69,13355929156955451007018),(70,11409891374),(71,842269898818248750),(72,129205166981166),(73,15637749806),(74,96768365748270),(75,71032472544640482080079918),(76,1058448728715903022),(77,15052993575242592559183),(78,62868385780973069826007071),(80,9003065053097269018671),(85,927841588460593183),(87,13577857607013986074672),(88,1058466322848129158),(90,116562259984431),(91,65289853400927223210492040),(92,6936818031165765992494),(93,6936818037214422122542),(95,8633918497493259206703),(96,64684246648805621980454938),(98,127005405274158),(99,1044962121572474926),(101,7932924208294592069678),(102,127005002620974),(104,18943527324513387903853903513211125792),(106,1277980),(108,1035930730847363118),(109,8523220006007638736942),(110,1058448726903808046),(111,8523238035801391841326),(113,14429650968),(114,954878582408495218),(115,842267148361449518),(116,287),(117,824258247879999602),(119,311),(120,13356483115103921463342),(121,15975627995610272235545),(123,8671005645374336581678),(127,129204898291758),(128,1035875747010904094),(129,1837523629186318408),(135,15772475506),(136,481935193209544730),(154,14228791503),(155,767579347320991775760293568543),(159,986407079609893021),(163,10470162465),(170,435806883542358035070301847687),(178,1288047087694594070),(180,202317388120111),(189,10201727009),(211,102816619053134),(215,842273745968218226),(227,127006882013353),(236,1908873),(246,968374537145335943),(253,846779546632380530),(287,202317387653161),(302,12148154512),(308,11289920815357093109778),(313,102816485367922),(316,102816619585650),(318,102816350888050),(319,932333094333259921),(320,527426234951974958342899630214),(321,175925887426592),(326,71031328720404924974973062),(327,115461137539186),(328,12765664862997775097882),(330,391843957598109727),(333,127007485648942),(335,120410617634973),(350,11140472878),(372,83566574952471),(373,101717107900569),(376,1630431714076123171),(377,8523364134390055624818),(393,48384350765078),(399,3800344561948100517910),(409,11437445244293988343833),(415,932333094064758919),(420,17594266632214),(425,10469253151),(426,981863889644036127),(427,1787984033285242952),(435,8154280614884291125279),(437,118211392749703),(454,576949881779781130929118003315),(456,32644686820714090854678562),(459,490950089381412898),(474,1035907085977788447),(479,199018785939533),(481,104584701379487241093767187),(485,96767157788718),(486,1359921),(488,930965972413156858389449736226),(489,940945662838588103936665059362),(493,102816485187731),(497,100615582834826),(504,1441254139098431518),(511,13577181984602884276258),(512,450410545104248866),(514,7718264919),(530,1837523629186359375),(533,120410819158130),(538,120410684416114),(541,981901281160478835),(555,47834259308566),(558,6912663599),(561,467996951341241270804879163528),(564,927825089276420127),(565,1540279456911474758),(566,1540279456911474710),(569,117659959230487),(590,129204227285038),(593,4026990640),(595,842274297670320242),(599,1558295504352788506),(602,85769625231420),(606,8634062630277010899082),(612,134154512908402),(617,842271545871089778),(621,202317320814639),(626,14161436786),(636,16443146355),(638,1884275),(639,129752775090291),(657,842273746773524594),(681,13577857607020696944687),(683,8043753311868605218931),(696,1053962173465280683),(704,79172689879056),(705,986407080079450226),(709,432),(718,15089887040847405711394),(719,203417369329714),(720,3449143),(722,3514655),(726,3691372576),(728,3383583),(730,26296202859679909463449626),(735,10662668463157113323554),(736,3350817),(739,63779392602162),(742,103366643826827),(747,846779546565165170),(748,8633918500793740501106),(751,113259898847265),(752,100059584921630),(753,3481903),(754,3547439),(755,3186995),(758,3383607),(761,3221487645),(762,16926990787607296603275286),(768,10551929453568162258970),(773,3547457),(798,3514711),(800,1612415124260970526),(802,113257550340174),(803,3514715),(808,119857237147681),(816,3481963),(817,12214280222),(820,1040432681274515591),(822,175925887434799),(823,846779546565034098),(825,3449203),(826,202317387923503),(830,896319142465953906),(833,8523287577596651708530),(836,202317388111920),(838,1666451723256750181),(844,7718240312),(845,424),(862,11878760480),(863,945853785933807672),(913,1917043),(960,1630431721793634346),(963,83568857112606),(971,1040450275608289415),(976,4026925088),(981,47832447205401),(983,413),(987,7785349176),(989,11437373169657520209951),(992,420),(994,416),(997,129206845038727),(998,7785472088),(1005,428),(1007,6912868400),(1011,113812004331655),(1012,11142297321521979711530),(1020,13960339527),(1027,1040440377856114857),(1031,13893157009),(1045,707150362641645626),(1046,7718273084),(1048,102814874558598),(1050,73752592536779443454320793),(1053,3691380768),(1054,58829174079505),(1057,247724370334834713),(1060,7181303856),(1063,3416445),(1082,842274297670213779),(1083,3481969),(1087,127007553347719),(1091,4026916896),(1095,6912933944),(1096,522468138336845856),(1097,8486484158686758821927),(1098,7785504860),(1101,102816753819802),(1106,3416435),(1111,11812552750),(1120,3416427),(1121,11812519982),(1129,3449191),(1163,127005874331694),(1168,175925618802717),(1172,14564294809),(1180,117657945956491),(1186,9664077854),(1189,1693479911446478878),(1190,321),(1196,3547447),(1210,24025817158),(1214,129206576603275),(1217,3758481440),(1219,1035927976699158551),(1220,14832697501),(1221,1540347076943732758),(1226,113260167282749),(1227,14021182880059786469424),(1229,12765628834200219279389),(1232,1842027227269890082),(1237,1693416687648833561),(1238,12415524896),(1251,1378133375638200343),(1258,208914927673436),(1259,10201014302),(1262,3758489632),(1263,968374537144442910),(1266,1058449279075721355),(1271,21475319849),(1285,13893156939),(1290,12215058489),(1303,129205167063086),(1309,102816485294234),(1312,927841588460568607),(1316,13356032115),(1320,103366643761299),(1341,203423812050994),(1347,486447589735653418),(1355,13825605679),(1356,7718404188),(1367,102816753819818),(1385,15704367134),(1396,15638143144),(1399,170435509936178),(1410,129208119345182),(1424,1058472370632253579),(1427,981870491076845706),(1428,819740354534367366),(1429,103366643605651),(1440,990912328102273181),(1470,8486430115490425069607),(1479,11437373169657520111647),(1487,126454038577185),(1493,56825417187140971892138077),(1501,842273747645841542),(1503,119857237680263),(1517,1053942929327014026),(1520,128656685768782),(1522,113261912113209),(1535,1035941170838364191),(1548,968376736571383955),(1553,166029410254886),(1565,104580717400684026562592794),(1577,197369316966448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c1437d80290035 0x1e1c44740178b16 0x400b401b93ae 0x1bea00ac03d002a) (w 0x401486f9006e 0x13041e94015802a 0x21dc42786030656 0x14408083070802)) (q (w 0xc434d87c50f5e 0x1bec03280550272 0x4437f87050dea 0x252a00bc0010e0e) (w 0x19ec345855d006a 0x1943d780510cce 0x1bfc38286f5002a 0x5c00087070022))) (q (q (w 0x245c0194017802a 0x10541e940238052 0x8c2ae854f060e 0x1bfc02886f500ca) (w 0x1ebc34586670c06 0x2c143e086730df6 0x540008011002e 0x5f429a85be8047)) (q (w 0xf4c1698997098e 0xc1c20089ef00ba 0x1a2c011824107e2 0x14430186670cf6) (w 0x1bd437d80150f5e 0x4400086ff0e0a 0x13402a403180f2 0xa401981670e46)))) (q (q (q (w 0x265a00ac015000e 0x9041f88ad3060e 0x21dc4278603002a 0xc434d87c50f5e) (w 0x5600b80010df6 0x4400a8a970045 0x5c41e8708802f 0x1bfc00a89450d4a)) (q (w 0x19d2000c0010022 0x2008c52f07f2 0x3dc000401585be 0x11c1d6803a802f) (w 0xf7c27e81a70002 0xb400040238002 0xb613980008053 0x2018c3190001))) (q (q (w 0x7e4000403583e2 0xf60238000806f 0x2020c4d30001 0x4ac0004047825a) (w 0x14e0948000809b 0x202cc1210001 0xbec000407985ea 0x28e17b80008113)) (q (w 0x9a2052c2fd0001 0x9e400040a9802a 0x2e0058000815b 0x2038c0710001) (w 0x9dc00040b384fa 0x32617680008187 0x2069c31b0001 0x5441540d785de))))) (q (q (q (q (w 0x3de43a800081eb 0x207cc5cd0001 0x279400040fb8a46 0x23e04780008203) (w 0x271a082ca510001 0x2440004107802a 0x6600c80008123 0x2085c89b0001)) (q (w 0x2cac0004113955e 0x45e2eb8000822b 0x208cc4a70001 0x25c000411b8bb2) (w 0x2860508000812f 0x208ec3db0001 0x20c4000411f9832 0x2e605c80008243))) (q (q (w 0x205dc0bb0001 0x2d0400040bf817e 0x26604c80008247 0x2092ca2f0001) (w 0x13c00041278cde 0x4a60d38000809f 0x2095c1af0001 0x1a0c000412d8cfa)) (q (w 0x36606c8000825f 0x2099c7e70001 0x37c00040dd81ba 0x4ee51d800081bf) (w 0x2073c0e70001 0x4dc000413d853e 0x5065dd8000826f 0x2017c02f0001)))) (q (q (q (w 0xa3400040818102 0x60fd80008287 0x65200ac01501a1 0x6609d8019011a) (w 0x1e8204ac0850129 0xdac00b40d1857a 0x51641d86f88277 0xf406e811301f9)) (q (w 0x44e0cb809081fb 0x52659380dd0241 0xa20a5c0250121 0x52c23f414d8212) (w 0x5360a681648297 0x162c162860b009d 0x1b42f68aee809f 0xac03c860304aa))) (q (q (w 0x34c0ca402b858a 0x10ac25c414f8062 0xc5c1984151899a 0x2a1a0a9c0570dc2) (w 0x1c2437f870315a6 0x56e01e84fa82af 0x1d04370899b0e6d 0x620afc73b00ae)) (q (w 0x24a405b415b82b6 0x1f2c0ca807d074a 0x2440438473003a 0x4ec00b808d0076) (w 0x56c0a4803d029a 0xee074802301b2 0x414098802b00ad 0x3640ad803d0076)))))) (q (q (q (q (q (w 0x13c37c40238046 0x3f2011c4fb0046 0x24400e80c1030a 0x844191825d053a) (w 0x2140ca402b85fe 0x1804520403b893a 0x54c05585b4809f 0xec02785b10c06)) (q (w 0xac03c8255005a 0x25c0018239007a 0x198c28b8c528057 0xac01dc7070c82) (w 0x8e400680970006 0x14c023804d115e 0xf427e815b0212 0x44c2fa40238046))) (q (q (w 0x124c0a28a1505d2 0x2efc06e814b00ae 0x4240928239002e 0x54a00bc02302b6) (w 0xfc0a24023929a 0x5c09282390046 0x24200bc15b0212 0x6140aa401d803a)) (q (w 0xc027816508e6 0x198c49086da8047 0x8c11c81528057 0x54a011c02b0c02) (w 0x162c1a4860b019e 0x13ea01fc2390057 0x18040af4017802e 0xc3ed86470b4a)))) (q (q (q (w 0x15e0298054809f 0x1f600b84fd0052 0x203c278807b02f5 0x1b400e802507ea) (w 0x3640a480550242 0x1f401e801702ce 0x1e2012c02909fa 0x95415f8a1508c6)) (q (w 0x2440cb82ad171e 0x33c01e858b12b2 0xec019806502ce 0x48400e80dd00ca) (w 0x9402a88af0472 0x5c01e84fd0052 0x39c04a8194802f 0x5c27d401d8016))) (q (q (w 0x134023800c802f 0xbfc35e8124804b 0x13f4090811700aa 0xa401e801701fe) (w 0xc5c25a401789f6 0x264391402981aa 0x54421a80e48077 0x344288857080f7)) (q (w 0x28c17f809900fb 0x21402484a2810f 0x1dc042c8c3079a 0x1ec0438055005e) (w 0x28c14d82ff01ce 0x312017c0170076 0x12f203dc7a10472 0xa0c0af4087886a))))) (q (q (q (q (w 0x182c03d80e7010e 0x1c43ed858b0c8e 0x5c05182ff0132 0xec05182ff0bc2) (w 0xbfc042402f805e 0x154018819500ee 0xbc00b800b0146 0x1c8a017c0a50076)) (q (w 0x71c1e5403b807a 0x1e0203bc2f306de 0x198452087bb00d2 0x55c2c5869b12b2) (w 0x139425e80770006 0x2cc05d829b003a 0x32401d8041005a 0x5c0ed803d00e2))) (q (q (w 0x6600c802f04aa 0x1cec370810d0221 0x7637c87410e6e 0x157436d84c51121) (w 0x1f2016c6630e06 0x13406a803d062e 0x35c14d80e70172 0xbe00b803b0032)) (q (w 0x160c063809315d1 0xd2405e80268083 0x13402080e6804f 0x9c0ab4041802e) (w 0x12c063836f03b2 0x72013c03d03b6 0x124c071858b01e6 0x29c23e84810a22)))) (q (q (q (w 0x9c07380b9013e 0x6406b81090082 0xec0178017007a 0x13401180e6803b) (w 0xc038800b00a6 0x182c3ed85a50212 0x64017801d0b16 0x2c02781568017)) (q (w 0x640ed8109003a 0x152005c02f007a 0x7600b829b0172 0x8e3bd853101e1) (w 0xaa419683110151 0xbc400282c50bd2 0x1e0403780230786 0x2e4007808f0472))) (q (q (w 0x18f400b80d703b6 0x256430587db0c8e 0x33c34d86610b16 0x740ab803d00ca) (w 0x15c01980d703b6 0xec00580550032 0x9400c4005807a 0x2e0028017019a)) (q (w 0x2f44528a7b0901 0x1202007c3490f8a 0x2ca200ec09f014e 0x10ec2ab84810926) (w 0x84427f853d0686 0x292400e88af0262 0x64002812100da 0xfc092401d8016))))))) (q (q (q (q (q (q (w 0xbfc016801d0006 0x64090800b0212 0xac00780028017 0x9540488a49028a) (w 0x2c09280790472 0x33400c80050212 0x2e3918005002e 0x1942007c005115d)) (q (w 0x48406a8291004a 0x1f6c32380650212 0x1400c8017019a 0x8e42f9400b8016) (w 0x6409080d5001e 0x3e00b8005019a 0x3c02a80cd0241 0x1400580170032))) (q (q (w 0x1cc0488722800b 0x7a005c017000a 0x3e03981190216 0xd0421b805713b9) (w 0x4bc289828f0a3e 0x34096801f079a 0x1c4065800f01b6 0x2b408c80df057e)) (q (w 0x5c00280730016 0x1b6c2628c3a800b 0x564004400b8e06 0x1fa44498707130e) (w 0x1a6c2f182411846 0x1c346803300ca 0x3e00287c5114a 0x54a00bc5ad0009)))) (q (q (q (w 0x1ebc30180170482 0xd1c4074017800a 0x1e5c1c680128033 0x30c0a081b901c2) (w 0x7603a80048027 0xafc16986690d99 0xbfc0808994803f 0x340dc81ec8047)) (q (w 0x7c0298142804b 0x221c03a82ff132a 0x7e00b80051306 0x92013c9ad023d) (w 0x8c44340138026 0x14013801300ea 0x10143b14013802e 0x7c009800300ea))) (q (q (w 0x4040064003800a 0x275c17f866901ee 0x260c44386db057e 0x5c00182410be6) (w 0x2eaa001c4fd000a 0x265400688950242 0x3dc0c286690aba 0xafc16982ff0d9a)) (q (w 0x19c4c188870d62 0x1400b80750ed2 0x1d42a940138006 0x1400987af0cce) (w 0x26c2cf40138006 0x9544ea88491342 0x3dc334800d01f2 0xafc4eb82d105fe))))) (q (q (q (q (w 0x260c443868b0ce6 0x1c1437a87af0f82 0x90400187090dfe 0xe0028013002e) (w 0x234c4ba83e70fbd 0x90400187070f82 0xe00280130dfe 0x4e280850302d1)) (q (w 0xada00fc3ad0105 0x8e0068141022a 0xdc4be80110a59 0xafc17f80230762) (w 0x199c0028983110e 0xc00b81330f5e 0x243b140038e46 0xb1409b84a28013))) (q (q (w 0x256403280050482 0x19142a740118b16 0x19cc09e841100ea 0xc0b680d50f82) (w 0x5640044023800a 0x19cc346807502ba 0x1c00280230f82 0x26283800300ca)) (q (w 0x743b386450089 0x1a2c33980630d1a 0x1f042f286670cf6 0x1c011858b0f5e) (w 0x14004800300ca 0x8e1a980028013 0x134409183ad0e45 0x222012c0090046)))) (q (q (q (w 0x12ba013c03501a6 0x5643ed86471416 0xc9c1c8402b868e 0x4443f80f4805b) (w 0x115a008c3550812 0x33c00884190056 0x2401280650066 0x3da008c0230006)) (q (w 0x1b44069800d05d6 0x10240b8814312fa 0xae099835501ea 0x4d40bd82811069) (w 0x262405e84830812 0xd7c22b846b013a 0x18f40048167068e 0xc03284190fb6))) (q (q (w 0x155412a8806805f 0xc427c802f032a 0x19cc099814301a6 0x4401584190f82) (w 0x19400480250046 0x4cc01181210006 0xb2008c0090022 0x275402d83c5047e)) (q (w 0x1dec12084db0a62 0x18c3d7868b0cce 0x19cc346858b0bca 0x1c8a016c0070f82) (w 0xe43e640118022 0x89c1628b8e805f 0x162c4ac8033001e 0x9403280050022)))))) (q (q (q (q (q (w 0xac016400f8006 0x6404e402b800a 0xf4200cc0650812 0x1a242c384c100ba) (w 0x6412083b50b02 0x65417f8067037e 0x16408e80270286 0x182c590800d0282)) (q (w 0x1ebc345867b0cce 0x1942c585e500c6 0x1401580070266 0x9e3fc809c8033) (w 0x9a016c4db015d 0x64120802d07f2 0x24011800f0056 0x1400887af0cce))) (q (q (w 0x26012800300ca 0xc5c2c384c707a5 0x90437a86db0aba 0x1a2c333858b0c16) (w 0x3e00480050f5e 0x4636089d71355 0xd5c21285330a91 0x11b200cc5c10b7a)) (q (w 0x105434c85c7020e 0x16ec2f38019090a 0x1ebc33387db0c7a 0x157400880ed00d6) (w 0x1bfc028800f0272 0x1ebc33d82410e0a 0xc03280050012 0x194400f805e801f)))) (q (q (q (w 0x1b6c014833f062e 0x3c0088167028e 0x19400487af0cf6 0xf1454c40198006) (w 0xe5c2ce810307fe 0xc5424384850a3a 0x19b434c85770622 0x2c4381401f8482)) (q (w 0x20b402f83d10982 0xb4419389970cd2 0x7c15f8663059a 0x3c2ae80110032) (w 0x182c12087050dea 0x1a2c33d86670b16 0x19400280090f5e 0xbc4a5400f8006))) (q (q (w 0x1a2c00787070aba 0x1943d786670cf6 0x2438286f50006 0xc00e81288007) (w 0x1b3416187368013 0x43a008c01d001f 0xb0c37c40198006 0x904421401f8d82)) (q (w 0x74366873716fa 0x52011c019000a 0x1c1c0cf89dd0476 0x8c37a87050df2) (w 0x5600c80050006 0x4600a801f0022 0x28545cf834f063d 0x19401985df08e6))))) (q (q (q (q (w 0x1400c8011000e 0x564c180048023 0x7e008800913ae 0x1945cf80090035) (w 0x460088019003e 0x1400e800f1305 0x52007c00508d2 0x6637c86c10586)) (q (w 0x95431e898b0d7d 0x11cc3c387ab0fb6 0xb0c00c800700ca 0xc00786c10df2) (w 0x200cc009001f 0x260a000c2bf05fe 0x14003800913be 0x6e0078003015a))) (q (q (w 0x140958939017d 0x2a00ec003015a 0x6e45ed8121008e 0x13ec23680bd01f6) (w 0x191c26480a10822 0x1edc3ed855b0c7a 0x6438089d70f0e 0x2b400d801d0212)) (q (w 0xc0028011001e 0x4a450a80148017 0x3e001800b07be 0x13dc1fa835f1311) (w 0x154032816700c2 0x28540bd84090066 0xc00583df0252 0x67c14a4011801e)))) (q (q (q (w 0x1940028011173e 0x4a40078a150066 0x46001800b07be 0x845cf80ef0665) (w 0xcc00886c10f0e 0x4a4002800f00ca 0x2e001800b07be 0x9043d0800113b9)) (q (w 0xc00280170003 0x461f1800a801f 0x3ec15b80eb0085 0x20401b80350022) (w 0x460058003015a 0xc0878bff0009 0x44019800508ba 0x56007800300aa))) (q (q (w 0x128c0068059026d 0x90419f8b210b42 0x1c35c82c50f82 0x59c03280110066) (w 0x5cc0028003021e 0x9fc02440078016 0x67c3e085a1171e 0xcc0028015000e)) (q (w 0x1540b3801100ca 0x1e0058003001e 0x1c582845d0e0d 0x3c02a80110066) (w 0xe42003c003000a 0xb6408d400d877e 0x2d2007c00b0006 0xc4c241813f026a)))))))) (q (q (q (w 0x19409e84110856 0xc00b805502ce 0x89c0454011800a 0x1da45c7823f0722) (w 0x2f943b1824117c2 0x16843e288c100ea 0x1a6c2f180630f82 0x443d786670026)) (q (w 0x5c0198065019e 0x15413f8005000e 0xc005801702ce 0x13dc1de89288023) (w 0x14c40cc83f90722 0x12403f8b8f09b6 0x4c00883670482 0x199c2d085e300c6))) (q (q (w 0x59c3d787c10d36 0x1c002800b0006 0x13ec00b80650066 0x8fc006400b800e) (w 0x212446086670cc6 0x2b4c12087c50f5e 0x2c37a87050e12 0x49a005c007000a)) (q (w 0x2a006c053029e 0x400240098012 0x340ab40018006 0x154040800f03b6) (w 0xc09483df0002 0x480070016 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h7 h31 h32 h55 h56 h59 h60 h61 h62 h79 h95 h96 h112 h113 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1077 18),(R Z2033 u48 48),Z3613⟩,⟨(R Z400 u71 71),(R Z1286 u81 81),(R (R Z2222 u111 111) u123 123),Z3862⟩,⟨Z614,(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),(R Z3970 u79 79)⟩,⟨(R u112 Z816 112),(R u98 Z1827 98),(R u62 Z3196 62),Z4143⟩⟩,⟨⟨(R u65 Z128 65),Z1130,Z2088,Z3651⟩,⟨(R u65 Z446 65),Z1337,Z2281,Z3895⟩,⟨Z650,(R (R Z1550 u96 96) u126 126),Z2700,Z4018⟩,⟨Z937,Z1877,Z3333,Z937⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u56 (R u32 Z1191 32) 56),(R u34 Z2119 34),Z3733⟩,⟨Z519,(R u32 Z1395 32),(R u62 Z2335 62),(R Z3919 u79 79)⟩,⟨Z706,(R u98 Z1736 98),(R u56 Z2872 56),Z4045⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z3475,(R u18 Z972 18)⟩⟩,⟨⟨(R u7 Z302 7),Z1251,Z2174,Z3806⟩,⟨Z558,Z1453,(R u63 Z2398 63),Z3944⟩,⟨(R u7 Z733 7),Z1779,(R u60 Z2969 60),Z4103⟩,⟨Z1038,Z1959,Z3539,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1089 18),(R u112 Z2046 112),Z3617⟩,⟨Z405,(R u18 Z1299 18),(R u60 Z2233 60),Z3868⟩,⟨Z618,(R u62 Z1507 62),(R (R (R Z2615 u49 49) u55 55) u59 59),(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4159⟩⟩,⟨⟨Z172,(R (R Z1151 u31 31) u55 55),Z2094,Z3682⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3900⟩,⟨Z654,(R u32 Z1620 32),(R (R (R Z2726 u49 49) u55 55) u61 61),Z4024⟩,⟨Z948,Z1886,Z3341,Z948⟩⟩,⟨⟨(R u65 Z226 65),(R u56 (R u32 Z1200 32) 56),(R u34 Z2134 34),Z3741⟩,⟨Z528,(R u60 Z1404 60),(R u62 Z2349 62),Z3924⟩,⟨Z717,Z1751,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4054⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z3493,(R u82 Z998 82)⟩⟩,⟨⟨(R u7 Z309 7),Z1260,Z2185,Z3829⟩,⟨(R Z563 u79 79),(R (R Z1471 u31 31) u61 61),(R u112 Z2472 112),Z3950⟩,⟨Z778,Z1789,(R (R (R Z3013 u114 114) u124 124) u126 126),Z4109⟩,⟨Z1051,(R u7 Z1971 7),Z3559,Z1051⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u82 Z1113 82),Z2064,Z3633⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),(R u112 Z2254 112),Z3879⟩,⟨Z627,(R u62 (R u32 Z1513 32) 62),(R u113 Z2636 113),Z3985⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),Z3319,(R u82 Z907 82)⟩⟩,⟨⟨Z184,(R (R Z1178 u71 71) u119 119),Z2103,Z3697⟩,⟨Z492,Z1381,Z2309,Z3906⟩,⟨(R Z666 u79 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u62 (R u56 Z2755 56) 62),Z4031⟩,⟨Z952,Z1894,Z3460,Z952⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1230 u96 96) u120 120),(R u98 Z2154 98),Z3763⟩,⟨Z532,(R u60 (R u32 Z1412 32) 60),(R u112 Z2359 112),Z3930⟩,⟨Z721,Z1764,(R (R (R Z2934 u49 49) u59 59) u61 61),Z4060⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z3500,(R u82 Z1008 82)⟩⟩,⟨⟨(R u7 Z317 7),Z1267,(R Z2196 u59 59),Z3835⟩,⟨Z594,Z1490,(R u128 (R u112 Z2478 112) 128),Z3956⟩,⟨(R u32 Z783 32),(R Z1795 u97 97),(R u60 Z3087 60),Z4118⟩,⟨Z1058,(R (R Z2006 u71 71) u111 111),Z3575,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1120 82),Z2076,Z3641⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),(R u112 Z2267 112),Z3883⟩,⟨Z632,Z1532,(R u56 Z2654 56),Z4005⟩,⟨Z922,Z1860,Z3325,Z922⟩⟩,⟨⟨(R Z191 u66 66),Z1182,(R Z2114 u97 97),Z3718⟩,⟨(R Z509 u66 66),(R Z1391 u123 123),(R (R Z2325 u111 111) u125 125),Z3912⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2800 u114 114) u120 120) u126 126),Z4039⟩,⟨Z963,(R Z1903 u97 97),Z3467,Z963⟩⟩,⟨⟨Z288,Z1239,Z2166,Z3792⟩,⟨Z546,Z1428,(R u112 Z2370 112),Z3937⟩,⟨(R u7 Z726 7),Z1769,(R (R Z2961 u123 123) u125 125),Z4083⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),Z3521,(R u82 Z1012 82)⟩⟩,⟨⟨Z353,Z1274,Z2211,Z3854⟩,⟨Z607,(R (R Z1497 u95 95) u125 125),(R u113 Z2525 113),(R Z3964 u79 79)⟩,⟨(R u32 Z791 32),(R u34 Z1801 34),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4127⟩,⟨Z1069,Z2011,Z3589,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1081 18),(R u112 Z2039 112),Z3614⟩,⟨(R Z401 u71 71),Z1288,Z2223,Z3863⟩,⟨Z615,(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),(R Z3971 u79 79)⟩,⟨(R u112 Z818 112),(R u98 Z1828 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4147⟩⟩,⟨⟨(R u65 Z129 65),(R u7 Z1132 7),Z2089,Z3661⟩,⟨(R u65 Z447 65),Z1341,Z2283,Z3896⟩,⟨Z651,(R (R Z1552 u96 96) u126 126),(R (R (R Z2721 u49 49) u55 55) u61 61),Z4020⟩,⟨Z938,Z1880,Z3335,Z938⟩⟩,⟨⟨(R u1 Z211 1),(R u56 Z1192 56),(R u34 Z2122 34),Z3735⟩,⟨Z522,(R u32 Z1400 32),(R u62 Z2337 62),Z3920⟩,⟨Z707,(R u98 Z1739 98),(R u56 Z2878 56),Z4047⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),Z3488,(R u18 Z981 18)⟩⟩,⟨⟨(R u7 Z305 7),Z1254,Z2177,Z3809⟩,⟨(R Z559 u79 79),Z1455,(R u63 Z2399 63),Z3945⟩,⟨(R u7 Z735 7),Z1780,(R u62 (R u60 Z2977 60) 62),Z4104⟩,⟨Z1039,Z1960,Z3540,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),(R u112 Z2052 112),Z3619⟩,⟨Z406,(R u18 Z1303 18),(R u60 Z2239 60),Z3873⟩,⟨Z621,(R u62 Z1509 62),(R (R (R Z2616 u49 49) u55 55) u59 59),(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z173,Z1156,Z2096,Z3684⟩,⟨Z455,(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3901⟩,⟨Z663,(R u32 Z1623 32),(R u113 Z2745 113),Z4026⟩,⟨Z949,Z1887,Z3385,Z949⟩⟩,⟨⟨(R u65 Z227 65),(R u56 (R u32 Z1202 32) 56),(R u98 Z2145 98),Z3745⟩,⟨Z529,(R u32 Z1406 32),(R Z2351 u48 48),Z3926⟩,⟨Z718,Z1752,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4055⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z3495,(R u82 Z999 82)⟩⟩,⟨⟨(R u7 Z310 7),Z1262,(R Z2191 u59 59),Z3830⟩,⟨(R Z564 u79 79),(R (R Z1473 u31 31) u61 61),(R u128 (R u112 Z2473 112) 128),Z3951⟩,⟨Z779,Z1790,(R (R (R Z3017 u114 114) u124 124) u126 126),Z4111⟩,⟨Z1052,(R Z1979 u55 55),Z3560,Z1052⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u82 Z1114 82),Z2065,Z3635⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),(R u112 Z2256 112),Z3880⟩,⟨Z628,(R u32 Z1514 32),(R (R Z2645 u119 119) u123 123),Z3993⟩,⟨(R u82 Z910 82),Z1850,Z3321,(R u82 Z910 82)⟩⟩,⟨⟨Z185,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2106,Z3703⟩,⟨Z497,(R Z1388 u95 95),Z2311,Z3907⟩,⟨(R Z667 u79 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u62 (R u56 Z2767 56) 62),Z4034⟩,⟨Z960,Z1898,Z3462,Z960⟩⟩,⟨⟨Z275,(R (R Z1234 u96 96) u120 120),(R u98 Z2157 98),Z3784⟩,⟨Z536,(R u60 (R u32 Z1413 32) 60),Z2362,Z3932⟩,⟨Z722,Z1765,(R (R Z2935 u59 59) u61 61),Z4062⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3505,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 Z318 7),Z1268,Z2198,Z3837⟩,⟨Z599,(R Z1494 u95 95),(R u128 (R u112 Z2480 112) 128),Z3958⟩,⟨(R u32 Z785 32),(R Z1796 u97 97),(R u60 Z3091 60),Z4119⟩,⟨Z1063,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3577,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1121 82),Z2077,Z3642⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),Z2276,Z3884⟩,⟨Z633,Z1534,(R u60 (R u56 Z2664 56) 60),Z4007⟩,⟨Z924,Z1866,Z3327,Z924⟩⟩,⟨⟨Z194,(R u32 Z1184 32),(R Z2115 u97 97),Z3719⟩,⟨(R Z510 u66 66),(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3913⟩,⟨Z700,(R u34 Z1719 34),(R (R (R Z2801 u114 114) u120 120) u126 126),Z4040⟩,⟨(R Z966 u81 81),(R Z1904 u97 97),Z3469,(R Z966 u81 81)⟩⟩,⟨⟨Z289,Z1242,Z2170,Z3801⟩,⟨Z547,(R (R Z1442 u96 96) u124 124),(R Z2380 u126 126),(R Z3940 u79 79)⟩,⟨Z728,Z1770,Z2965,Z4091⟩,⟨Z1023,(R u98 Z1950 98),Z3524,Z1023⟩⟩,⟨⟨Z392,Z1277,(R (R Z2217 u111 111) u123 123),Z3858⟩,⟨Z611,(R Z1498 u125 125),(R (R u113 (R (R Z2537 u81 81) u97 97) 113) u114 114),(R Z3965 u79 79)⟩,⟨(R u32 Z794 32),(R u34 Z1802 34),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4128⟩,⟨(R Z1072 u81 81),(R u56 Z2014 56),Z3591,(R Z1072 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1083 18),Z2041,Z3615⟩,⟨(R Z403 u71 71),(R u18 Z1290 18),(R u60 Z2226 60),Z3864⟩,⟨Z616,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),(R Z3973 u79 79)⟩,⟨(R u112 Z821 112),(R u98 Z1829 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4153⟩⟩,⟨⟨(R u65 Z130 65),(R u7 Z1135 7),Z2091,Z3668⟩,⟨(R u65 Z449 65),Z1344,Z2285,(R Z3897 u79 79)⟩,⟨Z652,(R u32 Z1617 32),(R (R (R Z2722 u49 49) u55 55) u61 61),Z4022⟩,⟨Z940,Z1881,Z3337,Z940⟩⟩,⟨⟨(R u1 Z213 1),(R u56 (R u32 Z1197 32) 56),(R u34 Z2128 34),Z3737⟩,⟨Z524,(R u60 (R u32 Z1401 32) 60),(R u62 Z2339 62),Z3922⟩,⟨Z715,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4051⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z3489,(R u18 Z985 18)⟩⟩,⟨⟨(R u7 Z307 7),Z1256,Z2179,Z3823⟩,⟨(R Z560 u79 79),(R (R Z1469 u31 31) u61 61),(R u63 Z2401 63),Z3947⟩,⟨(R Z747 u31 31),Z1781,(R u62 (R u60 Z2978 60) 62),Z4106⟩,⟨Z1044,Z1963,Z3543,Z1044⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1103 82),(R u112 Z2055 112),Z3620⟩,⟨(R u1 Z420 1),(R u18 Z1306 18),(R u112 Z2250 112),Z3874⟩,⟨Z622,(R u62 Z1510 62),(R (R Z2619 u55 55) u59 59),Z3981⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z3317,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z174,(R (R Z1176 u71 71) u95 95),Z2097,Z3686⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3902⟩,⟨Z664,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z4028⟩,⟨Z950,Z1892,Z3424,Z950⟩⟩,⟨⟨(R u65 Z237 65),Z1211,(R u98 Z2148 98),Z3747⟩,⟨Z530,(R u60 (R u32 Z1407 32) 60),(R u112 Z2356 112),Z3928⟩,⟨Z719,Z1754,Z2912,Z4057⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3496,(R u82 Z1000 82)⟩⟩,⟨⟨(R u7 Z314 7),Z1264,(R Z2193 u59 59),Z3832⟩,⟨Z565,Z1478,(R u128 (R u112 Z2475 112) 128),Z3953⟩,⟨(R u32 Z780 32),Z1791,(R u60 Z3085 60),Z4114⟩,⟨Z1053,Z1985,Z3572,Z1053⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1115 82),Z2067,Z3637⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),Z2258,Z3881⟩,⟨Z630,(R u62 (R u32 Z1515 32) 62),Z2647,Z3995⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1852,Z3323,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z187,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2109,Z3706⟩,⟨Z498,(R (R Z1389 u95 95) u123 123),Z2320,Z3908⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1663 1) 34),(R u62 (R u56 Z2768 56) 62),Z4036⟩,⟨Z961,(R Z1900 u97 97),Z3463,Z961⟩⟩,⟨⟨Z276,Z1235,(R u98 Z2160 98),Z3787⟩,⟨Z541,(R u60 Z1414 60),Z2364,Z3934⟩,⟨Z723,Z1766,(R (R (R Z2938 u49 49) u59 59) u61 61),Z4079⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z3506,(R u82 Z1010 82)⟩⟩,⟨⟨(R u7 Z320 7),Z1271,Z2200,Z3839⟩,⟨Z600,(R (R Z1495 u95 95) u125 125),(R u128 (R u112 Z2481 112) 128),(R Z3961 u79 79)⟩,⟨Z788,Z1799,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4121⟩,⟨Z1064,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3578,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1126,Z2083,Z3644⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),Z2277,Z3885⟩,⟨Z634,(R (R Z1548 u96 96) u126 126),(R u60 (R u56 Z2665 56) 60),Z4011⟩,⟨Z926,Z1867,Z3328,Z926⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u32 Z1187 32),(R Z2116 u97 97),Z3722⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3915⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2805 u114 114) u120 120) u126 126),Z4042⟩,⟨(R Z967 u81 81),Z1905,Z3471,(R Z967 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1247,Z2171,Z3803⟩,⟨Z548,(R (R Z1446 u96 96) u124 124),(R u63 Z2394 63),Z3941⟩,⟨(R u7 Z729 7),Z1777,(R u62 (R u60 Z2966 60) 62),Z4093⟩,⟨Z1027,Z1955,Z3536,Z1027⟩⟩,⟨⟨Z395,Z1280,(R (R Z2219 u111 111) u123 123),Z3860⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),(R (R u113 (R (R Z2538 u81 81) u97 97) 113) u114 114),(R Z3967 u79 79)⟩,⟨(R Z799 u48 48),(R u34 Z1810 34),(R u62 Z3194 62),Z4130⟩,⟨(R Z1074 u81 81),(R u56 Z2017 56),Z3594,(R Z1074 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1087 18),(R u112 Z2042 112),Z3616⟩,⟨(R Z404 u71 71),(R u18 Z1293 18),(R u60 Z2231 60),Z3866⟩,⟨Z617,(R u62 (R u32 Z1504 32) 62),Z2594,(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4155⟩⟩,⟨⟨(R Z139 u71 71),(R u7 Z1141 7),Z2093,Z3670⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),Z2294,Z3898⟩,⟨Z653,(R u32 Z1618 32),(R (R Z2724 u55 55) u61 61),Z4023⟩,⟨Z941,Z1882,Z3339,Z941⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1199 32),(R u34 Z2131 34),Z3739⟩,⟨Z525,(R u60 Z1403 60),(R u62 Z2348 62),Z3923⟩,⟨Z716,Z1746,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4053⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z3491,(R u82 Z997 82)⟩⟩,⟨⟨(R u7 Z308 7),Z1259,Z2183,Z3826⟩,⟨(R Z561 u79 79),(R (R Z1470 u31 31) u61 61),(R u63 Z2402 63),Z3949⟩,⟨Z777,Z1782,Z3001,Z4108⟩,⟨Z1046,(R u7 Z1965 7),Z3553,Z1046⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1107 82),(R Z2060 u120 120),Z3632⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),Z2253,Z3875⟩,⟨Z625,(R u32 Z1512 32),(R (R (R Z2620 u49 49) u55 55) u59 59),Z3983⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),Z3318,(R u82 Z906 82)⟩⟩,⟨⟨Z176,(R (R Z1177 u95 95) u119 119),Z2102,Z3691⟩,⟨Z488,Z1375,(R Z2302 u61 61),Z3904⟩,⟨(R Z665 u79 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2753,Z4029⟩,⟨Z951,Z1893,Z3445,Z951⟩⟩,⟨⟨(R u65 Z238 65),Z1214,(R u98 Z2152 98),Z3756⟩,⟨Z531,(R u32 Z1411 32),(R u112 Z2357 112),Z3929⟩,⟨Z720,Z1763,(R (R (R Z2933 u49 49) u59 59) u61 61),Z4059⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),Z3498,(R u82 Z1007 82)⟩⟩,⟨⟨(R u7 Z315 7),Z1265,(R Z2195 u59 59),Z3833⟩,⟨Z572,Z1481,(R u128 (R u112 Z2477 112) 128),Z3955⟩,⟨Z782,Z1792,(R u60 Z3086 60),Z4116⟩,⟨Z1057,(R (R Z2005 u111 111) u119 119),Z3574,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1119 82),Z2070,Z3639⟩,⟨(R u65 Z434 65),(R u82 Z1325 82),(R u112 Z2262 112),Z3882⟩,⟨Z631,(R u62 (R u32 Z1516 32) 62),(R u60 (R u56 Z2652 56) 60),Z3997⟩,⟨Z917,Z1854,Z3324,Z917⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2112 u97 97),Z3716⟩,⟨Z501,(R (R Z1390 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3910⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1666 1) 34),Z2789,Z4038⟩,⟨Z962,(R Z1901 u97 97),Z3465,Z962⟩⟩,⟨⟨Z287,Z1236,(R u98 Z2161 98),Z3789⟩,⟨Z542,Z1423,(R u112 Z2368 112),Z3935⟩,⟨Z725,Z1768,(R u113 Z2958 113),Z4081⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z3517,(R u82 Z1011 82)⟩⟩,⟨⟨(R u7 Z323 7),Z1273,Z2205,Z3841⟩,⟨Z606,(R (R Z1496 u95 95) u125 125),(R u112 (R Z2483 u111 111) 112),(R Z3963 u79 79)⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4125⟩,⟨Z1065,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3579,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1129,Z2086,Z3649⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2278,Z3886⟩,⟨Z643,(R (R Z1549 u96 96) u126 126),(R (R (R Z2699 u114 114) u120 120) u124 124),Z4017⟩,⟨Z935,Z1874,Z3331,Z935⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u56 Z1189 56),Z2117,Z3724⟩,⟨Z518,Z1394,Z2329,Z3918⟩,⟨Z705,(R u98 Z1735 98),(R u56 Z2871 56),Z4044⟩,⟨Z970,(R u34 Z1906 34),Z3473,Z970⟩⟩,⟨⟨(R Z298 u66 66),Z1248,Z2172,Z3805⟩,⟨Z554,Z1447,(R u63 Z2396 63),Z3943⟩,⟨Z731,Z1778,(R u60 Z2968 60),Z4097⟩,⟨Z1032,Z1958,Z3538,Z1032⟩⟩,⟨⟨Z398,(R Z1285 u81 81),(R (R Z2221 u111 111) u123 123),Z3861⟩,⟨Z613,Z1500,(R (R u113 (R (R Z2539 u81 81) u97 97) 113) u114 114),(R Z3969 u79 79)⟩,⟨Z814,(R u98 Z1826 98),(R u62 Z3195 62),Z4141⟩,⟨Z1076,(R u56 Z2021 56),Z3596,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
