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
private def s2563650 : Store4 := (node (node (node (node (node (lf 155659) (lf 63225878454323) (lf 121510733373595) (lf 1884262)) (node (lf 10403111059) (lf 1414162721943142426) (lf 129207851638955) (lf 10403111059)) (node (lf 981886983818403978) (lf 15638012103) (lf 3195173) (lf 981886983818403978)) (node (lf 15637881001) (lf 63227757764691) (lf 3219847) (lf 15637881001))) (node (node (lf 84122371432583) (lf 133603213598867) (lf 14832738461) (lf 84122371432583)) (node (lf 5838675991) (lf 4094124061) (lf 1990771) (lf 5838675991)) (node (lf 270363) (lf 113813212455051) (lf 3506487) (lf 270363)) (node (lf 129205167055019) (lf 1089988771796639890) (lf 117657408552976) (lf 129205167055019))) (node (node (lf 11476885643) (lf 16443187381) (lf 194621209362531) (lf 11476885643)) (node (lf 963870386017198214) (lf 175925887434784) (lf 16443408564) (lf 963870386017198214)) (node (lf 1482921) (lf 7315628109) (lf 3293511) (lf 1482921)) (node (lf 12685025453) (lf 1761367) (lf 119857237147676) (lf 12685025453))) (node (node (lf 82209907429036952849055752) (lf 101167352037526) (lf 127558852591782) (lf 82209907429036952849055752)) (node (lf 6107144219) (lf 127008023060679) (lf 3449251) (lf 6107144219)) (node (lf 127005875298439) (lf 114363102478534) (lf 3309929) (lf 127005875298439)) (node (lf 1450033) (lf 119311441764505) (lf 128655343566906) (lf 1450033)))) (node (node (node (lf 1204363) (lf 11289668611578937106450) (lf 120960977551514) (lf 1204363)) (node (lf 14161240211) (lf 102816351084699) (lf 129207784521898) (lf 14161240211)) (node (lf 103914386186389) (lf 14027399305) (lf 3326245) (lf 103914386186389)) (node (lf 58827026571307) (lf 12470512453668838203410) (lf 3359103) (lf 58827026571307))) (node (node (lf 110511187370119) (lf 1482805) (lf 778331) (lf 110511187370119)) (node (lf 5838921751) (lf 499757) (lf 1666395641519816754) (lf 5838921751)) (node (lf 1318945) (lf 120410416439435) (lf 3391803) (lf 1318945)) (node (lf 1053937981860438154) (lf 7852466261) (lf 133050571571216) (lf 1053937981860438154))) (node (node (lf 112710479126669) (lf 1499191) (lf 16242262243) (lf 112710479126669)) (node (lf 101715094462601) (lf 1679561) (lf 208914994659388) (lf 101715094462601)) (node (lf 56628003282983) (lf 13758980237) (lf 3342675) (lf 56628003282983)) (node (lf 15906349229) (lf 12617996333166656798742) (lf 1277980) (lf 15906349229))) (node (node (lf 936836693155217544) (lf 3825655849) (lf 1621353597059530792) (lf 936836693155217544)) (node (lf 3959644171) (lf 127007486173319) (lf 3383707) (lf 3959644171)) (node (lf 3825541159) (lf 1712209) (lf 3457387) (lf 3825541159)) (node (lf 401453) (lf 14564368537) (lf 119860592590926) (lf 401453)))) (node (node (node (lf 319495) (lf 100617462112403) (lf 6241869901) (lf 319495)) (node (lf 86321931657363) (lf 103366643761306) (lf 130307900154029) (lf 86321931657363)) (node (lf 121508719730837) (lf 1663051) (lf 3309867) (lf 121508719730837)) (node (lf 10994520702001000833034) (lf 133605361361107) (lf 3473791) (lf 10994520702001000833034))) (node (node (lf 900812294115631238) (lf 7852204085) (lf 1810649) (lf 900812294115631238)) (node (lf 100615582834823) (lf 103916332548268) (lf 133605898215603) (lf 100615582834823)) (node (lf 270353) (lf 1053955576194228362) (lf 3375425) (lf 270353)) (node (lf 4094009387) (lf 14832804051) (lf 102264782405656) (lf 4094009387))) (node (node (lf 385041) (lf 1396146674501828630) (lf 1612345848116297766) (lf 385041)) (node (lf 6789122479188201341064) (lf 1630279) (lf 3187075) (lf 6789122479188201341064)) (node (lf 100617059377319) (lf 14832738445) (lf 3359067) (lf 100617059377319)) (node (lf 3288719399) (lf 118211661586583) (lf 113261912113206) (lf 3288719399))) (node (node (lf 3422740499) (lf 11511025036863824265240) (lf 15638003880) (lf 3422740499)) (node (lf 120407060603027) (lf 1035945575462789254) (lf 3211543) (lf 120407060603027)) (node (lf 11879653543) (lf 114912858316945) (lf 3482023) (lf 11879653543)) (node (lf 97318524526737) (lf 51133398278219) (lf 119861129461846) (lf 97318524526737)))) (node (node (node (lf 11208417415) (lf 133602810945683) (lf 14832853149) (lf 11208417415)) (node (lf 954862087250813074) (lf 4094124077) (lf 202317388120144) (lf 954862087250813074)) (node (lf 8117414157133615939724) (lf 12175256455500821782538) (lf 3277107) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 120410953375891) (lf 85771570872336) (lf 96218878664843))) (node (node (lf 614411) (lf 12148170901) (lf 1712289) (lf 614411)) (node (lf 118209782145159) (lf 4094107697) (lf 133605831098546) (lf 118209782145159)) (node (lf 10805780625) (lf 6241755211) (lf 3547567) (lf 10805780625)) (node (lf 7315365933) (lf 16443449557) (lf 1245208) (lf 7315365933))) (node (node (lf 385031) (lf 100617327796375) (lf 127008828350631) (lf 385031)) (node (lf 7969822190145161576584) (lf 12027736546106405347334) (lf 3285391) (lf 7969822190145161576584)) (node (lf 127005875314855) (lf 5302214727) (lf 3514795) (lf 127005875314855)) (node (lf 96768768688294) (lf 118761685827734) (lf 128655075131446) (lf 96768768688294))) (node (node (lf 5570453523) (lf 1531963) (lf 1630362445917470762) (lf 5570453523)) (node (lf 120409073868947) (lf 5973352521) (lf 3440927) (lf 120409073868947)) (node (lf 12416589993) (lf 14027399313) (lf 3342709) (lf 12416589993)) (node (lf 97318457376912) (lf 12765570287955624935450) (lf 128657491050586) (lf 97318457376912))))) (node (node (node (node (lf 141838208024582) (lf 32439284424723) (lf 120410684874907) (lf 133056611369066)) (node (lf 12013723795) (lf 103916399648939) (lf 129758144512202) (lf 12013723795)) (node (lf 981886983751221386) (lf 13490512009) (lf 3227941) (lf 981886983751221386)) (node (lf 15637749897) (lf 63228026216531) (lf 3375485) (lf 15637749897))) (node (node (lf 92918464454791) (lf 837769598330101906) (lf 995415378645057692) (lf 92918464454791)) (node (lf 3691175955) (lf 4094074909) (lf 64329148555315) (lf 3691175955)) (node (lf 270359) (lf 129207314784459) (lf 3522871) (lf 270359)) (node (lf 129204361715851) (lf 1089990970819895442) (lf 119856431841296) (lf 129204361715851))) (node (node (lf 13624369291) (lf 12685058197) (lf 133606435250403) (lf 13624369291)) (node (lf 963870385950048390) (lf 175925887369248) (lf 7852630077) (lf 963870385950048390)) (node (lf 1482925) (lf 14027432139) (lf 3244363) (lf 1482925)) (node (lf 11879686285) (lf 48934106587159) (lf 126454307012636) (lf 11879686285))) (node (node (lf 114908697043081) (lf 100617260679318) (lf 127008761233574) (lf 114908697043081)) (node (lf 50031738724379) (lf 118210990497927) (lf 3482023) (lf 50031738724379)) (node (lf 819750800968704134) (lf 13960339658) (lf 3342697) (lf 819750800968704134)) (node (lf 3288719405) (lf 14564384969) (lf 133053390143546) (lf 3288719405)))) (node (node (node (lf 9799024774) (lf 11289920813158069854226) (lf 120410617757850) (lf 9799024774)) (node (lf 14161436819) (lf 846779546229620890) (lf 1941613) (lf 14161436819)) (node (lf 121506572230797) (lf 15638143177) (lf 3162407) (lf 121506572230797)) (node (lf 58827831877675) (lf 120410953392339) (lf 3383707) (lf 58827831877675))) (node (node (lf 92919001391241) (lf 3825639475) (lf 6376054863) (lf 92919001391241)) (node (lf 84023517546404981246148614) (lf 499741) (lf 1666395641519685682) (lf 84023517546404981246148614)) (node (lf 2214830105) (lf 129206509461643) (lf 3506491) (lf 2214830105)) (node (lf 1053944578930204810) (lf 7852499029) (lf 1179664) (lf 1053944578930204810))) (node (node (lf 918828891648401546) (lf 31339772796967) (lf 1892455) (lf 918828891648401546)) (node (lf 119307280507017) (lf 1745097) (lf 208914457788476) (lf 119307280507017)) (node (lf 56628540203047) (lf 14832771277) (lf 3408215) (lf 56628540203047)) (node (lf 15906218125) (lf 12617996332616565440534) (lf 100067235512366) (lf 15906218125))) (node (node (lf 936845490254913676) (lf 3825655833) (lf 15638249672) (lf 936845490254913676)) (node (lf 6107127819) (lf 127008023044231) (lf 3244303) (lf 6107127819)) (node (lf 3825606697) (lf 5436465229) (lf 3285391) (lf 3825606697)) (node (lf 3288670225) (lf 14564270233) (lf 126457662455886) (lf 3288670225)))) (node (node (node (lf 10134560903) (lf 133602945179827) (lf 6241869853) (lf 10134560903)) (node (lf 99516071190675) (lf 102816283967642) (lf 15906717900) (lf 99516071190675)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 3457327) (lf 6936696433977169445004)) (node (lf 10994736874783114616842) (lf 120410819158163) (lf 3506559) (lf 10994736874783114616842))) (node (node (lf 900812294652502150) (lf 7852236853) (lf 1810641) (lf 900812294652502150)) (node (lf 118207768879239) (lf 103916332548252) (lf 134156727894226) (lf 118207768879239)) (node (lf 88521223381137) (lf 1053962173263995018) (lf 3408193) (lf 88521223381137)) (node (lf 3020251149) (lf 16443416787) (lf 113259898847256) (lf 3020251149))) (node (node (lf 647185) (lf 1396146674501730326) (lf 1612345298024710182) (lf 647185)) (node (lf 7969714099905612644488) (lf 47834058006599) (lf 3195139) (lf 7969714099905612644488)) (node (lf 96218610196615) (lf 15906480269) (lf 3391835) (lf 96218610196615)) (node (lf 3154468903) (lf 118761685926086) (lf 117659958689846) (lf 3154468903))) (node (node (lf 5570224147) (lf 101717107974297) (lf 1925227) (lf 5570224147)) (node (lf 102814874558603) (lf 5436416071) (lf 3375389) (lf 102814874558603)) (node (lf 12416524455) (lf 14027448521) (lf 3391859) (lf 12416524455)) (node (lf 97318524493969) (lf 50033349713947) (lf 128657222615126) (lf 97318524493969)))) (node (node (node (lf 13355901063) (lf 102816619585683) (lf 121510733455517) (lf 13355901063)) (node (lf 954862087519248530) (lf 4094124061) (lf 202317388120112) (lf 954862087519248530)) (node (lf 8117414155484147122316) (lf 12175328519691929477130) (lf 3309875) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 133605092909203) (lf 95667175669776) (lf 129204361732267))) (node (node (lf 2885902347) (lf 16443154611) (lf 120960776274080) (lf 2885902347)) (node (lf 819738705199775878) (lf 4094107681) (lf 2007157) (lf 819738705199775878)) (node (lf 368681) (lf 7315497035) (lf 3178821) (lf 368681)) (node (lf 11879686315) (lf 16443482325) (lf 100066027552796) (lf 11879686315))) (node (node (lf 647175) (lf 828762948696850582) (lf 127558852821190) (lf 647175)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 3293443) (lf 7969822190145161560200)) (node (lf 100617059360903) (lf 12322848423588720623686) (lf 3342691) (lf 100617059360903)) (node (lf 11812593834) (lf 118211594469526) (lf 1490998) (lf 11812593834))) (node (node (lf 10403094675) (lf 1414163272303001642) (lf 1630362445917274154) (lf 10403094675)) (node (lf 120409073868939) (lf 7047094345) (lf 3490079) (lf 120409073868939)) (node (lf 11879653513) (lf 941365585509941392) (lf 3252619) (lf 11879653513)) (node (lf 97318323159184) (lf 12765570287405265141786) (lf 133055537627226) (lf 97318323159184))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 120960977617098) (lf 1917034)) (node (lf 14161207443) (lf 103916399648923) (lf 129758144512170) (lf 14161207443)) (node (lf 85835946946058649289785356) (lf 14564335817) (lf 3260709) (lf 85835946946058649289785356)) (node (lf 8560118009301034123400) (lf 50033618214931) (lf 3391869) (lf 8560118009301034123400))) (node (node (lf 110510650499207) (lf 1089971177462849682) (lf 6376087639) (lf 110510650499207)) (node (lf 5838659603) (lf 499765) (lf 64329148424243) (lf 5838659603)) (node (lf 221207) (lf 120410282221707) (lf 3211577) (lf 221207)) (node (lf 129205167022219) (lf 1089990970954113170) (lf 126453501706256) (lf 129205167022219))) (node (node (lf 13624500363) (lf 16443220149) (lf 15705358563) (lf 13624500363)) (node (lf 1253401) (lf 175925618933792) (lf 208914994790492) (lf 1253401)) (node (lf 12081004712) (lf 14832738507) (lf 3342667) (lf 12081004712)) (node (lf 15906250925) (lf 12617996333166656897094) (lf 128653330300956) (lf 15906250925))) (node (node (lf 114910844559497) (lf 1515577) (lf 1908841) (lf 114910844559497)) (node (lf 3959644179) (lf 127008023109831) (lf 3514795) (lf 3959644179)) (node (lf 1035923583082487942) (lf 13960339654) (lf 3359083) (lf 1035923583082487942)) (node (lf 3288719401) (lf 14564384921) (lf 1523770) (lf 3288719401)))) (node (node (node (lf 1105927) (lf 11289920815357093109778) (lf 1810525) (lf 1105927)) (node (lf 7748434236364146507923) (lf 103366643826858) (lf 893035) (lf 7748434236364146507923)) (node (lf 121508719730843) (lf 15638012041) (lf 3162411) (lf 121508719730843)) (node (lf 58827831894059) (lf 133605092925651) (lf 3408255) (lf 58827831894059))) (node (node (lf 110511187435657) (lf 7852171315) (lf 778327) (lf 110511187435657)) (node (lf 100615582834835) (lf 103916399665309) (lf 1666395090623021106) (lf 100615582834835)) (node (lf 270365) (lf 129207314768011) (lf 3522875) (lf 270365)) (node (lf 1417261) (lf 6241820693) (lf 85772107743256) (lf 1417261))) (node (node (lf 918828892453707914) (lf 31339772796951) (lf 56631493189671) (lf 918828892453707914)) (node (lf 119307280490633) (lf 1745101) (lf 3129438) (lf 119307280490633)) (node (lf 56628003266567) (lf 15906513101) (lf 3424599) (lf 56628003266567)) (node (lf 1433647) (lf 119311441748119) (lf 113261375242286) (lf 1433647))) (node (node (lf 936845490254913672) (lf 3825639449) (lf 15638249640) (lf 936845490254913672)) (node (lf 6107389979) (lf 963883583378350214) (lf 3490065) (lf 6107389979)) (node (lf 3825541129) (lf 5436465225) (lf 3375473) (lf 3825541129)) (node (lf 401449) (lf 977398781112287384) (lf 128656685744206) (lf 401449)))) (node (node (node (lf 11208302727) (lf 102816485367955) (lf 14832853205) (lf 11208302727)) (node (lf 99516339658901) (lf 1548349) (lf 15906717868) (lf 99516339658901)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 3522863) (lf 8117288054694580748428)) (node (lf 10994736881380184383498) (lf 133604958691475) (lf 3539327) (lf 10994736881380184383498))) (node (node (lf 221195) (lf 12416622771) (lf 1810593) (lf 221195)) (node (lf 118209782161559) (lf 103916332482716) (lf 134156727894194) (lf 118209782161559)) (node (lf 10805813401) (lf 1053962173398212746) (lf 3506497) (lf 10805813401)) (node (lf 7315234859) (lf 14295916693) (lf 117657945423896) (lf 7315234859))) (node (node (lf 385035) (lf 1396146124410372118) (lf 128108608643271) (lf 385035)) (node (lf 7969822190145161576596) (lf 56630687948871) (lf 3227907) (lf 7969822190145161576596)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 3490139) (lf 127005338443943)) (node (lf 1360113478899417126) (lf 118761685926038) (lf 119858981978166) (lf 1360113478899417126))) (node (node (lf 3422773267) (lf 101717107875993) (lf 58830516477995) (lf 3422773267)) (node (lf 120407060603019) (lf 5973286983) (lf 3359007) (lf 120407060603019)) (node (lf 11342766217) (lf 14027448465) (lf 3424627) (lf 11342766217)) (node (lf 97318457409704) (lf 12765570287955625001034) (lf 1753174) (lf 97318457409704)))) (node (node (node (lf 13356032135) (lf 133603213631667) (lf 121510733389981) (lf 13356032135)) (node (lf 1237015) (lf 499771) (lf 202317387923504) (lf 1237015)) (node (lf 8117414157133615890572) (lf 120410416455883) (lf 3326259) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 133605361344659) (lf 102264245534736) (lf 129205167038635))) (node (node (lf 10403029131) (lf 12685090997) (lf 1859683) (lf 10403029131)) (node (lf 963853893275631750) (lf 4094042145) (lf 7852679253) (lf 963853893275631750)) (node (lf 160532187676712) (lf 5167996941) (lf 3293509) (lf 160532187676712)) (node (lf 12684992683) (lf 14832803989) (lf 102265050841116) (lf 12684992683))) (node (node (lf 647215) (lf 101167352135846) (lf 127558852821158) (lf 647215)) (node (lf 1269787) (lf 127007486189767) (lf 3326211) (lf 1269787)) (node (lf 127005875364007) (lf 114912858300615) (lf 3424615) (lf 127005875364007)) (node (lf 11812593830) (lf 1777753) (lf 113262180548666) (lf 11812593830))) (node (node (lf 12013707411) (lf 1414163272303001626) (lf 1630361895557480490) (lf 12013707411)) (node (lf 981870491076804746) (lf 14027399367) (lf 3522847) (lf 981870491076804746)) (node (lf 15637815465) (lf 1728595) (lf 3449251) (lf 15637815465)) (node (lf 1466419) (lf 121510733439179) (lf 1785946) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 63225878437907) (lf 120960977617050) (lf 1982578)) (node (lf 12013756563) (lf 103916399583387) (lf 129758144315562) (lf 12013756563)) (node (lf 85837127663781805736280076) (lf 15638077641) (lf 3309861) (lf 85837127663781805736280076)) (node (lf 1400875) (lf 63227757748243) (lf 3416479) (lf 1400875))) (node (node (lf 92919001325703) (lf 1089973376486105234) (lf 6376087631) (lf 92919001325703)) (node (lf 3691175943) (lf 4094009373) (lf 1666395641519816786) (lf 3691175943)) (node (lf 1288081172622163990) (lf 129207314800843) (lf 3359035) (lf 1288081172622163990)) (node (lf 837765199746654346) (lf 5973385299) (lf 128652524994576) (lf 837765199746654346))) (node (node (lf 86321394720907) (lf 9002857885867424759956) (lf 16242229475) (lf 86321394720907)) (node (lf 48932092846103) (lf 178126521466952) (lf 208914994790460) (lf 48932092846103)) (node (lf 1368103) (lf 15906480331) (lf 3490127) (lf 1368103)) (node (lf 12684992653) (lf 12617996333166656897046) (lf 133051376877596) (lf 12684992653))) (node (node (lf 792721505079361672) (lf 3825655861) (lf 7047274569) (lf 792721505079361672)) (node (lf 6107127827) (lf 118211393151111) (lf 3547567) (lf 6107127827)) (node (lf 1035927981128999046) (lf 13893189830) (lf 3391851) (lf 1035927981128999046)) (node (lf 401455) (lf 119311441666201) (lf 117661569302606) (lf 401455)))) (node (node (node (lf 188423) (lf 102816619602099) (lf 6241869909) (lf 188423)) (node (lf 10182981059645284720658) (lf 103366643826842) (lf 892973) (lf 10182981059645284720658)) (node (lf 121506572181645) (lf 8560262142083443769480) (lf 3244331) (lf 121506572181645)) (node (lf 58827026554891) (lf 118211795902611) (lf 3441023) (lf 58827026554891))) (node (node (lf 110512261243017) (lf 4094107701) (lf 778319) (lf 110512261243017)) (node (lf 118207768879251) (lf 103916399599773) (lf 134706483716307) (lf 118207768879251)) (node (lf 270361) (lf 981897982156300426) (lf 3350935) (lf 270361)) (node (lf 3288703019) (lf 14564368595) (lf 100065759117336) (lf 3288703019))) (node (node (lf 139271) (lf 31339772698647) (lf 1612345848116297798) (lf 139271)) (node (lf 119309428007049) (lf 14228750536) (lf 3162371) (lf 119309428007049)) (node (lf 10847144912192706764806) (lf 15906611405) (lf 3490135) (lf 10847144912192706764806)) (node (lf 3288719403) (lf 119311441649815) (lf 1425454) (lf 3288719403))) (node (node (lf 1204243) (lf 3825541145) (lf 128108541313192) (lf 1204243)) (node (lf 102814874558611) (lf 1035941177416278150) (lf 3178773) (lf 102814874558611)) (node (lf 7046897705) (lf 14027448525) (lf 3457393) (lf 7046897705)) (node (lf 401425) (lf 1794139) (lf 1687630) (lf 401425)))) (node (node (node (lf 13355786375) (lf 133603213615283) (lf 14832853197) (lf 13355786375)) (node (lf 117108525703317) (lf 4094124085) (lf 15906472108) (lf 117108525703317)) (node (lf 8117414157133615939732) (lf 58829979607051) (lf 3162419) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 133605361377491) (lf 83572547584016) (lf 102816082665643))) (node (node (lf 352267) (lf 12685058227) (lf 1777873) (lf 352267)) (node (lf 118209782145171) (lf 103915929829532) (lf 134156727763122) (lf 118209782145171)) (node (lf 10805813393) (lf 5436448843) (lf 3522881) (lf 10805813393)) (node (lf 4094042157) (lf 14832836821) (lf 119856968712216) (lf 4094042157))) (node (node (lf 647179) (lf 101717107859607) (lf 128108608413863) (lf 647179)) (node (lf 7969822186296669536392) (lf 47834057990151) (lf 3260675) (lf 7969822186296669536392)) (node (lf 100616656707719) (lf 1695823) (lf 3318163) (lf 100616656707719)) (node (lf 96768768688294) (lf 972895731106496662) (lf 126456051843126) (lf 96768768688294))) (node (node (lf 5570256915) (lf 101717040857256) (lf 1630362445917470794) (lf 5570256915)) (node (lf 120409073885339) (lf 7047028807) (lf 3408159) (lf 120409073885339)) (node (lf 15637749927) (lf 14027432081) (lf 3309941) (lf 15637749927)) (node (lf 97318457409680) (lf 12765570287955625000986) (lf 126458467762266) (lf 97318457409680)))) (node (node (node (lf 891803995751907463) (lf 133602945163411) (lf 14832803997) (lf 891803995751907463)) (node (lf 3691192343) (lf 4094124085) (lf 202317119488048) (lf 3691192343)) (node (lf 2214813719) (lf 129206509478091) (lf 3424567) (lf 2214813719)) (node (lf 102816082649227) (lf 981902380739747986) (lf 113259361976336) (lf 102816082649227))) (node (node (lf 13624254603) (lf 12416622741) (lf 63229100089443) (lf 13624254603)) (node (lf 963870386017198226) (lf 175925887434800) (lf 1675403390463148084) (lf 963870386017198226)) (node (lf 1417385) (lf 6241787981) (lf 3342661) (lf 1417385)) (node (lf 15906218155) (lf 16443416725) (lf 113260167282716) (lf 15906218155))) (node (node (lf 9961593105863934033926) (lf 101167352135830) (lf 1044962122311188646) (lf 9961593105863934033926)) (node (lf 3959660571) (lf 113812943986823) (lf 3350935) (lf 3959660571)) (node (lf 127005338427527) (lf 114363102478534) (lf 3457383) (lf 127005338427527)) (node (lf 11745444006) (lf 14564384981) (lf 119859250413626) (lf 11745444006))) (node (node (lf 14161191059) (lf 1414163272302936090) (lf 130307900137643) (lf 14161191059)) (node (lf 981886983818403986) (lf 14564270279) (lf 3178789) (lf 981886983818403986)) (node (lf 12416524425) (lf 50033618231379) (lf 3187075) (lf 12416524425)) (node (lf 32439284441139) (lf 121510733439131) (lf 128658296356966) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x166a304c39707a5 0xb3a305c1ef03ce 0xbf41b1460d860a 0x162c27a460f86ce) (w 0x14c2308c53109eb 0x3b409346138b16 0x185e1b883628c2b 0xb1429bc4e70a6d)) (q (w 0x186e221845a8c33 0x133230ec3e7059d 0x149a30fc4e90b12 0x155c28345278b16) (w 0x1886163813d0a7a 0x114c2afc4e30abd 0x189619384048c47 0x11c2313c26504bd))) (q (q (w 0xe5c202462982ee 0x18361a1860c8c57 0xd0c1b2462d86ca 0x16242c5856c8c5f) (w 0x13f627384fc8c63 0x77a276c55909d9 0x18d60ad86338342 0xa3231bc14b03a9)) (q (w 0x79c1624639843a 0x18f62c984cc8c77 0x170231fc4fb09ca 0x97a320c2c10536) (w 0x51c1314643813a 0x2cc1ec445388a6 0x18b631683668c8b 0x972323c32906cd)))) (q (q (q (w 0x19260ac84610302 0x2a325c15f08c1 0xdd41b2464d8442 0x13fc2bf85168c9f) (w 0xafa28bc13d0416 0x9042604651853a 0x195600a80328ca7 0xc1617e830507b1)) (q (w 0x117232bc5270a61 0x9d4068465982ba 0x151e2ac85468cb7 0x2a270c4e10a3d) (w 0x14a228fc0f101ea 0x197e27b865d8b0e 0x2a28fc51f0bbd 0x147c330c0ef01e6))) (q (q (w 0x198e1b982ce8a3f 0x198a332c2e506bd 0x163c2664663882e 0x18761f0861c8b1f) (w 0x3fa289c4e30a25 0xb3a07fc1010012 0x1394290410186de 0x1532290c4fb04a6)) (q (w 0xf2427c854d8afa 0x145627385148ccf 0x98a0ccc19903b5 0x161c2c2466982ba) (w 0x139627284fa8cd7 0x4f429285810a01 0x83426c851889f7 0x137c28444d98a0a))))) (q (q (q (q (w 0x10414644df827a 0x6842434501851e 0x1426043800a8a0b 0x772292c4430909) (w 0x161c2a9466d82ba 0x12e22a5c54b0cdf 0xca420246718886 0x19d60ae81de8ce7)) (q (w 0x133416186130b11 0x17f2309c2ab0b13 0x10bc2f746778852 0x19ee21685f48cf3) (w 0x26a138c4fb04e1 0x67c0ed44fb8472 0xf841c783d48cfb 0x164e2ac85928cff))) (q (q (w 0x1592271c4e30add 0xba41b245658b16 0xa840c6827e8adf 0x1a060f081dc8b17) (w 0xd922bac57d0ae9 0x50c13b468385ce 0x8f41474685827e 0x65c0ed4687846a)) (q (w 0xb0432b827c8d13 0x1a2e2bf84ce8caf 0x1a3609e800309fe 0x15ca0c4c189031e) (w 0x42406845738b0e 0x134426780028d1f 0x134617e82f0899f 0xd8a348c01b06c9)))) (q (q (q (w 0x6aa268c36709a2 0x9ac2dc41ab8376 0x17940c685ce8d27 0x1a5e02282928d2b) (w 0xd9a273c4e70a59 0x10c244452d8656 0xc9c1b346998082 0x1a760c381de8d37)) (q (w 0x15a234fc1a103b5 0x7040ed45698ae2 0x76a350c1bd0ae3 0x81413e417182e2) (w 0x159e2c385668d47 0x198a352c4e704f5 0x12342654663882a 0x1aa621c83648d4f))) (q (q (w 0xf5416d83df059d 0xb6c1ec46ab87b6 0xe5c20546ad87c6 0x15762be855c8d5f) (w 0x10222bec2e506cd 0x105c16746b1882e 0x1ad620b84048d67 0x1ade00c801d07b5)) (q (w 0x76a35cc3b7059d 0x20420346bb8082 0x1afe0a181fa8d7b 0xb3a360c3df07b1) (w 0xf6a361c3df07c6 0xec416746c585ce 0x1b2620a86b28d8f 0x7de0fc813f03ed)))))) (q (q (q (q (q (w 0x7e61e983fd06c1 0xd8a1aec35d07a5 0x15a423d43618086 0x4061b981008d97) (w 0x97c366c17302c9 0x13a42c184ca8d9f 0xc345853a89d3 0x80c346453b858e)) (q (w 0x914260420383fe 0x1b4610e82628d17 0xa4a369c26504b9 0x10c1b346d5843a) (w 0x1b661cb83d48daf 0x12ca36dc61d0c89 0xe4420386dd8776 0x136626c813c8dbf))) (q (q (w 0x1b862058345080d 0x1b8e21680a1024d 0x111a372c21d0971 0x84412f46e788b2) (w 0x1bae2c384f68dd3 0xfd4376c66f0b19 0xbf423046ef899a 0x10c19846f1860e)) (q (w 0x1542379c407080a 0x11da274c3f509d2 0xc0c0194551891a 0x1bac2a946f5802e) (w 0xe141bf853a8aa7 0xfac1f482ce86ff 0x8ec122828c8dd7 0x1be606f81268def)))) (q (q (q (w 0x77a37dc2e507b5 0x1634266417182e2 0x1bfe18e86168dfb 0x49a380c21d0969) (w 0x1b52333c0a90cce 0x164c2a74703834a 0x18522c9c3c9099a 0x161c2c6463f8c7e)) (q (w 0x163626685858b0a 0x14fc1634705898a 0x1c1e2c184c68a7f 0x153a2c8c5910999) (w 0x2a42c9454f8ab2 0x13342c284ca8b27 0x1c260d2864c8b0b 0x133414084e70b29))) (q (q (w 0x161e2c386fc8503 0x1654291c5390a45 0xf5229cc4cd04a2 0x1332385c3d30036) (w 0x4e421d46318c62 0x1c3e29182548e1b 0x1c4638582ef07a5 0x74389c01b04c1)) (q (w 0x1c5e11d84c08e2b 0x97412f801902c9 0x12cc38b84b882cb 0xd8a38cc4430e2f) (w 0x2a4093471b869a 0x1c7e042825e8e3b 0x1172390c01b04c5 0x74176472382b2))))) (q (q (q (q (w 0x1c9e22d872588ba 0x118a394c2e908c5 0x14a2314c45b0c52 0x161e13f85298b0e) (w 0xd8a395c245051d 0xc7c1b1472d8656 0x1ad619186b48e5f 0xfe2237c17708dd)) (q (w 0x14f4163473181da 0x14f621e84b2858f 0x102a2aac5590aa9 0xf7c388455981f6) (w 0x120c022832e8e67 0x14a413e4735890a 0x1cde20a86248a53 0xfda39cc0dd07ed))) (q (q (w 0xf4a376c4cd0dda 0x5d432a473b85ca 0x1f603e84fa82eb 0x19fa27dc3bb0d15) (w 0x10a430a4655815e 0x136e26d80028c2b 0xa26ec4dd0005 0x135400144d389a6)) (q (w 0xe26b800289ab 0x4f226bc4ff0279 0x141c09e44ff8a06 0x13362ca84cc827b) (w 0x1432281c57f0a15 0x160426945078afe 0x13562bd84d489a7 0xa27fc57b09fd)))) (q (q (q (w 0x155c2a040038ad6 0x136e2ab84da8a17 0x1472163c557058d 0x14bc26e450d8a5e) (w 0x1476216871c89bb 0xd7a297c42d0b25 0x4941e5454185a2 0x163c337854d07f6)) (q (w 0xba431445578dfa 0xa6c160456b8016 0x166c02985cc8af7 0xa3c0de81a88aff) (w 0x2404485818526 0x165630f85308b27 0x146a2cdc6310939 0xc741b1451b89b6))) (q (q (w 0x18c61d886dc8b9b 0xece25a83b30971 0x14ea33fc2a909bd 0x14f236ec2d705a6) (w 0xdb41bf453d86fa 0x15221bfc05700b6 0xdf425b471d89ba 0x18860c586208e7b)) (q (w 0x189a2c2c48d0b09 0x12342cd462783fa 0x18f427281268b37 0x1d0629b82c08e7f) (w 0x13a6246831309d1 0x125a2cac5950581 0x1d162448743837e 0x7f432147478906))))))) (q (q (q (q (q (q (w 0x1d1e19387468c87 0xfda3a4c37d07a9 0x2623a5c0e10826 0x1d3608e811900f6) (w 0x1bba3a7c2d107b5 0x2141d146ef8626 0x4f23a8c3d907a6 0xbac32247538552)) (q (w 0x1d5622184828c8b 0xd6a3abc2e107b1 0x10223acc33f0672 0xc6a3adc0f5065a) (w 0x11da18dc35b0072 0x158a1a0c3410672 0xb841e9456389be 0x1d7e07a86ae8ebb))) (q (q (w 0x1d86231830108b9 0x110c3aa83450e69 0x1d9617583d88ec7 0xa4c14882370449) (w 0x1da617183d88ecf 0xb123b5c0f30521 0x2241d0476d8a62 0xc8c35a876f8812)) (q (w 0x16223b8c2cd082e 0x22c2c94773853a 0x1d423bac3a10b27 0x14023bbc2cb05c2) (w 0xc442044779843a 0x1df619884088ef7 0xb3a3bfc21d04b9 0x1d0a20ec41d0836)))) (q (q (q (w 0x1d0e2418489069e 0x143e27f850f0325 0x117422d801d02c5 0x98411a82268f03) (w 0xebc306478384c6 0xe1c05283ca8c1b 0x124402081a68f0b 0x1d923c3c4830912)) (q (w 0xbfc39347658172 0x1dbc202472788b6 0x1e2614e82c08edf 0xb0a078c0f1080d) (w 0x21c112478b853a 0x129a3c6c28d0522 0x98a253c58f0aea 0x1e4605b878f8436))) (q (q (w 0xa323c9c02b01b1 0x12e23cac21d033a 0x27c0934797873a 0x1e6e1a582ce8f33) (w 0xd8a3cec21d051d 0xb9422d479f864e 0x1e8e18e876e8f43 0x1e8a3d2c1bf034d)) (q (w 0xb741af47a7859a 0x7a40f684de86bf 0x1ea6115851689bf 0xb1e1638577097d) (w 0xfe22bbc3450d71 0xb1a3d5c63d0aaa 0xf52119c2330752 0x13121d4c39b016e))))) (q (q (q (q (w 0x185a119c4cb0466 0x2a430a44c5863e 0x1eb611082928c2f 0x822363c3450d8d) (w 0x61c23e42098a32 0x7f42564519887a 0x1ec617483668f5f 0x3c2394c1610e51)) (q (w 0xba423047b3873a 0xebc1d147b582c2 0x1ee6172852c8f6f 0xb941ec80850e75) (w 0x22404086fa8f77 0x116c18586288f7b 0x1f061a682ce8f7f 0xf123e1c2df06c9))) (q (q (w 0x193414747c58706 0xfd42a583ca8f8f 0x1f2e16d83d28f93 0x18a23e6c1fd04b9) (w 0x50c24b47cf8886 0x21400547d18982 0xf623eac0190fa7 0x67c14847d785ce)) (q (w 0x1f6e20684c88fb3 0x122c24684870bb1 0x1f7e1f283d88fbb 0x17623f0c2ab0b75) (w 0x68414947e38342 0x1f9e22184888fcb 0x76a3f4c48d08f5 0x1f8c3ee47eb830e)))) (q (q (q (w 0x5122e5c5cb091a 0x1f8e15787dd855a 0xa9416082310991 0x39c07584da8fdb) (w 0x108420f82ce8fdf 0xa5c13682c08fe3 0xa4411b82928fe7 0xee41d784b28feb)) (q (w 0xe7a3fbc4430773 0x59c0ef47f9875e 0x740ef47fb82e2 0xede1db86b28ffb) (w 0x6ae0ee81ab03bd 0x1ace20480890809 0x11723ffc33306c5 0xd0c199480182aa))) (q (q (w 0xfec2a583c49007 0x12141a3832e8a97 0x88414748058912 0x1ac0bd86f4900f) (w 0x110c3a2480980d2 0xc2c16747458eaa 0x1c9e22187f70e4e 0xa3229ec53d0aa1)) (q (w 0x12a405c291010e 0x71e08a8117038e 0xf6227fc4ff0a85 0x2a2a1c3d30faa) (w 0xec43cd480d8106 0xd8c17e840b0812 0x8ec111479b86ce 0xd92407c4b90966)))))) (q (q (q (q (q (w 0xf62401c3671006 0xd9c306c3650c1a 0xbba362c2e70d8a 0x20461ed83d505fe) (w 0xe5c25c48138732 0x12cc11d84b8902b 0x6c4346423b872e 0x8ec11184b8902f)) (q (w 0x67c3b34819872e 0x20760ad81aa9037 0x1fea40fc15d04c1 0xd941b182e5008a) (w 0x118c0bb81629043 0x1e94241416388b6 0xb9423147a58912 0x209617082ce9047))) (q (q (w 0x5260a681490d19 0x12aa0a6c50709ad 0x14540ea44ab8ae6 0x15f430686fa8a0f) (w 0x72424b460d85ca 0xe841d884088df7 0xec41d048278ab2 0x20ae04284b69053)) (q (w 0xa7e0ff829f04f5 0x1222416c37506c5 0x167a1a3c485068e 0xf1a417c05d00a2) (w 0xc8c35848318152 0x121437d82908d63 0x1a9426646fb868e 0x136c28846a5853a)))) (q (q (q (w 0x76a0c8c1911067 0xec41d14835850e 0x56c0ef43ff87fe 0x12d41d98652906f) (w 0x5e40b981dc9073 0x20f63b082ec9077 0x117241fc44308c5 0x8f414648418886)) (q (w 0x5e40b981d89087 0x211e1d8839e908b 0x6aa014c02901a5 0x210a424c1df0336) (w 0x56c0ee4843846a 0x213611a82629097 0x2042427c31306b5 0x1b8419848518736))) (q (q (w 0x56c13143318816 0xe3e1c782ce90a7 0x175a42ac2d50ba1 0x54c0ee4857887e) (w 0x216e0af81de90b3 0x1222402c1a11009 0x64319485d8342 0x1cf625d873c90bf)) (q (w 0x218616482cb0845 0x2ee1ea870b0175 0x75a431c15f03b9 0xb3a0a9c1f302a6) (w 0x7720ebc37706f2 0x15c414648658032 0x1bf42b3847890cf 0x21ae18983f890d3))))) (q (q (q (q (w 0x101a30cc1e10c31 0x1c177486d81ee 0x11c2437c3a30ea2 0xbfc30d48718616) (w 0x11c43c048738616 0x21de09f819b10eb 0xbb61768007073d 0x88a43cc83904bd)) (q (w 0xecc260487b84c2 0x50c15a487d896a 0x188c2c842b38566 0xe0c3e442b5887e) (w 0x38e07187aa8c47 0xdea3d5c30708e1 0x1c423e4c2cb059a 0x89a43fc3d30602))) (q (q (w 0x89e130825d0106 0x220601380b301b1 0x772441c1a303b5 0x183a442c17d02ee) (w 0x1e62443c2c90666 0xfc026412b8256 0x222604a80da8f33 0xffa1dbc3e3076d)) (q (w 0x10a439843ff8112 0x20c621688308e63 0x1d2a429c0b910a5 0x10b43c2474b8852) (w 0x208600288208f0b 0x155a2a5c4250a95 0x1c060442f885e 0x10943e240bf817e)))) (q (q (q (w 0x155e004881a8183 0x188a377c4270ddd 0x13ac02f4425884a 0x1004199405f89aa) (w 0xc9c41644d58086 0x188e00d846089d7 0x1c9630d84430e49 0x91a3e2c3270f35)) (q (w 0xbbc1ec481b8566 0x200c44382f09117 0x11743b08470911b 0x120c02281a6911f) (w 0x158c2344891890a 0x12141a384968ac7 0x20f641e84629127 0x2256002832b09a1))) (q (q (w 0x3f244bc31308f9 0x20414748998102 0x15fe417857e9137 0x20e244ec0b504bd) (w 0x10843614839843a 0x22861078144913f 0x202c148804301f9 0x22961cb84b29147)) (q (w 0x1022453c3970e15 0xaac35348a981ee 0x156619685589157 0x97a456c0810525) (w 0x22be10e877f0032 0x640ab88a104bd 0xf6c17f86b89163 0x100445146b987aa)))))))) (q (q (q (q (q (q (q (w 0x224c0e284849147 0x22ce0be888e9127 0x97a45ac15103b9 0x57412e48b7816e) (w 0x22ee02283629173 0x160c1fb873d0991 0x132631e861f0aaa 0x1cf642188450289)) (q (w 0x1aba395c72b0e01 0x202a422c041008a 0x52c2e848bd832e 0x37c2e048bf8bd6) (w 0x59c0ee48c181da 0x2a404f85b482cf 0x230e07085bc8b6b 0x16d42d780a10ba5))) (q (q (w 0x16be02885a68143 0x1802283c5070999 0x16a22dac5db0296 0x1442d545a980a2) (w 0x1b8435c84068ba7 0xc2c30446b9872e 0xca443f430b8602 0x12dc22a80830016)) (q (w 0xeec31888a70c12 0x1abc18582cf0aee 0xe5c20386e10d72 0x1b86054825288ab) (w 0x205e0ea8037102d 0xb0a43fc1a102e1 0x22c413048c583ce 0x87c415825e9163)))) (q (q (q (w 0x20ae406882a918f 0x2a1a9c353092d 0x15e2464c0af0166 0x8b410584bf0a1a) (w 0x8b60bc81f48417 0x7d2286c0090445 0x232e035806902f6 0xf52466c21d096d)) (q (w 0x71403548cf8106 0x1442d048d18396 0x19fe152867e8b43 0x234e0d0889303b5) (w 0x1bda46ac0370329 0x23540ea48d78082 0x2366250822691ab 0x19b432c815d1165))) (q (q (w 0x754008814e8cb3 0x3bc10a828e8023 0x1174442888e829f 0x1a7634e84789167) (w 0x42433c19f10cd 0xd8a008c4d70a06 0x11e2281c3610d2e 0xc9c35946978ad2)) (q (w 0x1d1c38d848291b7 0x604389471b864e 0x11744478463107a 0x1d1e13287cc8e27) (w 0x78434f47cd82ba 0x237619487d4907b 0x21a2074c0e9099d 0x744014869891a))))) (q (q (q (q (w 0x77c3fd800511bf 0x12e41d9839e91c3 0x17361b785cc91c7 0x1e8e16684170f45) (w 0x1baa053c0a7099d 0xb43f848e586de 0x23e1d6808e91cf 0x135c072c0e501d1)) (q (w 0x29e05180a681d3 0x136a1d6c531057d 0x11a2474c05900aa 0x6e424e849b05f6) (w 0x61c33a41b7836e 0x9ec03a87a888d3 0x190c13e48eb84fe 0x14c427a85270c2a))) (q (q (w 0x1c8a476c0ed0586 0x159c23e47238302 0x972477c43f0dfa 0x1dca478c237047a) (w 0x87c3cb48f383ce 0x83628d820c8f2f 0x1a2228dc19f0ed5 0x6f415b468983e2)) (q (w 0x173a3b5c28f0526 0x1d410648f583ba 0x836248848680eb 0x17b2248c1f103b5) (w 0x99c26b48f780ba 0x8360ce820c91f3 0x176a47dc05d0bdd 0x7cc45a48fd8d26)))) (q (q (q (w 0x23fe0f38588916b 0x24060a582d50569 0x1672481c05d0bb9 0x7f4294490580a2) (w 0x89e0ac8226920f 0xa743b981cf0b0d 0x2a42ea490981da 0x39c29d45f18be2)) (q (w 0x242e02480688a77 0x3f216cc2f505b1 0x121217ac005000e 0xaac2e4419d833a) (w 0x140038102921b 0x24460168068921f 0x452489c0490229 0x1a543024915812e))) (q (q (w 0x1e4e13a87928d2b 0xb1a055c4f10155 0x11c03442c785f6 0x245e102852889e3) (w 0x17b248cc17904ed 0xc5c1fd491b891a 0x6ec0a2431781d6 0x247e00c80d2923b)) (q (w 0x1792490c0df0b15 0x132a491c5fd01da 0xef404c49259236 0x2042493c1130232) (w 0x24a613083db003a 0xd921dcc3b90e2d 0x1efc1ec492b8f56 0x168c076859c925b)))))) (q (q (q (q (q (w 0x2a497c12700a2 0x24b2498c0b70172 0x2374332492d85ca 0x18a43d5873b0eee) (w 0x223c17287a10f7e 0x89e0a082268c53 0x1222332c2e507b1 0x111441c48dd834a)) (q (w 0x1ba605686e89267 0xf5406a83b500f9 0x16aa44ec0b5113a 0x24de2f7893580a6) (w 0x24e637c86150b81 0x2a49dc48d0e09 0xd34468493d8652 0x13421a6c4950926))) (q (q (w 0xc2401944938086 0x1352033c06700d6 0x72c1a94309868a 0x53e156814e8397) (w 0x213a0ccc1f10331 0x10a418b4353884e 0x10a6041889a862f 0x20aa24ac20f0e55)) (q (w 0x10b433344d5800e 0x4ee09d81b6885b 0xa420dbc42b1201 0x4fc0b3442b9146) (w 0x199e22184b282cf 0x1df2213c42710d5 0xcc41d083b1059a 0x6fe0df81448e57)))) (q (q (q (w 0x24123bec14704b5 0x86c005482b81be 0x21ae0ae888e909f 0x18a2001c0030411) (w 0x1e84411892d02ee 0xa8406f827c8413 0x18a63ae82ce8543 0x171c2f189210c05)) (q (w 0x180e10d88b68b8f 0x5123aec0810015 0x79c0ea47a1832e 0x111424a887c9137) (w 0x1b42451c21d0e06 0x1e0a367c21d0d9e 0xa3a468c2630116 0xebc4454901909e))) (q (q (w 0x222e40883a30596 0x24160d188931105 0x1c7a3ecc7d91201 0xc0c06b471f8116) (w 0x228c005490185fe 0x21c04484b89147 0x1df6132877c9243 0x9f2496c0b70d71)) (q (w 0x14d429582c10c4e 0x189e1d783a08a6b 0x192249fc839115d 0x4bc2d94941843a) (w 0x251605c86c49287 0x7740ef81790f41 0x252615585bc928f 0x1ac635883230f0d))))) (q (q (q (q (w 0xdbc080838d0d55 0x2407d88268f0f 0x1ab41c786aa904f 0xd761ae8404871f) (w 0x1022192c3250809 0xed406946ab8d32 0x204e05b88129297 0x253619483610811)) (q (w 0x1bca3ddc7bb0015 0xe2c0804325864a 0x1ee63dc84488de7 0x1b0a113c723044d) (w 0x1acc0054723863a 0x1af41c746b3929a 0xf5235ec00b0732 0x1af23aec4070eba))) (q (q (w 0x253434186b3063a 0xd72359c67b0cf2 0x1acc1b786c30de6 0xca4413435d8cf2) (w 0x19dc1ae867a86df 0x7e416d82ce86bb 0x19e420a84170862 0x10cc1ae41f986ba)) (q (w 0x7e633b867b03f2 0x1b41aec1c30099 0x2094304467780d2 0x16f445585e08c13) (w 0x19ee0cf87fa8cf3 0x26a359c33306cd 0x1af606980d9047e 0xfdc412c6a70bf1)))) (q (q (q (w 0xfde0fc866b0cde 0x209e098812d0b31 0xfde04e874907ed 0x16b23a4c12d0b81) (w 0x241c26445ad825e 0x18c421148ab83f2 0x1d8e3b18443069e 0x22aa3b9c1f90ee5)) (q (w 0x7e427448ab853a 0x103407688aa89d3 0x4b42d648ab8bfa 0x154618985508b5b) (w 0x1b6a2cfc1310b3d 0x148409346db85c6 0x2bc069452183f2 0x2e43b449078122))) (q (q (w 0xf6400c81628ed3 0xb124a6c2e10ec2 0x10f42a8494f91fa 0x160c1be85650e2e) (w 0x16f4155867909d2 0x1652274c5dd0bc2 0x24922b2c1f911fa 0xb0c299866b00ba)) (q (w 0x24342b2459583ce 0x219c47882b68acb 0x173a33cc50102ba 0x140414a86790b2a) (w 0xea43b2821d0016 0x103445584e90aca 0x235c00543a98862 0x24fc451870110fa))))))) (q (q (q (q (q (q (w 0x1c441cd8565043a 0x13a443083a9088a 0x16b4218840d1156 0x7e42c689248753) (w 0x1bf41fb873e89d3 0x16142e243f783f2 0x24340fc83f701c2 0xea41f2840d07ef)) (q (w 0x159c25d853c8753 0xc4c37e893b0dde 0x7e409685bf0b8a 0xea620683a90a03) (w 0xea41ef850107ed 0x1ac2ce43a9881a 0x17742c4805303c2 0x4b40fc85bd0556))) (q (q (w 0x16f4211834b06a2 0xec439943f79156 0x140421a83f68a03 0xfde43083a90ec6) (w 0xd2c10688cb105d 0x141421a85cf06a2 0x108c1a7834507ee 0xea443087630a02)) (q (w 0x10342c68824841b 0x7e410685c10556 0x173c09688fe8697 0x108c1a783450a0a) (w 0xaac1a587630a02 0x22ac10685df0b82 0x16fa106c1f910c2 0x85c3d0434b8e96)))) (q (q (q (w 0xd4646780ba869f 0xa3a1d4c51b0f8d 0x2a1a7c291069e 0x2e436843f781de) (w 0x1041fb450582c2 0x18a229ec6390f3a 0x159620f8421113e 0x1bf4147866f0e71)) (q (w 0x13a60fc84e9052a 0x13a42c2c6ef0c09 0x13a61be840d0962 0x150c0aa87e30a35) (w 0x10c43f882e10ec2 0x107c218862909d2 0x13a42b2458d8842 0x227c4a687f089d3))) (q (q (w 0x14f22b2c4e90b1a 0x1594282870109f6 0x22ac10685e509d2 0x13ee175864a89d3) (w 0x14162f6891b08f1 0x118e175815f08c5 0xea628d83f70751 0x17ba1fbc4e90bf9)) (q (w 0x1c5c1be840d0b0a 0xfde1fb84450c62 0x17f2274c8fb0b9d 0x67c00543f787ee) (w 0x14f408682930acb 0x179229ec21d10a6 0x12c440245859156 0xea428d828d0e16))))) (q (q (q (q (w 0xbc06d458d8342 0x1cf429e84b106a2 0x1bec3d68293028a 0x4341568111055e) (w 0x1b0c16784350b1a 0x684106841f0842 0xbe274858507ee 0x21ba086c1f90dd9)) (q (w 0x44601787110a02 0x8363f8889f0eed 0x98c42980b70015 0x9940fe8656816f) (w 0xd460ae881f04c6 0xf12093c1f9024d 0x7e41fc43c583f2 0xfd60fc83f487ef))) (q (q (w 0xf2a1e4c1f90791 0x7e41e343cb83f2 0xfe60fc83fa878f 0x184a1adc1f906b5) (w 0x7e437c43fb83f2 0x12c60fc8538886b 0x1332274c1f90c3d 0x7e42c744cd83f2)) (q (w 0x14f60fc86fc8a73 0x16422c2c1f90c79 0x7e418d458d83f2 0xa060fc82808637) (w 0x1d622c7c1f90e7d 0x7e4352459183f2 0x38e0fc80e28b2b 0x129a15ac1f90569)))) (q (q (q (w 0x7e409544a783f2 0x16fe0fc87048257 0x1322294c1f90a51 0x7e443444c983f2) (w 0x166e0fc859a8c27 0x162230fc1f911e5 0x7e4477458983f2 0x141e0fc85068c53)) (q (w 0x24222c3c1f90b0d 0x7e447f463d83f2 0x19e60fc89168caf 0x24ba352c1f91271) (w 0x7e431f46ed83f2 0x18fe2aa858483f3 0x173a088c6c90221 0x153c1e446f983b6))) (q (q (w 0x1c061be83ca8dfb 0xd2a382c05d0b9d 0x179e2f385e90706 0x1c4609386151185) (w 0x832399c0470229 0x19b42e7420d8832 0x1ce616188c503c2 0x1f5a108c211116d)) (q (w 0x2405e473f8172 0x5a40ea4759800a 0x158e0b7856283ab 0x1a2008c1d50021) (w 0x19ac29e41d5809a 0x1d96274856c8ec7 0x125c0e581c90239 0x72e27483ac8393)))))) (q (q (q (q (q (w 0x16221d6c365065d 0x1ac14a877783c2 0xaac46247a1823a 0x121437383648f5b) (w 0x22b2373c1a103be 0x20dc05e47c78436 0x3e404283308faf 0x97c0ad884e8fc7)) (q (w 0x6843fd482584c2 0x21a61c1810c905f 0x1812437c38307f1 0x154c1fc48a3887e) (w 0x1ffe45d87fe8aa7 0x173a455c0e10b91 0x13a43b6483b9076 0x178c21285de8edb))) (q (q (w 0x197e32f827e915b 0x177a45dc3830795 0x1242352c6a50e22 0x4bc37144918336) (w 0x230e054858e8e23 0x14ea255c4ab0a79 0x104420783f9062e 0x1bbc16b82d30cde)) (q (w 0xe0c189842f0a7a 0xfe41ac83ca85a7 0xc5e3a084cc85af 0x16321acc69f0b9d) (w 0x1084489442f8d96 0x9c058865a8843 0x14ee3088126804f 0x196e0a0814303e9)))) (q (q (q (w 0x1c1a34fc5690b19 0x892365c48d09d2 0xb4415a42258116 0x1c1e2a385848ddf) (w 0xfe2217c313085d 0x17442ec83830626 0x1d8c26547418baa 0x233e19b83188997)) (q (w 0xdc007818b0d19 0x14f432e858f04fe 0xdb41b5853e8317 0xb5437e858486d7) (w 0x132e14e84ca86db 0xd8c1b282ff0aed 0x15ee096857a85ff 0x5743ea84450dc9))) (q (q (w 0x1a360cf81a10efe 0x17f237ec12d07f5 0x90426a8607084a 0x13c400585f5013a) (w 0xb7c16d80d31112 0x10343f88419005a 0x25421086eb0876 0xb444168311028a)) (q (w 0x752212c37506ca 0xd14430802d0652 0x35411a808c83ab 0x324406824689e3) (w 0x199c37382b309e2 0xccc005865505e2 0x206a123c365002e 0x208406142b38526))))) (q (q (q (q (w 0x2406a82b304b2 0xe0c31f83f48567 0x12dc2fa86070e92 0xacc13982351042) (w 0x5c123804503be 0xef40a2879900d2 0x1b2436382cf0776 0xd1417f81d5092e)) (q (w 0xd944168311081a 0x1612278c42506ea 0x206e1e286e78a9e 0x23410cc2190c0d) (w 0x2c40d837d0706 0x1a400b80cd0196 0xc841a481450e92 0xf9437585f50dfe))) (q (q (w 0x1094278843b07ba 0xdd41b282d1105a 0x109620985c48197 0x35223ec69f08f9) (w 0x13140d086eb1086 0x12e428c86f6898b 0xfdc3038425096e 0x152c2aa85690706)) (q (w 0xf942fa85850b1a 0x1314184843b07ba 0x514043807b0112 0x3f43a480ff1132) (w 0xd94168882d0622 0x13c61ba836101ba 0xc7428cc6eb0875 0x17c41e444018802)))) (q (q (q (w 0x12dc30386e70182 0x91400586e90112 0x47400b80cf046e 0x1bac2fa804900d2) (w 0xb441ee843107ca 0x20b4200836106ca 0x1fc211bc09506ea 0x42e08584319222)) (q (w 0x13c40a282370876 0x20b41ba80cb0802 0x226403d84c48197 0x51408580fd01fe) (w 0xd84416843b0612 0x1e843f0407b86ea 0x2c374842d0b12 0x5c06780cd028a))) (q (q (w 0xbfc1a480690bea 0x1ec1ee83e50dd6 0xb4441680dd06c2 0x1ee065837506ca) (w 0x42e29783fb0b75 0x51400586e90842 0x17d400b80cf019a 0x1bac190834900d2)) (q (w 0xb4441683dd07ca 0x1ec065837506ca 0xbfe132876c846f 0xb3c1dd83bd0566) (w 0x77c034802d0fe2 0xccc3ff8005007e 0x10ec1a2807b0196 0x8dc0a2882d06ea))))))))) (q (q (q (q (q (q (q (q (w 0xace0f981f103c2 0xeec1de824700d1 0x75421187990d8e 0xbfc4444247868a) (w 0x1cb412387f1005a 0xd140a284970566 0x20b403d82370876 0x7cc0f880cb06ea)) (q (w 0x754364407b83c2 0xc74375843b0832 0x20b40f8807b06ea 0x32e1ee810a80f7) (w 0x14bc065812d0b75 0x3042e040cb87ba 0x153c27385c70dfa 0x32c4638585099a))) (q (q (w 0x33c066811d1016 0x5c0dd81c10016 0xd94465806905a2 0xdd42fa83dd03c2) (w 0xfa432d84c107ca 0x15dc18f83490b9e 0x32e03d83eb0dd6 0xb7c0e187f10099)) (q (w 0xdd4010836500d2 0x22b414d82be809b 0x170439885bc819b 0x12b41fa85fa819f) (w 0x177c3a486408217 0x30407185e283ab 0x33408583c303aa 0x994064808d03fa)))) (q (q (q (w 0x14e42ba854f01fe 0x155406784e90a62 0x1d242c440c98b0a 0x274456829b01c6) (w 0x155406780c901aa 0x1214215843d0b0a 0x1a40e281bb0382 0xbc4333835d1196)) (q (w 0xeec1de86550bea 0x7843f886c7059e 0xd14199840d0622 0x8b2064c2d10876) (w 0x24403480db0386 0x1ec0648861005a 0x10ec1a2804d0016 0xdd41b283750196))) (q (q (w 0x32607083f6809b 0x14dc33781d5019e 0x32e13284cd0a7a 0x1a9406780c90e91) (w 0x133429e84fd0cde 0x10ac06580d5013a 0x10341de88cb0382 0xb421d87f1059e)) (q (w 0xfc19080690dd6 0x1ec1ba804d008a 0xd74488404d8622 0x1bac21d84190d92) (w 0xdd4026831d0652 0x4b42e4404d905a 0x3263f285ce80f7 0x1332065c6570b9d))))) (q (q (q (q (w 0x81414040cd8e1e 0xf2c1d38388819f 0xeac25f40e38792 0x160c14e84cb098e) (w 0xa5c26b410b89d2 0x71609280a704fa 0x163c25880e511f1 0x13342738203038a)) (q (w 0x9a4072c05700b6 0x14c416182c50532 0x9403441c589d2 0x7840f388f483ab) (w 0x8b616a88ba8407 0x208a11bc7630d4d 0xed41d042478f72 0xafe17d85628567))) (q (q (w 0xb7e0b986870289 0xbce17982f70931 0x124a17bc0050925 0xd9a17fc0410cea) (w 0x37408a43098c5e 0xd1618482ce8643 0xd262c786430a51 0x98a1aec45708dd)) (q (w 0x87426a88c705be 0x2243ce86d5037a 0x6c3684361919a 0x1bc423843a1803a) (w 0x22ba1dec64908c2 0xabc17a43c39266 0x8741318157028a 0x173c0f381ca8793)))) (q (q (q (w 0xa541e480b10fae 0x120431c82931086 0xe84003821d0d36 0xef20e5c8af04ca) (w 0x1cfc0e583c302c2 0x8741b28367086e 0x17bc45788390742 0x1f1c0de84288397)) (q (w 0xf0e214800a877b 0x1d6213ac2750289 0x9d441c84450afa 0x1dfc0de81a5008a) (w 0x209a13ac77911e2 0x13d409343c986ea 0x37429d863a87d3 0xa4c0ef85cf013a))) (q (q (w 0xf243bf8265043a 0x140c13a829301e6 0x79c2e74275843a 0x14c416181e10d76) (w 0x1de414a83c907d2 0x87428180f301ba 0xf4437243c9813a 0xfa61b384d1088a)) (q (w 0x56422c84950289 0x6f4022836707d2 0x9d41e486d50e06 0x6f416f42758ef2) (w 0x219c36641bd8daa 0xd9c41c8459028a 0x5cc11e81bd0086 0x1de413a826304be)))))) (q (q (q (q (q (w 0x11643594275843a 0x12bc35086cf0ce2 0x3e40b98241028a 0x194c1668263037a) (w 0x87412f800b06c2 0x116440143c984ea 0x22f43ca80f90d9e 0x9040a283c90f3a)) (q (w 0x5cc13a800b06c2 0x20e410e826304be 0x1dfa0b9c21d04be 0xf2637288390faa) (w 0x6a41f4c48109a1 0x24c43bf868d02b2 0x9141de81450f8e 0xf0c1e4800b06c2))) (q (q (w 0xfa21f5c27502e6 0x95c4a381a90886 0x1f1c1de824507d6 0xf24498800b06c2) (w 0x17bc13a81730786 0x6f43ce41738396 0x6f610e825f04c6 0x10820e5c0071025)) (q (w 0x19cc1924245826e 0x97e16486da84af 0x13213ac0090fc5 0xb2c280404d8272) (w 0xbfe00282fe864b 0x6121b0c1a10df5 0x5f449541858026 0x5f6174864b10c6)))) (q (q (q (w 0xef630787c106c5 0x472180c30106b9 0x3fe08180ff007a 0x12e208ec50d034d) (w 0x1d20d3c39b0442 0x187448340758456 0xf0e14e894886bb 0x102a07fc0ff022d)) (q (w 0x12221e4c4091052 0x19a20dfc483037e 0x10f422384ad03fa 0x2a42eb43e98942) (w 0xfde196875e87d7 0xe5c385832d0eb9 0x21541f544018c56 0xf161e383c51062))) (q (q (w 0x143a1e3c60b0b11 0x9f413d803b035e 0x145c000850e8077 0x9ee188882c8003) (w 0xe0c06080c70795 0xfae31f8426818f 0x108606c823f01a5 0x177c07080ed0b79)) (q (w 0x6342f644279182 0x6360c685868857 0x1272216c1310b45 0x1c428443783ce) (w 0x5bc0b4845088af 0x4bc375859682df 0x87c040866888a3 0x120e221892088df))))) (q (q (q (q (w 0x12161c683e107a9 0xb8443985430ec1 0x215c2ec44898886 0x125632687e48927) (w 0x16aa24cc8a104c5 0x21cc16744af8262 0x107407844bf8fee 0x8448f43938726)) (q (w 0x90e1218118883b 0x26600480470132 0x5ca24fc765093d 0x209c3b644c586ae) (w 0x9944a3868701ee 0x96a268c1dd03c2 0xf241b382890036 0x56c0ef835702e6))) (q (q (w 0x1814314860089ab 0x1ca40ef818709e3 0xd5c0b986350892 0x1354188860702b6) (w 0xd5c0b9815b09a2 0x6e427f831889a3 0xa9c2e141b98676 0x6e423c843f0022)) (q (w 0x1454283803902d2 0x8bc2c68569099a 0x169419e806082d3 0x5bc0b688cf0632) (w 0xe1c26e81890a8a 0x63c14681fd095a 0x157c0b4818708ea 0x8bc29e85730b1a)))) (q (q (q (w 0x16a42c482950eda 0xe1c3d74061904e 0x5bc0c38189051a 0x16342af843f0c52) (w 0x16940b4c53d0ae6 0x8bc2d085a900a2 0x1842c482950eda 0xfbc07b85a1104e)) (q (w 0x440b485a880c3 0x61c0d481ad0b42 0x162411782950522 0x14542e782490eda) (w 0xacc0e34011899a 0x4a44138419080e 0xf24188831d0022 0x13b4006824900c2))) (q (q (w 0x173c22487290b0a 0x79c1ab817309a2 0x173c2d784d10b9e 0x52446a401189a2) (w 0xa9c28885a50546 0x136c17483c703ce 0x14402a869b0b32 0x163c28a85a1014a)) (q (w 0x173c0068279099a 0x3dc41380dd08e6 0x134400883270792 0x34a008c35702e6) (w 0x189c2034061875e 0x4a407b84190876 0x19da0a4c35702e6 0x5242d687a30042))))))) (q (q (q (q (q (q (w 0xdd41ab81730252 0x99438a41498022 0x1c008837506ca 0x212c2e74011800a) (w 0x1db429b81e10c76 0x140088149099a 0x79c24f4011800e 0x173c2b7846506d2)) (q (w 0x1ed439484490c6a 0x11b20a4c35702e6 0x11aa0b4c1490302 0x5a438a8365060e) (w 0x122c21b41698292 0xda422388a1033a 0x13a42b685cf06ca 0x18d40b2835702e6))) (q (q (w 0xd9c00883090666 0x5260a480050e2a 0x4fc0ab81851161 0x18d40b481f70292) (w 0xd9c00883090666 0x1c820a4c0050e2a 0x18d44a38803041e 0x1db20abc00502b6)) (q (w 0x55c2e781e7095e 0x526008814904ca 0x205c001844d0959 0x9bc063803501ce) (w 0x195c31d8711045e 0x17f42dc838303ce 0x92430085f50c0e 0x153c2728279001a)))) (q (q (q (w 0x133428a85370b0a 0xe008853d0ae6 0xc008c12f0b71 0x1b2001c4c50b9e) (w 0xdd409c80c7809a 0xe0a480030042 0xc2b783750291 0xdd434884988007)) (q (w 0x524344815b116a 0x79c3b640038006 0x55e14e827c8293 0x5963c486110c29) (w 0x2072030c3b500c1 0x18640ee4169800a 0x22404281bc82db 0x61610e86e511c6))) (q (q (w 0xd2a0c7c0050cf5 0x173c2c2855500ba 0x5c00581450332 0x19541c580610e92) (w 0xdd41bc8377059e 0xdf441387930fbe 0x2d444e827307aa 0x6762d683e50252)) (q (w 0x22c3b584270219 0xec420683ff0746 0xf5444e827306fa 0x10ec05a86c90e92) (w 0x4a42d683e5033a 0x4341b1802e821b 0xf5421d86c90d8e 0x16b41f2819d016a))))) (q (q (q (q (w 0x72c35e410d8252 0xb6c181886105c2 0x10ec1ea83b1021a 0x67405a87df07ca) (w 0x31a086c5ad0252 0x184a063c3750042 0x1b9c1e5419d887e 0x7840f386f88353)) (q (w 0x6e61328316835b 0x1c2a0dec1410d7d 0x57c45941cb8772 0x11740c0888e83ef) (w 0xc340c1847084e7 0x1dac34380d48307 0x1daa151c08900fe 0x236151808d0126))) (q (q (w 0x7ac11580710315 0x1dcc18b85290b1e 0x643624093853a 0x7ae0d585ce8317) (w 0x1cec1c682e50689 0xace10988e28547 0x137c25185790215 0x123414f84790b2a)) (q (w 0x1334273858d0ad2 0x942085c29d0d96 0x7fc3c48529023e 0x1334291853704ce) (w 0xb1c24d41ff853a 0x11e42ca810b0946 0x16342b484e3053e 0x1b2c1d584cd09ce)))) (q (q (q (w 0x1234265833f053a 0x94417d862084a3 0x166c24d8269067e 0x14dc2c684e30ca2) (w 0xa7436583ab099a 0x173a128c48d0996 0x7840f3810b0fd6 0x7fc2f2860504a2)) (q (w 0x1fcc074410b8bca 0xa5441e858881d3 0x794137876c83ff 0x163c03983f883cb) (w 0x9462c2855501ce 0xb5a14fc2950b11 0x19a2163c385014a 0x11440142d7846a))) (q (q (w 0x8c418b42db86ce 0x8c626f867f0d96 0x38a17dc1c10e79 0xbec146430d8a92) (w 0x7660ae81d91172 0xbee1dd83b1096d 0x1dca18cc70706a5 0x2ea18ec1ef0262)) (q (w 0x20fc30340bb8746 0x161c15e8506867b 0xc240248808857b 0x2054303433f86e2) (w 0xf2c1c185fc868b 0xd4e415858e8697 0x181a04fc09f0b71 0x10fc30343718972)))))) (q (q (q (q (q (w 0xbc18586c8870b 0xb9436b800a8617 0xe1423e43a38f7a 0x181422282db102a) (w 0x18040c381a10512 0xe1617383670622 0x62e1c2818b03bd 0x1c002869b0205)) (q (w 0x130c254438585ce 0x16342ba856908ee 0x81421f86790a72 0x5a440c85db0c0e) (w 0x180430284451006 0xc44003800501ba 0xe142f282e706ce 0x15940ef418b8316))) (q (q (w 0x2243a743858f22 0x67c302800b056a 0x4343b643b98342 0x78430180ef04ca) (w 0xd9c3778604821b 0x434005804311ba 0xe140a383b903b6 0xd5c0b98607088e)) (q (w 0x202a086c3a30c02 0x43417841ff83fe 0x7fc3fd8803110e 0x3e40408009000e) (w 0x436077807b0896 0x17d40ffc8c30bb5 0x18043de866905e3 0x21c077807b021a)))) (q (q (q (w 0x1362043c0dd0102 0x99c1c18079054e 0x9541e582c304d2 0x13d4270854d0a62) (w 0x2a428e852109f2 0xd9c2ed814705a2 0x1ec2fe85c903be 0x3cc02182ff0bea)) (q (w 0x216c00583a301f6 0x76c0f0827901ba 0x2c00181fe821b 0x43406e83c105ee) (w 0xad442e8604854f 0x51c1688607088e 0x63c0ef836702e6 0xad630083570086))) (q (q (w 0x2c0c582a70be9 0x512086c10d056a 0x15c40a2418b8d42 0x5c4043880b0fea) (w 0x1fd40c58290810f 0x432153c1710317 0x7040a282ad00f6 0xad604381db02e2)) (q (w 0x4217bc0870219 0x2c00c801501a2 0xbdc094807b0a36 0x5c40a282350472) (w 0xa9c15a828d03be 0x4c40864171810e 0x76c0b881f10b56 0x181a043c087054e))))) (q (q (q (q (w 0x1a2c403410d88ae 0x88449084b50766 0x11c40c080da82e3 0x10c48a41818306) (w 0xddc197803f03ae 0x70c0e0874c8473 0x4c409785968387 0x55e0768156856b)) (q (w 0xc6c2c8833b0b7d 0xe402d84dd0a8a 0xe62c2854706b6 0x3ae075831507f1) (w 0xea073c0e7058d 0xb1e0b5820504ce 0x33c10281d30199 0xbde250878c819b))) (q (q (w 0x181a17fc5250c0d 0x84c3034315872e 0x85e10b86068427 0x181a18dc4b50c0d) (w 0x12dc303433b8966 0xe5e2218606870b 0x11221d1c64d0c0d 0xe3430343b98942)) (q (w 0xe461c88606871b 0xe921cac3950c0d 0xe7430343a58942 0xe6e1cd8606873b) (w 0x181a10ec21d0c0d 0x87c30342218442 0xeee3578606843f 0x181a1e3c4a1088d)))) (q (q (q (w 0x1c5c30343c98dbe 0x110e384860687ff 0x1d42223c7190c0d 0x186c30344498942) (w 0x115e3188606889b 0x181a1d9c3b30c0d 0x12843b7445d8eaa 0x11ae250877088cb)) (q (w 0x181a236c7cf0c0d 0x206430344758f66 0x8ee11d860688f3 0x181a24cc4a10f05) (w 0x12842ab449f8e8a 0x12a639386068947 0x181a259c8070c0d 0x1c9430344b590fa))) (q (q (w 0x12e64538606896f 0x181a262c8a50c0d 0x1dfc30344cb8c72 0x1356407860689a3) (w 0x181a26cc8450c0d 0x1b6430344c98992 0x115622a860689bf 0x181a270c6b90c0d)) (q (w 0x12843d144ed91c6 0x13fe3f3860689f3 0x822280c8790c0d 0x1e5c30342098942) (w 0x143625088d08a07 0x222a287c7870c0d 0x24fc30345178942 0x149649686068a37)))))))) (q (q (q (q (q (q (q (w 0xdba113c4a1044d 0x2484303436f8942 0xbe01786068a5f 0x181a1d4c3a90c0d) (w 0xd3c303453b8c56 0x15163048606869f 0x1caa2a5c4a10ee9 0x2104303454d8942)) (q (w 0x158e25087a68aaf 0x1d9a0b9c1730c0d 0x12843db45718942 0x91e25082468aef) (w 0x181a1d0c3a10c0d 0x100430345799282 0xfde1fb86068803 0x181a0d3c1a70c0d))) (q (q (w 0xacc30344898912 0x120e24186068567 0x181a25fc4bf0c0d 0x125430342a38546) (w 0x12162428606892b 0x892237c46f0c0d 0x72c30342258942 0x6160c286068397)) (q (w 0x181a106c4a10419 0x128405d42fb85f6 0xc2e18586068177 0x1ada0b8c1710c0d) (w 0x159414844a18aee 0x104c1f544b38966 0x7cc0f8814487d7 0x15de47e876c83e3)))) (q (q (q (w 0x1a5a258c2050961 0x17ac2f6858d087e 0x176421785d08afb 0x127415f849a885f) (w 0x10141d78464857f 0x43c0eb843a875f 0x7041584405812e 0x9de11e82768937)) (q (w 0x1fc402480630a31 0x1014069402d805a 0x1dea031c0490dd6 0x234c3c044058832) (w 0x57c21e869c8a33 0x20c270459183ee 0x20e23c83450a5e 0xeae1c083ab094d))) (q (q (w 0x17f223cc8850289 0x6d40ca44a78626 0xd261328348832b 0xe922ccc41910d9) (w 0xdbe1ab817306de 0x166e0948115104d 0x1bb42a9c0ed0aa5 0xb122d0c5a30b3a)) (q (w 0x14c40c481cf04da 0x794128847d00b2 0x169c0b9843f09d2 0xca419585a30b42) (w 0xd5c2cb800b0b4a 0x6261be80510622 0x79612386f10545 0x96402882930b41))))) (q (q (q (q (w 0xca4022804303ca 0xc441be81890f76 0x2d41b38365056a 0x27404283cd0e7e) (w 0x16742a986148313 0x168c2c482950516 0x46c1da810083cb 0xfe41fa8427081a)) (q (w 0x3a208dc63f06fa 0xb14093826f009e 0xa64266853709fa 0xa2c08d85b70bbe) (w 0x1622027c2b5052a 0xd9401f804f056a 0x7840ef825903ca 0xca4022804303b6))) (q (q (w 0x2141e6873f0016 0x2d415a81890b9e 0x2741be83670622 0xdd42e9404f8c9e) (w 0x5a40c4c5cf0237 0x2f400186910d36 0x2a0f2c04f010a 0x2140f282478162)) (q (w 0x139432786ec83cb 0x1622137c5cf0b0a 0x1aa408a828b8786 0x120441642a38096) (w 0xa8c45a81450566 0x5a441b884903c2 0xc487826f03ba 0x211c3ea809d017a)))) (q (q (q (w 0xe941cf83b5059a 0x91c02781e5010a 0x193c15a40bd810a 0x2f604280bd048e) (w 0x10e01f80430229 0xed4094807b06ce 0x7963238847073e 0x77c222825909d9)) (q (w 0x21402783a50cea 0x91e05e80450656 0x1702137c1350085 0xfe42fc85df0b16) (w 0x109c27b865d0cde 0x1442d042a38d4a 0x173c15180430266 0x274188832b048e))) (q (q (w 0x211c3ac81e506fa 0x2f41b7839f076a 0x191c1b38085009e 0x4cc3994043817a) (w 0x2f61ba870c809f 0x2741be81a90be9 0x10e02183d105a2 0x6f4343835311e9)) (q (w 0x46c41d81448267 0x1a1441385c90266 0xed421c80db038e 0x23941ba81010806) (w 0x1a441b383090cc6 0x6400280bf013a 0x214061801b0026 0xec40e3411b8086)))))) (q (q (q (q (q (w 0x4d43524133859a 0x12c0bc859b01b6 0x217c0dd81fb0206 0x1404e886503be) (w 0x173a00cc0130032 0x161427280190ba6 0xd9c1668333076a 0xe7c061801b000a)) (q (w 0x46c04287f9108e 0x2f200cc043017e 0x46c00c87f9108e 0x660218085017e) (w 0x200c05fc6f306c9 0xa2a06dc01907a2 0x7742cd813303c2 0x77c0cd804b0872))) (q (q (w 0xed41b986c706ea 0x18cc08186330202 0xd9418483670d36 0x79c15a894e8097) (w 0x173c274853106ea 0xd943e980b30096 0x10c04287d501b6 0xd92025c01907a2)) (q (w 0x21600c83d10312 0xe341dc82090ff5 0xd9c1b280450202 0x12c00280850a5a) (w 0x66021801907a2 0x18b2021c3fd108d 0x1f2a025c3cf07c2 0x1a2c1c240858032)))) (q (q (q (w 0x40e04a811281b7 0xe9c03b871d0711 0x16c16a836d0352 0x1db2089c58f006a) (w 0x64332411b849e 0xcb435541338e76 0x66e1cb86588313 0xb9409983df0c59)) (q (w 0x71e1cf84468377 0x1efc23685430596 0x1c002833d072e 0xb241d6849e83cb) (w 0x5dc48284710f56 0xe5c0b1833d089a 0x24ac197416383ca 0xb2c22341e582ee))) (q (q (w 0xb2c23641fb88da 0x9643e8831a848f 0x7ec123839f07b2 0xe5c17f8347097e) (w 0x7ee0048163067a 0x11c4123c2c9093d 0x11340bb81fb008a 0x7943d241fb867a)) (q (w 0x11c42a182c9030a 0x11340bb83970f7e 0x7ec19e816302ba 0xcbc00481c682c7) (w 0x13fc16782dd05c2 0x5de0b18397068e 0x74005832b096d 0x125c09f888f08e2))))) (q (q (q (q (w 0xe541c681c7872e 0x58c1a384ff05fe 0x7961cb81770596 0x11c412c851909a9) (w 0x71c09f83d5111e 0x12fc27f82ff092e 0xecc1658163068e 0x7960f2839702ee)) (q (w 0x224c0ed813f10e9 0xbfc0f2821f092e 0x5dc1d982cb068e 0xc7c1674177872e) (w 0xe6c00541db85ba 0xb2422382ed05d6 0x58c1cb81db0e6a 0x76e0bb845d008a))) (q (q (w 0x4740a284791001 0x2c10f821910ee 0xecc39a82e90886 0x1140ed82cb059a) (w 0x5dc0b1839708ba 0x11fc166849e823b 0x1e020edc177023a 0x7961cb81410426)) (q (w 0x7940df81590445 0x21ea0acc3970aae 0xc0423882730282 0x21d20acc39702b2) (w 0x56425a85010282 0xe6c0058905034a 0x111c17683d105d6 0x47423f8163072e)))) (q (q (q (w 0x91a0acc1db02ee 0x58e0bb811d08fe 0x76c0b183bd02b1 0x4760bb811d08fe) (w 0x7d20acc7dd069d 0x232a0b1c06b0382 0x1240e68163027e 0x196c0354163826e)) (q (w 0x73409b81630e9a 0x1db20b1c049059a 0x22fa0bbc1ef0262 0x21fc0c541a580ba) (w 0x197c093418b8342 0x1b8401a8074837f 0x13f4291851d04aa 0x100435a86c28383))) (q (q (w 0x12fc3ab41db862a 0x122423641e5859e 0xf520fdc00505d6 0x79625f81e5071a) (w 0x136427085090689 0x7ec0f28347023a 0x27430641e5872e 0xb943df42138bea)) (q (w 0x241c0bf80d48433 0x5fe04883e5026a 0xb0c160816b11d5 0x1e6a10fc53709ce) (w 0xb403142238622 0x1b4016806a80c7 0x1f7a016c375009a 0x241c0bf80310606))))))) (q (q (q (q (q (q (w 0x2bc1ea4031815e 0x5fe34085ce80db 0x12620a1c1430385 0xca43cd41c382c2) (w 0x32c3bb86ba848f 0x13403540cb8786 0x4a441385ad06ea 0x161a01ec03d0196)) (q (w 0xf4123404d81be 0xf407a8246807b 0xf407d8246807b 0x16240f785aa807b) (w 0xf446d800a8197 0x91e18a840683df 0x1ea2139c1a70105 0x1744a1428b835e))) (q (q (w 0x9840bc81448547 0x14424884d03ba 0x56c319826102b6 0x7843b985e484c3) (w 0xace0ad863303ba 0x16c432887470b29 0xacc2748531025e 0x7740f081df030e)) (q (w 0x56c31982610162 0x140421e845284c3 0x14a4126858e8567 0xb061cb84d4849b) (w 0x30a166c40d10d1 0x25444480d107ca 0x34616b881e8187 0x185402d84d30155)))) (q (q (q (w 0x8d41c240ab80ae 0x5f42e742358482 0x336066890282fb 0x90635e894b07a9) (w 0x12e306804b0265 0xa61f380b30051 0x7aa16bc44507fd 0x1b0c0ed82b502c6)) (q (w 0x1adc25c800507ca 0x227c18a807b10da 0x16b20b1c07b0972 0x7ae20c86c904be) (w 0xb8615a890b0d85 0x7ac21d83e50b5a 0x90c12242e58252 0x33c2f242438092))) (q (q (w 0x4c1ed850d0bb6 0x90c06e80f70dea 0x7d40a281df030e 0x8c0ba806b0286) (w 0x16b415a804905ca 0xf941ef83e30d86 0x7ac0b181290876 0x10ec12f87f0819f)) (q (w 0x7543f841638252 0x4a40b182b50876 0x1a0c05d830a82c7 0x1da41718025061e) (w 0xad421d841f0fe2 0x9606780070252 0x10ec3f8810f0051 0x960948163004a))))) (q (q (q (q (w 0x209c05980210481 0x1c09480250b5a 0x92014c3e5004b 0xa42d6812905c2) (w 0xcd41a683548177 0x514121890f0c66 0x5d4035814303ea 0x12434180bb0046)) (q (w 0xf7c1f186c3113e 0x9401485ad056a 0x8e0028129019e 0x4c00b87df0569) (w 0x9436081d6804b 0x4e01180170026 0x7740ef81791239 0x1f7c00e857f004b))) (q (q (w 0x75c080842101b2 0xf9405980d3012e 0x4401180130252 0x4405983e50482) (w 0x4e00980070252 0x59c2bf40238016 0x126c158845b016a 0x46418382fd060a)) (q (w 0xfc0eb809506f6 0x10241c5826f0686 0x4c1f2843b04ae 0x4a407a82470772) (w 0x8c01e84190eb6 0x2641da82568053 0xa415a8047022a 0x106401180f50eb6)))) (q (q (q (w 0x1b2011c07b0252 0xa61cc85ad07ca 0xe64014841901e1 0x5ec01940238046) (w 0x240a014c06900d6 0x173c47b80dd031a 0x2d41ec82ef0cea 0x25c07f82950026)) (q (w 0xce011841f0252 0x354069802b04ed 0x147c18c85dc8057 0xf4c16888f7031a) (w 0x37400980cd071a 0x8f4061406b8bb6 0x66435d82b100ca 0x107c04b804f0012))) (q (q (w 0x1ac2e7406583ae 0xcc015809d00ca 0x72414a8041090e 0x25c11c80ff009e) (w 0x8c0098129083e 0x75c004837906d2 0x1ec00883770d86 0x75c32a85b88057)) (q (w 0xac009800b025e 0x19e415d84b08057 0xae01584ae8067 0xae0158375095d) (w 0x1fc4032c0850d59 0x209c1f2806b8876 0x1ea042c129056a 0x4a421d80650fe2)))))) (q (q (q (q (q (w 0xa740c640658056 0x1961f28064812b 0x16b419f86c300d5 0xac094808500ca) (w 0x1b0c024802880cb 0x11c005404987c6 0xc0c1ae893700d2 0xc9416488610892)) (q (w 0x4a41f2843b0222 0x19401580230026 0xf9421d40698022 0x1940088069005e) (w 0x19601580230252 0x10ec017820d00f5 0x4cc01580230252 0x1961f2802380ca))) (q (q (w 0x16b415a80490045 0x4c094802b00ca 0x34c473808c8047 0x224045807f0876) (w 0x2bc32a83d503ae 0x2c1f280230252 0xc4005402b8026 0x4a41f2802b104e)) (q (w 0x75a009c0110026 0xae027843b012e 0x11c01584330861 0x4c011812901e6) (w 0x1ec257801107ca 0x50432d80668027 0xae00181688047 0x4c0948061073d)))) (q (q (q (w 0x1260cb85ce8063 0x173a027c1130bed 0x62c2e7406583ee 0x564157834e80cf) (w 0x181416985ee80d3 0xa7439c406b8bfa 0x21642e85ce80ff 0x57440f80d10049)) (q (w 0x23615c82c68117 0x1e2204cc22710d5 0x13a42988773011a 0x187c046c53d0cba) (w 0x47c166843a815f 0x4a406081a907ba 0x2ce1c185850a9e 0x87a05ac51d0e81))) (q (q (w 0x27404540bb83c6 0xa7435140c18b1e 0x2741a840c38bb6 0x5943e68156819b) (w 0x33430a84f70cba 0x18f42e780ed053a 0x185430b8212819b 0x176c061852b09ca)) (q (w 0x3042e740c381da 0x29c26b40cf80ba 0xa6414b803703da 0x14a414081c503f2) (w 0x29e07685db040a 0x1792066c0cd0bc9 0x29e2f780cd014e 0x133429b807f0bbd))))) (q (q (q (q (w 0x29e05385fc819b 0x57433681bd11b1 0x1440bb85cf04ca 0x120433a40d18b3a) (w 0x133429b807e81ab 0x30c2f2407f8bca 0x29e2fe807f014e 0xeac04e86dd0351)) (q (w 0x17d404c843d07d2 0x39c07587050026 0x16142aa854f0bde 0x17d41c1853d0ae6) (w 0x15541fc83390026 0x3b41c1858510d2 0x29c00985f50bca 0x3b401940c38bfa))) (q (q (w 0x4c2fa80a90bca 0x29c06185db0bfa 0x167401685b08067 0x2ca061c07b0252) (w 0xc442d583750a82 0xe0c2c2855507f2 0x30c07680130bea 0x29c098812f0066)) (q (w 0x10b401685b68187 0x4bc01980c30e92 0x17d2019c0a70252 0x29e0fc80a90376) (w 0x13742ad84410aa1 0x16c302831304a2 0x17bc29e856700ae 0xcc225811d0bfa)))) (q (q (q (w 0x36610c81328187 0x9fc04e808b0d29 0x14c427a85270c2a 0x1794076829d0e72) (w 0x3360668033023a 0x176a075c0330239 0x33406185e5014e 0x196438240a78bfa)) (q (w 0x12342b38477087a 0x4742f0853d0626 0x161a061c0330bba 0x336076829d08d2) (w 0x11c3ac88f10205 0x19d404581f10082 0x1060ae81dd0356 0x23da045c0cd0185))) (q (q (w 0x47404585cf012a 0x22e01980c301da 0x10b408e80410e09 0x4c094808b0bd2) (w 0xce053803300f6 0x3ac045c10b0bb5 0xfc19940338066 0xcfc1b182dd0052)) (q (w 0xdd42b7864f005a 0x3ac03d8129095e 0x64a014c0a70066 0x16c26d40339066) (w 0x173c06a8098807f 0x29e204809580ba 0x392057c0af0bb5 0x176c0e281e903da)))))))))) (q (q (q (q (q (w 0x155c34c84548187 0x7ec1a28259101a 0x7ba066c39703ca 0x106405340d58f62) (w 0x33c06e80df0b92 0x29e01485ef0bca 0x11cc05380af0bc9 0x1d0c0218446814f)) (q (w 0x2242021c397082a 0x1d8444781c7027e 0x2c1918161067a 0xe5c28180cd0f4a) (w 0x10c0c480af8336 0xe5c01480cd0a06 0x120c1604043814e 0x29e1cb83c90722))) (q (q (w 0x17bc02180c30bc9 0x1b24331835e8087 0xa4021832701aa 0x1f2404a84648087) (w 0x4a42cf84510876 0x4b42e484190262 0xa4021801308d6 0x2c05881c2812b)) (q (w 0x10ec1bc81d70726 0x4402140b18dd6 0x10643ad80b08187 0x172409480950186) (w 0x10c009846b025a 0x23f425840958052 0x107431180d28163 0xe4c0c0800b0042)))) (q (q (q (w 0x10ec1bc81d7012e 0x2c420c875b0dd6 0x176c05484af0bca 0x17242fa8129012a) (w 0x10c009846b025a 0xc9c06a40958052 0x4b42e48419012a 0x10a04ac0290086)) (q (w 0x7dc3584097895e 0x25c0eb843b0952 0x4a405780a70016 0x106423a875b0026) (w 0xa4021812d0b92 0x40204bc095072e 0x25c312879f0722 0x4b42e48419012a))) (q (q (w 0x6aa021c0430052 0x15ea022c675008a 0x14c406f829b049a 0xedc2a2409589d2) (w 0x1ce204bc415082e 0x13a429884190786 0x3740228408814f 0x240a022c15d0182)) (q (w 0x29c02285cf0c3e 0xaf2022c0290086 0x240c090805d0856 0x4a402085aa814f) (w 0x1412020c07b0026 0x14f42b3805d03a6 0x4c402085cf014e 0x1c4a057c043008a))))) (q (w 0x29c0a380af087a 0x4c09880410b9e 0xfb2022c043008a 0x1bac49e82dd0726) (w 0x1ca421d87bf075e 0x29e20c80d90ac6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312457154427036184838297629319208),(1,963884132261617799),(8,1245217),(9,1761313),(12,14161666199),(17,54710313525159134074339462),(18,101716906598566),(19,6752269527285920596103),(20,15503933626),(21,8634040110628063273095),(22,932333094333259921),(23,995415378846400626),(24,65894242384129611611045921),(25,32038231518424478720802822),(28,35062759883935824722051090),(29,6368939076971017257972522568499240),(30,14698537099),(31,222656406372362),(32,70730683680988008282333200),(33,15772475578),(34,127007418958007),(36,102815948431406),(37,127008023109785),(38,32989308600349),(39,569518308734706944349917413398),(47,2877899250978227568646),(48,7859263322892843270280),(49,5903665252851260727437),(50,127008760717358),(51,129205166882862),(52,6899870505871676227698),(53,1053962173397491799),(54,972895731106128019),(58,34456525938062699905761286),(61,1277985),(62,116560246309013),(63,127006076756000),(65,8338914727845095194738),(66,1058470170803527726),(67,113812004266154),(69,15704998070),(70,4243228550952982528032),(71,10183021592041931055122),(73,481917597869359121),(74,32439284269085),(75,1040453024656056434),(76,8523413677836462317683),(79,10200997911),(80,117659959230487),(83,4685796233537656261597418858193011),(85,5800994477726347653479185850236946),(89,7674363498653939187745),(90,57494912166266088324436146942078353434),(91,7932924208295196278922),(93,8782565626846194613513293222199328),(94,990910679170097297),(95,986406530055790790),(99,932333094064758919),(100,1058448728715903022),(101,9664167968),(104,8523233532199482318906),(109,954878582408495218),(113,846853145309220564801958363154),(115,12766687180113188610067),(116,792299458421976331781299970054),(127,544759510679549847462585991314),(128,14228791503),(133,15704997943),(134,8486470661086043594866),(137,34458186293667916167774230),(141,247724370401951767),(142,129208120197234),(147,157232310468630),(149,1288059731944095769),(157,1657522581810946093),(158,222104838832168),(164,3758481440),(166,164380478373928),(167,102816485187731),(169,788223404620783751),(171,172629432950834),(178,409860005442093078),(182,1950154857059385376),(183,1612345298024603689),(184,124257364500594),(185,102816619053134),(190,127007485648942),(191,11140472878),(193,1908873),(194,8338910223695779127410),(198,481918149437284378),(199,1035930730847658123),(200,17531121683048928624328710),(202,10994750418568285085706),(206,63229100089386),(210,1035941176207073319),(211,1017931725836279922),(212,47834259308566),(214,1392689),(219,34760565381070958293868591),(220,12415631392),(223,2213875024315052933142),(224,8782565635006407006921444038983686),(229,1017931727379685490),(236,8523238035801391882410),(237,1058466873409724530),(255,100061396860954),(257,1359921),(260,1040455773166624883),(261,4317051569788667977746),(264,968375087236817043),(267,102816485367922),(270,102816619585650),(272,102816350888050),(273,120410416037963),(274,950359589014364275),(278,103367400792108542871592982),(280,1842031074755280928),(281,114852159207477920639057992),(282,115461137539186),(283,7181402172),(285,1017933926738862194),(291,990912328974418034),(294,2213875032562933694490),(299,1053963273782313099),(304,129204898619527),(312,2103172047373022330904),(313,8338914727844826472562),(314,8634062628076712550547),(317,13892722763),(325,282267558142474281625288245266),(335,12683968544),(336,172627285393437),(337,113259898593313),(339,102816082641050),(345,108205613165563493527380038),(346,10201727009),(351,111225160360664306899353644),(361,517972787127312463),(363,1053968770870689906),(364,12027736552154121953286),(365,1053962173465280683),(367,842274846687944858),(376,117659958247450),(377,202317387866183),(378,119857237680263),(379,6936818044912748806259),(381,121510330515570),(390,1010262439420710375717817466898),(394,120410953375858),(395,4026990624),(397,134155586650226),(398,483345),(400,8117288054694178029595),(408,8634062630277010899082),(413,134155586912370),(416,1630361895557636173),(418,1017933926738837618),(420,6751778579394756608026),(421,12618554794363857715222),(423,6936818041063652671602),(428,129205167063086),(429,1504246261309063238),(432,1058470169796796570),(437,224306009874511),(440,124258908258418),(447,3357699280217888645196),(450,134154512908402),(454,118211795902578),(455,968387733029568659),(456,120410819158130),(461,118211661160562),(462,120410684416114),(464,896319142465953906),(465,842271545871089778),(468,6936818041062914310258),(473,124259109585010),(475,121510733488343),(476,15705333875),(477,986406529451376754),(481,12483526717),(482,103371644007166285533864018),(483,15436898419),(485,1540278906820018198),(501,481935193209544730),(507,8670956121169920614514),(508,1558295504352788506),(509,3221487645),(511,124259042738290),(514,120407060594763),(528,7969808679346279465096),(530,1053928081825964123),(532,103366643605651),(535,70729761325728686972256298),(538,1288061931168702486),(539,202317387923503),(555,124259646742642),(561,1040455773166362759),(567,8523220017003292156018),(570,990912325082046578),(578,968391028141899890),(584,129204361732241),(585,8634112154473641828406),(586,71031291772857637833588850),(592,65894464024291018871464051),(593,6899902034917157068915),(595,119853948723275),(597,63779392602162),(599,1179681),(601,6936818041062712983666),(602,124256894992498),(604,986407080079450226),(610,1099002568590942322),(612,6567554351181762887706),(613,846779546565165170),(614,432),(615,213856219643910),(616,842274297670320242),(622,224851335921670),(623,986407080079573106),(624,986406526230118514),(625,3481969),(626,3514655),(627,3547451),(628,413),(629,129207314800785),(630,8338910223695174844530),(632,1053968764360015914),(634,3383583),(636,986405980031524979),(637,1044962121572802695),(638,3547423),(642,13356496664934795034666),(643,26391433527334),(645,3318087),(647,968388832742522994),(649,3481903),(650,3547439),(651,569518312461471699435135221875),(653,1017916332404957298),(654,1288077325875019802),(656,2066283055127843782678),(657,3547447),(658,8080642278820318175346),(660,32989308665882),(663,124255217016946),(666,129361814882669232803545114),(667,3547457),(668,420),(669,990912328974811250),(670,416),(671,224306009833544),(673,972895730300936330),(675,3514703),(677,70730056608798486438461555),(678,579422134970316159343226077299),(679,3514711),(682,3514715),(684,1058466323049701515),(686,3449191),(687,3481959),(690,842269349062525062),(691,3416427),(692,3481963),(693,8523413689382475022474),(695,127007553347719),(696,6899902032168378056819),(698,3449203),(699,100065759068192),(700,8523287577596651708530),(702,70730646877534465519370282),(704,8633918497494601515146),(706,428),(707,32989308600346),(708,4026925088),(710,424),(711,2147696662),(712,13356483137095965966443),(713,1053958323832209555),(716,120410617634973),(730,126456051392551),(741,7453326878971850571822),(742,14698537165),(745,1179695),(755,104580127140965141401460814),(769,968376736571383955),(778,1288079525166710806),(783,3959808032),(793,129205167055014),(795,11142297321521979711530),(797,175925618925600),(802,1040450275608043655),(807,13893157009),(811,4026916896),(812,127008761110703),(814,3416379),(816,102814874558598),(821,3416445),(830,102816149790859),(833,118211460325511),(835,102816753819802),(837,16443408573),(839,467996951341241270804879163528),(841,10201014327),(842,128655344123947),(844,129207784136843),(848,12685009069),(862,534854175943384603354314457224),(866,118211392749703),(869,7785504828),(873,100617260679225),(880,1396163716999208998),(881,1288077324331466777),(885,14564294809),(892,11812552750),(893,1058470169796755610),(896,1540347076876484630),(901,118761685926023),(909,129207784661199),(911,116010826260627),(913,986407629835854027),(918,129206576603275),(919,129206576603341),(923,1058466323251216591),(932,119857237147681),(933,190221619183645),(937,222105442877480),(949,842272098311438490),(950,3758489632),(953,3959816224),(955,11878760480),(958,824256598410469415),(962,1540294300318351379),(964,175925820325920),(965,175925820260384),(967,842273746773524627),(968,968376736504135827),(973,120410416431258),(975,129207314809039),(982,175925014822941),(993,114363102470279),(994,129207314800794),(1004,6936818045462168944774),(1005,208922041286716),(1007,118210788794518),(1012,199018785882154),(1014,1711543786435682336),(1015,222657211752454),(1016,14832697501),(1018,102816485294234),(1021,1035927981598785670),(1022,109413152407687),(1025,1053962173465280650),(1026,71032730812578761746538634),(1032,8486470663288824971398),(1035,6125438744705404038538038238920710),(1042,6899911046515867697290),(1047,8671005645374336917638),(1048,1540279456911474743),(1050,851283145722814619),(1063,842273747645841542),(1065,968374537145409671),(1068,96768768680071),(1069,127005338452103),(1071,1058448728514551943),(1073,127005405601927),(1076,517964540790104090),(1079,12765664862997775466522),(1080,15638143144),(1088,65289927187896921448718471),(1089,129204428857483),(1090,15637799081),(1091,1053962173465305226),(1094,70730646931632093517660294),(1097,129207784317098),(1098,1058472370632253579),(1099,13355924648408021327914),(1101,166029410254886),(1104,842273747646120104),(1105,128650578813027),(1108,990912328102273181),(1109,10469728283),(1113,127008761045158),(1114,100617059377297),(1115,968375087236792467),(1122,175925887361056),(1124,118207768879242),(1129,129207784399023),(1130,747805852612901954708832616486),(1135,8634058125025498710151),(1136,70730646931628243549544618),(1140,27179474962),(1142,55617339620464475131740192),(1146,11812519982),(1149,1687599),(1150,12215058489),(1152,7416487435122425118868),(1164,101717040857265),(1165,128656685768782),(1169,14631256091),(1171,465519862336850895076083253388),(1172,69521167673662056447795350),(1178,1179727),(1179,1687696),(1186,118211393020039),(1191,1441251946517626912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x29a057c61f01a1 0xf0c0578375026e 0x2642e780290cae 0x2be02180450772) (w 0x169a053c129014d 0xda41ba8437091a 0x1ec09880a70163 0x173c274856d0772)) (q (w 0x10c1dc80af0132 0x2a04cc0450052 0x15b42e780b10ade 0x106423a84e90082) (w 0x1fc03d8131007a 0x10c01480450132 0xa4021808a8053 0x106391853a8053))) (q (q (w 0x132021c8b30b9d 0x81c01940458536 0x73c0d78037001e 0x139402284350542) (w 0xce26684e70b0a 0x17f402d84eb0bdd 0x17d437180ed01d2 0x9b401d81fd116e)) (q (w 0x139c27485310bca 0xc5c132816b099a 0x784441800b08e6 0xc8201dc5cf04c2) (w 0x1fb40318529081a 0x9c405680910402 0x220c005803b0b72 0x17242ed813704c2)))) (q (q (q (w 0x173c2398033011a 0x14c418e85ab0c3e 0x5ac0f084e90b06 0x1dcc0f4829d062e) (w 0xbcc22740338bca 0xd0425e853f08ce 0x10fc11b86cb0462 0x5ac0198605091a)) (q (w 0x1394271855f0ad2 0x16142c68773062e 0xa430085e5053a 0xee09281128067) (w 0x8ac0f481ed0001 0x14c40ab878b118a 0x6fc27b84f50cba 0x3b414e81650c2a))) (q (q (w 0x8fc09b80fe8003 0x1d2c47685c9047a 0x68c0a2837d035a 0x2c45a88110aaa) (w 0x173c13084910a6a 0x404e810d00ba 0xa412480530b56 0x17f4076829d08e6)) (q (w 0xcc1ab802f0bca 0x176c1268316805f 0xc7c1c7800a808b 0x251428783630656) (w 0xbc2f78001013a 0x114124803308e6 0x179414e85fd01da 0x5ac052828a8003))))) (q (q (q (q (w 0x163c2c38529062e 0x4017c5f50ee6 0xa7407680450492 0x601985e50bfa) (w 0x17f2026c349062d 0xa74026806381da 0x2ac2ea404d8bca 0x1c401b800f00be)) (q (w 0x14a42c3818d049a 0x31403180930b1e 0x179414e878911fa 0x18142c284e50782) (w 0x13400084e90a62 0x17e28e85da8003 0x42fa85e500c6 0x6026858509ca))) (q (q (w 0x2c20d832d05ad 0xeec12380b90b92 0x37418a852509c2 0x173c34a80ba809b) (w 0xf4193800b0056 0x11d4204803b0bde 0xfbc30085c90832 0x1dcc2fa80dd0492)) (q (w 0xa7406f804d099a 0x179400080330052 0x12ec3ed81da8057 0x7f41a28385088a) (w 0xc5432e866b04fa 0x1361ab89288077 0xedc02680410bdd 0x49c132809d09be)))) (q (q (q (w 0xec29984f70f12 0xac0178315053a 0xa412485e5053a 0x1382015c0010066) (w 0x172406e83f71192 0x20c04a824d088a 0xbe14e83170bb6 0x44c2f787c50215)) (q (w 0xfbc30085db0152 0xc5c47e802f0bea 0xa401585e5053a 0x11406e80330002) (w 0x601585e5053a 0x17f42f781230459 0x16142a785f50c02 0xa4000802b8026))) (q (q (w 0xce0908000805f 0x17f42d5827b10dd 0x4c2c285550bea 0x4098802f0066) (w 0xce0148600805f 0xb541fc837f06b5 0x122c10584c68077 0x18140d484870152)) (q (w 0xec188831307e2 0x13a42c180e705aa 0x16142aa854f0a8e 0x17ba01dc40f0822) (w 0x61c264803b005a 0xa740ab858703fa 0x179400885ab1246 0x1ec09885f50252)))))) (q (q (q (q (q (w 0x13342738033005e 0xbe2fe80010026 0x15c03c84dd0619 0xce2a7805b0796) (w 0x37408f8701080d 0xe201dc0130bea 0xe04252836b0d96 0x16c1e5805709ba)) (q (w 0x48c2c2854f0f0a 0x106416a803b0a52 0x179403d85ef053a 0xbc1f785f50c02) (w 0x400985850a9e 0xacc2ed40398052 0x7f4019809d0152 0xa7416a803b0a52))) (q (q (w 0x18042f285ef0072 0x16142a783ef0bea 0xa400985390aba 0x409685c90832) (w 0x13e43754029805e 0x4c00885ab017a 0x2a019c5c90832 0x4a400885ab018e)) (q (w 0xa401e803308ea 0x4b409885c90832 0xb12000c02f0002 0x27a014c26903da) (w 0x1ff43fd402f87ca 0x1d4129403386ce 0xd40a5805904aa 0xe627e8523024e)))) (q (q (q (w 0x173a01dc22308f5 0x6842e7404182a2 0x1360ad85ce808b 0x173a031c15f0b9d) (w 0x67c2e7407583be 0x1fe0ae85ce80f3 0x173a041c1550b9d 0x19f42e7408b83e6)) (q (w 0x24635085ce811b 0x173a049c1cd0b25 0x128c2e740958ff6 0x2960a985ce8133) (w 0x173a053c8050b9d 0x214c2e740ab8c66 0x2be44285ce815b 0x173a058c8590b9d))) (q (q (w 0x1f642e740bb8cb2 0x30e1d485ce8183 0x1602062c34f0b9d 0x118c2e740cd839a) (w 0x34643185ce819f 0x173a069c4fb0b9d 0x7342a540b7816e 0x36641285ce81ab)) (q (w 0x173a06fc3610b9d 0x20d42e740e590b6 0x3ae47085ce81d3 0x173a076c4950b9d) (w 0x11bc2e740f1831e 0x3fe46985ce81eb 0x173a081c85f0b9d 0xa9c2e7410b83b2))))) (q (q (q (q (w 0x21e04385ce821b 0x173a087c5650b9d 0x12cc2e741118b22 0x4560b685ce8227) (w 0x173a034c0690b9d 0x942e74119905e 0x47e13085ce804b 0x173a011c1cd0045)) (q (w 0x4c2fa40338066 0x48e0a380748243 0x452093c14711e9 0x74c12a411584d6) (w 0x48e0918254825f 0xafa099c39d06e1 0x205a09fc48d0552 0x15b415f41418146))) (q (q (w 0x195c27482670552 0x1be20a1c1e70292 0x1df444d41519126 0x8bc09f41538292) (w 0x55613c8000827f 0xca08cc1190001 0x5cc0008045064e 0xd5c1938085078e)) (q (w 0xf1c07f40338002 0x19c00040858002 0x3fe0ce860080cf 0xa4c04c82250661) (w 0xea0abc0010fea 0xee2c68569091a 0x20acc20f0001 0x85c000415b842a)))) (q (q (q (w 0x57e156800082bb 0x2022c0450001 0x3ec00041618746 0x3e607c800081f7) (w 0x207bc0f70001 0xa1400041638512 0x3ce079800082cb 0x2077c0ef0001)) (q (w 0xa440004167851a 0x5b6147800082d3 0x20bac2930001 0x1240004177843a) (w 0x1e603c80008093 0x20c0c2210001 0xa0c00041898436 0x63615780008317))) (q (q (w 0x20c7c2870001 0x24c000408d811a 0x64e37d80008127 0x64204cc0990001) (w 0x29c000419182aa 0x2ae0558000814f 0x20cbc78f0001 0x228400041998d0e)) (q (w 0x67e2ac80008337 0x20d0c5cb0001 0x132c00041a38852 0x6b626880008357) (w 0x20d7c15511a9 0x180c000414f829e 0x6f628d80008377 0x2060c0c10001))))))) (q (q (q (q (q (q (w 0x30c00041bf8cc2 0x31606280008187 0x20e1c76b0001 0x35400040cd819a) (w 0x716454800081ab 0x20e3c7910001 0xbdc00040d981b2 0x32606480008393)) (q (w 0x206fc0df0001 0xd6400041cd84ea 0x5ce0b98000839f 0x2074c0e90001) (w 0x15c400041d585be 0x7661d0800083af 0x20edc5790001 0x3b400041a7834e))) (q (q (w 0x3c6078800081db 0x20c2c1850001 0x40c00040038006 0x5c60b880008207) (w 0x2085c10b0001 0x21c000410d821a 0x43e0878000810f 0x20cac1550329)) (q (w 0x166400041138226 0x77e427800083bb 0x702000c0690001 0x55401c406982aa) (w 0x1cc24984ac8073 0x4ca038c0a300e2 0x1812039c10f02c2 0x22c05841338fd2)))) (q (q (q (w 0x9cc0e5800a82ab 0x115c12b41c1862a 0x131418a81c10982 0x251400141c18476) (w 0x796026807483c7 0x18020bfc17f0b11 0x1ddc07441eb9146 0x3a60b38175052a)) (q (w 0x6ee0e381d50375 0x150a0e3c8df11e9 0x175a0f6c01d0942 0xa540b441ef833a) (w 0x43c0d3888c82d3 0x17bc253860483e3 0x1b1408741f38266 0x1a6405341f5834e))) (q (q (w 0x1d400281ec83ef 0x163c2fa809d0a2e 0x155426684fd016a 0x51c05541ed8b0a) (w 0x7dc04c80a683f3 0x29e00e80aa8133 0xf620fdc91b0af9 0x13c2f440a7814e)) (q (w 0x2661e38098809f 0x512100c0b10189 0x1812102c15f031a 0x81e0c3803b8076) (w 0x75a04ac0950066 0xcc04a8007040e 0x43c1cc8330812b 0x3fc30241d7808a))))) (q (q (q (q (w 0x82e0c38045040f 0xf1c10580df02ad 0x1f0c1674095812a 0xe4420340df8202) (w 0x173406f4157882a 0xcc086844500e6 0x3b2019c157007a 0x1c2c1ff8445033e)) (q (w 0x55c18a8247076e 0x43403c807281bf 0x1ce04a8067088a 0x5b4076c68b0635) (w 0x254033844502ae 0x10242068232833f 0x1274188833705f2 0x18141e2848d08f6))) (q (q (w 0x15b42c1854f0ad2 0x78427485850b1a 0x67c0ae81450162 0x1240c3833106fa) (w 0x17d40338073000a 0x43404a803301be 0x19c0c38206800b 0x17dc0ce85f880e7)) (q (w 0x17d4050834a8163 0x1ce039810c8143 0x7c20cfc1a1085d 0x114222807900e6) (w 0xfcc09941a1800a 0x1dc26e854901c6 0x2a428e81a9006a 0x15a42c2854f09ca)))) (q (q (q (w 0xb9c2fa85db0b1a 0x68400682db05a2 0x114002818700e6 0x1a402d85ee806b) (w 0x175202dc1270152 0x17d402d8069833e 0xcd40c3810f034e 0x3b2071c079008a)) (q (w 0xe3410081278316 0x133401a80e30396 0x140398045088a 0x17d402d84cc81c7) (w 0x61c03980e300d2 0x1140028035066a 0xa7c089405b80f2 0x35c09a807c80d3))) (q (q (w 0x253c1f288c91102 0x3140b6817b02f2 0x1e40e5838d024e 0x99c3a9407d83c2) (w 0x1fbc01482c30eda 0x17d4054851d009e 0x176c034800d00fa 0x139401a805b03c2)) (q (w 0x1427485850a62 0x434022844500e6 0xd60f785d8801b 0xf9417380bf07ad) (w 0x27428e809f0bea 0x13e2c284e50b1e 0x16e2d3819d0b49 0x4e435e80610e15)))))) (q (q (q (q (q (w 0x27c1f2805b0042 0x17d42c78053013a 0x139401a81fb0a3a 0xf1c0a840218b0a) (w 0x186105808680b7 0x1f7c21080170015 0xf9449b8139056e 0x27428e809f0bea)) (q (w 0x23a034c5db0122 0x176c08381050256 0x64427781b10366 0x2c0108037099e) (w 0x3c03481c90452 0x3ec06e858f00e2 0x139427484f301f2 0x18429c85750b0a))) (q (q (w 0x3dc2e4820b00b6 0x2140754021801a 0x7b201bc0210416 0x2d42fa83d50112) (w 0x2742c2855509ca 0xf9406e80990b1e 0x176c2c785f5013e 0x82c00680dd016a)) (q (w 0x2642c2855509ca 0x21a010c021006e 0x37402f4037808a 0x2740fa405b8bea) (w 0x111406e858f00b6 0x34010858509ca 0x13c2ed405b806e 0x78414f816702c2)))) (q (q (q (w 0x8400680dd0df2 0xdc075805b01e2 0x7e4290403780b6 0x176c1f288fd013e) (w 0x37408c8103014e 0x3406e82f1001a 0x5600a80aa809f 0x16e2fa80dd03fd)) (q (w 0x8402784450382 0x108425a405f801a 0xf943ef8135002e 0x176c2c7809d013e) (w 0x3740d380fd021e 0x1114178816300f2 0x374027805f0042 0x3b40b34017801a))) (q (q (w 0x30c00e807480c3 0x240448c86f8803b 0x7417a809b05de 0x1214030815d02ca) (w 0x2742ed809f0fbe 0x5c00680dd0b1e 0x11140d3803700be 0x3741788021009e)) (q (w 0x3dc03d400d801a 0x23f43478166802f 0x95437081fd04ca 0x133429180ab028e) (w 0x48409480a9008a 0x6fc00a81030bb6 0x56006806700f6 0x181407f8187010d))))) (q (q (q (q (w 0xefc1ff401d802a 0xad401881170676 0x5ec045801b0fe2 0x71c0a28803110e) (w 0x13b4005815d0316 0xcc024807b02e2 0x11140098129021a 0x7400680f1002a)) (q (w 0x13b40b180ea8037 0x6c03d80f701de 0x11140068013003a 0xb4c058401b802a) (w 0x76090860503f6 0x25400a801b001a 0x840c3810c8043 0xae00b802a8043))) (q (q (w 0x6e00d800d0042 0x12408781550289 0x574257810d0043 0x4c002817109da) (w 0x6c00a8445001a 0x7f40b18122800b 0x133429180a909da 0x1403d80f701de)) (q (w 0x176c00a84450036 0x1600680130242 0x21a443783130849 0xd5c0428172801b) (w 0x3ec0054015800a 0x1408f80f90037 0x1ddc0e7403180ce 0x6fc0d5807b052a)))) (q (q (q (w 0x47c01881f7078e 0x19c00a8045000a 0x640dc825a802b 0xa5410281dd0082) (w 0x78c01e81df0182 0xc442784031800a 0x70c0cc871f0816 0x77c0ba810f030e)) (q (w 0xd5c0b981e3007a 0xc600a8031000a 0x7740208019032d 0x43c018807b040a) (w 0xf406081df02ea 0x97200cc00503c6 0x514046804103be 0xc5c2c4826503c2))) (q (q (w 0x78c14a815f031a 0xc600281e30182 0xce0f180791119 0x70c08782111119) (w 0x78404681df02ea 0xa5418b858904ca 0x6400a81e30182 0xca018c031000a)) (q (w 0x64018810d0026 0x12b200cc005002a 0x2b41be81fd03d6 0x15d403c81d70662) (w 0x43400280df0a72 0x1c7c0ea82628063 0x1408781df039a 0x5403c83310092)))))))) (q (q (q (q (q (q (q (w 0x15340de40338032 0x1403c8033000e 0x5400c8031088a 0x1b4c18b4007821a) (w 0x56401280d88063 0x1402680ad0172 0xcc0dd810e8067 0xce00280790092)) (q (w 0x8a401bc03f0279 0x1040b581e9028a 0x15c01883170b12 0xa540c381fb0092) (w 0x11140c28187003a 0x4840268030803b 0x7403780e7021e 0x7ec058816d052a))) (q (q (w 0x61c2c285550a9e 0xcc2228005030a 0x7600a8019000e 0x66c0ef81550b55) (w 0x6140fd8053003a 0x61c02480790066 0x1400a8019088a 0x163a003c10d000e)) (q (w 0x14bc005400f801e 0x1114002820b037a 0x660038079002a 0x9c15a401d81d2) (w 0x6340a2800b014a 0x4a4002810902be 0x59c00380f301de 0x6400e812d0b92)))) (q (q (q (w 0x9e00c8086803b 0x179c00683eb0be5 0x3cc2e485170bfa 0x2740f281df01f6) (w 0x155400c80dd0b1e 0x9c00381890b0a 0xac0028015003a 0x182003c007004e)) (q (w 0x1400381770766 0x1600c8015088a 0x17f2003c0c90075 0x163c09c802d1156) (w 0x2842ed80cb0152 0x17d414a82db05a2 0x153c1dc80050412 0x1c064816d0b0a))) (q (q (w 0x20c0214007830e 0x140a7800d828a 0x32403d83b90092 0x2bc2384007800e) (w 0xba41b2845f060e 0x1c087801580c6 0x1e06480050772 0x660ab839d01b5)) (q (w 0x760bf845905b5 0x5b40b882950192 0x23d404584ae804f 0x1ec000802b8106) (w 0x5f40878019004e 0x6002800702da 0x14003c065021d 0x9e06480198772))))) (q (q (q (q (w 0x99c0f48057006d 0xc5c2c485ef02d6 0x1bc00082950bb6 0x1ea013c16d004e) (w 0x7cc0648133080a 0x3242c68569030e 0x342013c001004e 0xcc2018c58903c2)) (q (w 0xc408781f3073a 0x1e40c3858d0ad2 0x140b682950192 0x512000c001004e) (w 0x5b403d815f0056 0x5d400080050092 0x6602280188003 0x1400c815b0019))) (q (q (w 0x402283b90092 0x15a449a8504801b 0x194010843d0b1a 0x5840ae818102fa) (w 0x61c0228079001a 0x60868001000a 0x17542dd80e107d5 0x21a2006c5d90ba2)) (q (w 0x82417840198826 0x37402283b9000a 0x3e400340218002 0x4003c3b9000a) (w 0xbc2c74027808a 0x20404483d50bb6 0x37400280cf021e 0xae02283b90002)))) (q (q (q (w 0x9c01580b50be9 0x842c284e50aaa 0x86022800101ba 0x3bc2e480190e91) (w 0x1400a810f01f2 0x48402283b901ba 0x1ac0228006802b 0x40108121002a)) (q (w 0xaac00e4007808a 0x3e429785c9008a 0x63c0be810f0186 0x5600280070002) (w 0x12e406980af10e1 0x163c04e801e8033 0x3e400c810e803b 0x60c00e4019800a))) (q (q (w 0x7603180d305d6 0x16e426681150019 0xf541ed845907ca 0x30c29780810112) (w 0x37400c801d021e 0x140228001031e 0x402d8007002a 0x5f4061807a801b)) (q (w 0x12340884015800a 0x225c30240198bf2 0x13b421e85050032 0x63c0c380ef0186) (w 0x16342b48013000a 0x63c00a804502c6 0x3403d8001002e 0x3637c8007800e)))))) (q (q (q (q (q (w 0x172400681e107f5 0x1c0728001037e 0x3940df400d800a 0x14000800d00f6) (w 0x2ac1dc4001800e 0x1400080bb00fe 0x6b40cc8024800f 0x5c3b6400d80fe)) (q (w 0x8d423882cb073e 0x9410181db08c2 0x3407a800b03b2 0x42c1328079016e) (w 0x1fc0038177035a 0x1a0a000c0050002 0xf1c0c9400586ea 0x3647d8000800f))) (q (q (w 0x226a00ac1a51135 0x42c685130b6a 0x5a432b4017830e 0x174a00cc0170002) (w 0x4a40008011005a 0x18040db85ee803b 0x1c2e48605003a 0x6409085db025a)) (q (w 0x6ba003c001002e 0x65200bc1b1029a 0x4f200cc1b5029a 0x163c15485f70fde) (w 0x18dc00a811b0e36 0x14c401486570a0e 0x79c02c814904ce 0x562c6851309d2)))) (q (q (q (w 0x226a00ec13f0bfd 0x195c31d8269002e 0x14440d7401783ce 0xa41528018803f) (w 0x11cc32b8143002a 0x7a00ac4e90a62 0x195c47482a903ce 0x28c2c6851308e6)) (q (w 0x40a580dd0b1e 0x1c1e38055002a 0x205a00ac5db0002 0x79c0148267049e) (w 0x14c400cc63b118a 0x3c2c6851309d2 0x1c406e858f0002 0x15d400380dd0b1e))) (q (q (w 0x205a00fc0150a72 0x79c0e9816f045e 0x14c401a863b0cae 0x1574266851509d2) (w 0x1c42eb84930a72 0x15d400f858f001e 0x1c00a80dd0a72 0x28c00c400f8002)) (q (w 0x13a429880590b1e 0x4f200ac4cd0a2a 0x1fbc00cc5610276 0x860e88252803f) (w 0x20c2012c2d10c9d 0x23a41c3878505b2 0x153c2b680190a16 0x1614274826904ce))))) (q (q (q (q (w 0x6602c81490cae 0x13342bb85230041 0x1dc25540218d26 0x4f400b88e90496) (w 0x123c13482670986 0x52432b85370a2a 0x112c26680150286 0x5e0008473001e)) (q (w 0x112c02e891b0285 0x5e00b8001001e 0x5c000804b0041 0xd5c00c4021801e) (w 0x49401085f50002 0x5c2258001002a 0x4bc23d400f801e 0x1e6c066831103fa))) (q (q (w 0x13342918001007a 0x176a00bc53d0ace 0x174000400f801e 0xf40ef80cc8033) (w 0x68c0a940218002 0xa540b381870016 0x9e0ef80010cae 0x11c0168023124d)) (q (w 0x3cc0048001026e 0x1eb42e485d3004e 0x145429b8657052a 0x3c0068001099a) (w 0x26007800d03c6 0xb2c2b5400f80f6 0xc9c1dc80d50126 0x3c0ee8419038a)))) (q (q (q (w 0xf400480130002 0xc0104023801a 0x1c6c00780f7000e 0x240098023078e) (w 0x940594003801a 0x1442d5812106ea 0x2400680010bfa 0x640b940038006)) (q (w 0x9ac2e840078006 0xe426640098b66 0x4e0a48000801f 0x400c80090291) (w 0x2600380010546 0x660018097048d 0xd5c0b988fd0025 0x2600880030012))) (q (q (w 0x3e001800f0001 0x1cda005c72d0015 0x343cf81010722 0xe6c03640118006) (w 0x2a009c0030012 0xf940098375000a 0x3400085d30012 0xbec0168422800b)) (q (w 0x1cbc0b086eb017a 0x4e41ba8895018e 0x174c001811d0012 0x14008800d0002) (w 0x52c0a0800e8007 0x15b42898059003a 0x13a42c6826904ce 0x40f381490cae))))))) (q (q (w 0x16400f8014800b 0x52401485fd04ce 0x15b429886570896 0x62000c00109d2) (w 0xf9432280130036 0x123400b400b8012 0x2a428e800d01ba 0xc302858509ca)) (q (w 0x400585f50bb6 0xc00240018bb6 0x32000c5db0002 0x4094807b005a) (w 0x409885ab0012 0xe 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h55 h56 h59 h60 h61 h62 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3979 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1242,Z2311,(R (R Z4156 u60 60) u124 124)⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),Z2745,(R u65 Z443 65)⟩,⟨(R Z668 u79 79),(R u98 Z1828 98),Z3489,(R Z668 u79 79)⟩,⟨(R u82 Z1011 82),Z2067,Z3868,(R u82 Z1011 82)⟩⟩,⟨⟨Z172,Z1280,(R u112 Z2370 112),Z172⟩,⟨(R u15 Z519 15),(R u62 Z1510 62),Z2912,(R u15 Z519 15)⟩,⟨(R u15 (R u7 Z726 7) 15),Z1882,Z3578,(R u15 (R u7 Z726 7) 15)⟩,⟨Z1064,(R Z2114 u97 97),Z3907,Z1064⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u65 Z237 65)⟩,⟨(R Z563 u79 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R (R Z3017 u114 114) u124 124) u126 126),(R Z563 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z3649,(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),Z2170,Z3951,(R u82 Z1113 82)⟩⟩,⟨⟨Z379,(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z379⟩,⟨(R u15 Z622 15),Z1780,Z3333,(R u15 Z622 15)⟩,⟨Z963,(R (R Z2006 u71 71) u111 111),Z3799,Z963⟩,⟨Z1182,Z2253,Z4060,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1256 u17 17),(R (R Z2326 u111 111) u125 125),(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z1490,(R (R Z2752 u119 119) u125 125),(R u65 Z450 65)⟩,⟨Z703,(R u98 Z1838 98),Z3496,Z703⟩,⟨Z1027,(R Z2089 u33 33),Z3880,Z1027⟩⟩,⟨⟨Z176,Z1288,(R u63 (R u15 Z2398 15) 63),Z176⟩,⟨(R u15 Z531 15),(R u62 (R u32 Z1515 32) 62),(R (R Z2934 u59 59) u61 61),(R u15 Z531 15)⟩,⟨Z777,Z1893,Z3591,Z777⟩,⟨(R Z1072 u81 81),(R u34 Z2131 34),Z3915,(R Z1072 u81 81)⟩⟩,⟨⟨Z288,Z1341,(R (R (R Z2539 u81 81) u97 97) u114 114),Z288⟩,⟨Z599,(R u98 Z1735 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z599⟩,⟨Z924,(R u98 Z1938 98),Z3706,Z924⟩,⟨(R u82 Z1120 82),(R Z2195 u59 59),(R (R Z3959 u60 60) u124 124),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z401 u71 71),(R u32 Z1399 32),(R (R Z2671 u50 50) u60 60),(R Z401 u71 71)⟩,⟨(R u15 Z632 15),Z1791,Z3341,(R u15 Z632 15)⟩,⟨(R u18 Z972 18),Z2011,Z3806,(R u18 Z972 18)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u112 Z2262 112),Z4104,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1264,(R u62 Z2337 62),(R u7 (R u1 Z100 1) 7)⟩,⟨Z486,(R (R Z1497 u95 95) u125 125),Z2789,Z486⟩,⟨Z716,Z1852,Z3524,Z716⟩,⟨(R Z1044 u17 17),Z2096,Z3884,(R Z1044 u17 17)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1303 18),(R u128 (R u112 Z2473 112) 128),(R Z190 u66 66)⟩,⟨Z546,(R (R Z1548 u96 96) u126 126),Z2958,Z546⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1901 u97 97),Z3614,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3924,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R (R Z1364 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),(R u15 (R u7 Z308 7) 15)⟩,⟨Z612,Z1746,Z3318,Z612⟩,⟨Z948,(R u98 Z1949 98),Z3733,Z948⟩,⟨(R u7 Z1135 7),Z2211,Z4038,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1418 u60 60),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u1 Z420 1)⟩,⟨Z651,(R Z1796 u97 97),Z3424,Z651⟩,⟨(R u82 Z997 82),Z2041,Z3830,(R u82 Z997 82)⟩,⟨Z1211,Z2281,Z4114,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1271,(R u112 Z2359 112),(R u65 Z128 65)⟩,⟨(R Z509 u66 66),(R u32 Z1502 32),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z509 u66 66)⟩,⟨Z721,(R Z1874 u33 33),Z3559,Z721⟩,⟨Z1052,Z2103,Z3896,Z1052⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u82 Z1322 82),(R u128 (R u112 Z2481 112) 128),(R u7 (R u1 Z207 1) 7)⟩,⟨Z558,(R u32 Z1617 32),(R (R Z2964 u123 123) u125 125),Z558⟩,⟨(R u112 Z821 112),(R u34 Z1910 34),Z3620,(R u112 Z821 112)⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),(R (R Z3938 u60 60) u124 124),(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1381,Z2636,(R u15 (R u7 Z317 7) 15)⟩,⟨Z616,(R Z1769 u33 33),Z3324,Z616⟩,⟨Z952,(R u7 Z1971 7),Z3763,Z952⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z4045,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),Z1447,(R (R Z2722 u55 55) u61 61),(R u1 Z426 1)⟩,⟨Z663,(R u34 Z1810 34),Z3463,Z663⟩,⟨(R u82 Z1007 82),(R u112 Z2055 112),Z3849,(R u82 Z1007 82)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2300 u61 61),Z4128,(R (R Z1233 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1247,Z2320,Z4159⟩,⟨(R u65 Z446 65),Z1478,(R (R Z2747 u119 119) u125 125),(R u65 Z446 65)⟩,⟨(R Z670 u79 79),(R u98 Z1829 98),Z3491,(R Z670 u79 79)⟩,⟨(R u82 Z1012 82),Z2076,Z3873,(R u82 Z1012 82)⟩⟩,⟨⟨Z173,(R Z1282 u81 81),(R Z2380 u126 126),Z173⟩,⟨(R u15 Z524 15),(R u32 Z1512 32),Z2921,(R u15 Z524 15)⟩,⟨(R u15 (R u7 Z729 7) 15),Z1886,Z3579,(R u15 (R u7 Z729 7) 15)⟩,⟨Z1065,(R Z2115 u97 97),Z3908,Z1065⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),Z2525,(R u65 Z238 65)⟩,⟨(R Z564 u79 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u62 Z3195 62),(R Z564 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3665,(R u82 Z910 82)⟩,⟨(R u82 Z1114 82),Z2174,Z3955,(R u82 Z1114 82)⟩⟩,⟨⟨Z392,(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z392⟩,⟨Z628,Z1781,Z3335,Z628⟩,⟨(R Z964 u81 81),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3800,(R Z964 u81 81)⟩,⟨(R u32 Z1184 32),(R u112 Z2254 112),Z4062,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1259 u17 17),(R (R Z2328 u111 111) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),(R Z1494 u95 95),Z2753,(R u65 Z452 65)⟩,⟨Z706,(R u98 Z1839 98),Z3498,Z706⟩,⟨Z1032,Z2091,Z3881,Z1032⟩⟩,⟨⟨Z184,(R u18 Z1290 18),(R u63 Z2399 63),Z184⟩,⟨Z536,(R u62 (R u32 Z1516 32) 62),(R (R Z2935 u59 59) u61 61),Z536⟩,⟨(R u15 Z778 15),Z1894,Z3595,(R u15 Z778 15)⟩,⟨(R Z1074 u81 81),(R u34 Z2134 34),(R (R Z3916 u60 60) u124 124),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1343,Z2594,(R Z296 u66 66)⟩,⟨Z600,(R u98 Z1736 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z600⟩,⟨Z935,(R u98 Z1942 98),Z3718,Z935⟩,⟨(R u82 Z1121 82),(R Z2196 u59 59),Z4017,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z403 u71 71),(R u32 Z1400 32),(R (R (R Z2694 u114 114) u120 120) u124 124),(R Z403 u71 71)⟩,⟨(R u15 Z633 15),Z1792,Z3385,(R u15 Z633 15)⟩,⟨(R u18 Z981 18),(R u56 Z2014 56),Z3823,(R u18 Z981 18)⟩,⟨(R u32 Z1199 32),(R u112 Z2267 112),Z4108,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1265,(R u62 Z2339 62),(R u65 Z116 65)⟩,⟨Z488,(R (R Z1499 u95 95) u125 125),(R (R (R Z2800 u114 114) u120 120) u126 126),Z488⟩,⟨Z718,Z1866,Z3540,Z718⟩,⟨(R Z1046 u17 17),Z2097,Z3885,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1306 18),(R u128 (R u112 Z2475 112) 128),(R Z191 u66 66)⟩,⟨Z547,(R (R Z1549 u96 96) u126 126),(R (R Z2959 u123 123) u125 125),Z547⟩,⟨Z814,(R Z1903 u97 97),Z3615,Z814⟩,⟨(R u18 Z1082 18),(R u98 Z2151 98),Z3928,(R u18 Z1082 18)⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R (R Z1366 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),(R u15 (R u7 Z309 7) 15)⟩,⟨Z613,Z1751,Z3319,Z613⟩,⟨Z949,(R u98 Z1950 98),Z3735,Z949⟩,⟨(R u7 Z1141 7),(R (R Z2217 u111 111) u123 123),Z4039,(R u7 Z1141 7)⟩⟩,⟨⟨(R u1 Z421 1),Z1423,Z2700,(R u1 Z421 1)⟩,⟨Z652,(R u34 Z1800 34),Z3451,Z652⟩,⟨(R u82 Z998 82),(R u112 Z2042 112),Z3835,(R u82 Z998 82)⟩,⟨Z1214,Z2294,Z4119,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1273,Z2362,(R u65 Z129 65)⟩,⟨(R Z510 u66 66),(R u32 Z1503 32),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z510 u66 66)⟩,⟨Z722,(R Z1877 u33 33),Z3560,Z722⟩,⟨Z1053,Z2106,Z3900,Z1053⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),(R u112 (R Z2483 u111 111) 112),(R u1 Z211 1)⟩,⟨(R Z559 u79 79),(R u32 Z1618 32),Z2965,(R Z559 u79 79)⟩,⟨(R u18 Z890 18),(R u34 Z1911 34),Z3632,(R u18 Z890 18)⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3944,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R Z1388 u95 95),(R (R Z2641 u119 119) u123 123),(R u15 (R u7 Z318 7) 15)⟩,⟨Z617,Z1777,Z3325,Z617⟩,⟨Z960,(R Z1979 u55 55),Z3774,Z960⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2222 u111 111) u123 123),(R (R Z4048 u60 60) u124 124),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1469 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R u65 Z437 65)⟩,⟨Z664,(R u34 Z1811 34),Z3465,Z664⟩,⟨(R u82 Z1008 82),(R Z2060 u120 120),Z3854,(R u82 Z1008 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2302 u61 61),Z4130,(R (R Z1234 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,(R (R Z2323 u111 111) u125 125),(R (R Z4160 u60 60) u124 124)⟩,⟨(R u65 Z447 65),Z1479,(R (R Z2748 u119 119) u125 125),(R u65 Z447 65)⟩,⟨Z692,(R u98 Z1836 98),Z3493,Z692⟩,⟨Z1021,Z2077,Z3874,Z1021⟩⟩,⟨⟨Z174,(R Z1285 u81 81),(R u63 Z2394 63),Z174⟩,⟨(R u15 Z525 15),(R u62 (R u32 Z1513 32) 62),Z2922,(R u15 Z525 15)⟩,⟨(R u15 (R u7 Z735 7) 15),Z1887,Z3582,(R u15 (R u7 Z735 7) 15)⟩,⟨Z1069,(R Z2116 u97 97),Z3912,Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z239 65)⟩,⟨Z565,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z565⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),Z3670,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1115 82),(R Z2191 u59 59),Z3956,(R u82 Z1115 82)⟩⟩,⟨⟨Z398,Z1394,Z2647,Z398⟩,⟨(R u15 Z630 15),Z1789,Z3337,(R u15 Z630 15)⟩,⟨(R Z966 u81 81),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3801,(R Z966 u81 81)⟩,⟨(R u32 Z1187 32),(R u112 Z2256 112),(R (R Z4063 u60 60) u124 124),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨Z88,(R Z1260 u17 17),Z2329,Z88⟩,⟨Z455,(R (R Z1495 u95 95) u125 125),(R u62 (R u56 Z2755 56) 62),Z455⟩,⟨Z707,(R u98 Z1841 98),Z3517,Z707⟩,⟨Z1038,Z2093,Z3882,Z1038⟩⟩,⟨⟨Z185,(R u18 Z1297 18),(R u63 (R u15 Z2401 15) 63),Z185⟩,⟨Z541,Z1532,(R (R Z2938 u59 59) u61 61),Z541⟩,⟨(R u32 (R u15 Z780 15) 32),Z1898,Z3596,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1076,(R u34 Z2135 34),Z3918,Z1076⟩⟩,⟨⟨(R Z298 u66 66),Z1344,Z2610,(R Z298 u66 66)⟩,⟨Z606,(R u98 Z1739 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z606⟩,⟨Z936,(R u98 Z1943 98),Z3719,Z936⟩,⟨Z1129,Z2200,Z4022,Z1129⟩⟩,⟨⟨(R Z404 u71 71),(R u32 Z1406 32),(R (R (R Z2695 u114 114) u120 120) u124 124),(R Z404 u71 71)⟩,⟨(R u15 Z634 15),(R Z1794 u97 97),Z3397,(R u15 Z634 15)⟩,⟨(R u18 Z984 18),(R u56 Z2017 56),Z3826,(R u18 Z984 18)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2273 u124 124),Z4109,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1267,(R u112 Z2356 112),(R u65 Z117 65)⟩,⟨Z497,Z1500,(R (R (R Z2801 u114 114) u120 120) u126 126),Z497⟩,⟨Z719,Z1867,Z3543,Z719⟩,⟨(R Z1048 u17 17),Z2100,Z3886,(R Z1048 u17 17)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u82 Z1316 82),(R u128 (R u112 Z2477 112) 128),(R u7 (R u1 Z205 1) 7)⟩,⟨Z548,(R (R Z1550 u96 96) u126 126),(R (R Z2960 u123 123) u125 125),Z548⟩,⟨(R u112 Z816 112),(R Z1904 u97 97),Z3618,(R u112 Z816 112)⟩,⟨(R u18 Z1083 18),(R u98 Z2152 98),Z3929,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R (R Z1367 u31 31) u59 59),Z2623,(R u15 (R u7 Z314 7) 15)⟩,⟨Z614,Z1763,Z3321,Z614⟩,⟨Z950,Z1955,Z3739,Z950⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z4040,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z423 1),Z1428,Z2719,(R u1 Z423 1)⟩,⟨Z653,(R u34 Z1801 34),Z3460,Z653⟩,⟨(R u82 Z999 82),(R u112 Z2046 112),Z3837,(R u82 Z999 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2297 u61 61),(R (R Z4122 u60 60) u124 124),(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1274,Z2364,(R u65 Z130 65)⟩,⟨Z512,(R u62 (R u32 Z1504 32) 62),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z512⟩,⟨Z723,Z1880,Z3561,Z723⟩,⟨Z1058,Z2109,Z3902,Z1058⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1325 82),Z2488,(R u65 Z225 65)⟩,⟨(R Z560 u79 79),(R u32 Z1620 32),(R u62 Z2971 62),(R Z560 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1912 34),Z3639,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z3945,(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R u15 (R u7 Z320 7) 15)⟩,⟨Z618,Z1778,Z3327,Z618⟩,⟨Z961,Z1985,Z3787,Z961⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2223,Z4053,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1470 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),(R u65 Z440 65)⟩,⟨(R Z666 u79 79),(R u98 Z1826 98),Z3467,(R Z666 u79 79)⟩,⟨(R u82 Z1009 82),Z2064,Z3861,(R u82 Z1009 82)⟩,⟨Z1235,Z2307,(R (R Z4131 u60 60) u124 124),Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1254,(R (R Z2325 u111 111) u125 125),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u65 Z449 65),Z1481,(R (R Z2750 u119 119) u125 125),(R u65 Z449 65)⟩,⟨Z695,(R u98 Z1837 98),Z3495,Z695⟩,⟨Z1023,Z2080,Z3875,Z1023⟩⟩,⟨⟨Z175,(R Z1286 u81 81),(R u63 Z2396 63),Z175⟩,⟨(R u15 Z529 15),(R u32 Z1514 32),(R (R Z2933 u59 59) u61 61),(R u15 Z529 15)⟩,⟨(R (R u15 Z747 15) u31 31),Z1892,Z3589,(R (R u15 Z747 15) u31 31)⟩,⟨(R Z1070 u81 81),(R u34 Z2119 34),Z3913,(R Z1070 u81 81)⟩⟩,⟨⟨Z275,Z1337,(R (R (R Z2538 u81 81) u97 97) u114 114),Z275⟩,⟨Z575,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z575⟩,⟨Z917,(R u98 Z1937 98),Z3686,Z917⟩,⟨(R u82 Z1119 82),(R Z2193 u59 59),Z3958,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z400 u71 71),(R u32 Z1395 32),(R u56 Z2653 56),(R Z400 u71 71)⟩,⟨(R u15 Z631 15),Z1790,Z3339,(R u15 Z631 15)⟩,⟨(R Z967 u81 81),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3803,(R Z967 u81 81)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2258,Z4103,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1262,(R u62 Z2335 62),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z483 u2 2),(R (R Z1496 u95 95) u125 125),(R u62 (R u56 Z2768 56) 62),(R Z483 u2 2)⟩,⟨Z715,Z1850,Z3521,Z715⟩,⟨Z1039,Z2094,Z3883,Z1039⟩⟩,⟨⟨Z187,(R u18 Z1299 18),(R u63 (R u15 Z2402 15) 63),Z187⟩,⟨Z542,Z1534,Z2946,Z542⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z1900 u97 97),Z3613,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3923,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1349,(R (R Z2615 u55 55) u59 59),(R u15 (R u7 Z305 7) 15)⟩,⟨Z611,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3317,Z611⟩,⟨(R Z941 u17 17),(R u98 Z1948 98),Z3722,(R Z941 u17 17)⟩,⟨(R u7 Z1132 7),Z2205,(R (R Z4032 u60 60) u124 124),(R u7 Z1132 7)⟩⟩,⟨⟨Z406,(R u32 Z1411 32),(R (R Z2696 u114 114) u120 120),Z406⟩,⟨Z650,(R Z1795 u97 97),Z3412,Z650⟩,⟨(R u18 Z985 18),(R u112 Z2039 112),Z3829,(R u18 Z985 18)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2276,(R (R Z4112 u60 60) u124 124),(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1268,(R u112 Z2357 112),(R u65 Z118 65)⟩,⟨Z498,(R u32 Z1501 32),(R (R (R Z2805 u114 114) u120 120) u126 126),Z498⟩,⟨Z720,Z1872,Z3553,Z720⟩,⟨Z1051,Z2102,Z3895,Z1051⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u82 Z1319 82),(R u128 (R u112 Z2478 112) 128),(R u7 (R u1 Z206 1) 7)⟩,⟨Z554,(R (R Z1552 u96 96) u126 126),(R (R Z2961 u123 123) u125 125),Z554⟩,⟨(R u112 Z818 112),(R u34 Z1906 34),Z3619,(R u112 Z818 112)⟩,⟨(R u18 Z1087 18),(R u98 Z2154 98),Z3930,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1375,Z2630,(R u15 (R u7 Z315 7) 15)⟩,⟨Z615,Z1764,Z3323,Z615⟩,⟨Z951,Z1958,Z3756,Z951⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2220 u123 123),Z4044,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1442 u96 96) u124 124),(R (R Z2721 u55 55) u61 61),(R u1 Z424 1)⟩,⟨Z654,(R u34 Z1802 34),Z3462,Z654⟩,⟨(R u82 Z1000 82),(R u112 Z2052 112),Z3848,(R u82 Z1000 82)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z2299 u61 61),Z4127,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1277,(R u112 Z2368 112),(R Z139 u71 71)⟩,⟨(R u15 Z518 15),(R u62 Z1507 62),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u15 Z518 15)⟩,⟨(R u15 Z725 15),Z1881,Z3575,(R u15 Z725 15)⟩,⟨Z1063,(R Z2112 u97 97),Z3906,Z1063⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),Z2499,(R u65 Z227 65)⟩,⟨(R Z561 u79 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2989 u50 50) u60 60),(R Z561 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3641,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3949,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z323 7),(R (R Z1390 u95 95) u123 123),(R Z2643 u119 119),(R u7 Z323 7)⟩,⟨(R u15 Z621 15),Z1779,Z3328,(R u15 Z621 15)⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),Z3789,Z962⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u112 Z2250 112),Z4055,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1471 u31 31) u61 61),Z2736,(R u65 Z441 65)⟩,⟨(R Z667 u79 79),(R u98 Z1827 98),Z3488,(R Z667 u79 79)⟩,⟨(R u82 Z1010 82),Z2065,Z3866,(R u82 Z1010 82)⟩,⟨Z1236,Z2309,Z4153,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
