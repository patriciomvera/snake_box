import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128656685744206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 133605361377491) (lf 3449251)) (node (lf 936845490254913676) (lf 12685058197) (lf 12765570287955625001034) (lf 3260753)) (node (lf 101715094462613) (lf 1876169) (lf 1612345848116068390) (lf 3441021)) (node (lf 319523) (lf 1053962173263995018) (lf 132506990739664) (lf 15369224222))) (node (node (node (lf 13355786375) (lf 131956025983066) (lf 13355786375) (lf 13355786375)) (lf 401447) (lf 14295916693) (lf 3195173)) (node (lf 14161207443) (lf 12282290327) (lf 6241869853) (lf 3490145)) (node (lf 32437673615371) (lf 118210990497927) (lf 108807751488355205353373736) (lf 102264245534736)) (node (lf 1876141) (lf 14832738445) (lf 134156727894226) (lf 14631067738))) (node (node (node (lf 5033385995) (lf 136355146301546) (lf 5033385995) (lf 5033385995)) (lf 132503030800529) (lf 119311441748167) (lf 3408183)) (node (lf 47832447000599) (lf 103916399648939) (lf 6376087631) (lf 3359083)) (node (lf 120409073868947) (lf 14027399367) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 1035920284480454790) (lf 5436465225) (lf 1117027413064843444) (lf 119858981978166))) (node (node (lf 5301854225) (lf 133603213631667) (lf 8120901717) (lf 3547567)) (node (lf 118208171532435) (lf 1532087) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 8117414157133615939724) (lf 99739700883462732043010058) (lf 7584194637) (lf 117658213859356)) (node (lf 1400875) (lf 132505178546321) (lf 7852499005) (lf 131953878499386)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 981902380739747986) (lf 3383707)) (node (lf 1543675923) (lf 1499191) (lf 121510733439179) (lf 3359063)) (node (lf 119307280490633) (lf 125358554317000) (lf 127558852821158) (lf 3383707)) (node (lf 1368227) (lf 7315497035) (lf 1085497268139327664) (lf 133051511095326))) (node (node (node (lf 891803995751907463) (lf 15436914790) (lf 891803995751907463) (lf 891803995751907463)) (lf 401453) (lf 16443482325) (lf 3162411)) (node (lf 7748434236364146507923) (lf 136901614297241) (lf 761885) (lf 3260771)) (node (lf 87421711769747) (lf 127007486173319) (lf 136904835915977) (lf 119856431841296)) (node (lf 3691323431) (lf 44535523139655) (lf 133605831098546) (lf 15436374118))) (node (node (lf 11476885643) (lf 32439284441139) (lf 118761685926086) (lf 3522871)) (node (lf 30238650327047) (lf 846779546229620890) (lf 6375989279) (lf 3506539)) (node (lf 1286173) (lf 14564335817) (lf 130307900137643) (lf 119856968712216)) (node (lf 3288670217) (lf 7583965261) (lf 206716307144808) (lf 128655075131446))) (node (node (lf 647179) (lf 8929043885775664726162) (lf 8120901657) (lf 3293509)) (node (lf 118209782210711) (lf 21475328048) (lf 1089999767986790562) (lf 3342709)) (node (lf 2080595991) (lf 129206509478091) (lf 130307900154029) (lf 131951865233436)) (node (lf 7181131819) (lf 63227757764691) (lf 208914994659388) (lf 14362001475)))) (node (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 5973385299) (lf 3391773)) (node (lf 5570224147) (lf 1396146124410372118) (lf 990912328639266970) (lf 3359067)) (node (lf 7969822190145161576584) (lf 47834057990151) (lf 66528037642343) (lf 3506559)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 1666395641519816786) (lf 12482723875))) (node (node (node (lf 110511187435657) (lf 16242221170) (lf 110511187435657) (lf 110511187435657)) (lf 925745) (lf 1761367) (lf 3440943)) (node (lf 117108525703317) (lf 1531963) (lf 121510666338460) (lf 3424615)) (node (lf 102814874558611) (lf 1035945575462789254) (lf 132506789159081) (lf 131951059927056)) (node (lf 6912663591) (lf 114912858300615) (lf 7852679221) (lf 16241279011))) (node (node (lf 86321394720907) (lf 63225878470707) (lf 1777753) (lf 3522875)) (node (lf 100615582834835) (lf 499771) (lf 193520355475544) (lf 3375473)) (node (lf 86322065875085) (lf 14564270217) (lf 129758144315562) (lf 133051108442136)) (node (lf 11342766217) (lf 7583965201) (lf 136904835801273) (lf 12482797626))) (node (node (lf 647199) (lf 7852171315) (lf 119311441666201) (lf 3162443)) (node (lf 7896026205551489900690) (lf 581699) (lf 958565) (lf 3449251)) (node (lf 10671579287) (lf 129206375243915) (lf 1974385) (lf 10940039198)) (node (lf 102815948431499) (lf 102158438002440724053245970) (lf 3187075) (lf 16107044931)))) (node (node (node (node (lf 581639) (lf 14630559834) (lf 581639) (lf 581639)) (lf 15906218125) (lf 7852433429) (lf 3440927)) (node (lf 12013707411) (lf 12416639143) (lf 1810525) (lf 3318163)) (node (lf 50029859676187) (lf 118211393167559) (lf 66527500754985) (lf 86871082516496)) (node (lf 1417385) (lf 13758980237) (lf 134706483716307) (lf 13825761358))) (node (node (node (lf 221195) (lf 133056342933606) (lf 221195) (lf 221195)) (lf 3288670225) (lf 12617996333166656897094) (lf 3277107)) (node (lf 1237015) (lf 1414163272302936090) (lf 778327) (lf 3178857)) (node (lf 120409073885339) (lf 7047028807) (lf 1925227) (lf 86871619387416)) (node (lf 127005875314855) (lf 13960339654) (lf 136905641320629) (lf 102266795671606))) (node (node (lf 95118293082253) (lf 133602945179827) (lf 8120901719) (lf 3440961)) (node (lf 118208171548823) (lf 499741) (lf 1859683) (lf 3506545)) (node (lf 121508719730829) (lf 50033081294923) (lf 62129722712141) (lf 100066027552796)) (node (lf 15637815465) (lf 132505178595529) (lf 1121530463204868280) (lf 12483076154))) (node (node (lf 114910844690577) (lf 12148170901) (lf 977398781112287384) (lf 3457359)) (node (lf 1261056275853262868) (lf 630857) (lf 2007269) (lf 3219847)) (node (lf 88521290514584) (lf 129207314768011) (lf 1657386792527921200) (lf 113260301500446)) (node (lf 837764100167843978) (lf 118211795902611) (lf 3285391) (lf 119860592590926))))) (node (node (node (node (node (lf 1138823) (lf 131955220676686) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 120410953375891) (lf 3482023)) (node (lf 936845490254913672) (lf 16443220149) (lf 12765570287955625000986) (lf 3162451)) (node (lf 101715631349911) (lf 1745101) (lf 1612345298024710182) (lf 3506557)) (node (lf 352291) (lf 1679437) (lf 132506990739632) (lf 126454441230366))) (node (node (node (lf 11208417415) (lf 133055537627226) (lf 11208417415) (lf 11208417415)) (lf 352295) (lf 14832836821) (lf 3260709)) (node (lf 12013756563) (lf 828762948696850582) (lf 6241869853) (lf 3514795)) (node (lf 50029859659787) (lf 127007083520135) (lf 136905372803303) (lf 9664225296)) (node (lf 1876149) (lf 15906480269) (lf 134156727894194) (lf 1335397))) (node (node (node (lf 5033517067) (lf 133057014022256) (lf 5033517067) (lf 5033517067)) (lf 97318323159184) (lf 119311441748119) (lf 3424567)) (node (lf 30238650327059) (lf 12550824107) (lf 6376087583) (lf 3391851)) (node (lf 120409073868939) (lf 14564270279) (lf 1630361895557480490) (lf 10201096216)) (node (lf 1035927981061849222) (lf 7583965263) (lf 2039929) (lf 12214640694))) (node (node (lf 647185) (lf 133602945163411) (lf 5973385241) (lf 3178821)) (node (lf 118209782145171) (lf 1532063) (lf 133606435250403) (lf 3506547)) (node (lf 8117414155484147122316) (lf 99740291179273090748661770) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 3959791659) (lf 941365585509941392) (lf 7315628093) (lf 133053390143546)))) (node (node (node (node (lf 1335435) (lf 14362124374) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 1089988771796639890) (lf 3244303)) (node (lf 1812111379) (lf 170427993702438) (lf 121510733373595) (lf 3408215)) (node (lf 119307817394313) (lf 1630279) (lf 127558852591782) (lf 3408255)) (node (lf 1400995) (lf 6241787981) (lf 1990771) (lf 136350046027806))) (node (node (node (lf 84122371432583) (lf 16107044965) (lf 84122371432583) (lf 84122371432583)) (lf 401449) (lf 14832803989) (lf 3244331)) (node (lf 86321931657363) (lf 136901614280857) (lf 121510733455517) (lf 3309923)) (node (lf 87421711769739) (lf 127008023044231) (lf 136904835915945) (lf 9664503824)) (node (lf 6912548903) (lf 5436465223) (lf 2007157) (lf 15704809578))) (node (node (lf 13624369291) (lf 63225610018867) (lf 118761685926038) (lf 3359035)) (node (lf 47830836371463) (lf 1548349) (lf 6376071249) (lf 3539307)) (node (lf 10478164998020038606868) (lf 15638077641) (lf 129207851638955) (lf 10201374744)) (node (lf 7046832169) (lf 5436448785) (lf 206716307144792) (lf 131953610063926))) (node (node (lf 253959) (lf 8929061900174174208146) (lf 136903762043093) (lf 3342661)) (node (lf 118209782145159) (lf 2621500) (lf 827491) (lf 3252619)) (node (lf 1288081172555055126) (lf 113813212455051) (lf 132507057627309) (lf 133051376877596)) (node (lf 7181000715) (lf 63228026216531) (lf 208914457788476) (lf 14630469699)))) (node (node (node (node (lf 73735) (lf 131955757547606) (lf 73735) (lf 73735)) (lf 11879686285) (lf 6241820755) (lf 3490077)) (node (lf 3422773267) (lf 12416639155) (lf 120960977617050) (lf 3391835)) (node (lf 7969822190145161560200) (lf 56630687883271) (lf 62129454243913) (lf 3539327)) (node (lf 1384611) (lf 14027432139) (lf 1666395641519816754) (lf 12483584058))) (node (node (node (lf 900812294652502150) (lf 16643981413) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703057) (lf 48934106587207) (lf 3457327)) (node (lf 117110136348821) (lf 33539064487963) (lf 121510666272924) (lf 3457383)) (node (lf 120407060603027) (lf 1646665) (lf 8855486620552901755048) (lf 133050571571216)) (node (lf 6912532487) (lf 114363102478534) (lf 8121131061) (lf 16241680498))) (node (node (lf 95117487743115) (lf 63225610002451) (lf 5973401685) (lf 3350935)) (node (lf 118207768879251) (lf 4094124061) (lf 193520355475536) (lf 3408241)) (node (lf 121506572230797) (lf 15638012041) (lf 129207784521898) (lf 136349643374616)) (node (lf 15637749927) (lf 101553901283135817486237712) (lf 136905574121688) (lf 113262180548666))) (node (node (lf 9961593097067841011718) (lf 4094074901) (lf 136903762043033) (lf 3244363)) (node (lf 7896026202252887867526) (lf 614467) (lf 1876195) (lf 3506553)) (node (lf 87971601793174) (lf 129207314800843) (lf 62129722499121) (lf 100066161770526)) (node (lf 129205167038635) (lf 102158438020455122562727954) (lf 3195139) (lf 16241279043)))) (node (node (node (node (lf 4764917767) (lf 15369715802) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 14564368595) (lf 3490079)) (node (lf 14161191059) (lf 12416639127) (lf 6241869909) (lf 3375457)) (node (lf 50031738724379) (lf 127007486189767) (lf 66528037642281) (lf 9663963152)) (node (lf 1482921) (lf 14832771277) (lf 134706483716275) (lf 14362001443))) (node (node (node (lf 352267) (lf 136354877866086) (lf 352267) (lf 352267)) (lf 7583703081) (lf 12617996333166656897046) (lf 3309875)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 778319) (lf 3211625)) (node (lf 120407194820755) (lf 5973352521) (lf 59930565173323) (lf 10200834072)) (node (lf 127004935774343) (lf 13893189830) (lf 134706483601589) (lf 12214362166))) (node (node (lf 112710479126669) (lf 102816485367955) (lf 5973401625) (lf 3473729)) (node (lf 100615582834823) (lf 103916399665309) (lf 63229100089443) (lf 3539313)) (node (lf 6936696433977169445004) (lf 58829979623499) (lf 62129722712109) (lf 102265050841116)) (node (lf 12416524425) (lf 114912858284177) (lf 136904768684216) (lf 15369453626))) (node (node (lf 792721505079361672) (lf 16443154611) (lf 1117012018828214424) (lf 3490127)) (node (lf 1261056275853262856) (lf 11953940565911115726914) (lf 1892455) (lf 3375485)) (node (lf 88521290514576) (lf 1053962173398221003) (lf 1657386792527724592) (lf 117658348077086)) (node (lf 1053944578930204834) (lf 133605361361107) (lf 3293443) (lf 13825253454))))) (node (node (node (node (node (lf 1204359) (lf 133054732320846) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 133605092909203) (lf 3514795)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 12765570287955624935450) (lf 3277139)) (node (lf 101715094462601) (lf 1876173) (lf 128108608643271) (lf 3539325)) (node (lf 417827) (lf 5436448843) (lf 132506990543024) (lf 128653464518686))) (node (node (node (lf 13355901063) (lf 136354072559706) (lf 13355901063) (lf 13355901063)) (lf 166029477363750) (lf 16443449557) (lf 3309861)) (node (lf 14161240211) (lf 136901614297269) (lf 761941) (lf 3539297)) (node (lf 50031738740763) (lf 127008023109831) (lf 132506789404873) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 134156727763122) (lf 1876131))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 131953275011240) (lf 119311441649815) (lf 3473719)) (node (lf 47830836371475) (lf 12550824091) (lf 6376054863) (lf 3441003)) (node (lf 6862900449933387776138) (lf 15638012103) (lf 130307900334283) (lf 113259898847256)) (node (lf 1384489) (lf 5436465169) (lf 66528306077785) (lf 15369420854))) (node (node (lf 253963) (lf 133603213598867) (lf 8120901705) (lf 3227973)) (node (lf 100615985488007) (lf 1499295) (lf 1053968771944571042) (lf 3539315)) (node (lf 8117414157133615890572) (lf 99740291233316286277107722) (lf 132507057873101) (lf 126454307012636)) (node (lf 7181017131) (lf 1080978823225868432) (lf 208914994790492) (lf 136351925076026)))) (node (node (node (node (lf 1335443) (lf 15369683030) (lf 1335443) (lf 1335443)) (lf 11611234445) (lf 1089990970819895442) (lf 3490073)) (node (lf 1812127763) (lf 170427993702422) (lf 120410684874907) (lf 3424599)) (node (lf 7969714099905612644488) (lf 47834058006599) (lf 127008761233574) (lf 3441023)) (node (lf 1466531) (lf 7315529805) (lf 64329148555315) (lf 12214255651))) (node (node (node (lf 110511187370119) (lf 16108003440) (lf 110511187370119) (lf 110511187370119)) (lf 7583703081) (lf 16443416725) (lf 3309867)) (node (lf 99516071190675) (lf 136901614182553) (lf 121510733389981) (lf 3342691)) (node (lf 102815008792731) (lf 963883583378350214) (lf 136905372803273) (lf 126453501706256)) (node (lf 56628540153895) (lf 5302214727) (lf 8121131123) (lf 16107044899))) (node (node (lf 13624500363) (lf 63225878454323) (lf 118761685827734) (lf 3391803)) (node (lf 47832447049751) (lf 4094124085) (lf 6241853521) (lf 3309933)) (node (lf 10478164998020038606860) (lf 14027399305) (lf 129758144512202) (lf 126454038577176)) (node (lf 11879653543) (lf 7583965257) (lf 206716307046488) (lf 133053121708086))) (node (node (lf 5301854215) (lf 1482805) (lf 119311441764505) (lf 3211591)) (node (lf 6715326495144419672198) (lf 21475328048) (lf 860261) (lf 3375481)) (node (lf 10805829787) (lf 129207314784459) (lf 1067481769849749676) (lf 136349911810076)) (node (lf 58827831861259) (lf 63227757748243) (lf 3129438) (lf 15435874371)))) (node (node (node (node (lf 188423) (lf 133055269191766) (lf 188423) (lf 188423)) (lf 15906250925) (lf 7852466261) (lf 3359007)) (node (lf 5570256915) (lf 101717107957927) (lf 120960977551514) (lf 3473755)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 62129454243881) (lf 83572547584016)) (node (lf 1417379) (lf 14832738507) (lf 1666395641519685682) (lf 1335363))) (node (node (node (lf 1138699) (lf 16644874360) (lf 1138699) (lf 1138699)) (lf 3288702993) (lf 48934106587159) (lf 3522863)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 121510263619740) (lf 3506535)) (node (lf 102814874558603) (lf 5436416071) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 56628540137479) (lf 114363102478534) (lf 112434528969722038816768052) (lf 16643981347))) (node (node (lf 95118293049483) (lf 92484965266054652776169490) (lf 66526426882133) (lf 3375425)) (node (lf 87421443301511) (lf 499765) (lf 193520355442768) (lf 3457393)) (node (lf 121506840682645) (lf 8560262142083443769480) (lf 1941613) (lf 86871887822876)) (node (lf 12416589993) (lf 132505178595533) (lf 136905574121656) (lf 117660227125306))) (node (node (lf 1187857) (lf 7852236853) (lf 136903762026649) (lf 3342667)) (node (lf 7896026205551489900678) (lf 680003) (lf 1908965) (lf 3539321)) (node (lf 88521357631633) (lf 120410416439435) (lf 62129454063665) (lf 102265185058846)) (node (lf 129204227498123) (lf 120410953392339) (lf 3227907) (lf 16643981379)))) (node (node (node (node (lf 10134560903) (lf 126458467762266) (lf 10134560903) (lf 10134560903)) (lf 3288686631) (lf 14832804051) (lf 3522847)) (node (lf 10403111059) (lf 101717107859607) (lf 6241869901) (lf 3408225)) (node (lf 32437673615379) (lf 113812943986823) (lf 108807456308923179341512744) (lf 10939924496)) (node (lf 1876137) (lf 15906513101) (lf 134706483585203) (lf 14362632278))) (node (node (node (lf 614411) (lf 131957099724906) (lf 614411) (lf 614411)) (lf 7583703057) (lf 12617996333166656798742) (lf 3326259)) (node (lf 30238650343447) (lf 12685107379) (lf 778271) (lf 3309929)) (node (lf 120407194820747) (lf 7047094345) (lf 1630362445917470794) (lf 10939990040)) (node (lf 127005875298439) (lf 1712209) (lf 136905641074869) (lf 113261912113206))) (node (node (lf 918828891648401546) (lf 133603213615283) (lf 66526426882121) (lf 3506497)) (node (lf 118207768879239) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 8117288054694580748428) (lf 58829979639883) (lf 7315742797) (lf 10469531676)) (node (lf 15637881001) (lf 132505178595473) (lf 7852630109) (lf 126456320278586))) (node (node (lf 936836693155217544) (lf 12685090997) (lf 1794139) (lf 3539279)) (node (lf 88520954929301) (lf 1679561) (lf 1612345848116297798) (lf 3391869)) (node (lf 88521290481808) (lf 981897982156300426) (lf 1657386792259289136) (lf 119857371365406)) (node (lf 1053936882281627786) (lf 120410819158163) (lf 3326211) (lf 15369617486))))) (node (node (node (node (node (lf 1335431) (lf 136353267253326) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 133605361344659) (lf 3547567)) (node (lf 1204243) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3293523)) (node (lf 119307817394325) (lf 1876181) (lf 127558852821190) (lf 3359103)) (node (lf 811043) (lf 6241755211) (lf 132506722107568) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 15435874405) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 14564368533) (lf 3326245)) (node (lf 14161436819) (lf 136901614297257) (lf 761933) (lf 3162467)) (node (lf 85232590957988797898440714) (lf 118211393151111) (lf 132506789404841) (lf 117657408552976)) (node (lf 1368103) (lf 1695823) (lf 1099011914909499570) (lf 15435874339))) (node (node (node (lf 13624254603) (lf 136355683172466) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 118211661586583) (lf 3506487)) (node (lf 47832446984211) (lf 12550758555) (lf 6376054815) (lf 3457387)) (node (lf 8043618172539877081226) (lf 13490512009) (lf 130307900334251) (lf 117657945423896)) (node (lf 7046766631) (lf 62127843434513) (lf 1693419988130267224) (lf 126456051843126))) (node (node (lf 5301854219) (lf 6863008549520194945170) (lf 5973286937) (lf 3260741)) (node (lf 118208171532423) (lf 12483739806) (lf 1089997568963535010) (lf 3309941)) (node (lf 1302559) (lf 120410416455883) (lf 132507057873069) (lf 128653330300956)) (node (lf 3959775243) (lf 1728595) (lf 208914994790460) (lf 13825065027)))) (node (node (node (node (lf 89070240874630) (lf 126458199326806) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 1089990970954113170) (lf 3244315)) (node (lf 3422740499) (lf 170427993604118) (lf 120960977617098) (lf 3490135)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 1908841) (lf 3473791)) (node (lf 1859747) (lf 5436448781) (lf 64329148424243) (lf 12215148598))) (node (node (node (lf 92919001391241) (lf 16241279077) (lf 92919001391241) (lf 92919001391241)) (lf 401425) (lf 9003002018649834406036) (lf 3359023)) (node (lf 99516339658901) (lf 833265998702641304) (lf 121510666338508) (lf 3359079)) (node (lf 120407194837147) (lf 1035941177416278150) (lf 136905372803241) (lf 128652524994576)) (node (lf 3691307015) (lf 12322848423588720623686) (lf 7852679253) (lf 16107462768))) (node (node (lf 909820593553113227) (lf 32439284424723) (lf 118211594469526) (lf 3506491)) (node (lf 47832446984199) (lf 4094124061) (lf 1585318752055656528) (lf 3285391)) (node (lf 121506840682651) (lf 15638143177) (lf 129758144512170) (lf 131951596797976)) (node (lf 12416524455) (lf 5436416017) (lf 136905641238745) (lf 136351656640566))) (node (node (lf 647175) (lf 4094074931) (lf 136903762043081) (lf 3342663)) (node (lf 7895918115861830975622) (lf 2621488) (lf 893029) (lf 3424633)) (node (lf 10805829783) (lf 120410282221707) (lf 1080994217999302828) (lf 10603487262)) (node (lf 90068884532266470469812234) (lf 102157552558725185994768402) (lf 3162371) (lf 15704342595)))) (node (node (node (node (lf 319495) (lf 136353804124246) (lf 319495) (lf 319495)) (lf 15906349229) (lf 7852499029) (lf 3408159)) (node (lf 5570453523) (lf 101717107957911) (lf 120410617757850) (lf 3490139)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 66527500755017) (lf 85771570872336)) (node (lf 1482915) (lf 15906480331) (lf 1666395090623021106) (lf 13825064995))) (node (node (node (lf 106507) (lf 131956831289446) (lf 106507) (lf 106507)) (lf 7583703085) (lf 48934106488855) (lf 3162419)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 778331) (lf 3539303)) (node (lf 120407060603019) (lf 5973286983) (lf 9150666052578913616040) (lf 85772107743256)) (node (lf 100616656707719) (lf 13960339658) (lf 136905641320661) (lf 16644333688))) (node (node (lf 112711552835723) (lf 92487031319405306755432466) (lf 5973401673) (lf 3408193)) (node (lf 100615985504407) (lf 499757) (lf 193520221225040) (lf 3482023)) (node (lf 121508719763613) (lf 1663051) (lf 7584194667) (lf 10940022812)) (node (lf 11879653513) (lf 114912858316945) (lf 136905573990584) (lf 119859250413626))) (node (node (lf 114910844559501) (lf 12416622771) (lf 136903761928345) (lf 3359055)) (node (lf 7896026205551422750854) (lf 811075) (lf 1941733) (lf 3187075)) (node (lf 88521223381137) (lf 129206509461643) (lf 1657386792527921232) (lf 10603749406)) (node (lf 129205167022219) (lf 133605092925651) (lf 3260675) (lf 117661569302606)))) (node (node (node (node (lf 11208302727) (lf 128657491050586) (lf 11208302727) (lf 11208302727)) (lf 401451) (lf 16443416787) (lf 3178789)) (node (lf 12013723795) (lf 12282388631) (lf 761947) (lf 3440993)) (node (lf 50029859659795) (lf 127008023060679) (lf 108807751456828358694338600) (lf 100065222246416)) (node (lf 1482925) (lf 15906611405) (lf 133605898215603) (lf 14630469667))) (node (node (node (lf 2885902347) (lf 133056611369066) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3359031)) (node (lf 47830836387863) (lf 12685107371) (lf 6376087639) (lf 3342697)) (node (lf 120409073901723) (lf 7047159881) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 819747502366670982) (lf 5436465229) (lf 1103514964915290292) (lf 117659958689846))) (node (node (lf 253969) (lf 133602810945683) (lf 66526426882073) (lf 3522881)) (node (lf 118209782161559) (lf 103916332548268) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 8117414157133615939732) (lf 50033081278475) (lf 7315742765) (lf 113260167282716)) (node (lf 15637749897) (lf 132505178579089) (lf 7852630077) (lf 128655343566906))) (node (node (lf 936845489248239752) (lf 16443187381) (lf 51133398278171) (lf 3244369)) (node (lf 84122774184073) (lf 1745097) (lf 1612345848116297766) (lf 3416479)) (node (lf 1335331) (lf 1053955576194228362) (lf 132506789224625) (lf 10604027934)) (node (lf 4094009387) (lf 133604958691475) (lf 3350935) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeba424c4010891 0x21361e1884b8976 0xeda427c3490611 0xd041db4851877a) (w 0x17c39648538776 0x215e38486ae90ab 0x195430ac7090c29 0x18c6378863090b3)) (q (w 0x11a43a6485b8d62 0x195242fc51110bb 0x11a43a748618e12 0x4940b54863908a) (w 0x219e1eb83b690cb 0xbbc32fc6070cbd 0x217642e883a90d3 0x1964435c6f10ddd))) (q (q (w 0x21be17785c910db 0xee2438c4e30a0d 0x11c418448738696 0x21de384862e90eb) (w 0x1bbe37786f10d3d 0x135243cc5cb09aa 0x14442e3487b897a 0x21fe30a869a90fb)) (q (w 0x220630487070bd9 0x1c1a441c7090dd9 0x221e34d88858e12 0x222e26a88898bda) (w 0x13f4446c8570dd9 0x192a447c51110fa 0x1a64312464b8e12 0x224617d81910cd2)))) (q (q (q (w 0x140c449c6030d65 0x221644286ec912b 0x1bb42e448978bda 0xbbc430862e9133) (w 0x220e441863e8c5f 0xeea44dc373091d 0x74c29b489d888e 0x228619383ba913f)) (q (w 0xee4451c393109d 0x229e1c983b8914b 0xc22454c7090da1 0xc22455c3d707b6) (w 0x181c30e48ad86d6 0x22c60d88224915f 0xbba459c3bd0771 0x1c442f648b58462))) (q (q (w 0x17b43038712916f 0x18bc112461d8c3a 0x22e616787688c5f 0x113245dc30b0771) (w 0x12e440448bd81ba 0x22941dd48bf896e 0x23061ba83ba914b 0x230e25b84bd0ef9)) (q (w 0x3a462c65505dd 0x18da463c18d04ca 0xb4417446378dee 0x232e13f85c09193) (w 0x146e116851b0af1 0x23361a083490899 0x1abe2bb88a90d5d 0xd0419783d50611))))) (q (q (q (q (w 0x233e13b82669153 0xad4468c64b0ca9 0x106c45148d385d6 0x235e23985da91ab) (w 0x1a7637e86ff0d39 0x1bea46cc79d001d 0x1a8c35048db8c12 0x134c46fc65d11bb)) (q (w 0x1b5c33c48e185da 0x19ee351867a8cf3 0x134a300c6010c85 0x1bfc32b48e390fe) (w 0x12fc3be48e58dfa 0x4cc09b800e91cf 0x23ae384869091d3 0x181432748ed8d36))) (q (q (w 0x193637f864c91df 0x23bc34b48f18c2e 0x1e4c47487d691df 0x1e863d0800e91d3) (w 0x23a409c8131026a 0x23ce47586fa91d3 0xeca3c9c793001d 0x1c342f648f5864a)) (q (w 0x21d623688748e1b 0x1fda319c6030c65 0x1dea47bc779098e 0x131647b84c9098a) (w 0xc24264c7a5001d 0x23de25b881a8f4b 0xa3a47cc7090c7d 0x21b42e548fb9106)))) (q (q (q (w 0x23fe47c865491fb 0x18143234901851e 0x1a32323c61b051e 0x240e30c868d8de2) (w 0x1bb4344c7090d11 0x18663008618920b 0x18d23c7c78f001d 0x11643e746358c0e)) (q (w 0x1a2434d49078f7e 0x242e37f86fc9213 0x18e2302c6050c35 0x17e631182570bf2) (w 0x186e406879d0349 0x189a311c66305f5 0x124a2ffc1910bfe 0x13e42d146278142))) (q (q (w 0x12e43ea479d89e6 0x243e201844a921b 0x153a488c69d09ad 0x1c2433b491389c6) (w 0x1a4a48ac69b0cef 0x1a2e34589178dfe 0xee248cc3250771 0x148c407491b8632)) (q (w 0x18c4321491d9026 0x190e473877a8c63 0x190c26384c31011 0x239e1ba848e8c87) (w 0x1c1a48fc3eb1039 0x1c1e2f682ed10c2 0x1dea3ccc799001d 0x1e0a430c4b9097a)))))) (q (q (q (q (q (w 0x136c3c24921897a 0x249625e87891247 0x1e02493c279016d 0x12f43b84929897a) (w 0x13cc27c85a09257 0x24be1fc844a925b 0x6240e0493188da 0x7340e985868383)) (q (w 0x1c4635187109267 0x24d627a84f90ba9 0x24de1a4834f0b0d 0xeec1a4839307c9) (w 0x180c36a49398772 0x12c2a884e89277 0x13dc1ce856e927b 0xbfc18183e4927f))) (q (q (w 0x1b0638486c087cb 0xca41dc49418dda 0xb4c0f482b89287 0x251e11782ee928b) (w 0x1b824a4c3e7092d 0x1c2436e46e18de2 0x252e19383b88e13 0xb642f488e505d5)) (q (w 0x6c440e494d8952 0x1c24368494f8f82 0x1b7c37f864092a3 0x17a446d86dc92a7) (w 0x1b7612882d30b26 0x1bb246dc6ef09ad 0x13dc2b649558c96 0xbac46882b692af)))) (q (q (q (w 0x256637b85ee91a3 0x256e0c880010c3e 0x172a0f5c1e503d6 0x16b43c5495d88d2) (w 0x1b7e37f86de92bf 0x25862c989530519 0x17be2f885ef0001 0x135a2f8c3410661)) (q (w 0x18fc14644d788d2 0x18fe37682470c12 0xee24b1c90b0da5 0x16b42ca4965804a) (w 0xa3c44185cc92cf 0xeec2f883b69107 0x25a60f487e48be3 0x16b425d894d0ebd))) (q (q (w 0x25b625d880492d7 0x201a4b7c4bb0f79 0x12ec3fc49718976 0x6c41474973896e) (w 0x25de1ec830892eb 0x17a2303c6070ca1 0x2572328c4a905a6 0x140a46dc46911b6)) (q (w 0x13cc27349798362 0x192c37d44e7831e 0x180c322497b856e 0x25fe1bb83ba92fb) (w 0x2606024804b0aa5 0x1fda4c1c3730775 0x22fc1b989858972 0x180c32d49878976))))) (q (q (q (q (w 0x12ec25e87788c07 0x262e46183731313 0x1b524c6c2cf11a1 0x9444c646038c06) (w 0x264625e8738931f 0x165a4c9c4bd0ee5 0x12ec4c2499584a2 0x5042018496930b)) (q (w 0x24ae495800e932f 0x266617588ff0519 0x1e124cdc1410925 0x1b5c363499d897a) (w 0x1ace4be86b2933f 0x1b0a4bec5030516 0x150c32086c38dfe 0x268e25d87989343))) (q (q (w 0xee24d2c41f0815 0x181c15a49a787b2 0x26ae0d8828a9353 0x161a4d6c4b70fad) (w 0x12dc40e49af844e 0x26ce25b881e9363 0x1a0a4dac4bb0ffd 0x26de33186838dee)) (q (w 0x125a338c6f70ce1 0x8bc39849b986e6 0x155c2f549bb8462 0x26fe28785d2937b) (w 0x125a4e0c3190899 0x155c2bd49c38802 0x1ac637886b0938b 0x1bc6112885b0a01)))) (q (q (q (w 0x113a42dc3250775 0xc224e3c023004e 0x233422589c98846 0xc641d949cb8736) (w 0x235646a844c939b 0x16042c281d90a69 0x2746193844e939f 0x274e18484230925)) (q (w 0x18c614786310449 0x16fa4eac41d0611 0x275e2e985db04fe 0x12541cd89d51395) (w 0xd9c1da49d98632 0x277602583b693b7 0x1ace28086b3051d 0x174c2eb81dd0a65))) (q (q (w 0x1cf639e800e93bf 0x182630486fb0bd5 0xbec00089590cc5 0x924127895a8cc7) (w 0x64e0c9800e92b3 0x27862e984f913ad 0x123a4f1c4d90b45 0x13cc27249e58836)) (q (w 0x279e25d880089cb 0x12c625883030965 0x112a259c6a30db1 0x10a42d049e98802) (w 0x27b61fd849313d7 0x175a4f7c3730765 0x112a0eec5d303ba 0x1c7a4f8c44f0686))))))) (q (q (q (q (q (q (w 0x17e40c849f380be 0xe6c1d0807e8bf3 0x125c1ca849293eb 0x131c05f816a93ef) (w 0x27ee13085a893f3 0x172a4fec6ff0c2d 0x16b4442c5ed110a 0x280644484d093ff)) (q (w 0x1204501c9170e15 0x12dc24f8a058bda 0xd641af8662940f 0xd2c1a0850a86b3) (w 0x282627185a086bf 0x124c247804b06fd 0x283616c82ea9417 0x15b247ec8fd05d5))) (q (q (w 0x1824348456d873e 0x155c29e46098902 0x841a380328d23 0x161a508c1db141f) (w 0x242426a4a138a46 0x27f43494a15887a 0x1c3e38785ec8d27 0x143c2c349fd8dae)) (q (w 0xbbc2e68a17844e 0x160410a856c9433 0x1b5c34a456d8b0e 0xd742a184810d8e) (w 0x1b5e08b816a8d8f 0x121250dc325089d 0x1a8c3714a1d893e 0x19d2371c6970b22)))) (q (q (q (w 0x41b185fd0ca6 0x12ce25986a0943f 0x1a8628983cd0aed 0x245626a8915075d) (w 0x1422510c3c30aed 0xf0426a4a238a4e 0x17b4388868e944b 0x289e38585ec8e23)) (q (w 0x2802514c4a91401 0x1bfc3854a2b893e 0x179437ec5ed0dfa 0x19ae33582fa8e17) (w 0x6942b781bb1445 0x187630e816a8377 0xbac511c8e50bd5 0x1abc27e4a2d85a2))) (q (q (w 0x1a3e351868e8d5f 0x1c4a517c1f7118d 0xaee2f682bb0c0e 0x1c4c324c6610c91) (w 0x112a330c5ed051a 0xeca518c449004a 0x1762519c30b077a 0x22242674a358552)) (q (w 0x28e615485d6946f 0x112251dc2d3056d 0x176a51eca31065e 0xf0c2bd42a7854e) (w 0x1b564fe86d4947f 0x3340b549fd8aee 0x1c4638884389483 0x290e34f868d0875))))) (q (q (q (q (w 0x14ac28481cf0bb5 0x14ac0dc8508948b 0x16e412c85a2948f 0x199633282fa9493) (w 0xcb251bc3c3146d 0x292e2838509004e 0x1432526c3290a19 0x174a44fc507113e)) (q (w 0xddc1db4a4f8a46 0x294e0e9853294a3 0xbea52ac1250909 0xdb424746698cd2) (w 0x296626185ec94af 0x170252dc4d90b41 0x29762d085a904f6 0xbb244bc8970b99))) (q (q (w 0x1bbc2e34a5f8c06 0xda41ea83b694c3 0x140c0e3852094c7 0x298c18441c789fa) (w 0x26de4db82fa94cb 0x1a5a533c4750bad 0x50c24b46978d46 0x29ae28784fc94d3)) (q (w 0x10ba536c0cd0519 0x1341be442f8162 0x134a537c54f0a9a 0x221e24f8a59110e) (w 0x280e2f68a030905 0xb06160820b03f1 0x160252cc3250891 0x2644934a718a46)))) (q (q (q (w 0x13960c784e4924f 0x6fa135c18d04d5 0x6240e141bf8312 0x16fe27c85be8387) (w 0x9a2274c18f09d1 0x62c0fc4269831a 0x7ee0c581fa83f3 0x99a0fec18b03f9)) (q (w 0x13e44654267831a 0x170627c85c09197 0x14da299c4f50a65 0x13dc2b7453789ea) (w 0x14d627a85348adf 0xb02467c18d119d 0x13b428e42c1831a 0xd9617983648a3b))) (q (q (w 0xd821b1c2f306c5 0x60c0f7436185e6 0x147e276851e83df 0x16d2290c4ed0a41) (w 0x61412b45b589e2 0x9560c2825484af 0xfca2b1c4ef0ac5 0xbd41f743f385ea)) (q (w 0xfc617a83f087df 0xc5218bc2f1062d 0x61c26f431585e2 0x13760c384dc89bf) (w 0x24c2270c18709c1 0x130c432493181a6 0x287625b8a1c90cb 0x24f250fc2f3143d)))))) (q (q (q (q (q (w 0x60c0f5493d831e 0x285625c8a1483d7 0x24521acc2f306b1 0x12dc51549158976) (w 0x221e25e88869457 0x20ddc0070375 0x17f400045fb8bf6 0x17ce2f980008bfb)) (q (w 0x22fac5f50001 0x187c0c840018bee 0x187e31081908bef 0xbea0c8c6250321) (w 0x1c4c2f642fb8cce 0x184637f86108bdb 0x184a306c6a30c19 0x1bdc35346138d46))) (q (q (w 0x189637b86288c43 0x187a2f9c6f90be5 0x1bac2fa461f8df2 0x18a637586648beb) (w 0x1a02332c6cf0d51 0x1b3c00046678d9e 0xbee36782fa8003 0x17ea340c6990d0d)) (q (w 0x1a6433445fb8d32 0x18f6329863c8cd3 0x3a2fec6530bf9 0x65c00741898312) (w 0x63e0c7800e832f 0x3a0bfc17f001d 0x634007418b8316 0x6560ca800e831b)))) (q (q (q (w 0x3a329c795001d 0x1dc400746878f46 0x1a8e3d4800e8d33 0x3a353c7b3001d) (w 0x1d5c00746a98f5e 0x1bae3db800e8d9f 0x3a37bc7ab001d 0x1c0d2400f8e3a)) (q (w 0x2e00581a4800f 0x137a006c00d0349 0xbdc26e41a585ee 0x137e17b84e089bb) (w 0x13720d2c4eb0349 0x13ac26f44dd89d6 0x138627984e889bf 0x24f2274c4c71481))) (q (q (w 0x13dc0dd46f98092 0x1bfe0de82668377 0x29c0c6832b0811 0x66429a85868e27) (w 0x273c38ec957042a 0x1dc608d8a3a8eaf 0x6323cac297119d 0xeda3d1c00b000e)) (q (w 0xe541db47a986d6 0x1ebe16782ea8f57 0x1ece20480a70b45 0x22423dbc39f0b09) (w 0x195249ec5170a32 0x1b542bd4a3b9102 0x29ce2fd863a9483 0x24162e589050875))))) (q (q (q (q (w 0x29d61678117056d 0xa3253bc367076d 0x10744f54a798c92 0x168c20f85a893d7) (w 0x161c10a895694f7 0xb5c2ff4a7d8b02 0x17ac479848494ff 0x23ce16984a30236)) (q (w 0x198a540c5b7149d 0x297a188c311061a 0xf9c52d4a5f85a2 0x2a0e51d82ee94b7) (w 0x1022511ca2305d9 0x17f43564a858142 0xbbc43685cc950f 0x278e12389e29513))) (q (q (w 0x288a545c5230ad9 0x16042c38555044e 0x155c5204a238a46 0x10e02183609483) (w 0x10ec08a83e70925 0x2a3e37e85e8951b 0x2412548c65f05d5 0xd7430449058182)) (q (w 0x28ec1754a938aae 0x164429d85e4952b 0xee254bc90b0902 0xedc1c080030662) (w 0x2a6e2c785e89533 0x154c54ec20f0add 0x139c550c54d153f 0x2a8e2248a590762)))) (q (q (q (w 0x1af2552c0c10875 0x19a43664aa78cd2 0x1472102c2050ac6 0x137230fc61f0d76) (w 0xdcc24a44dd950e 0x21f44a086908d77 0x15da43ec5ad09b6 0x181c3b849418aae)) (q (w 0x2aae1b98aa09553 0x120a556c3e70895 0x1202557c1190946 0x26dc1f846e38dc6) (w 0x2ac61ae8a04936f 0x1032559c0d90895 0x2ad622684490142 0xc7c55bc5250a0d))) (q (q (w 0x2aee18f85069573 0x2ae255ec31f0899 0xd042c04abf89c6 0xcac45e4ac1868a) (w 0x2b0e2718a5c917b 0xeba562c4e30a99 0x17f2563c38b070e 0x2b261d7803d002a)) (q (w 0x10e421e809107e5 0x2b361bc84949597 0xfba567c12f0925 0xfbe2c98591012e) (w 0x2b462b2836d0a99 0xd961d7803d06c9 0x13421d7c39900f9 0x1342569c5e90d3a)))))))) (q (q (q (q (q (q (q (w 0x2a443524ad591be 0x2b6609b89c295af 0x1422566c1431599 0x134256dc50d068a) (w 0xa0c2e04a439486 0x2b141ca8a6e95bb 0xcac2264adf89c6 0x238e471816a95c3)) (q (w 0x2b8e24a80a50815 0x1022572c2d10e0d 0x10e2573c37d0012 0x15842bb4ae987ce) (w 0x2bb605c8aac95d7 0x2bbe25684ab0611 0x15342a9839f1539 0xef456b84d2953b))) (q (q (w 0x39c5704ad79446 0x2bce073844c95e3 0x188a57ac88909a5 0x147a57bc3650ce2) (w 0x177429e451f954e 0x134c34e85ea954f 0x6fa34ec4a905a6 0x2be62848507004e)) (q (w 0x142452285db0532 0x15941ef85808533 0x2bf62b2854c95f7 0xc2257fc52d0611) (w 0x7e2580c46f08d6 0x15342a985690092 0x2c1629485069607 0x133a55dc5291575)))) (q (q (q (w 0x292a583c4a508a6 0xc22584c5070686 0x275a585c47708ea 0x148c5278b0d8852) (w 0x108c1cd884e961f 0xbfc29689d6909f 0x2c4e16882ea9623 0x124a571cae3091d)) (q (w 0x2a9c1f74b158266 0xea60e3830f0752 0x275a1f7c5230531 0x1642553c2ff0696) (w 0x2aca58bc70d0dc2 0x143c2804ab387ce 0x175a58dc5d31633 0x8241214b1d854a))) (q (q (w 0x2c86273854c963f 0x16fa52fca5f0af9 0x161a591c5330336 0x16e458e4b25877a) (w 0x2c9e5228af8963b 0xa62594c4070b51 0xb141334b2b89c6 0x2cb613b80a30526)) (q (w 0x2cbe1cf8397091d 0x2502598c39b0611 0x9742d249418786 0x1ecc2d04b338b72) (w 0x2aee2718aba8f67 0xeda3d4c7a90611 0x15941844b3586e6 0x2ce61928506966f))))) (q (q (q (q (w 0xeca59dc41b1135 0x11044524b3d86ae 0x2d061b38ae2967f 0x287c33782f9062d) (w 0x6c020808d0bfa 0x10ec21c84810906 0x23610781f88037 0xbe616485490b09)) (q (w 0xc5e50383570775 0xd8a50fc41f0611 0x226a1b1c6230ce2 0x2a925a1c429083e) (w 0xc0c5a04aa588b6 0x143c45d84fc9683 0x2d1e0208362968b 0x6a5a4caef0929))) (q (q (w 0xc6455a401b87d6 0x108c59d4b4b85fe 0x2bf61b48afc9677 0x123a5a6c5ad0bd1) (w 0x1bbc2684b4f8762 0x8dc11d85fe8ddf 0x14640d684fe846f 0x163e2c7828c96a3)) (q (w 0x16d25a9c3ff0611 0x2722373c6690dce 0x10543734b55872a 0x38c225441584ea) (w 0x16dc2d04b57880a 0x17925adc3f716b3 0x125a20ac5eb082a 0x219a5aec4070282)))) (q (q (q (w 0xe5c2c0486786d2 0xf5429188f516bf 0x2d8e1cb83b696c3 0x29f24bbc3d512ed) (w 0x2d9618483d90a5a 0x112a4e6c3d91399 0x148c5954b67880a 0x17dc04985ee9657)) (q (w 0x2dae0ea858696d3 0x29f238ec3970e39 0x1c744e74b5f96be 0xee41a28a7c8e3b) (w 0x2dbe1ee83b896db 0x29da4eac39513a9 0x23ac00d4b7187aa 0x6e268869b0d12))) (q (q (w 0x13525b9c63904a9 0x143c53e4b758966 0xedc185836709fa 0xca41dd4b778772) (w 0x29360de8a4c96f3 0x2dee0de83290a15 0x25fa5bec41b0819 0x28452c4b7f864a)) (q (w 0x142a5c0c325089a 0x27450d4b83839a 0xa742eb4b85814a 0x141c1a7889e853b) (w 0x298653084d4970f 0x2e2629582ad0bb5 0x1422582c31b1609 0xc225c5c5271266)))))) (q (q (q (q (q (w 0x15d41774b8d873a 0x21ac32a84d50b9a 0x22dc386888111ba 0x2e3e259857c8aeb) (w 0xa2a5c8c3eb0875 0x4a40b94b938c92 0x23f62d688fc972b 0x2e5e18c84050891)) (q (w 0x1122477c8ef0571 0xae25ccc4010632 0x19241474b9b8c0e 0xc241cf8580973b) (w 0x1761cc805c973f 0x227a5d0c11b0905 0x2840c4489f89c6 0xdcc5bc4ba38046))) (q (q (w 0x2e9e193844c974b 0x1cfa094c1290f1d 0x11a45154ba981b2 0x241c2348ba89757) (w 0x138c2a94ba98f9e 0x2ebe16985ea975b 0x2744193848d0775 0x2ece20d88a49763)) (q (w 0x27441938bb5889a 0x4a60958128976f 0x1ef25dcc6031389 0x1c43b94bbb80e2) (w 0x2efe1ee83b6977b 0x17da5e0c2d505d5 0x17ea5e1c2290456 0xbaa5e2c11f0246)))) (q (q (q (w 0x8ac0c84bc7859a 0x77c2ed4bc98452 0x1e3a508ca0f1422 0x1c3e2800d0016) (w 0x109420d85a09797 0x18603087bc979b 0x10225e7c4e31799 0xe742a84bd18836)) (q (w 0x2f56484887a97a7 0x2f5e24a80a5091d 0x2a1247ec2d111f9 0xe4c1c04a858836) (w 0x1344476848097b3 0x2f2e3e28bca97b7 0x1f404081d7141d 0x8c42888a88941f))) (q (q (w 0x173444685009513 0x138c54f488d8a22 0xd3c1844a9f958a 0x1e3c4638b2897bb) (w 0x9742dc85a297bf 0x2f8e2e285e497c3 0x1e3a52dca5b0d21 0xc225f2c09d13ba)) (q (w 0xedc4c44be78636 0xc2c0d8897c97d3 0x5240a2809d089e 0x12344c4837510c2) (w 0x262c4ce84db1186 0x25825f5c2510562 0x24ac4e880b912be 0x9445f587550266))))) (q (q (q (q (w 0xd9c580848d06ea 0x24a443088c31312 0x262c4ce84db097a 0x12a445988da92c3) (w 0x25d246dc78b12be 0xc9c46d4beb8c92 0x4e44cd87551256 0x122c1ba89610eea)) (q (w 0x21d44c88b01091a 0x2184461898906ce 0x29e246dc4bd1252 0x25744e886f50172) (w 0x91c05185ab1256 0x236c3c485a90b42 0xdd44c584fb09ca 0x2644580878b091a))) (q (q (w 0x230c4c4836710ea 0x236e25e892910c2 0x10942e6863f0b49 0x142c45284e10a1e) (w 0x2e449589c70a1a 0x1e0c50d8b85064a 0x1234580878b11b6 0x24a44c5836706ea)) (q (w 0x12f4461898910c2 0x2284430463f88a2 0x272c1db48db9312 0x113c4e58b4e92bb) (w 0x17ac123897a92c3 0x2a8c2aa897b8b4a 0x192c4a249c78aa2 0x271c4ce89bd0df6)))) (q (q (q (w 0x50c024877505a6 0x27451887551256 0x108c2148aef022a 0x1e1c24784970932) (w 0x230c18483f512c2 0x271e49488611312 0x18fc49580eb1325 0x11244278493013a)) (q (w 0x25844e383750762 0x24a418483f51312 0xf6c1ee88c310c2 0x24aa4e3c98907ae) (w 0x1aba53cc491013a 0x136c4af888f0996 0x2fa2265c78b0a22 0xb4c3aa46af938e))) (q (q (w 0x2a8e24788c2911f 0x16ac32586fb0ca1 0x139c0f085a50572 0x2c0438e4b4f8aa2) (w 0x100c04e844b0e3b 0xee418c898b064a 0x252c495892906ce 0x1abc1ba8861138e)) (q (w 0x1ada5c2c9891186 0x264c5f4cb7717d6 0x108c22580b901c6 0xc244f689250926) (w 0x24844c584e506ce 0xee418c8b85064a 0x271c4a5892b0806 0x21844c486af06ea))))))) (q (q (q (q (q (q (w 0x24aa5c2c9291186 0x2fb643080e301d6 0x14441aa8b010f15 0x2fb44c94bef8a1e) (w 0x2184224844f0c7e 0x18fe4c488c306ea 0x16a458084cb0f11 0x155c04e80a30896)) (q (w 0x6c44c94bf18806 0x112c3588bed0a06 0x132c348846b0d8a 0x2fc44f68789124a) (w 0x139449583090806 0xc9419383191242 0xd5c43089290616 0x2624461837506ce))) (q (q (w 0x26745c287870aae 0x2972265c6af1316 0x21f43c4840113da 0x2622357c78b08d2) (w 0x271c26586c58772 0x21844508a788997 0x124a43ec8c31312 0x1b14427887d0c7e)) (q (w 0x2184224844f1186 0x230c4c488c11252 0xf4448889bc90fb 0x11144ae8aa29223) (w 0x2624430887d1252 0x112c04e84969243 0xc9c461892b1242 0x2486430898910fa)))) (q (q (q (w 0x25761698a910d6d 0x26424e3cb0d0ba5 0x37c46e83bd09ae 0x1e1c4c987030ada) (w 0x257c28886dd0ca2 0x13f428789c70f16 0x1264185844512ba 0x262418c8aef0eaa)) (q (w 0x1e2449488c310c2 0x125c4614445924a 0xc244f5844489af 0x50c1cd89cb0eea) (w 0x230c49484d713ba 0x21f418c84fb09ca 0x239c49088611312 0x111646189891242))) (q (q (w 0x13ec3c389df0d5d 0x2e45f6899317d2 0x27ac214844b124a 0x13944ce848b0846) (w 0x26441d8835709f6 0xc641b383091262 0x11141ba892b1252 0x218443e83271186)) (q (w 0x1c743c344d79312 0x124c04e8bf10896 0x13ec272899d09ae 0xc641b383b10616) (w 0x11141ba892b1252 0x218443e83271186 0x9442c944459312 0x275c59189de89af))))) (q (q (q (q (w 0x16444a885768adb 0x19463c5895f0a22 0x1ea2357c3d90765 0xc9c18c892b1152) (w 0xfd420184fb1252 0x262443088c3088a 0x1b744bb86c48dbb 0x11141fa89891252)) (q (w 0x2a9a362c8611186 0x244236ec3091602 0x1dd43aa82d30952 0x236c4958143026e) (w 0xe6c24a856d08a2 0x24a436e82fd06ce 0x100c26587191312 0x2184461840107ea))) (q (q (w 0x276c4c446dd8f0e 0x2cf4348471d9186 0x26242bb86d10d82 0x155c265871907a2) (w 0xecc1ba892a8f53 0x11343d48bef003a 0x1b7438e83091602 0x100c27d89891252)) (q (w 0x1c641e8865107ea 0x1e1c4ce85570996 0x10043c489250d8a 0x11141f388611186) (w 0xc64220856c8dbb 0xf442ab86510dba 0x1e2449286c50f0e 0x11141f3840107ea)))) (q (q (q (w 0x26244308929133a 0x13ec26587191186 0x132e1ce8a50888b 0xc9c18c892b0612) (w 0x26242a688611252 0x273418446519316 0x19444f7839d127e 0x139c2a68553041e)) (q (w 0x24a4201840107ea 0x262c461898910c2 0x27bc42784488ca3 0xb4c4bd46c59136) (w 0x15443ba84e70aaa 0x2d0c02481430aa6 0xe6c04e83091256 0x45424c88a112c2))) (q (q (w 0x2bbc3aa898b092e 0x226c43086c50632 0x1b7649488c31312 0xc245978b4f0a99) (w 0x112c3ba842305a6 0x24ac04e81410146 0x2bbc3aa86dd13ba 0x125c08a86c50632)) (q (w 0x262c328889b1142 0x26244308929088a 0xa3a222c4fb1186 0x174c2d5859112a6) (w 0x1b1616582ec8ca3 0x2c041848ab9170d 0x24a44c5836709c2 0x26242228783064a)))))) (q (q (q (q (q (w 0x230c43083f50802 0x111442d87828dbb 0x2e8c226471d9312 0x23ec4c947a98892) (w 0x257c05c8bed0b8e 0x1b745808a1b0f16 0x143c0d387a908a2 0x1e2427085070a1a)) (q (w 0x11143c183251252 0xdd41b3898b10c2 0x229236ec9891186 0x212431f84930846) (w 0x230c49486dd0802 0x26242228783064a 0x1116430871d10c2 0x143428781a71105))) (q (q (w 0x12f4222463f8a0e 0x1b7610e853e888b 0xbba38ec3190775 0x27c0c648619202) (w 0x125420e8b3090fb 0x9ec1334883892e 0x236e2d485a11187 0xeec47dcbd90771)) (q (w 0xb3c48082ea9223 0x112c1a1832e9203 0x10042d44921889e 0x168413d85a8924b) (w 0x7fc4ad49298802 0x24a413385a89257 0x4ec4d149518802 0x254e4b98445027a)))) (q (q (q (w 0x23224aec9f713a5 0x1e8211ec23d1772 0x6fa4b0c0e701c2 0x25ee283850d03a6) (w 0x23dc4c4cbb51435 0x262e45f8973064a 0x2f2412781af0bf5 0xbbc5e3828d051e)) (q (w 0x150c365865f0c92 0xd5c1bb881f03d2 0x25ec01a83bb09b2 0x262c05c80e712c2) (w 0xb9417187c10fae 0x22fc4b98445064a 0x262e3f5879f1032 0x8bc41083dd0e51))) (q (q (w 0x2ed422749918462 0x195447c828f0172 0x6c41dc899105de 0x273a4c9c2e50f82) (w 0x20824cec8a916c6 0x11cc412899d1512 0xc64193887508da 0x14644ad499d88a2)) (q (w 0x79c00a808f0492 0xa3c145850103c6 0x21dc47c8857044a 0x271e0d882ef0caa) (w 0x1ca429a81df0105 0x8bc4c885358b0e 0x223441089c7044e 0x1fac3cf8819104a))))) (q (q (q (q (w 0xe64507488d8362 0x8bc4c88729076e 0x13642d48822938f 0xa2c281824704a2) (w 0xbbc32a88f910ae 0x26744468b01138e 0xb8c3eb84510882 0xc2c17287c10362)) (q (w 0x137a446c9930632 0x540478251150e 0xa2c28181e903ce 0x23e442b8225051e) (w 0x6c4177865510ee 0xc2449887a0933b 0x20c1cb80471422 0x1ca41db85850102))) (q (q (w 0x8c411789911042 0x1fac3cf899d044e 0x271e18c83270616 0x20824e5c12b02e5) (w 0x8c411789910a6a 0x1e7c4e3899d044e 0x223418c830b0fd6 0xb8c3e087d71326)) (q (w 0x25cc47b844505ca 0x14d64c589b1117e 0x1132446c1e90449 0x262e19389d10836) (w 0x150a29ac4b70a69 0x9444cc499189b2 0x2f240f385fa9327 0x197c30382e90572)))) (q (q (q (w 0x25f435b824f0492 0x1532174c1b10a06 0x2572046c553011a 0x14324bec44b13e2) (w 0x220c1d949c7864a 0x1a9a4e6c2fd06ce 0x1b3c0c78951131e 0x26d24e9c78f0f26)) (q (w 0x1364185832b05d2 0x25b42008951089e 0xb3c4b78011131e 0x1f9c3cb87d30ebe) (w 0x12ec4e98bb10ff6 0x4bc08a82e305ca 0x111429a8173027a 0x274e185850285d3))) (q (q (w 0xeec26c880f0352 0xdcc2a984e30322 0x78c0f388110bf6 0x215c15c81e103d2) (w 0x92412786550c96 0x263c4c682eb102a 0x24343b08011059e 0x1fa440588d90f7e)) (q (w 0x4f417489850f36 0xb941718115025e 0x12e429a844502e6 0x1434360899085d3) (w 0x6c4175880f0caa 0x24340f48901059e 0x20441ab844505c6 0x261429a83bb06e6))))))))) (q (q (q (q (q (q (q (q (w 0x6c4318498d8972 0xd7c1ec880f1376 0xb2c4c9499187b6 0x10841fd815f102a) (w 0x264457783090926 0x24341b9881103d2 0xb8c1dc83bb139a 0x944c68761025e)) (q (w 0x2e429a84450046 0x263625c880d130a 0xeec1db83411105 0x264e1ba813d1323) (w 0x2364072898d0f7d 0x11144c2880d1326 0x39617484b90a6a 0x1a9c14784db1341))) (q (q (w 0xb8c3c9895103d2 0x1bdc3c781b1031e 0x14341ab83730d46 0x264c0c4818f0776) (w 0x240457786ce931b 0xb8c0b887930926 0xc6422386a30362 0x1e3c05c898d064a)) (q (w 0x2406073899301d2 0xdd409e889d092d 0x26342648900931b 0x142c4da490181ce) (w 0x8bc31881a70362 0xd3c1a8807d0e4a 0x108c4f3830903d2 0x27dc427804706f2)))) (q (q (q (w 0x2e422484970926 0x39c4a987990ffa 0x25bc25d82e30fa6 0x39407485351202) (w 0x2662318c2e9088a 0xc7c184498d85a2 0xde427284291327 0x169424989f70c62)) (q (w 0x25b420089c312a2 0x1f4c4c6824704a2 0x1e644a9896f05c6 0x3a407389010ffa) (w 0x111417480b901ca 0xd7a072c4bb0a6a 0x19241dc828f034e 0x150c18486cb0636))) (q (q (w 0x169426c84e50852 0x9444c642e98b52 0x7a417488150c63 0x27dc1ab83731022) (w 0x20343df84970926 0x27c050890d130a 0x5cc17180b901c2 0x1114072813b05ca)) (q (w 0x25ea072c4b90a6a 0xdcc2a942e9864a 0x6cc0d5895a8a6b 0x1b2e26d85908367) (w 0x2406072816d0889 0x254e072816f0889 0x26743ed897d0fad 0xc2c220850305ee))))) (q (q (q (q (w 0x5bc17189011272 0x6c4112818310ae 0x394177865510ee 0xfd42b64939888a) (w 0x1f6c3eb87e50802 0x140c28882f7133a 0x113418583190a02 0x8940c189390896)) (q (w 0x12dc27d85710362 0x215c43b816f05c6 0x39411882ef0caa 0xbdc281456d888a) (w 0x1cc30585f505e2 0x60c01d808f002a 0x6c4112828f0516 0x195443b88f910ae))) (q (q (w 0x8c403a83a705de 0x1ce22281670ada 0x1d61db89d90775 0x17da2b6c9630af9) (w 0x8c4430460b8c4a 0x21860b780e48c4b 0x1d420183750f1d 0x1f044a9897d176e)) (q (w 0xb9425b80730f8a 0x1652039c4451202 0x94414549398dbe 0x1a8c0c48ada92c7) (w 0xd9c1ba84e10612 0x10041fa840306e6 0x26365db897d00ea 0x13cc27a8b391051)))) (q (q (q (w 0x26640b7898c9333 0x1cc222890101ca 0x267625b87c0931b 0xee44a988d51435) (w 0x26344d8832510b6 0x2622039c0731332 0x106c59f48d5864a 0x263625b88209313)) (q (w 0x16140f482270c5d 0xedc1b483971366 0x1cc4c683091152 0x6c417189ad176e) (w 0xb944ce88d51362 0x23dc4c489f1089e 0x12dc41149a1888a 0x94426c85a7139b))) (q (q (w 0x215c1458503048e 0x2c4a2d3c1b111f2 0x10942d389d78caa 0x2624227830b1342) (w 0xb8c4d682e5133a 0x23dc22288d51362 0xb8c16889ac8b4f 0x9444e649a1888a)) (q (w 0xbac32a88f90516 0xb8c4d683f71342 0x1bc24d0c1b1088a 0x16040f482270a1e) (w 0xda41cb89b30b0a 0x268418488a9076e 0x112c226830b0632 0x23544d881b10b4e)))))) (q (q (q (q (q (w 0x23dc1718bb7135a 0x263422282e5133a 0x13ac4ad45a780e6 0xc9428546f185ee) (w 0x3940b785a691ef 0x27043d245a7888a 0x13244be83f51312 0x13dc2c0882c8f4b)) (q (w 0x113c4be83b109ea 0xf741218582931b 0x68427a84f7105a 0x2edc1dc819d833a) (w 0xd9c03a499d864e 0x125a264c7a50992 0x67403a47a5931a 0x100c2648375076e))) (q (q (w 0x169c4a9899d0f4a 0x1ff2039c90100e6 0x233444140758976 0x7ec5118b20833b) (w 0x161402789710412 0xb441cf83a112d6 0x1d44b98aef0612 0x12644b680e502da)) (q (w 0x111417184bb0fa6 0x2b041a7844c83f7 0xd1422644c98b02 0x126451645a7869e) (w 0x155417184bb0fa6 0x125c1fa81fb0992 0x5b40ce89c3092a 0x25cc03a844501ca)))) (q (q (q (w 0x23e414541fb80e6 0xa417781a70caa 0x11342c38351044e 0x279a264c3210b4e) (w 0x6c45688877111a 0x23244da84e70caa 0x16144b882271446 0xc24168839f12d6)) (q (w 0x7ec4d184c915de 0x12ec3e9880304a2 0x25b4172896f05c6 0xfd424a84991386) (w 0x3940b6819d092e 0x1cc4b98075088a 0x7ee10e82b4833b 0x195447c864b0516))) (q (q (w 0x5d43af82cf05d6 0x1e62264c22f0e4a 0x2ae4195830906de 0x69c0d889b50a1a) (w 0x1364145807512e6 0x231447c87090b2e 0x1f4c40182510992 0x25bc171819d0976)) (q (w 0x25b41fa83e705ca 0x5b403a897d0802 0x1cc4b9844501ca 0x15342ab89e6833b) (w 0x15e43cc836f0aaa 0x2b6c287832b0612 0x6c44da85090a1a 0x165c26c828b034e))))) (q (q (q (q (w 0x196c47c87091276 0x1f4c12888b50caa 0xb944b782e30976 0x10044b683f507ce) (w 0x3940b6807512fa 0x11140ce823112e6 0x100c4be419d80e6 0x25cc222819d0276)) (q (w 0x1114430807300ea 0x1d62d685c880e7 0x113c225831f12b9 0x132611788c8833b) (w 0x1c262aa83bd0af5 0x29a4205841d0929 0xc00480f290c3 0x23161718444911b))) (q (q (w 0x261c2a88709076d 0xae40f081e91022 0x195432d864b1276 0x4bc3b082cf05da) (w 0x243445f8985022a 0x111425c8231118a 0x261c4c842cf80e6 0x196e03988bf130a)) (q (w 0x24c124855b0de1 0x150c00b81a90072 0x89415c82b50a82 0x195443b864b0d82) (w 0xb943df82d105da 0x22fc4c2899106ae 0x196c40881e90f36 0x2314486880d059e)))) (q (q (q (w 0x1cc22284b90462 0xae620e840a8493 0x92403984b91025 0xb4412888d28493) (w 0x269a2adc815059f 0xc2446c8709863a 0x13642d489ed080e 0x1b0415a8543048e)) (q (w 0x156c17586550c96 0xdd432d881103d2 0x20344c8835706ce 0xb8c48682e50f7e) (w 0x22fc124898502da 0xb4422280e500e6 0x1cc22282e3121a 0x3961ec8b6c80e7))) (q (q (w 0x1422039c4b900e5 0x69c112416d8a46 0x111649b8b368493 0xcc22adca6b0ba5) (w 0x14b42c0465b868a 0x68c5ee85d490ef 0x15ba0d1c267119e 0xabc0cc81d50b0e)) (q (w 0xc24451834f0baa 0x153c2a984f71616 0x29c0d182c317c2 0x68e5e685a30b42) (w 0x22fe2a783970aa5 0x29444bd84410659 0x159429981f90006 0x67c0cd82fd073a))))))) (q (q (q (q (q (q (w 0x29c45f82c304ce 0x15341b881f8918b 0x233c0cf85d5118a 0x68c45f82c304ce) (w 0x68e2d185a1014e 0x231603180710e31 0x23143bc805f0e49 0x10ea480c07f11a7)) (q (w 0x214469490d819a 0x1de408b875e92a7 0x159c2a7495d8fa6 0x2474274878692d7) (w 0x1864145496d8f96 0x15da30cc7cb12da 0x25b614586451276 0x1f043ac84a31409))) (q (q (w 0x1864321896d92da 0xee428683bd034e 0x91c1bb818d0652 0x186627d83570a1e) (w 0xdf4001832d12f5 0x1e1c08c876892df 0x91c30c896d1042 0xef432183570a1e)) (q (w 0xca428681a70772 0x58c4b78377031a 0xfec21082e3058a 0x277c1848b5b13d6) (w 0x154c45f896b07ce 0x153c10c82170aaa 0x9dc3d188cf03e6 0x174c27a81dd0bae)))) (q (q (q (w 0x168c2d080a70346 0x2aac17189008c33 0x168405388cf0f66 0x246c469496d8b46) (w 0x169c1578103010a 0x25b41a5835305c6 0x186417f83530696 0x22fc2a78219042a)) (q (w 0x1e8c46781f312d6 0x13d40ee85d704ee 0x168405381a30ba6 0x8c42bc41a38b46) (w 0x15bc18187b28b4f 0x12454e854d092a 0x26a42f64619809a 0x1a9a4b7c2d112db))) (q (q (w 0x25c6418800b000e 0x1f6c00580070f25 0x2c34c4973801a 0x1e040068781000e) (w 0x255e1ce8956930b 0x172a4c3c5830b0e 0xca401446ef8dde 0x2636271850c8053)) (q (w 0x13fa4cec4e30a11 0x107420449a190ae 0x1db423487369347 0x209423487488e6f) (w 0x17fc35681a4934f 0x26a62028920834b 0xdfe24b89f706fd 0x26b624f84a90ec5))))) (q (q (q (q (w 0x1e124d8c4db0f8d 0x28c407649b38aae 0x83c4c249b58896 0x27662b38550939b) (w 0x17542eb834f14a5 0x28161e184d293cf 0x284611885110af1 0x142428383411265)) (q (w 0x9044c245318a62 0x148c2c14a23847e 0x516025814494a7 0x2802535c6e10b2d) (w 0x14bc5b54a7980e6 0x2a461ae8484950f 0x21a21f0c3e10611 0x4e42494869844e))) (q (q (w 0x27f62ab89fc9547 0xa4c2eb8b0117a1 0xe5c0d185a3014e 0x7a429f4b0d8a8a) (w 0x126451b87789643 0x12424a899100e6 0x10241b6855103f2 0x66415184430142)) (q (w 0x106c29989e70612 0x17442d185a509c6 0xb843c084510b9e 0x138c4ef45d18f0e) (w 0x237426849e78b46 0x17a43818b2380e6 0xe941de8a5e9663 0x14cc0cc81f9008a)))) (q (q (q (w 0xb843ba8ac50aa2 0x297e28787870462 0x127c1e1856d0bd1 0xda41b687790efa) (w 0x143c3c3823114be 0x15b6170877505a2 0x17a4382865f1191 0xc24168856d0932)) (q (w 0x17444f385ab0b6e 0x8c417087750f02 0x127c3be45d18f0e 0xd3c1a1887093cf) (w 0x99c004808c94bf 0x28bc4c28b378372 0x138c2d085a90b72 0x167430c86989673))) (q (q (w 0x1cc3884619814e 0x22fc2288b3907ce 0x2b142b4877b09c6 0x1e045e7830906d2) (w 0x168430c85a28e23 0x173c38885088c33 0x2f3c1848afd0c32 0xc9418584e30f02)) (q (w 0x261230cc31b0652 0x138c2dc8711948a 0xddc2658ac4967b 0x29c34c8377153e) (w 0x186459e85a3149e 0x2d4a265c32909c6 0x7d4562869906d2 0xca43c084cb041e)))))) (q (q (q (q (q (w 0xffc34c44cb8636 0x154c45f83770612 0xca427187810996 0x14ac28444cb8636) (w 0x2b142b48b39130a 0x16e418488bf06d2 0x1e0426585a10b6e 0x132e18d832909c6)) (q (w 0x120c22a845d168d 0x1a2447584390902 0x1d5425185e50df6 0x2943be864302c6) (w 0x1dec3bf8777080e 0x294434c461987ce 0x17041418618967b 0x101c04d87b30b56))) (q (q (w 0xe8c1ce8a5d167a 0xda45628555073e 0x14e43c083030706 0x18663c583a709c6) (w 0x2cf63aa82cb02c5 0xaec326811b056a 0x1240228775144e 0xddc2a981e1145e)) (q (w 0xffc3be86430d32 0x91c4f583fb0842 0x14221ffc4e314f6 0x28bc4c28527166e) (w 0x2b142a98a9f041e 0x25542e34b3789c6 0x2be43aa850f0ee2 0xb040cc820d02c6)))) (q (q (q (w 0xb063ba824703f2 0xb044b58b8b1309 0x1d52160c37708b2 0x23cc10c821702c6) (w 0x2be23b8c5550ade 0x244c0fc81990a6e 0x28c3ba82c10ee2 0xddc34c88c704c6)) (q (w 0x190c59b83570762 0x16ac2dd842d0efa 0x29ec1ff85a11136 0x1e2c30c830913d6) (w 0xca418d877b0996 0xc2c2718781064a 0xffe02681f88583 0x6741be830314b9))) (q (q (w 0x66457c8345065a 0x98c051809f07fe 0x138c3c08005014e 0x7e2265c04d0582) (w 0x1c4c52e46198332 0x1343c0837d0606 0x223a321c4e30582 0x193408a82b502c6)) (q (w 0x8341058a270576 0x16ec2168619130a 0xc244f583fb0b42 0xc8c262864306da) (w 0x1dd426586990656 0x78416084e30f02 0x132e1618247009a 0x186619680050811))))) (q (q (q (q (w 0x190e19584050d31 0x1c4e184836d0c31 0xc8c53784070d31 0x29ec321871305fa) (w 0x152402684cb0b52 0x132e16084e30f02 0x2b9c20383790d31 0x231603f88c4911f)) (q (w 0xc7c191888f14b9 0x22fc160878105fe 0xcb2479c4e30996 0x14051809f033a) (w 0x6644b58536833b 0x1a6419581bb1496 0xfec2d085bb033a 0x29ec2a782c106f2))) (q (q (w 0x132c45f88f30612 0x2cf20cec4e30f02 0x1bec2f285e70946 0x16842d5842d1102) (w 0x11c025832d07ee 0x1df41be84c10006 0x23cc18489eb033a 0x132c2a788bf0aaa)) (q (w 0xb043bc84e30f02 0x16842dd8b36833b 0x138c1818a7b07ee 0xf0c11888e08997) (w 0x58c3aa89ad05a6 0x9642d18283050a 0x13040cd853715f2 0x23863c3839f0efa)))) (q (q (q (w 0x14240ec81df1189 0x26142d182670372 0x15941ce88e10b82 0xcb43ba84cb0612) (w 0x2402481f7008a 0xb043bc87810006 0x6742a98ac5041e 0x132c52e48e189c6)) (q (w 0x138c3c0832b0c86 0x186452e44cb833a 0x9740fc461989c6 0x2b1410781bb11e7) (w 0x138c53d83030aa6 0x1a2437685cc92ab 0xcb44aa861895cf 0xb043c088e10996))) (q (q (w 0x16ec0dd4619833a 0x238618183fb0b42 0x19cc22a845d0c51 0x19dc34483650872) (w 0x1c641e385770da2 0x29740ec83e700fe 0xe8c1ce87870a6e 0x2384184838315a2)) (q (w 0x292c196850f0042 0x1ddc3c0877b098a 0x1de418585390efe 0x83c2aa878b0582) (w 0x138c0ce8553158a 0x132a1b2c61908fa 0x18641b289c30092 0xd96271819d0aa6)))))))) (q (q (q (q (q (q (q (w 0x894469822700fd 0xe8c319870e8747 0x6742a981e1008a 0xb0426283470682) (w 0xd9456d81a7063e 0x101c52e43a389c6 0x1dcc170808c878f 0x43c39c845f120a)) (q (w 0x232c1f38ba30136 0xf1c3d985ab14ba 0x1dec26283a30d32 0xc7c191834715b6) (w 0x6741b282ff0686 0xb0427187810f16 0x154c10787108137 0xd0c191888f158a))) (q (q (w 0x16dc16084e305fa 0x27320cec09b0b72 0x292c45f8ac50a56 0x190c0ce83090e26) (w 0x16dc16084e30f02 0x2ce20cec09b0b72 0x26142958509004e 0x26c2718ac5041e)) (q (w 0x9c51781f886cb 0x138c4c2852b0a12 0x98c34c43a38136 0xf1e2848af9004e) (w 0x21343aa8aa90cf9 0x1a64051809902c6 0x115612387790616 0x1154002856d04cd)))) (q (q (q (w 0x82c0f98775078e 0x29c43c383a30332 0xe541cb83990efa 0xd941ab836d0726) (w 0xb043c08309117e 0x26c2dc85b70b56 0xf1a1b2c4e30b52 0x14a438884e30332)) (q (w 0x6742d483650686 0x67604d84e30b72 0xd962d182590345 0x2f3c38943a389c6) (w 0x99c14985d7011a 0x138c2d085a3014e 0xf1c13081a2878f 0x29c34c83230746))) (q (q (w 0x6742d085a30c86 0x26c16084e30f02 0x1e0458685a0833b 0x7d42a7855306f2) (w 0xc8e271809b033a 0x14a456d82950bb5 0xc8c2db83090686 0x291c4c281f5117e)) (q (w 0x26c0ce878104b2 0x14a4593429589c6 0x28bc45f83090686 0x1e042db85b904ce) (w 0x674004800309c6 0xa540d182950136 0x231214ac09b09c6 0x261449f81cd03a2))))) (q (q (q (q (w 0x7463bc820f008a 0x22fc184831f111d 0xc16087810aa6 0xa5453d85a9033a) (w 0xb040e8432389c6 0x14ac284804d158a 0x67419181f5130a 0x26c14a85a30b72)) (q (w 0x24dc52241d189c6 0x7340e885650612 0x2b144c2852b0a12 0x16e4191804d03ea) (w 0x67414a85a314f6 0x26e27187810136 0x6762b285250611 0x67429b82fd153d))) (q (q (w 0x168c53d85b903a3 0x2b144bd898504b2 0x1e04001804d03ea 0x21c4271850d03a6) (w 0x2f840fc42958136 0xc8e47985a28583 0xb0419185bb03a1 0x1e041078549130a)) (q (w 0x21c4271850d03a6 0x7e20e8c2950136 0x2f0c11243a385c2 0xa2c04782570c6e) (w 0x1bd431a8649051e 0xac43bf876f0b92 0x21c4287858b03f2 0x16ac13681e1034e)))) (q (q (q (w 0xc8c1d187730f16 0x143414a819f0582 0x25ea160c4e30136 0x1429485230ba2) (w 0x107c2ce84090b82 0x26c43882c103a2 0x1bfc34c432389c6 0xc8a1e3c0a70747)) (q (w 0x173c184836d0f52 0x168c53d85c10a52 0x2b1414a8781078e 0xb044c281f303a2) (w 0x21c4271850d03a6 0x98c4bd41d18136 0xc8e28683a3000a 0x7cc19181d10b51))) (q (q (w 0x74c14a82c1130a 0x26c43884e30a1a 0xc8c1bb890083a3 0x138c0e885530136) (w 0x15e45c986da852b 0x1dcc03f87190466 0x168c123829504c2 0xbfc1a583530b82)) (q (w 0x74c0d3850f0a6e 0x155404d88710a1a 0x86410a819f0f0e 0x7442a788bf0ade) (w 0x16dc0d1429589c6 0x26c43885290612 0x1e0427181d1117e 0xc8c02587708583)))))) (q (q (q (q (q (w 0x1df416082610eea 0x16841fd842100e6 0xc242db89eb14f6 0x15bc0cf82950a52) (w 0x153c04d88710f02 0x7442a98357117e 0x30431f426189c6 0x7c087873908b2)) (q (w 0x1dcc286897b0046 0x9e42d083f70ef6 0x29ec2dd825904ee 0x6743c58985179e) (w 0x1e04130852312d6 0x26c438850d03a6 0x26e27181d10a9e 0x74626d88950e1d))) (q (q (w 0x9863e7845f0e7d 0x1d4a13bc34b0a6d 0x1d1a13cc45908b6 0x9e440b829588d2) (w 0x11241a28a3c84f3 0xc8e22d87508583 0x230a1d1c0df0ef5 0x112c2d0809f053e)) (q (w 0xf1e53d8bcd07ee 0x111222ac09b0f11 0x176c4c385d5084a 0x39617e80e4888b) (w 0x174a22ec52f130d 0x13e418384f508f2 0xc3428f44798602 0x1dd2262c4ed05e2)))) (q (q (q (w 0x2f4a265c2e105ca 0x18438f451f8726 0x15b62218a8480c3 0xa5202ec04700b9) (w 0x130c52a429588b2 0x186600687a28ba3 0x243231fc3d910ed 0x12fc5c844c7898e)) (q (w 0x190e27986f8897f 0x2c1a261c4c3155d 0xc0458846738972 0x1a260c386f08cfb) (w 0x29720cec4f70339 0xbd44db46db925a 0x1b9e27886e68de3 0x11721b1c2f306c5))) (q (q (w 0xc3c262445d8332 0x1b1e26086c6898b 0x24f20d9c1810365 0x12dc00d46f589da) (w 0x3c400280f48037 0x3d625c8aa481e3 0x281225cc46f1695 0x12ec51b46f98976)) (q (w 0x1c462608ab08dff 0x1c4e025848b0701 0x168a3a9c7db12e5 0x124a3b8ca7b0b82) (w 0x136c27f47818932 0x21de1b989908f47 0x160a447c30f0a01 0x113244ac4f509ee))))) (q (q (q (q (w 0x2b6c29b48c3865e 0x16404048c58a12 0x153c1ff854c91c3 0xa0e14185d487ff) (w 0x15ba479c37310a5 0x211a482c54f117e 0x1baa486c8390a22 0x20d4003800b001a)) (q (w 0xc1bb85f0906b 0x25562d68814927b 0x1ce24b9c3530065 0x340c743a38746) (w 0x26de27980070016 0x16fa4e6c00d0311 0x16b442145bf883e 0x28be2d687ce940b))) (q (q (w 0x1682130c2610f7d 0x10045184a378802 0x297609c849494ab 0x2722542c37914d1) (w 0x2726225844f0686 0xd2e1a583490bb5 0x1e0254fc0df0e71 0x1bf45a6478187ce)) (q (w 0x2a9618787788dfb 0x26e3c4809b0f09 0x2aa6024804d1385 0x2abe00680070315) (w 0x3400580070f31 0x6c43de47fd8ffa 0x45c3b14ab18ffe 0x2c362918af8960f)))) (q (q (q (w 0x1d1a583c125160d 0x1aca588c0cd017a 0x7a43e446b38362 0x11a45004b278f72) (w 0x2ce60398741166f 0x2cde0398b370ea1 0x2cf608d81250ea9 0x1f5259fc1190eb5)) (q (w 0x2d1e3a08775017e 0x2c4439f80bf0f7d 0x6c405e874c9623 0x3400386a29697) (w 0x25c2414c8290016 0x17c3ba4971801a 0x17c3be4b4f8e42 0x1f3c0d8883a96a7))) (q (q (w 0x2d4e5a9872896c7 0x161a5b5c05f0f11 0x10044be4b6d87ba 0xd141a78848970b) (w 0xd041a48848868b 0x6341ba82c0869f 0x21242d28505013e 0x2d5421489eb14aa)) (q (w 0x2e144e183450612 0xd16200849313ee 0x24aa5c3c0cd051d 0x112a495c2250076) (w 0x16ac4f14b8b90fa 0x1ac42e4828b09fe 0xbb24f1c86b0c02 0x3740c54b918462))))))) (q (q (q (q (q (q (w 0xa940764bb181a6 0x2ed600480030556 0x13e627c84f50ba5 0x99a5dcc1d50489) (w 0xab43fe4bd38012 0x27c2254bd98556 0x23be477848497bb 0x2fa610c82150101)) (q (w 0x2fb6393805f0ef5 0x19a22b1c6cd0ac5 0xef459a46cd894a 0x29fe16a8a7e97df) (w 0x7ba575c3c915d5 0x22ec2804bf18076 0x2fc65f882249177 0x2fce25384a50cd5))) (q (q (w 0x1b32512c4651449 0x16cc0d246cd894e 0x2f8c26741a58b5a 0x2fd6038877a97c7) (w 0x23625fbc48f1011 0x2543784bf98262 0x1aee09c86ba97f7 0x63a5fec3e70b21)) (q (w 0x267c29f4bff826a 0x300e24f84d29803 0x2cd2602c37317ad 0xdd41db4c0787ba) (w 0x48609085ee9813 0xeda605c5230ba9 0x2e6c2f645498a92 0x303625e8a949737)))) (q (q (q (w 0x2fda4b7c07312dd 0x15425fbc499093e 0x16d2607c56506da 0x29ec20445b58dd2) (w 0xf4460146e98b52 0x30461ce8b349807 0x197c609c0730bd9 0x17ba60bc2ed182b)) (q (w 0xcec3314c198192 0xdc20c8089002a 0x134426985e9071e 0x1bec0a6814b02d6) (w 0x192c309860511ba 0x45c25482b70c9e 0x2a5201bc4bd05a6 0x12845d0408980e6))) (q (q (w 0x52e0398a26822f 0x293a1c7c42702c9 0x1fda20cc5ab08a2 0xb4454a461380e2) (w 0x2e8603987d5152b 0x148260dc30b1631 0x148627f85030672 0x161449b839f0611)) (q (w 0x30760b48290926f 0x306208ec11d0241 0x119426741218186 0x307e13885e89833) (w 0xa3a4b6c1e912d9 0x12342a94c218172 0x1ac03285fa9847 0x309e588877a984b))))) (q (q (q (q (w 0x1c9a49bc423126d 0xb44606406380c6 0x154c02489909853 0x30b61b9808d1857) (w 0x1542617c6cd1791 0x2b92618c209042a 0x15ac57f4c338462 0xf8257fc5850b0e)) (q (w 0x2bfe57f83e187be 0x186a61ac1e90569 0x22261bc241047e 0x1cc5724c3985a2) (w 0x30f606888d89877 0x2a0a61fc3dd0c25 0x310e1188c4180e6 0x2a0a622c17702c1))) (q (q (w 0xd0c2854c478462 0x312e11887069893 0x136c51386c30a85 0x17fc35f8520989b) (w 0x313e6128bc88a43 0x160a594c2631651 0x29cc12b4445888a 0x29ce24f88248b07)) (q (w 0x49a628c04106c5 0x10fa093c5f50c1e 0x160a307c2f105ea 0xbba2c1c1850126) (w 0x1140b14c538472 0x315e24f85e898ab 0x1d7a2b4c5690aa1 0xc3c4bc4c5985b2)))) (q (q (q (w 0x19c036812698b7 0x85c1088a5280cf 0x115c1e08a1480db 0x7cc2b44a15861a) (w 0x317602f87308ad3 0x317e3e385230f95 0x2012630c06b1789 0x1c44034c6380e2)) (q (w 0x319e02f873498cb 0x161a547c49f151d 0x31a61ee852f0482 0x1dca635c05b0611) (w 0x1c44014c6d9776 0x2c44060873898df 0x7cc4b54c718862 0x31d6038874498e7))) (q (q (w 0x2aba63bc0710f11 0x17c3994aaf8016 0x31ee15585d698f3 0x10d634b84350905) (w 0x186236ac6d50af9 0x187263ec23f0482 0x10d650088b7086a 0x1874347847f0875)) (q (w 0x25c223fc8b71402 0x1c43c349719062 0x2c962878b2498ff 0x1e6251fc231147d) (w 0x1be2640c69900e2 0x1be2641ca3f0966 0x1ca2642c3c3171e 0x10b44934c87893e)))))) (q (q (q (q (q (w 0x322616c8768924f 0x1be446fc8df1169 0x10d609284349917 0x1dd2646c05f190d) (w 0x1c82647c7d300e2 0x1c43e94c9180be 0x325619a8aca9927 0xb44572821f1735)) (q (w 0x13b42e34c97824a 0x148c2ed4c9989e2 0x17a41c682049937 0x23fc5c342058bca) (w 0x238611f88e091ff 0xa264ec8ff05dd 0xa601580db037a 0x1f25fcc13517f1))) (q (q (w 0x22d46444c9f877a 0x29fc5f94ca185d6 0xc00281469947 0x3296165821a828f) (w 0x329e25580b102b9 0x10d6412849f0869 0x30924b4c9691081 0xe146284ca98126)) (q (w 0x32ae293858698a3 0x1f2656c26f0515 0x159c10d4caf80a2 0x1a6210dc05903e6) (w 0xf0460c40d181a2 0xaac2dc85d69833 0x223e0d8888e9963 0x2612310c6211785)))) (q (q (q (w 0x200a659c2dd05b6 0x186a65ac8010aae 0x15945384cb785b6 0x115c1e0888a9973) (w 0x9441f585969977 0x1e7c3f58890997b 0x1fc44484cbf9032 0x233a448c7ad1056)) (q (w 0x29e2d085a3014e 0x137c35680690bf9 0xfa61f486628d5b 0x11d458589771971) (w 0x198e15485230bb6 0x8260ec8209155d 0x1e123d1c1b10f45 0x1c43c14cb980e2))) (q (q (w 0x330e038877c9983 0x2312662cc7f1005 0x186437448c5837e 0x1f840f4883c998f) (w 0xfc634183f09993 0x11fa62ecc5d0f0d 0x331a23fc45b017e 0x1e82663c00d136e)) (q (w 0x36006800b000e 0x2fc038895d0c39 0x1d14234880692bb 0x33361e1888a9997) (w 0x32667c7790f0e 0x11a43f2400d9036 0x12a43b64cd18e82 0x3356254875e99a7))))) (q (q (q (q (w 0x218a646cc8d13cd 0x13442698ccb0786 0x335e65a85ea9997 0x56c0b0842b0169) (w 0x18743468a8c8857 0x23205fc0bf0e1a 0x1c43ff4a8d86e6 0x280424c80be99b3)) (q (w 0x2f3436d40bf88b6 0x232e5a188ca99b7 0x1cda66ecb430b81 0x12ba66fccd10dae) (w 0x4943904ce18736 0x338e0b5805f0e52 0x339607180eb031d 0x1db2248c1370921))) (q (q (w 0x1fd43da8833006e 0x27fc4214ce78fca 0x13541e18cd499d3 0x33a44224ceb89a2) (w 0x33b6192844c99d3 0x2732677c1f70aa5 0x11ea003c00b000e 0x2736225844f0686)) (q (w 0x1b52678c0270381 0x21943b146d58a22 0x155c3854cf38dae 0x6e40ec850899eb) (w 0x33e60c5855299ef 0x33ee3a0845b0fa9 0x1f9267ec04b0be1 0x24b45c24b399672)))) (q (q (q (w 0xca67fc401027a 0x340603d8081069a 0x25ca389c3950e25 0x13d41a2497383be) (w 0x31c61448c70868b 0x1b5a08bc4b7022d 0x12ec51246d7897a 0x300e25b8c02944b)) (q (w 0x2a9a10dc23f0435 0x61c0d243018602 0x12f625e88e2834b 0x2bfa471c18512b1) (w 0x225422241a18342 0x256659a8b76888b 0x86a25dc4bb1831 0x1304548421b85ba))) (q (q (w 0xc061a483008983 0x24da0d2c4f10349 0x8fc0d04937912a 0x12de25b8a8e8343) (w 0x2a5a107c20f155d 0x1e0a547c9170dbe 0x98c0a24a91954a 0x2a5e2d48493091e)) (q (w 0x1f52307c60f0fd1 0x45b947d588b2 0x225c4ff890c954b 0x28a43ad490d99d2) (w 0x2abe3378314954f 0x123a57fccc10ffd 0x11445564b738802 0x2dde4f586da955b)))))))))) (q (q (q (w 0xaea54bc401152e 0x15c1d24c1983d2 0x186c22c883480af 0x211422c88129983) (w 0x1f563ea87e499d3 0x1bb43a8851100e9 0x2204234885d10c6 0x62c4824075921a)) (q (w 0x169421289cc90bb 0x10145ab826301c6 0x243e071890e920b 0x340e3518a890d51) (w 0x2432682c2310449 0x30cc3eb4d0784f2 0x16cc37a4d099456 0x8a4445838b094a))) (q (q (w 0x2b945008885112e 0x1eb43f888370fc2 0x333c05f87449a17 0x333424c849506ea) (w 0x2e8417282791402 0x9e41708d0b1a12 0x333c4ae8c74817f 0x12c09e81370be2)) (w 0x342c6848ba1017e 0x5fc27905c2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073959),(5,1026919682631073931),(6,981883686357368922),(7,657604719695413264),(13,19109802627393729415829663466943692834),(20,8523328107792261324935),(27,30225580726323327115976733),(33,12175256455500821782571),(43,71334740861516989502693515),(46,111611974123661),(48,927841588460568607),(49,117657408553039),(51,1825612478804273427332050008104978),(54,1121528813870096557),(57,95),(58,74962330121229048862416990),(68,60),(70,1058470170803519626),(77,1040418382992457758),(83,9003105606937009922230),(95,41210936217154370815737029869551165534),(104,55314186107630342338822174),(114,132506856317129),(120,963870386419859607),(122,1540278906819895321),(139,1558295504352665629),(142,117570471193471488694116358),(144,117570471175457090184601610),(147,1825580289944514897476308764278790),(148,6715331001493094449206),(162,7490215850328657715346),(163,981886983952621703),(165,416),(182,1121528813870399654),(191,80273610948643),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(206,8892398125847945208020),(208,1121528812594897041),(209,9187577560622870315190),(210,4464639043075850993704),(217,255045873673483131460744527882),(221,71637378225854510466957447),(223,100066833784966),(224,126455112851590),(225,126456052375686),(227,7302553858654636807934968194465862),(232,4243233078744483151910),(238,136905573990569),(245,264949393987766173110248816646),(247,10994736881380184383498),(252,102266125508746),(253,11584825526706189508647),(254,128654404575370),(258,63140682836628136580608174587552268354),(260,1049464069583937707),(263,1067478468093370536),(269,8892389092256384262289),(283,15089945614031377539106),(286,508965587134144529),(292,166037463367722),(298,11289668611578937106450),(299,11289920815357093109778),(304,9150548930945954291766),(307,837769598330101906),(308,1089971177462849682),(309,1089973376486105234),(315,1117024664621293736),(316,136353804386393),(321,1121523863249158325),(330,117657945710681),(332,1121523866068074712),(334,9187577545775973195927),(339,1121523865061089449),(348,1089992620221554834),(349,423370803921633306),(352,8597218685024632193230),(359,63225878470698),(372,8523413693780991590534),(380,4888642609170149545734679540662426),(381,14794739153262386675778),(384,136905439715529),(392,16617114724944771795730637837180223498),(394,12027664488512367419398),(395,113812741775442),(401,1089954680358510679),(418,1094502817254269082),(421,136903225057464),(423,1094495120404390089),(428,2028466290842674116885172300431366),(431,127007620407462),(432,12175256455500821782538),(433,262473514573395310948597170186),(434,9187577560622870315189),(447,8634062630277010899082),(455,66498926925102680015872140),(465,6752219982737719935000),(468,1247046469598402444110914919839952431605977935049799202810015844524104),(471,7674768884197953249416),(483,1094498968695120058),(496,1085492868750647441),(498,131955691233424),(500,156546505898354161178027518096747805097990),(503,1121528813870399704),(504,14352080346988189212690),(505,12470512453668838203410),(511,1062978719843827884),(522,63140763971218915807341201539184787522),(524,1121528813869506649),(533,465519862336850895076083253388),(535,73752592536779443454320793),(538,74961444137006784366207007),(546,9187564043773251289260),(554,1058472916629209118),(558,1121528814071316649),(572,136904567341208),(575,423388398590615577),(584,8117553796212875042955),(600,14832844956),(601,3023201),(603,7785373756),(604,9187568539678377894089),(605,1585333595462557769),(606,414375148263784470),(607,12618090910408166268950),(608,12765628834750780792858),(609,1558295504352436253),(610,297137346941367964621597106216),(611,12617969311018801094687),(612,21475319825),(613,12281397278),(619,13651113095330338922551),(622,262474119589653374185372729350),(623,194621209395299),(624,16242262243),(626,15705358563),(627,16242229475),(628,1288077325875011610),(636,16711983320),(653,1657391190910009385),(654,13282160193960348811304),(655,129206643695786),(656,487304290122605574901487157182466651111458),(664,1085494518957547689),(665,1080992019110232232),(666,1058470171944542378),(667,1117024664621220008),(676,1067482318263410859),(685,108208048433055081740124230),(689,14905473674646081077292),(692,1058458625931436205),(694,119861331779735),(695,131957301805228),(698,66528037552216),(705,282270278373146871828672757766),(711,11437508310083813433366),(723,202317723697256),(730,15053083660431359901748),(735,134706416476340),(736,136355885252788),(744,12765561280205473407007),(758,3539038),(759,14351864145614343323654),(760,1035945575932575878),(761,14499438098204019736582),(762,14647012050793696149510),(763,14315123789751604543522),(764,2312442300355490579888528234397714),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,3449143),(769,3023169),(770,3514655),(771,3547451),(772,32644465531862044113453116),(773,11031603344631304355874),(774,3514649),(775,1540348726613663766),(776,3416349),(777,117661569302559),(778,3383583),(780,1026919683100868776),(781,963869287847886934),(782,51679127093270),(783,2271889873848535090615370251567138),(784,1598832846787977250),(785,14315123807345938333762),(786,62126098268182),(787,990912324880752787),(788,14647165200672710262850),(791,3221569574),(792,63225878470678),(793,3481903),(794,3547439),(795,3186995),(798,3350835),(799,1121528814205788361),(801,1090000867430719627),(803,157783609884694),(804,3547447),(805,3383611),(806,3416379),(808,5050894460773731803735194545209366),(809,80273610948675),(813,1049465171377447046),(815,3547457),(816,51680737902614),(817,616566986015761329823170355353),(818,3285347),(819,3285329),(820,14942313105852063088706),(821,15052993570294320398402),(824,3187019),(825,193519885656144),(827,3383631),(828,3481935),(829,3514703),(830,1121529364297220297),(832,3318099),(833,3187027),(835,80273610948709),(836,29922832695026112912244742),(837,2842967),(838,3449175),(839,3514711),(840,1630365194696540234),(841,2842911),(843,3514715),(844,711649014735487006),(846,486440442171711517),(848,1657386792527913033),(849,1035908187906162790),(851,1089951383434608754),(852,1080944184179867760),(854,282282369144097637601349091334),(855,1085481323207401670),(856,3449191),(857,468430990793433110),(861,8670960626971927077021),(864,3383659),(865,3416427),(866,21476384816),(867,32342381650910976496230442),(869,13651113095330943262802),(870,1824012830908153922),(871,702641815480746012),(874,4464621029226762076208),(875,1288061931101593622),(877,1117026313418997970),(878,13355929156955920539687),(879,3416435),(880,3449203),(881,287236849347507371761057022026),(883,297140974714950986839901093940),(884,8966135553199758000274),(885,1116972981198831736),(887,544999332895227992),(888,282280555275775397087943393298),(890,2454431560583041301546289728946210),(891,1053922586415644778),(892,193521630543951),(894,544998783139414076),(895,62128581705807),(899,6308724784),(900,132505044328583),(901,63778922938460),(902,3440734),(903,3473502),(904,481935743771099215),(905,128657693171867),(910,118211393175753),(923,1116978479696125980),(926,684627416971264024),(937,837768498281513018),(939,614091105900292577526392914120),(952,1117026313418735794),(960,120406858768467),(967,819735405792378934),(969,837749804301860922),(970,837771247530205330),(972,927821796849270862),(974,16309330098),(976,981864992377716826),(977,13208386729564038815799),(978,66196621669722373959630960),(980,972895730300936330),(981,121509995208909),(983,21475319837),(985,9003105606939157643476),(987,1085489020191482032),(1002,1117010367815032890),(1022,927840490828922958),(1044,1035926881885814886),(1050,1116991675178483832),(1060,1094495120471548102),(1061,1504246261309063238),(1062,1504264403250921542),(1063,125359158403281),(1064,13893189713),(1065,13893189833),(1066,126453501706271),(1067,3383655),(1068,2629919),(1069,127008023109834),(1070,72544220164500477556375686),(1071,8486186887577791701081),(1072,599229175598864247485581377675),(1073,1117024659184681049),(1074,1288079525166702614),(1075,129206509478033),(1076,3547313),(1077,3449209),(1078,3088705),(1079,66528238960688),(1080,1094503917638443206),(1081,128106997817542),(1082,1026940026482163865),(1083,1058471271456170138),(1084,544999332895195216),(1085,193519952723999),(1086,98416425255046),(1087,2892063),(1088,3383390),(1089,8412701700842472407194),(1090,66528238878808),(1091,6107562015),(1092,2891870),(1093,6308954192),(1094,963870386017198219),(1095,13208337187767973437495),(1096,594245071879327059109264850984),(1097,3481959),(1098,16175112368),(1099,66527433572440),(1100,226507516444776),(1101,1058466873409683663),(1102,968389932254576791),(1103,614091710584585833374241325254),(1104,118211393175687),(1105,1026940026280878283),(1106,1026940026280861894),(1107,113813212455110),(1108,72846267160992591470190726),(1109,1026937277300465809),(1110,8412670174545636294795),(1111,3547423),(1112,1360143716006101034),(1113,13893156945),(1114,2621553),(1115,3506270),(1116,1080949679992578107),(1117,13208805619304965660710),(1118,1040450275608043655),(1119,129207784546474),(1120,120410416398475),(1121,69521204589668203077222534),(1122,74962256293718160368271494),(1123,1094477525801844870),(1124,21475319856),(1125,9150688571675958173881),(1126,118211527385238),(1127,837771247731761298),(1128,32989308665882),(1129,13825720464),(1130,1040456872678252694),(1131,1121523864993988761),(1132,963850593868234838),(1133,8966135548799832473746),(1134,3514721),(1135,2891889),(1136,8892267487368991449233),(1137,2028404386284037923462673126735878),(1138,3121473),(1139,990912328639307915),(1140,707150362641645626),(1141,3383643),(1142,2892123),(1143,232760536037143348928926007322),(1144,2580767),(1145,129207314800841),(1146,1040449725382910154),(1147,1044962121573064870),(1148,3383607),(1149,8634058125027915120778),(1150,66528171720763),(1151,1445703312833036319),(1152,7674773372954039386248),(1153,2810143),(1154,9150679553479170785427),(1155,1117010367546597430),(1156,2892119),(1157,3416445),(1158,74962330121229046781821016),(1159,986407080079843475),(1160,1053962173465280650),(1161,1094504467595583658),(1162,396360752975921222),(1163,3416411),(1164,127008023118031),(1165,118211460325577),(1166,9187528005075795230806),(1167,8486484121853924925523),(1168,8486470663288824971398),(1169,8633787858466026315806),(1170,1094498968963571890),(1171,134702188167317),(1172,1094498968963571893),(1173,411077715929231053555777610326019267510278),(1174,16309330130),(1175,972895731307430035),(1176,118211795427475),(1177,132505111175335),(1178,16711983288),(1179,1085489020795486384),(1180,1878064824006098994),(1181,3481969),(1182,1058472370632253579),(1183,131957301846188),(1184,1657386792460812367),(1185,127007553347719),(1186,1414189110826082330),(1187,2621457),(1188,120410080493651),(1189,118211460325511),(1190,950301),(1191,1035947773277192231),(1192,73450582456316567458594962),(1193,62871743471240591371763848),(1194,1089988765688963158),(1195,130307833077932),(1196,108207753172555520635887714),(1197,2028404384168011861222355525255174),(1199,1116979576859156510),(1200,8043748777478558138458),(1201,1396179110363324454),(1202,114363102060679),(1203,1666398390298755122),(1204,1117021362931564587),(1205,1085496717980573866),(1206,481936841202163762),(1207,3959832618),(1208,1089970077414260850),(1209,128103306305670),(1210,170431214968854),(1211,1085492868750647503),(1212,1612345298024710199),(1213,1040455772025569414),(1214,8412701704141543784598),(1215,129206509420683),(1216,129207784136843),(1217,129207314800838),(1218,810742502202261534),(1219,1085496168627437740),(1220,1026940026482221263),(1221,968391031765778567),(1222,1094503917571063974),(1223,517946396431851546),(1224,1026941125456904346),(1225,8523422700980582056135),(1226,13651108582383788974135),(1227,986406529451647123),(1228,125908511481958),(1229,990912328639144083),(1230,1094503917638443174),(1231,3481963),(1232,1860043827621675046),(1233,995415378779332754),(1234,1103514963975757970),(1235,1117012564556595289),(1236,73450730012249808406995078),(1237,170431214968882),(1238,14631010397),(1239,132506722107441),(1240,8486321992267675230262),(1241,1053929181807484958),(1242,65289927304997658451706002),(1243,124806650757288),(1244,1058466323049865370),(1245,16107307057),(1246,1711429987989159996),(1247,136905573990505),(1248,972895730905194646),(1249,1094495120404332698),(1250,1657386792460615728),(1251,1040455773166624934),(1252,8412710711340798935190),(1253,720663362091008139),(1254,9150553451042148909206),(1255,74962293209726508034818248),(1256,968389382498336903),(1257,1612398074918617126),(1258,1026942225236975816),(1259,3375163),(1260,1085496716369961130),(1261,986402681496641734),(1262,114363102093451),(1263,75264635363109006095352008),(1264,1121529363693240532),(1265,127248408177052279909048358),(1266,990912329109119178),(1267,119857371389982),(1268,1094495120471548054),(1269,133605831188693),(1270,1094498968963555482),(1271,1058466322915647686),(1272,118211594494102),(1273,100065222246431),(1274,995408229403074696),(1275,120410617782426),(1276,1288077324264357913),(1277,1094498968359362743),(1278,508965588745044048),(1279,66528171769944),(1280,6308986968),(1281,423388948615282714),(1282,1090003059340124272),(1283,6107578442),(1284,1099011915513651410),(1285,8634067138824709456076),(1286,2621469),(1287,7674741838960152158348),(1288,1657391190910009447),(1289,1121528813870252208),(1290,47834058006550),(1291,132505110650929),(1292,13873392827815452155992),(1293,1040449725517127830),(1294,190221619118106),(1295,1103507267192979656),(1296,1657386792527921231),(1297,8892141388778314014750),(1298,193522167308361),(1299,3407966),(1300,6308954141),(1301,745560),(1302,7248511035),(1303,1116992770998689846),(1304,118761685926023),(1305,113813010128967),(1306,9187577554574280941721),(1307,1099011914909573335),(1308,1121530462130856089),(1309,2629726),(1310,8486475169637500305608),(1311,202317723697231),(1312,508965588073840688),(1313,3468402265407464554518),(1314,1121523315976634537),(1315,1121523315976364201),(1316,1121529913046130869),(1317,8560329705974331457736),(1318,1040455772629557383),(1319,1121530463808970968),(1320,129206576603275),(1321,1121528814205984944),(1322,1094495120471548039),(1323,1058466873409683661),(1324,1040450275608510671),(1325,109416789780668749611425866),(1326,990912328102273181),(1327,1094503917571219657),(1328,4464634540575400067152),(1329,132506923425997),(1330,8892389114798990287048),(1331,1121530461929537689),(1332,986403780672577675),(1333,1896078671618916402),(1334,1396163716932059167),(1335,8707921672962785788108),(1336,1121528814205984976),(1337,136354072559709),(1338,1414162721943052317),(1339,120410483581133),(1340,753752),(1341,133605831123122),(1342,1085496168627699916),(1343,1842027227269890082),(1344,9187573055923462799573),(1345,770096),(1346,1058466323049701515),(1347,1121528812326559913),(1348,66528037625944),(1349,75264524655623515829674192),(1350,8670987648569691291786),(1351,1032477055856009047308482863186),(1352,8486430102296889712670),(1353,279806791112572900514021892156),(1354,770107),(1355,5030639288877096410459539196067996),(1356,579425459663930110651060027592),(1357,14020043460559512240179),(1358,1080993118353596618),(1359,7932924197298468274200),(1360,1080993118353457354),(1361,990912328639144093),(1362,1338782651207984607975840436797446),(1363,837755298906832954),(1364,1094495120404078731),(1365,8855495625552529318092),(1366,118207567044691),(1367,15052930516600733884422),(1368,1035941176207327271),(1369,972895727683575891),(1370,8929206035155875692742),(1371,1085494518957547718),(1372,1085494518957662409),(1373,9187573052624927908041),(1374,1040450275608436886),(1375,8966203116541158547657),(1376,132506990485703),(1377,74962366992199753001500882),(1378,1094504467595583690),(1379,12322848430735546228806),(1380,67963555842068352477073370509482319890),(1381,6937420966373282454330931436748870),(1382,1058466873409495179),(1383,990912328638914717),(1384,1085496717980950733),(1385,522469239996219452),(1386,176477925245016),(1387,9187564043217454989372),(1388,8966104026352293486731),(1389,127008761258150),(1390,136355885252797),(1391,73450951463264434129682638),(1392,1040450275608019079),(1393,8929215044004330766538),(1394,6308716592),(1395,188574365188184),(1396,12618523257621661278278),(1397,202317723664461),(1398,118761684885527),(1399,1026942225773822109),(1400,1040450275608092807),(1401,972895730300870791),(1402,6308986960),(1403,3724368744495445259213762556098501381221564482),(1404,1044962122311057576),(1405,1085496718383489169),(1406,1085496717980852429),(1407,126457662914662),(1408,1121521666105204940),(1409,8670987640872774353051),(1410,1121523315976560841),(1411,981870484633411611),(1412,8560329705974532849870),(1413,1121521666105114777),(1414,9187564043226314096808),(1415,75264561580636860640370904),(1416,963870386016215063),(1417,2621499),(1418,990912328638898323),(1419,522480785271013458),(1420,1612416766616059942),(1421,108208048433055081739894822),(1422,1121529912375042229),(1423,97318256050320),(1424,1630362445917470779),(1425,28790456408),(1426,132502963167313),(1427,1053944579600334891),(1428,1094498968963309715),(1429,9187573055923731357912),(1430,12416606363),(1431,130306826453197),(1432,63777849147452),(1433,1121529911972421813),(1434,129207314809039),(1435,1089954680828477532),(1436,1116994972370567226),(1437,1058466323519676623),(1438,711654509138894875),(1439,6862891406993494630427),(1440,8929215044004330725581),(1441,1103511116020621519),(1442,13208918209852317950050),(1443,7896044219949998620695),(1444,8412701696994047139994),(1445,8486186851288941322263),(1446,1711434386572542012),(1447,102265185763386),(1448,13208413748962376736809),(1449,119857371807834),(1450,1026942225639629000),(1451,1094493471136735379),(1452,1121529913046376658),(1453,1121529913046393045),(1454,1094495119531794579),(1455,1085496168627699915),(1456,9187564043225576104141),(1457,1117019163639873575),(1458,75264524655621865488376012),(1459,1094493471136465043),(1460,16616688715106468934918845048620662790),(1461,133051511095313),(1462,1085495067438088337),(1463,132505044304017),(1464,132505849684173),(1465,1094495670428688586),(1466,202866204278864),(1467,1117026313419071698),(1468,127007486197895),(1469,1044962121035997319),(1470,1089990971155439762),(1471,1058472920455176331),(1472,1040450275608486035),(1473,1044962120431968425),(1474,8966144560948835467414),(1475,1396163716931960863),(1476,1121523315305160857),(1477,7969961829223145488518),(1478,1067478470241165512),(1479,1589832797848731696),(1480,21475762236),(1481,238047958810662),(1482,720663362091008147),(1483,8966090515553747280019),(1484,8966104026902922125513),(1485,423371354281426970),(1486,238047958712342),(1487,72846340947973834312122568),(1488,14362820694),(1489,116009685147786),(1490,1058472920723611783),(1491,972895730904776839),(1492,9150404803113427607606),(1493,8120918041),(1494,1094503917571096746),(1495,1711427238203187229),(1496,968367938397724810),(1497,1026940026213753030),(1498,9187311814154826997899),(1499,1026938926433222791),(1500,131953811923116),(1501,113261911916575),(1502,100066161975350),(1503,132505044336785),(1504,2621493),(1505,1747451634491203618),(1506,122407096840658888262115334),(1507,21475319861),(1508,1819509228529131554),(1509,819754099772031030),(1510,133605831155925),(1511,1094503917571219669),(1512,981904030141407378),(1513,837769598330101899),(1514,188572150399007),(1515,120960977551507),(1516,9187406391946964574286),(1517,3468402267056799105098),(1518,972895731106341011),(1519,601707171482019217629267410998),(1520,1121529913046163637),(1521,940940819793613608618845503568),(1522,62871780391747587306209334),(1523,8523422699330979070151),(1524,1067467472507240593),(1525,238051180077078),(1526,117658348552278),(1527,129207314800721),(1528,91284894117785883143143462),(1529,1837523629790265410),(1530,117658348077135),(1531,963885782534955094),(1532,7896048723000072126550),(1533,282280555275775397087943393307),(1534,1666447868389384290),(1535,8375664068916520566918),(1536,1914089222441812010),(1537,193521630535697),(1538,1058466873409659027),(1539,1085496717511090321),(1540,120410483581067),(1541,1121530463808970936),(1542,491551),(1543,1085496717511073962),(1544,1067482319001608397),(1545,432),(1546,321),(1547,491568),(1548,481936841134981146),(1549,1612416773058781222),(1550,11437229051169768464411),(1551,1711418439962632243),(1552,170434436194342),(1553,8670987648569959596187),(1554,1823994135250722834),(1555,7896026205551489368087),(1556,483359),(1557,71032804635591001771688075),(1558,8670996659618042208442),(1559,30226576909058899888709666),(1560,129206173704365),(1561,7584071739),(1562,1414189110893436978),(1563,8892294512816187121750),(1564,59),(1565,483376),(1566,64684283546847403920375894),(1567,8892294528756957757471),(1568,48),(1569,113),(1570,66497856761726133561598092),(1571,925790),(1572,1044962121707233446),(1573,7584071740),(1574,4243233078744483184682),(1575,30225580694797579968569362),(1576,262473514573408822846990909467),(1577,21475172369),(1578,66497856824778177679360139),(1579,208914994651196),(1580,113260167282749),(1581,13208332681419566997559),(1582,131951999713392),(1583,9187527987483609186358),(1584,14942272563556993196059),(1585,133054732320799),(1586,136353267253279),(1587,136349106503711),(1588,1121528812259319953),(1589,8412670170694258139277),(1590,113261912768566),(1591,131955220676639),(1592,711652309847171095),(1593,1085496717980688557),(1595,133051511095375),(1596,133050571571231),(1597,1121530462130839705),(1598,8892357563211104788625),(1599,131951999451215),(1600,927828394455941254),(1601,62129655480399),(1602,508963938672173104),(1603,119856431865872),(1604,131951865233469),(1605,7584055375),(1606,119857371807837),(1607,113262181204026),(1608,102264245534751),(1609,113262180384799),(1610,56831352556529929865878990329846833225),(1611,51683153895455),(1612,206716307021912),(1613,1121528813870317752),(1614,391843407372533791),(1615,720655664368648273),(1616,21476802716),(1617,30226576909058900492615714),(1618,8707655931444491026493),(1619,66196547657538609962229900),(1620,14942159965319971725339),(1621,1085494517749383337),(1622,1396149423280922662),(1623,7674566196924947456136),(1624,1121529912375025817),(1625,6973711525362110013470),(1626,1080992567254687822),(1627,64684505060910222651138134),(1628,128653464518735),(1629,51682885623881),(1630,111829881506892948957519927),(1631,539769061058762446553242501160),(1632,9150548929847785488473),(1633,119857371365455),(1634,131955221053552),(1635,73450656238788712510881960),(1636,1080992565912535083),(1637,106394622792125097779642460),(1638,62128715923535),(1640,1116994972370542650),(1641,136349911810141),(1642,113260167405646),(1643,114856808354500720858873916),(1644,126457662455839),(1645,1117026313419038930),(1646,9150688571675958173876),(1647,5801383221124669970695344217120790),(1648,121510666338513),(1649,86446239720610825192595478),(1650,1022435325195247754),(1651,9150422815860588953631),(1652,1117024663345430617),(1653,12987435655184253698136),(1654,1040450275608486038),(1655,1058470170803527819),(1656,126457193234599),(1657,86446239585475346231975958),(1658,522479686363365468),(1659,1040455771018895529),(1660,8670987639219748421766),(1661,963872585039945786),(1662,8486466158036507517062),(1663,8966104026349407748235),(1664,53198934889711963091337350),(1665,72544035336753077768101976),(1666,166033839439910),(1667,614091408353108402367861039198),(1668,981886980932223064),(1669,72544035516887715537469528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c24984991401 0xa8c0cd81c08e8b 0x33aa0e0c8cb19ba 0x27409981c11112) (w 0x16942d484e50e8a 0x2fc6818263080e 0x341c1708d0b1a12 0x2c4c3f040bf84f2)) (q (w 0x123c0258d028383 0x126420089050926 0x1d46858a011a12 0x169203ac2e1017e) (w 0x12d414f80bf8852 0x2f0411b47459392 0x1954575866b15ca 0x1d0c38788811276))) (q (q (w 0x218c42f874b0e76 0x11a4230846519a2 0x311203ac2e100ea 0x2f24383423780a2) (w 0x28045f986cd14fe 0x2d341268c2e8e0f 0x210c168859505da 0x1fc441587e1140a)) (q (w 0x112c1f38c470f5a 0x11642328ba101be 0x1bec36f890d08a2 0x1d44408a270caa) (w 0xb443f1459585c2 0x1f723a1c5ad05d6 0x1b4461985e31422 0xb844408c4b1402)))) (q (q (q (w 0x217e09b8b488bc7 0xb842f18a950fc1 0xe240d588908bc7 0x17ac28088c90406) (w 0x1bec35885c50b66 0x220438684b70caa 0x20dc2328461140e 0x208424f87e105a2)) (q (w 0xf9c200830b188e 0x2e8406f844b089a 0x16542f1845108b2 0x30f203ac07505c2) (w 0x35c06841ab81be 0xf9c24c8a4281a3 0x15f206bc497092a 0xf0c36a44b796ea))) (q (q (w 0x11642258ba08b2b 0x6ac39e45c588a2 0x337c39c45e3813a 0x269a36ac0b901be) (w 0x37c39c8cd110ca 0x18741d148638172 0x311c42243a38172 0x2ab4241407580ea)) (q (w 0x222645b86971402 0x251a448c61d0172 0x106c46148cb9476 0x19aa461c40d05fe) (w 0x61c2cb490d893a 0x21ac50c495d830a 0xef444086550e1a 0x218a502c0751116))))) (q (q (q (q (w 0x323457a486381d2 0x1d5e3ab83bd07ba 0x1e42461c8c31241 0x24860c181850576) (w 0x19a451dcbc905dd 0x2f04503835b1487 0x290a1adc8810caa 0x2f045038af5070a)) (q (w 0x11844408655093e 0x17141f38a4388ca 0x28ac23487d510c6 0x1f443c888b70c0a) (w 0x1dbc5214aad8fb2 0x281c17982e50efe 0x171444483e7024a 0x127c45b860510c6))) (q (q (w 0x28ac22c8ba108d2 0xbba556c2e1155a 0x11645154aeb844e 0x65c0c68770969b) (w 0xd5c2f84b75831e 0x31d64ff8822987b 0x171c2f382030de9 0x16b41688ae51782)) (q (w 0x1bec3768655094a 0x222c500838b1102 0x1bf42328c2e8407 0xb444ff8ae51782) (w 0x1fac646c8810caa 0x208c3eb879f1032 0x3252667c2e1155a 0x8ac5e487070d02)))) (q (q (q (w 0x280457284a51782 0x220432a84591116 0x1fac340c8b70d1e 0x162c3eb879f1032) (w 0x2a543eb47079742 0x20661708aad0f3f 0x2212556c5ad15a5 0x195450082eb0bc2)) (q (w 0x2f046174ae59102 0x30be3d387dd1192 0x1f743f186cb0fbd 0x1b2e3a185e905a2) (w 0x13ac26d8c8d0fbd 0x259c2c8818505ee 0x2a5654a87e292cf 0x259c17b84eb185d))) (q (q (w 0x1d0c3658a950b22 0x220437d865508ca 0x3342365c70d0dc2 0x126406f86fd05a2) (w 0x1b2c1f384930b8a 0x259e22c8ba1152a 0x125c06f83790e79 0x2e8448784690b8a)) (q (w 0x179239ec45108b2 0x126437d86550e86 0x22042a684950aaa 0x194c64686a68e87) (w 0x2a563c9868702fe 0x259c54a83790e85 0x114422c8ba1121e 0x206417084e715ca)))))) (q (q (q (q (q (w 0x259e4bb83b88e87 0xbc45d0830f185d 0x1e5c34087d2952b 0x5fc3404ae585e2) (w 0x2a5457283750f26 0x326421c82f1066a 0x222c32a86ed0d1e 0x11f444088b71402)) (q (w 0x10041708ba108b2 0x124c24a83e7080e 0xcd640c87430b16 0x1b5427284ab0db5) (w 0x1004225873d01d2 0x116423486051742 0xb8450088b708a2 0xcd424c88190e86))) (q (q (w 0x1b564bb83b2866b 0x11a42e288631741 0x28ac63a473d88b2 0x230c17287568e87) (w 0x218c17f83070606 0x1cf45d080a5081a 0x18143a1845908d2 0xcd403a82e1116e)) (q (w 0xb6425486fc8e7b 0x5040a186cf0d4e 0x28a43b346cf8272 0x2a9c1688b9b03d2) (w 0x1d5e08a81370e87 0x194c351817f0405 0x1d0a0bfc7930d4e 0x4543ab817f0266)))) (q (q (q (w 0xf9c36542038d9e 0x11a408a83a30b8a 0x1a621d1c13d08b2 0xe8c17287931852) (w 0x114422c8ba1121e 0xcd439e86cf0406 0x22044eb8aa68407 0x139c4c0817f0266)) (q (w 0x17140c58c2282ff 0x11a45d085e3121e 0x26040bf845108b2 0xcd410182e1199e) (w 0x21a4352417f89ce 0x116451587068407 0x2942d443a39742 0xe8c0bf45e38146))) (q (q (w 0x127c44443a385c2 0x4542f688af10c6 0xb843cf83a3066a 0x1a021d1ca0508d2) (w 0x24843c986870ca6 0x116423e81150eae 0x162c1d182e11742 0x2a5a340c33502fe)) (q (w 0xb944fd818d026e 0x178c3408401124a 0xcd40bf84e50746 0x32ec54a8ae88747) (w 0x126466a8c99091e 0x2804435868d0cbe 0x2e8422c870d0bda 0x1d1424745ed927a))))) (q (q (q (q (w 0x13cc2b285ed0802 0x12409b89810aa2 0xcd41708b750096 0x20640bf83a300ea) (w 0x17142d588848747 0x27405281410b4a 0x5fc19a83a30146 0x13043bc417f9032)) (q (w 0x1df44f383358f0a 0x13ce1ee8a508747 0xfa22e2c9eb095d 0x325c3f243e987da) (w 0xb943c5882505c2 0xf7460445ed82fe 0x17c39a8c650d03 0x1bac172878b00ea))) (q (q (w 0x3132343c5ed02fe 0x20ec4208969187a 0x100c3d246cb908e 0x15c454686cb01c6) (w 0xb8463284e70012 0x1a1c172878b00ea 0x205a03ac5ed02fe 0x2b42e04435886a)) (q (w 0x2a421389050b4a 0x10d420280e316ae 0x1d417087e504c6 0x5fc172878b0d0e) (w 0x13941b98c64815b 0x2b420385a9092e 0xb943c5807504c6 0x139a03ac68702fe)))) (q (q (q (w 0xdcc4c1808d0652 0x10344e840ad8006 0x30d221ac0051316 0x10142d445ed85a2) (w 0x50c430426384c6 0xdbc24746878012 0xc0c1cb8ae286df 0x13d427b85808d97)) (q (w 0x1ea40c789c689eb 0x266a367c3251702 0xdbc50547078806 0x282c1bc848e86df) (w 0x1d0e5bf84e08e7b 0x2b8419580230a19 0x1a1e1ba86868e8b 0x1aca3abcc71184d))) (q (q (w 0x92c14546b38616 0x1f2c4d588368497 0x1e960708b668f3f 0x20660c7819510b9) (w 0x2bca42ec9931091 0x25143dc4861864e 0x2c22431c7c90eb2 0x13d45b248698a46)) (q (w 0x14240e6845c9113 0xeea22ecb0d0a46 0x20b418445098702 0x137617b84dc9187) (w 0x1e121bdc39506f5 0x24163be87790e22 0x1a4c03981250905 0x47c378490f90ca))))))) (q (q (q (q (q (q (w 0x46c16988ee8de3 0xbfc257411b80e6 0x16e452748ef85fa 0x138c1cf85c49243) (w 0x159c4c245c595be 0x264e2c385850a5e 0x2dda3dbc39b0f6d 0x2a0467049d789b2)) (q (w 0x1cc60c49fb9516 0xe6c1cf89ce940b 0x14bc1534a0b895e 0x2a360398a92854f) (w 0x1e52549c1ad051d 0x13e44ef4795813e 0x174c28285a093bf 0x26ce4d98786952b))) (q (q (w 0x2bd254bca950891 0x2b7e24c8aa780e6 0x2b9603984511401 0x28aa37fc6ff1089) (w 0xd743484ae988a2 0x112c07488da95e7 0x2202584c3e70f4a 0x23746654b5780e6)) (q (w 0x200a5b3c073116e 0x16a25bbc073188e 0x2dfe22588db013e 0x191e039864702d5) (w 0x180e45a86030b4d 0x1c4436185ab14b5 0x1cc1ae8a2719ea 0x2e061718cc294b7)))) (q (q (q (w 0x1c7a604c8e51721 0x2a2a60cc72d0362 0x108c23d84af060a 0x2f744da447b91de) (w 0x13e627c89fa97bb 0x2fea05fc41d017d 0x1dfc48283a308c2 0x114455943a38f16)) (q (w 0x1f7c59c8a010e22 0x1d4a4fdc0730fa6 0x323a559c23f0482 0x27ee61c849913f6) (w 0x2fee545884f09f1 0x27ee61c87db13f6 0xd6c5e1811f07e1 0x118423282d51122))) (q (q (w 0x1de45008c0d1506 0x1f9c3cb88071002 0x1cc2c584310ff6 0x289c48b83a286b7) (w 0x2a9c1df83c11402 0x10c41ad807100e6 0x27ec1d1c2e30b16 0xe6c23d43f18932)) (q (w 0x13e42118473095e 0x2f0465f43f187e2 0x118423283bf0caa 0x2bd4440822b0452) (w 0x1cc4128a831402 0xfc440d87f917f6 0x1c443ef43f18932 0x1c41ad447b8fa6))))) (q (q (q (q (w 0x139436d83e7120a 0x1b6c1f3847b05c6 0x13944f58c390932 0x1144584435b87e2) (w 0x13940398a01140e 0x12643e987df06ba 0x13e61f88c39191e 0x642c1481b85c6)) (q (w 0x281c29d8503183a 0x10545e08a3d07ce 0x180435884510676 0x280457a890b0caa) (w 0x289c440870d1122 0x1de43de8ab100ca 0x1fec3f388010ffe 0x1c4482453b80e6))) (q (q (w 0x162463e88d2920b 0x28f42d485a10b9e 0x14ec272890507ce 0x30e424c85c30b16) (w 0xe0c18288ef17c2 0x13e4257839f0736 0xfc427289eb06b6 0xd6e27c82e11036)) (q (w 0xfc63fc8b810fad 0x6921adcc3906b6 0x1bec57985e50a36 0x1a54475893b133e) (w 0xd74546848105ae 0x250227cc0730aae 0x237436886fb17c6 0xf0c2ab86c90d82)))) (q (q (q (w 0x275c579451b80e6 0x1f9427c83e70a36 0x12643e987df0fc2 0x1c4465c44f989f6) (w 0x14ee098818e8a37 0xd6c27c84990745 0x237437c43a39872 0x28c446344f98d92)) (q (w 0x13e457946958b52 0x13e63e987df0fc2 0x2409881fd0591 0x1b064db8b89136a) (w 0x4040698bff02b5 0x1b040cc82af0206 0x10a42cd84af0742 0x14141718a970bb6))) (q (q (w 0x112c518844905c2 0x12c426c84f91666 0xe8c24c8c3906b6 0x200c56a88b48203) (w 0x4d429d410380e6 0x1e1c4d98c828a77 0xb8c228810300e2 0x1f446946c18932)) (q (w 0x1b0408046c9829e 0x30e41ad84d909f2 0x2ed422641018932 0x7742eb8505136e) (w 0x1b1c65c46c18ba6 0x1b0422881030d8f 0xb2417181e103e2 0x14ee26c853b031e)))))) (q (q (q (q (q (w 0x7742eb819f055d 0x7436482c903fa 0xc5788ae101ba 0x23ac34d84d0803b) (w 0x7f603981150906 0xb2417181e10d8d 0x74228810303fa 0xe6c1d0853b05c2)) (q (w 0x10742cf8599095e 0x13e408083e7080a 0xd6c25883a309b2 0xcd200ec4991872) (w 0x302466b410180e2 0xe6c4a941fd9006 0x10a45dc81db095e 0x14ac17181dd0bb6))) (q (q (w 0x126426c8c3909f2 0x11040e7850a866b 0x2b4c2d585a50baa 0x114429582cb057a) (w 0x55c0ac833500e6 0x7416e82db136e 0xd6c25884d909f2 0x761d184991872)) (q (w 0x1f840abc5571905 0x1e620acc7d30fbe 0x180a15ec1350262 0x200c65a82990a1e) (w 0x13e660489bc866b 0x4c435482311909 0x62c164452b826a 0x14ee34a88c7080a)))) (q (q (q (w 0x14ec00581f1009d 0xa64522850f0a56 0x56419a8be10742 0xa663a283050932) (w 0xb8c52280711965 0x12640ac83350532 0xb0c02788c68533 0x25ec22085a9058a)) (q (w 0x23b4080433585c2 0x40c08a812d09a2 0x27d2080c07308a2 0x143c00f84b7044e) (w 0x31fc1e185070a1a 0x40421582e302fa 0xcd4002832b0206 0x11445f083a10932))) (q (q (w 0x31fa080c07308e6 0x1344352865f1722 0x1cc0fe845105c6 0x56414c81010596) (w 0xe8c00e89eb095e 0xdec2588c390932 0x55c410401d86b6 0x126400e87f9103e)) (q (w 0x126423d401d86b6 0x200c50887fe8203 0x1b4428d8807196a 0x40417184991102) (w 0x13944f586db07ce 0x1cc61c835b003a 0x296a080cc3907e2 0x1f843e987df0932))))) (q (q (q (q (w 0x1a8420a8a008207 0x289c440890b0da2 0x1f9c65a88030ffe 0x28f2096c0730ff6) (w 0x32e438883e715ca 0x162c24c812d05c6 0x30e408081030b86 0x27ac257838311de)) (q (w 0x761ad801d09ca 0x74080cc3907e1 0xc26c808c803b 0x2754185832f0a06) (w 0x282a081ca3d089a 0x23bc3ed81030846 0x6c414780b90d62 0x171438686010fba))) (q (q (w 0x1ee40398c39003a 0x1bc452141039872 0x280444883bf08c2 0x10c4172877515ea) (w 0x12ec3e887d90f22 0x1f4c24c88b711ba 0x162c08180730fca 0x8c42ca41039872)) (q (w 0x17143ee81030fc2 0x30e43e987e5003a 0x108c51e410380e6 0x23bc505812d883a) (w 0x1e0a0abc01d0b8a 0x198414581b11696 0x566039870d0c02 0x26ac5b18575106d)))) (q (q (q (w 0x7f603984510516 0xa663de86f90f95 0xbcc2c182d5183d 0x310c3cf43358082) (w 0x120c40c8011066a 0x28f41f384050902 0x289c48589170b16 0xcd6039870d0c02)) (q (w 0xbcc02080110b05 0x101424084831032 0x16ac13885a507ce 0x201a020c0730b16) (w 0x1040fe42718dfe 0xcd42288271110a 0xa642a881f70586 0x237451389170932))) (q (q (w 0x1cc3868601116e 0x4b4257839f072a 0x171447781031872 0x12ba020c157003a) (w 0x1020abc305060e 0x106081815705c2 0x1edc081c2271881 0x6c43e54157895e)) (q (w 0x16644ef41fd906e 0x12642a68ae5147a 0xe541cf804102ae 0x23bc2e2812d095e) (w 0x2ef200ec101003a 0x1cc501404185c6 0x55e29785808203 0x1e2a138c0730ddd)))))))) (q (q (q (q (q (q (q (w 0x1cc0b5429999ce 0xc16039843882d7 0x1342183c07309a9 0x1cc242433580e6) (w 0xdee039848286b7 0x134a1d1c0730901 0x1cc26743f180e6 0x10e6039843c8863)) (q (w 0x10ea21ec073087d 0x1cc243443b80e6 0x11ee0398608887f 0x1982240c07313fd) (w 0x1cc442448380e6 0x121e039870c890b 0x1c3a257c073116d 0x1cc37144b180e6))) (q (q (w 0x133e0398ac88977 0x2b2a15dc0730575 0x1cc30e44d180e6 0x13560398ac689a7) (w 0x2b5a28dc0730d39 0x1cc57b452b80e6 0x1656039888a8a77 0x7422cfc07313f9)) (q (w 0x1cc58b41d180e6 0x180e0398a608b8b 0x1c2a304c07310f1 0x1cc37e461d80e6) (w 0x1a56039896c8cc3 0x30ca34ec0731481 0x1cc62646a180e6 0x1b1e0398a288d83)))) (q (q (q (w 0x325a364c0731735 0x1cc23f46e380e6 0x1bbe0398c4a88ff 0x33ca378c07319e9) (w 0x1cc67146fd80e6 0x1c2e03988968dff 0x2a3a307c0730c1d 0x1cc25b470d80e6)) (q (w 0x1c3e0398aac896f 0x232a0bfc07302fd 0x1cc666471180e6 0x15d603985748e8b) (w 0x2f6a06bc07301ad 0x1cc03a47b780e6 0x1d6347843880e7 0x1d5e58887570ee5))) (q (q (w 0x46a149c293119d 0x2d7c1db411b8946 0x159c61885848fb7 0x21e6481843c9037) (w 0x220630b891706f5 0x22160b58865167d 0x16fa445c36711e9 0x22465278c9b04fe)) (q (w 0x19aa44bc05102b9 0xaba45bc46308ce 0x38c49748cb84fe 0xfc41c8857a919f) (w 0xe461e4869b0da2 0x287a477c0eb174d 0x240e2ed85d70a5a 0xfc202bc56b00ad))))) (q (q (q (q (w 0x3ba24ec3bf093a 0x286a2b5c0030012 0x85450949058806 0x159c529421594e2) (w 0x3e4045816a925f 0x2d5c34d408b8176 0xef422c84310177 0x54e0a9807c8863)) (q (w 0x21203bc07702c9 0x42602d815d0212 0x596028812b02b9 0xfca29bc19b0a6d) (w 0x250621c843d08a6 0xd261a4834313dd 0x21024a9c3eb0201 0x1a4c21f496d89b6))) (q (q (w 0x18fe31f8a648d27 0x176a4d5c2510fc1 0x1a5c26049bd950e 0x27561718ba08983) (w 0xb0652782c10ba5 0x1f324ebc5231495 0x140427e81b109b6 0x27ee1f5843c93eb)) (q (w 0x1bf637e88850fad 0x22162a6839314dd 0xef44d7c9af1881 0x27fe1de8aa693fb) (w 0x10f249dc93b0961 0x24e40a54a018d1e 0x280e1ee85849273 0x2fb2505c2e317e9)))) (q (q (q (w 0xac0414a1185c6 0x289e24f8334943f 0x2fb2514c69b08a2 0x8c44094a4193aa) (w 0x237464f83f09487 0x54424f82ef0cba 0x2fe401581391012 0x216642c816a9497)) (q (w 0x292c08680b905de 0x292e5fc802b022a 0xbbc32e88dd144d 0x20243bd8a4b08a2) (w 0x292e5d089d50272 0x54404283e11485 0x2fe4015880d0162 0x173440b4085844e))) (q (q (w 0x16c2fb8b0b0396 0x2f0403d812105ae 0x197c435803d05d6 0x1a9434f816b143a) (w 0x28a4513861511d6 0x1fa43cd880b08a2 0x4e440481150ef6 0x20345fc802b0f7e)) (q (w 0x2e844ea8a4b044e 0xef424f84bc82a3 0x5440868a1f0172 0x1dec5258227010a) (w 0x275409c8809022a 0x2165d08bf90056 0x2120a8c2dd196d 0xd54635469f82ee)))))) (q (q (q (q (q (w 0x2c2c2ba88169013 0xc1c1de807d00b6 0x237c0178177101a 0xef4404807c943f) (w 0x22d432e88dd060e 0x2c405580f7004a 0x76450f81130222 0xbc0bb880d03aa)) (q (w 0xef446f887a9013 0xbc0bb88090106 0x30fc04148098ef6 0x5dc4048813186e) (w 0x20263bd802f0336 0x5c01c826f16d1 0x1a94324828d051e 0x57c24c83f1097a))) (q (q (w 0xbbc17582cb0402 0x49c2fe890c90f7 0xfc400b80390126 0x23740b5828d051e) (w 0x195432e861511f2 0x119423083bd10f6 0x75405c88170106 0x202c089810d055a)) (q (w 0xac43df87e90f36 0xbc0e281770292 0x11443bd869f1742 0x22ac30941279012) (w 0x2c43bd880d0cbb 0x941aa469f824e 0x16c08881930612 0x1f40ea81d900a2)))) (q (q (q (w 0x2c4055869f0106 0x20344048451024e 0x49e4ea802f02ee 0x22ac4098c8b0fed) (w 0xc403e81d587c2 0x7c402783950612 0x2c4055849911b2 0x203402c815b02c2)) (q (w 0x2145d0812702a2 0x80c041404f82ee 0x1264228884f066a 0x7c650587f68157) (w 0x8c4041881307ba 0x2e840bb8c41044e 0xa1c08280a886ab 0xc41848429083a))) (q (q (w 0x14446c825b06aa 0x2bc0af815b0742 0x544406804f0c36 0x5dc0428ba1024e) (w 0xbbc115887a8063 0x13e1f886a50cbe 0x13c1de83b90c25 0x1efc3f4879b1016)) (q (w 0x9405c89d50ef6 0x2140af80310932 0x2e84093815102ee 0x16432e807c809f) (w 0x13c05880af0c36 0x49c4ea877b101a 0x13e018802b02ee 0x58403e849903a9))))) (q (q (q (q (w 0x2c4057861b00b2 0x432054c177101a 0x13c054815f0156 0x54440680310056) (w 0x5dc0428ba1024e 0x13e13e82828063 0x912042c5050ba5 0x176a054c19b033e)) (q (w 0x12c2055c5d31196 0x88414740af933e 0xee41b38be68163 0x17e2082c8ab076e) (w 0x9bc2fc410d811e 0x5461e18306824f 0x22620adc1cb0c3d 0x30dc5f6415f96ae))) (q (q (w 0x89c287886e8397 0x29020eac5850b02 0x182414a82458062 0xef44a6876112aa) (w 0x72c655428392aa 0x7542b3861b05c6 0x138427389550506 0x72e5d08c431026)) (q (w 0x171430e83e717ed 0x30dc52985550a8a 0x139c26c88151482 0x205c621881309c2) (w 0xef42ca41d58396 0x290461b8a13052b 0x7542d58a4f08a2 0x310c40981cb102e)))) (q (q (q (w 0x143c0af41cb89ce 0x205c4aa8283135e 0x16520eacc431026 0xef413f8a4f08a2) (w 0x31041138587088a 0x72c0cf81d50a46 0x72e621881309ce 0x22dc0eaca7f05d5)) (q (w 0x12a43b080310e8e 0x1fa43cd880b094e 0x2d5c32a8c410456 0x18c1de8595154e) (w 0x8bc60b40318fee 0xc41ee8a4080c7 0x1aea018cc431026 0x25540af428395de))) (q (q (w 0x1116129828a86ab 0x1bc11582290d12 0x9b411284ff00d2 0x14bc48e861b0362) (w 0x1efc2878355102e 0x18d440a8c431026 0x12c44498c130c92 0x7cc112c9af0fee)) (q (w 0x310c4098ba103c2 0xc411245f98062 0x17e4621881312d6 0x87c62041cb8396) (w 0x205a0e5c1cb044b 0x143c1aa87a3123a 0x224c40a8c430f7e 0x72c40889af0962))))))) (q (q (q (q (q (q (w 0x72e0188c431026 0xc462189af1025 0x205c28783548bf3 0x310c40985f90a46) (w 0x1826358848686ab 0x72c25888931175 0x1efc0d885f90a1e 0xc60188355101e)) (q (w 0x72e2ce82c50925 0x18e21aac2cb0111 0x23c12b84df0cca 0x6c4145828f09fe) (w 0x17e660a8a0c8b3b 0x9162fc82450ec1 0x2f242698ca90905 0x160a309cbc105de))) (q (q (w 0x172401c80170b66 0x21ac0b5828d051e 0x195432c861511f2 0x1dec12287570c26) (w 0x1fa43cd880b05c6 0xc42c582b10f7e 0xe640b850f1742 0x18dc32f8bc305dd)) (q (w 0x23c2ce82570d6e 0x9160d8828f0516 0x25ac32a84d91341 0xb5430d82eb03e6) (w 0x188426f425784da 0x224c32a84ff05de 0x95c122864511f2 0x6c4158879b1016)))) (q (q (q (w 0xdb452e42458a72 0x14bc122891c84af 0xc42c5850f0072 0x2e843df8c431026) (w 0x168c123828a848b 0x1c9a2cec0310f7e 0x186c177822f0342 0x16dc62188130a5e)) (q (w 0x304c32a86490b3a 0x9142728b5717c2 0x2e8401887bf0362 0xe448e88130a46) (w 0x2db40f840319886 0x2e8462188131422 0x19aa018c1030062 0x286201cc45308ae))) (q (q (w 0x2a9a0f8c6550dda 0x1d425742458952 0x256a2cec30f00eb 0x724009820104e6) (w 0x3ec177808b01f2 0x22e2d6861c8027 0xedc1dc834316a9 0x3ee26d883681f3)) (q (w 0x51624781450925 0x150a009c01305d5 0x94415d40af815e 0xbdc29e87ee8393) (w 0x40c2c2427385e6 0x159431f45b38aaa 0x186e61c87e28c27 0x1ccc5b5861f85c6))))) (q (q (q (q (w 0x201430f8c768c43 0x18fe1b98c2a8c6f 0x189a1d7c393075d 0x187c3c44627813a) (w 0xb6016810e8c8b 0x54a0d5c0db0355 0x1e403b414f829e 0x1e6427893680ef)) (q (w 0x54e17688e518ad 0x10ea32cc45b0e29 0x121c3468a790f02 0x199618789fa8cbb) (w 0x1a7e5808b0b01dd 0x13362cf84cd0de1 0x240235bc41f0819 0x322417646bb83be))) (q (q (w 0x2df435b85d68de3 0x1fe411881528d6f 0x1d0c4e341539006 0xc0298d008e4f) (w 0x24d4154847880a7 0x302c23a82ae88f3 0x67c0d085b71502 0xc0c28447338332)) (q (w 0xa942dc8c0a8e87 0x1d1e051818a854b 0xeea3b0c00319f9 0x1e6e1848781914e) (w 0xb23dfccf10771 0x1a9a016c2a91616 0x22ac1dc47f78286 0x1fde0a087f69013)))) (q (q (q (w 0xc1a405c4590669 0x3ac5db480d88b2 0x1fc01581789023 0x13dc10748178102) (w 0x34606d80d0841f 0x1b2a0b2c17502c9 0x239c1b7439f873e 0x13de473873c86df)) (q (w 0x14a03cc89500f1 0x13d44e740538332 0x4b617f812c8d97 0x4220adc4ed02b5) (w 0xbd41f4410982ee 0x5fe2e1817e87d3 0x2952016c0db0059 0xc2c21e473d88e6))) (q (q (w 0x284c399895690df 0xcac0c7473394a6 0x33fc5c2844f0276 0x2e341db487b8802) (w 0x1664224489990a6 0x2434f89028b33 0x229e4f38aa68d3f 0x1d223cac7950b49)) (q (w 0xc1c1f8845b093e 0x232e2db8a949177 0x22142c282090b01 0x1f02104c8bf0aca) (w 0x54a442c749017a 0x2f4c0fc415380e2 0x101413285a891b3 0xb4416c875a91bf)))))) (q (q (q (q (q (w 0x239e24f87f891cb 0xc1247cc6f502b5 0xe6c3d54901861e 0x125415c84968f57) (w 0xd8e1c283628573 0x24362a6820f0aa5 0x10ea42fc37510bd 0x3343c1491d84f2)) (q (w 0x213c5cf49378f8e 0x3043a6494d8846 0x1d36480843b0f8e 0x3e2480c37915b1) (w 0xf0c3f040f9909e 0x138c522890c92ab 0xd962dc836492af 0x316c0c382f70d59))) (q (q (w 0xe1c179853a8d5b 0x26ec60b43879096 0xc1c1e08bf28a77 0x3a454f495b866a) (w 0x25ae18c896681d3 0x2c3a29fc1a50a7d 0x1d6a4d0c523129a 0x2c1c3eb8119167a)) (q (w 0x2206440816a935f 0x1ce24eac1e90d91 0x724fdc78b08be 0x144d44a0b9386) (w 0x19f62c5867c9353 0xb064fb8b010581 0xe361c2838d0a79 0x284a452c8a511a5)))) (q (q (q (w 0x184a508ca53073a 0x2cb42eb46138606 0x16dc1fd8b3b0b4a 0xdcc1ec89771106) (w 0x286627185e287b3 0x287e1fb846d0895 0xc7c52f87a915b5 0x2f345c547a989c6)) (q (w 0x822514c3f714f6 0x29c2eb420995a2 0x1f7c26d87dc814f 0x26c64d887c89483) (w 0xc22521c4590b29 0x2c321a4cb3b0692 0x7360b68a53039a 0x292e5e78a5f0611))) (q (q (w 0x14405a828102c1 0x49421f40b58012 0x15f649d857c8503 0x21ca49dc2d90ec9) (w 0x203441d431d863a 0x26ec620480f901e 0x141401488a490e7 0xb942ea87b309ca)) (q (w 0xd9c18182a9126a 0x28ac3eb402986d2 0x42440b47b39876 0x16043d982271376) (w 0xe640a380290b9e 0xb941db8367072e 0x114414a845105c2 0x4261b4808c8053))))) (q (q (q (q (w 0x249c0bb89bb0f65 0x14cc0ef810f0222 0x161411387b2828f 0x2d3a0a3c1470733) (w 0x16141138c7d1876 0x1f8426687de8f67 0x249c0bb89bb1876 0x14cc0ef810f0222)) (q (w 0xe5c1c981470f66 0x16ac28782fd06ce 0x30ec2be87e0828f 0xef41eb89771376) (w 0x29340848147076e 0x176c2eb850f0b36 0xc17282590052 0xaa406d82a3126a))) (q (q (w 0xe62014c30305c2 0x14cc1ea83b7072e 0xb8417e84e1149a 0xda428f83b68213) (w 0x17542eb84510212 0x66c0cf827b03f2 0x14014826b1682 0xaa406d82a30006)) (q (w 0xc74184402985c2 0x175c13d826b0b6e 0x140148b0b0bb6 0xaa406d82a3126a) (w 0x554088402985c2 0xc2425a8353005a 0x10a458582a901b6 0x1eac58585db0bae)))) (q (q (q (w 0xa615489350052 0xd2c2eb842d0611 0x1e0423c8b0b021e 0x6f415480db0f7e) (w 0xa400f8027036e 0x1e1c08e89f8803f 0x1f845e382e51786 0x1d3c3f8882b0f5a)) (q (w 0x3104302865f0462 0x2e8400884af1826 0x4a008c2e1003e 0x33ec5a3877500ca) (w 0x1f643a087d10f22 0x7c5898c130cbe 0x197c25786050c1a 0x4e17282e11826))) (q (q (w 0xb627a80299022 0x2c0444a8203060d 0xf541de88ef08a2 0xb440314109805a) (w 0x33ec22d871500c7 0x7c2ca83dd1742 0xb41de810905c2 0xef44ed88c2805b)) (q (w 0x11bc62085950462 0xc9c4c5843508a2 0x4401688ef01d6 0xa4c3ce4011805a) (w 0xb840758005176e 0xbac1138ca4805b 0xb4009410985de 0x24d401440118022))))))))) (q (q (q (q (q (q (q (q (w 0x11cc47740118022 0x8c425b4013803e 0xa607589d0803f 0xb6050809d1371) (w 0x30ec55385731459 0x44666d8a30821f 0x1e1a0a3c3dd12c9 0x8f43c341558b3e)) (q (w 0x4ec09f8950836f 0x236a0efcb8510f6 0x2172101c97b088e 0x27dc1608b010b6e) (w 0x24b420081df02e2 0x166455c41df8802 0x2aec53e83090682 0x2c045408a4f0612))) (q (q (w 0x8f629188951422 0x9ae00389b702d9 0x271c1748023176d 0x112c3ca85d684f7) (w 0xa4e18483f70b6e 0x28f2151c52f1379 0xb0617f846b07ee 0xc7634d86771095)) (q (w 0x1aa21a5c1751395 0x26643cd43538d42 0x23b41d14393864a 0x29641fb83928733) (w 0x216042844887af 0x1122216c7950bb1 0x10d658083091196 0x11e6224850516fd)))) (q (q (q (w 0x1694282809f089d 0x141446f44b78b42 0x12dc2e7844908f2 0x12de5c783f088f3) (w 0x222266c6a10fc9 0x20bc3d884f594fe 0x105c19e88f88ae7 0x121438582750402)) (q (w 0xc1c1c580891882 0x1fcc3d880bb066a 0x23e205dcc4308d2 0x80420b833d077e) (w 0x1214385859504ea 0x1ec40448b371882 0x105e3a884690fe6 0x20e205dc0bb0ea1))) (q (q (w 0x2a2c224850f0d66 0x26e405e8b0114fa 0x1c1c201878913ee 0x1a9c3fb87cd0c3e) (w 0xf74340894b05c2 0x2f0451d45999062 0xefc334882f0f62 0x2a9c23184670caa)) (q (w 0x16644028a7916ae 0x211c3a8882f0fe6 0x166e05d8c431086 0x166c40a845b14f1) (w 0x18da2cdc61b0ea2 0x2f24464459f8b32 0x19a42cf87e3178e 0xc8c2338815094e))))) (q (q (q (q (w 0x20bc3f987b108c6 0x166c05d88470ea2 0x256a191cc130cbe 0x15ce41787f30ae6) (w 0xb8440a80f50f99 0xf9c2b988050b32 0x1264363876b1546 0x12bc46e868f108e)) (q (w 0x310461c87e30456 0x2ec3a8859b0646 0x1f34170861a8177 0x2ec621884281eb) (w 0x17fc0d88cac8177 0x8ac509866b1072 0xef41df82270452 0x211c23184670c02))) (q (q (w 0x121c5538c410112 0x1fcc3d8841714f2 0x1d446218843105e 0x187416a85b48647) (w 0x8ac501855514fe 0x31040448463044e 0x20bc3d88b3714f2 0xc8c4028c431086)) (q (w 0x2ec3a88823093e 0xf0433540bb81ea 0x22dc53c85950936 0x3d625788dd093a) (w 0x1882191c22b1881 0x24421f40bb8176 0x12bc34b811f09a6 0x1a140328000882f)))) (q (q (q (w 0x127c3f987b107e6 0xc1406280cb0826 0xee4185868f0872 0x625788dd066a) (w 0x32e35389310611 0x127c411868106ce 0x440a83270632 0x12bc46e8831066a)) (q (w 0xf7405d83b9076e 0x32a000cc431086 0x2ec41883270632 0x143c00989f48197) (w 0x2d7c07288390662 0x205422c88471426 0x2cd41b3883f0196 0xee418583b70d02))) (q (q (w 0xbe2009c3dd0176 0x25c41c082db04b6 0xbc02d80510d4e 0x238404180810056) (w 0x45408c876b02ee 0x127c2e8835b0fc6 0x89c00080131046 0x2ec1db83571882)) (q (w 0x121c35884af0d2e 0x318c621884307ba 0x4e1ab8a1c8003 0x6322800118f1) (w 0x912017c4690ae9 0xaac14340bb8786 0x19a42308a788197 0xf3c1e581910d9a)))))) (q (q (q (q (q (w 0x19545e08c53046a 0xc6c357423596ae 0x7660ec8b8284b7 0x1b2a03ac45f00e9) (w 0xbfc4b542878aaa 0xbe64c6800085b7 0x592182c0b912e9 0x109c05a43cb816a)) (q (w 0xa4a05ac12b02ca 0x246c18442939602 0x7ec4b143cf9156 0x2c0442e41fb84a2) (w 0x21f9c4ad0956 0x3043e54413924a 0x16a4000445f8e9e 0x11a62948c4888cf))) (q (q (w 0x305a24dc9a90001 0x2a6a24ec7e11172 0x2d5c46881010df6 0x854490826a8ae7) (w 0x15d637187d2842b 0x166656185bb1411 0x12461ba8aef0921 0xd922cdc9130001)) (q (w 0x1004000459f89c6 0x96612c80008803 0x212ec25d0001 0x16e4000425f84be) (w 0x168e2d180008b43 0x22d2c5a50001 0x231c00044e389c6 0x13862c584e08b53)))) (q (q (q (w 0x1032134c58b04d1 0xfdc000440d8b16 0xfee1fd800087ef 0x103a205c58b0815) (w 0x101c000440f8b16 0x10162028000880f 0x22dac5b70001 0x162c321426584ca)) (q (w 0x16e64e180008b6f 0x139a2ddc58b1349 0x162c4f044e78b16 0x18364f680008ba3) (w 0x230dc6db0001 0x162c55a461f9586 0x18de54080008c43 0x2321cabf0001))) (q (q (w 0x27ac000464590e2 0x1a9e53d80008cef 0x2c3a357cb5b0001 0x2cac00046b38b16) (w 0x1b6e56280008d97 0x2b8a38ac8490001 0x162c18047518b16 0x1dae58e80008603)) (q (w 0x23c4cb5d0001 0x2e5c0004795913e 0x1e765cc80008f37 0x225cc58b0971) (w 0x24a400047ab92a2 0x68e0d180008f63 0x23d9cbe10001 0x1dc400047bf97be))))) (q (q (q (q (w 0x1f3652a80008ee3 0x23f1ca370001 0x236c00043c7878e 0x1fde55480008fe7) (w 0x21a2c3450001 0x2e14000434f869e 0x20465248000900b 0x2374c6e90001)) (q (w 0x28240004815975a 0x98e1318000902f 0xe7a411cb290001 0x2dd4000439f8b16) (w 0x2b62c580ac905f 0x2343c58b0d0d 0x7400045e38bc6 0x20c65b98000803b))) (q (q (w 0x241cc85d0001 0x1e94000483f93c6 0x210e2c588908f4b 0x16fa423ccc70001) (w 0x267400045bf8b16 0x72e0e580009093 0x2152c2a50001 0x162c35b47338e66)) (q (w 0x21762c58b7c8d6f 0x1c9a39ec73d0001 0x2d6400047278b16 0xae62c582b890e3) (w 0x243dca0b0001 0xd94000489192ae 0x227e480800086cb 0x21ecc3d90001)))) (q (q (q (w 0x1ea400048a591be 0x162e2c589a08f53 0x2461ca190001 0x77c00048c79496) (w 0x10d621a800083bf 0x2101c2030001 0xf5c000442d885a 0x232e514800087af)) (q (w 0x2468c9e90001 0x8f400048db943e 0x29e0538000847b 0x2088c1110001) (w 0x11e400042c18582 0x2fe05f800088f3 0x2149c2930001 0x85400043f387e6))) (q (q (w 0x237e6588000842b 0x22ccc5990001 0x22e43f040018b3e 0x128c26084ae8b3f) (w 0x23b60248c548983 0x23e625884db1801 0x2042480cb931825 0x1f72152c2a509ca)) (q (w 0x24e2489c7df03a2 0x181c1268c3504ea 0x45c3b6424d9826 0x1f743d187b8822f) (w 0xf0c48a42758fbe 0x1f843a287d29237 0x24961288a049243 0x1b1a3a2c7450f79))))))) (q (q (q (q (q (q (w 0x1d42493c75908a2 0x1a34243492993ca 0x1f3a498c4bf125b 0x254622889358902) (w 0xb7a4abc3dd13e5 0x1692108c21105c6 0x30e43dc4963848e 0x25c624f8aa692d7)) (q (w 0x29e24bac5dd154d 0x2b0455b498b88b2 0x45e08b8824931b 0xfc24ccc22b0a41) (w 0x1164544499d91ba 0x283c1a884489343 0x6bc14849a580fa 0x178c04f8804835f))) (q (q (w 0x1f3a2f1c7ab0826 0x16ac2288b0104e2 0x27dc27287c50fc6 0x1eae20084930932) (w 0x1f2c38f8c7d00fd 0x26a63e283c3078a 0x11c4d4831d07e1 0x1e3c18583470f7a)) (q (w 0x1eac3e687150f3a 0xc2424c8357069e 0x183424985b913ee 0x104c13287b10802) (w 0xc763e284e50bc6 0x178c20981cb0fc5 0x2a1418e41cb8f8a 0x2c043e688390f1e)))) (q (q (q (w 0x104c132840113ee 0x1f2132c7c50bc6 0x2744010806102f2 0x1dcc0b580b9089e) (w 0xcd434d813f0c2a 0xe843e6873d08a2 0x50c25a87bf0736 0x186c13281150272)) (q (w 0x12643e285e30802 0x1f2a030c1cb0cee 0x24541de83c3139e 0x13941b685451602) (w 0xc2c190832b0f7a 0x10043e2844f13a2 0x1144418835700c2 0x134c3b941798f9a))) (q (q (w 0x4540bc80b901ce 0x1f2a0bcc4010926 0xcbc28285811236 0xc2459783670f7a) (w 0xd0c22884251146 0x113c46885a50616 0x5e43c7809d0146 0x20c424983570096)) (q (w 0x5e603084010f8a 0x2cc415b85ab12c5 0x31b20e5c7b905a6 0x21ec08a81cb027e) (w 0x10045778b550eb2 0x54435286070932 0x11443de87c502f2 0x11bc24c8b66827f))))) (q (q (q (q (w 0x1f2c0bc813f08e2 0x197c5758078827f 0x126422883350d4a 0x3e209fc13f02f2) (w 0x3e609f81790f8a 0x4f41de84bd0ee5 0xb408a878f17ca 0x100452c84e51372)) (q (w 0x1f340bc849900c2 0xb607c88d10172 0x155430b890b175d 0x1dcc3ac85510dae) (w 0x4f444f87f70f72 0x122c04e878f150a 0x2e43e681790932 0x4fe20080f911a2))) (q (q (w 0xcd437c84630409 0x72e34d86fb07e2 0x3843b9802d1775 0x16e41bc8061031e) (w 0x3e43e688d1027e 0x1f2c0ef8ba8827f 0x237436b86f90ee6 0x2cc43828703115e)) (q (w 0x234405c84990bd2 0x1d64169802d0f7a 0x184272831f15de 0x5e43e280f90e2a) (w 0x1dcc5d48a7883bf 0x16942168247006e 0x1f0c3dc81df0b56 0x126420087bb0f1a)))) (q (q (q (w 0x2bbc3ac850511a2 0x1c5403084e5063e 0x4fc0bc87c501f2 0xb601687bd0082) (w 0x2a8a01bc4d90ab5 0x14f459385dd17fa 0x1b0c1db83570d82 0x121c0a584990dc2)) (q (w 0x11443e389b114f2 0x2dc41a487c9124e 0x117449a40418f8a 0x18627087cb08a2) (w 0xd2403082950081 0x11443e287cb16e2 0x3e622882948083 0x3e44a18b150f1d))) (q (q (w 0x1f14184841b0922 0x114453c8499124e 0x14f40f68360827f 0x4fc3e389b111f2) (w 0xc2420d8aa30f72 0x1f242ab847d124e 0x1b0c24c87c50692 0xf3431186710296)) (q (w 0x165453c838b094a 0x1eec3e183a708a2 0x23e4021853c827f 0x155c3e487c71362) (w 0x222431187cb0ce2 0x1f0c17f8333160a 0x13843e487bd0f76 0x317c4d889588087)))))) (q (q (q (q (q (w 0x4fc3e58a7d0a46 0x3e43de83490086 0x121c35885950716 0x12943e2814b0d86) (w 0x114451587c114f2 0xbb41918ca28087 0x1e343e18a13044e 0x4fe5ab86550f76)) (q (w 0x16741f38acf0ead 0x1f2c09f87c70e9a 0x1f0402183c30782 0x126407c89271456) (w 0x1a34228859514f2 0x2c2c5808031090e 0x28bc2e540438f8a 0x28ac3e040f98f9e))) (q (q (w 0x10e0218950827f 0x1f040218a770e89 0x11442ca83bd1456 0x2b4403089b082f3) (w 0x28ac3e0804309b2 0x77e0bc87cb08a2 0x1f2403083a90f8d 0x1b8435889510b86)) (q (w 0x77c0a586c3090e 0xbec34286cd0d7a 0x5e402087bd0782 0x1f0c2ca8a2b0f82) (w 0xe0c2288a79094a 0xe92030c7bb0086 0x16c030836d0aca 0x1043de83c50e3e)))) (q (q (q (w 0x12641de81790f96 0x28ac53c85950f82 0x106021892708a2 0x121a021c2ab0ea5) (w 0x242418340618dc2 0x77e48b814a82f3 0x12ba0f6ccfb1241 0xa3c3e042659402)) (q (w 0x275c434867c85f7 0xc7e2ab88f8863b 0x2252197c1b11201 0x310c41643438206) (w 0x444fd43438686 0x5521a3c69901a2 0x22ac20f85d90a1e 0xc2c1dc83bd07ba))) (q (q (w 0x1a3421d843d08a2 0xf9c49e8785090e 0xf920aac3430ef6 0xd3e1a183030d3e) (w 0xef41a78977036d 0xc2c1dc83430e32 0x1e14243868d087a 0x1e2c1548155127a)) (q (w 0x1dec1f380b902fe 0x344170877501b6 0x6de496843a82ab 0x2e40aa856b068e) (w 0x5563bd80a107ce 0x1e2c154c459036d 0x102420f8a390ef6 0x2841f380b917a2))))) (q (q (q (q (w 0x143c573843a869f 0xd1c0088b7b0f16 0xf9c05c856b01de 0x5560aa877b0142) (w 0x121c1dd868d10dd 0xf9c05c834f06ea 0x3460aa80d10ef6 0x5564ef829d0e4d)) (q (w 0x1e1c0aa802f0f15 0xbfc1fb841f01d2 0x110c05088ef0d32 0xe641f8402f81a2) (w 0x5743aa84a101d3 0xd5c023804b077a 0xf9c0be83bb0772 0x110c4778699088e))) (q (q (w 0x107421080df0142 0x2dbc06883f50efa 0xbe01780d1088e 0xd0c16d88ad0da9) (w 0x5561a1880881bf 0x37c0becc430f0d 0x110c4778699005e 0xbe06884470142)) (q (w 0x1bfc068c1250d25 0xb8414ec7290e42 0x17c1ab800f06ea 0xd7c1eb42db87ce) (w 0xeea1a3c4fb0e4e 0xbc22188ef05b6 0x219216dc0b90142 0x310c3f040d181a2)))) (q (q (q (w 0x1adc1a38072869f 0xee445583f70542 0xa6c22188ef0142 0xeec025837505b6) (w 0xfd440440738686 0xb843c980d10f42 0xeec1ab82db00e6 0xf9c05c844311de)) (q (w 0x1ce1a1802f0142 0x2e84243868d1239 0x2e4077801105c2 0x34603980a107ce) (w 0x330420f85331469 0x10ec45583dd07b6 0x17c346800f0772 0x6540c983e7090e))) (q (q (w 0x6ac5d98343032e 0x28405c80d101b6 0x3461a18073005e 0x103c18182f90a11) (w 0xfec18440db8812 0x25943c084e106be 0x3be1a1850d1306 0x344286818f01b6)) (q (w 0x3465d180730142 0x36e023804b02b9 0x207c3eb89450ec5 0x185c3268917087e) (w 0xa720aec6fd135e 0x57406d817700be 0xf9c05c835706ee 0x10844d1802f0ad6)))))))) (q (q (q (q (q (q (q (w 0x1cc06882e10812 0x34446083bb0142 0x1ce0bb8896805f 0xf9c13282e11741) (w 0xbc223830b0172 0x1cb43d1872e805f 0x1e8c3c140d18e3e 0x34402f87730f0a)) (q (w 0x2c2c24386b1137e 0x1e044c185bb01e2 0xbc05080f7004a 0xf744ef40d18686) (w 0x102c2dd82ff01a2 0x1e040788b0b12ca 0xbc05080f7004a 0x25dc43940d18686))) (q (q (w 0x259406883fb1156 0xd0c01780a101ee 0x3c60bc843a81a3 0x1e2a0aec84108b2) (w 0xf9c05c82a918ce 0x6ae068802f0062 0x57440784db0d21 0x1a3c361843b19d2)) (q (w 0x2d5c257814b0d36 0x6ac1ee88ab07f6 0xc41f380b901a2 0xd5c4b283bd1306) (w 0x28407b80250776 0x8c0778343005e 0xbc05080f7004a 0x57664383f081a3)))) (q (q (q (w 0xef45ab805f0d36 0x28407b80d112ca 0xd5c07441ab805e 0x944b283bb077a) (w 0x6ac18b877c81d3 0xbc07b802507ce 0x1df20d5c0a101a2 0x2f5421d429b940e)) (q (w 0x2e4503882508b2 0xbe414d89df0062 0xeec1de83570702 0x8c00183e712ca) (w 0xc0c17f840f004a 0x2f440a38409083e 0x28407b80d10356 0x111c40440d1805e))) (q (q (w 0x3de1a180d107ee 0xddc34c805f001d 0x284007c0dd0776 0x51e07b80d1088e) (w 0x6ae5a9849f01d1 0x51c07680f707ce 0x3a207bc0a1005e 0x3b2074c77d13ce)) (q (w 0x28401783e70356 0x34422380a1001e 0xd5c165847a801f 0x153c2a982c90aaa) (w 0x220448781150f26 0x63c43e87a1093e 0x2e406e8bb10d32 0x51e06880a107ce))))) (q (q (q (q (w 0x304c324894f05f5 0x252c1de80b9110e 0xbc0a380ed01d2 0x6ae1f380d10142) (w 0x15da14dc3bd110d 0x2d5c2e286d112ea 0x1364287829b1042 0x3a40d589c70a16)) (q (w 0xef45d180f707ce 0x3b4007894b07ba 0x111c050802f028e 0x1a5c21f400f81a2) (w 0x111c4bf800e81d3 0x344223898301a2 0x3de44e80d0801f 0x27cc0a3cbeb1825))) (q (q (w 0x271c05c81ab90aa 0x138407b83751746 0x344200802f001e 0x3441fa84471012) (w 0x26cc29e429b8686 0x52c49186c30e12 0xa6c3c286990f06 0xdd41848ba3138e)) (q (w 0x138407b835706ce 0x344050840107ea 0x244207bc343001e 0x1924182429b888e) (w 0xbc3b987831826 0x2e8c1af8392853b 0xa8622383b909f6 0x69c154cb9d1825)))) (q (q (q (w 0x2e41fb82a1068e 0x110c1dc802f0ee6 0xa86068829d088e 0x13844e3802305d1) (w 0x344017829d0542 0xba40e1429d801e 0x3c270802f0046 0x94453541c381a2)) (q (w 0x1a8c3c984db090e 0x1d0c31042a18dee 0x3dc0688443088e 0x28343b142db801e) (w 0x2d5c32a89ad0746 0xeec1ab84af0d2e 0x27cc60c828e85f7 0x45402f82fb00e6))) (q (q (w 0x3b4609864909a6 0x70c4e382db0006 0x18842708421083a 0xbc05083e70172) (w 0x34407b84470886 0x5720e1c29d001e 0x1a6c1dc83bd00be 0x3dc09a807316ae)) (q (w 0x3b40688447053a 0x1ce050802f0006 0xd3408981cf037d 0x13ec00183d7068e) (w 0x5540d5817b0772 0xa7422180b900e6 0x34422381c307ee 0x284017800301da)))))) (q (q (q (q (q (w 0x6fc13b850a80e7 0x66c0d583b911be 0x37c00180b702aa 0xb2c29d40b787ee) (w 0x15402e83ba8227 0xfdc06f811302c2 0x22ac6574055826a 0x3f407f80b700aa)) (q (w 0x111c22180b900e6 0x3440e183f7053a 0x284017800301da 0x33841dc402f8686) (w 0x70c07b802f07ee 0xee2017c0d1088e 0x181437f405593fe 0xd0c1fb88ab095e))) (q (q (w 0x3dc05c802f0772 0x34422381c3053a 0x3dc007829a805f 0xa82007c0d1005e) (w 0x1964078402f92f6 0x1761f383bd07ba 0x268a039c2e5001d 0xef40bc40b78912)) (q (w 0x3cc13c89650876 0x2841f380b90062 0x58c39b40d180e6 0xfc416589a70942) (w 0x195434d82eb060e 0xe04025804716ae 0xf54210841d07ea 0xee41a183bd12ee)))) (q (q (q (w 0x2a9a076c0d1088e 0x11c13e8163135a 0x7741c082af0096 0x107c20e83f51206) (w 0xef44bb83d50842 0x1cc22184470772 0x172023c34301da 0xc407989650e22)) (q (w 0x1cc05080b9008e 0x1a9432f8946808f 0x25941de805d1176 0x28405c803101e6) (w 0x176023837300e6 0xddc02e8a0712c1 0x3c1f3804706e6 0x6c4312404786ae))) (q (q (w 0x1b3c3c786a300bb 0x1cc05080b90d52 0x3b6221800f01ce 0x3c661088b503f9) (w 0x3c407bcc430f95 0x2d5c32a84870c02 0xf3c43940f180e6 0x3c417484e107ee)) (q (w 0xd0c00780e700e6 0x27142598c0281e3 0xddc1b580f081fb 0x23ea076c04701da) (w 0x2234012802301de 0x3b4050807301e6 0xfec455887281df 0xbfc4ef40f18686))))) (q (q (q (q (w 0x3c6078840b0b76 0x3c407fc3431765 0x3cc01283b901a2 0xe0402380ef0142) (w 0x3be03980ed111a 0x3c618183670811 0xbfc20f89df01a1 0x3fc207840905f2)) (q (w 0x9407880ef06e6 0x11c07680f30046 0x1f92012c0730142 0x65c4234047822e) (w 0xddc20781950326 0x36406a80a106e6 0x3461a1800f004a 0x1a5c21d8459008d))) (q (q (w 0x152023c4af0d1e 0x29c4d684e50a0a 0x5bc06d80470ba6 0xe04210841f05c6) (w 0x2e42b6840f0812 0x2dc039803107ce 0x3c01280d901e2 0x168a023c0d10142)) (q (w 0x63c3c782e3005e 0x107c4bb8352805f 0xb8c01783b90f26 0xdd443e82650616) (w 0x35401880d1008e 0xf9c05c802501b2 0xd0c039800f0142 0xf9c05c8264801f)))) (q (q (q (w 0x1cc22380310616 0x992007c00f0776 0x3f2012c3b90616 0x3c224402f87a2) (w 0x156206801c808f 0x822039c52f11ad 0xc22050cafd0686 0xd0c45440a78686)) (q (w 0x3461a18874816f 0x2a06ac3430c3d 0xd0c5b2400b8686 0x3b61a186b281b7) (w 0x213a077c3431601 0xd0c57740f18686 0x3f61a18b0a81e7 0x25f207fc3430f29))) (q (q (w 0xd0c5db41138686 0x5561a188d4822f 0x26420b7c3431105 0xd0c30c41798686) (w 0x64e1a1898882f7 0x27220cac34312ed 0xd0c40241ab8686 0x73e1a186628387)) (q (w 0x1b520eec3431691 0xd0c41c42098686 0x9e61a183e084ef 0xa0a13ec343108d) (w 0xd0c45542838686 0x4161a181048537 0x1a14ec3430c7d 0xd0c44c40078686))))))) (q (q (q (q (w 0xabe1a1894c8543 0x184a16dc34310bd 0xd0c1ec42fb8686 0xc1e1a18876860b) (w 0x231a184c3430b15 0xd0c13d43178686 0xd1e1a1843484f7 0x259a135c34304d5)) (q (w 0xd0c616434d8686 0xd261a1834886a7 0xfca149c3430525 0xd0c2cc435f8686) (w 0x8561a182148717 0x12421c9c343079d 0xd0c2f143998686 0x1fa4066860e8687))) (q (q (w 0xbcc0f480ae8747 0xea63e883a585ee 0xf3e52c800f19d9 0x1c41e8c2e30eed) (w 0x1c8a1eac7e70752 0x1ddc2c083dd00be 0x2d8407783ce87af 0x155429183d687b3)) (q (w 0xf540a586c304e6 0xf3c1d143db8a72 0xf5c287870b08a2 0x1a3c3bb83db0fea) (w 0x1b0c1398555095e 0xb8c29c83d50296 0xc943c080d084e7 0x9cc1d443a3879e)))) (q (q (w 0xea624c84bc84e7 0xf5617a82f71329 0xf5e2718afd062d 0x183a104cb3b0411) (w 0x494066843f0d16 0xd4c1e787eb0fd2 0xac417a82f307ae 0xac613987ef09c6)) (q (w 0xac41edc0710fcd 0xbd417982808563 0x18603083d48503 0xc1c3f742b18562) (w 0x3d584e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121525515335147634),(3,98967590600871),(5,98967590600843),(6,981883686357368922),(7,14161666199),(8,136903090692231),(9,190229135450138),(13,19109802627393729415829663466943692834),(14,995415378846400626),(15,62129387012176),(18,936862527785680918),(20,968389382498607239),(22,986406528108871734),(23,508965587872251921),(24,14362787926),(27,108208048433061136637419590),(28,15052993573043837698114),(32,119309226369078),(33,75262495293066586417733690),(35,972895730905170071),(39,136904768463029),(41,6494033124652429222027),(42,66801195282514881545879698),(43,72845898136035275971076235),(46,62129319632918),(48,63226415374391),(49,483345),(51,1825612478804273427332050008104978),(54,1121528813870096557),(57,9187564034427402395801),(58,544983388365463574),(59,66498631664601462463430801),(60,132505983983792),(66,75264635322574959376261330),(68,60),(69,66528171884636),(70,1058470170803519626),(77,1040418382992457758),(80,1085496717980836020),(83,14228750536),(84,16107610289),(85,9187523502580377649304),(86,8670956116773820227699),(87,58830449360938),(88,170427993694230),(90,544759207414955676838015410315),(91,8892366588004559020166),(93,7583948829),(95,121510330515570),(101,75264635128894884081246356),(104,119311441690777),(106,9150643533480191475826),(107,8080583716077814079510),(109,9187564044874642219212),(111,8892299034010014236811),(114,132506856317129),(116,1932094273424539674),(118,9187564043225978830963),(119,136903762043084),(120,14832836817),(121,121510733349021),(122,15052993574142812373017),(123,16107618358),(124,13873068536200447066166),(125,8855473046524315656291),(126,136903761952921),(127,74962256311735308865028210),(128,50583642456090),(129,177),(130,1040451924674601105),(132,1441281634741862540),(134,2312442300355490579888528234397719),(135,7584055355),(136,9150602992287317287026),(137,986406529988247702),(139,118211392749703),(141,409868251980709917),(142,117570471193471488694116358),(144,117570471175457090184601610),(147,2312442301262406305528384630046738),(148,6715331001493094449206),(150,1035949424760234190),(159,119858981961782),(162,66499000698567076326113426),(163,6912663574),(165,416),(167,8154397715624180719752),(168,193521630511183),(169,8855419053356834324511),(170,127008023109782),(171,1121528814205796521),(172,1035914785914806322),(173,277330306866150144393750085666),(174,1585386925266173968),(175,8121122920),(178,8117283551094550700171),(181,157232243359766),(182,1121528813870399654),(183,986403230916870298),(188,120410416431258),(189,98968060395688),(190,16107421726),(191,126456119214201),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,119311441748175),(202,132505379938511),(203,99515601338502),(206,8892398125847945208020),(208,1121528812594897041),(209,9187577556224219463794),(210,4464639043075850993704),(213,995413729243398294),(215,1396146124410241031),(217,255045873673483131460744527882),(219,48384350765078),(221,71637378225854510466957447),(223,100066833784966),(224,175937968095344),(225,986406526230118514),(227,7302553858654636807934968194465862),(228,517946396431958042),(229,8356639990833826405867060426457113),(230,9187564045975429071030),(231,75264524660127114047447193),(232,517972787932479526),(234,1842148176166191138),(236,127006882013353),(238,986399382491603098),(239,347),(245,264949393987766173110248816646),(246,8855401038963023216698),(247,10994736881380184383498),(248,1855615551587426392),(252,102266125508746),(253,94912114339021036592750641),(254,1080990366620844071),(257,4685796232327918672635962653196402),(258,63140682836628136580608174587552268354),(260,72846451587903680564248774),(263,130304208887976),(264,103915929870495),(266,75264524642104469267742834),(269,8892389092256384262289),(274,43),(282,36573695756985131434524689),(283,66497856761726133561598091),(286,9187564043225575850098),(290,655389),(292,166037463367722),(293,1396179110094872614),(294,517972786523103285),(298,11289668611578937106450),(299,8670960626971792859293),(300,100617462112370),(301,1085494517682487497),(302,102816485367922),(303,99517816004722),(304,9150548930945954291766),(305,1017931725567844466),(306,47834259308566),(307,837769598330101906),(308,819754100241612915),(309,9187564043223227007144),(312,66528238862424),(313,1085494510970495031),(314,886435798775119776134854410298),(315,69823546729544850863652978),(316,132505379938449),(317,1040455773166624950),(318,8043744285425212391538),(320,1558295503346032671),(321,8670956116774760177821),(323,9150670554527931367533),(329,9187446934790850691186),(330,1712216),(332,9150422816962517073970),(333,116562259992721),(334,1058470171944542347),(336,130306356666570),(337,1121528812863619241),(338,9187564044872695849074),(339,1121528812863414441),(340,3691298838),(343,1085495068377948360),(344,8892371011879525867551),(348,8080637785666051260531),(349,32438948806682),(350,7600900817820719300686),(352,9187514494833447780466),(359,63225878470698),(365,986402131270672523),(372,8523413693780991590534),(380,1058472919313989746),(381,1121528814138679501),(384,136903225057395),(386,75264524660120517112094834),(387,129207314800794),(388,9187564043225978699891),(392,16617114724944771795730637837180223498),(394,12027664488512367419398),(395,1058472920589369458),(398,75264524642109967228846195),(399,517976086736068650),(401,41),(407,6912663602),(410,23623073880),(417,8338914727845095194738),(418,1049459124130234482),(419,75264155635162102235725938),(420,1058466323519627468),(421,716158662482206859),(422,132505379922118),(423,16107651130),(425,1058470171944542394),(426,189),(428,2028466290842674116885172300431366),(429,1558296054712582170),(431,75264155662188648540119154),(432,12175256455500821782538),(433,262473514573408822846990909450),(434,1121525514999603314),(439,1053963273782313099),(445,1558296054712647706),(447,8634062630277010899082),(451,55497419007054343473973257905663180870),(453,9150643533480057020530),(454,1630361895557537869),(455,66498926925102680015872140),(456,226506979254320),(457,968390482010407057),(460,8080619774019407945867),(463,1067473522573025395),(465,127008023109785),(466,7181197371),(468,995339500194578454),(471,923349534779777160),(483,1017931727581429874),(485,4462655047742924050855373231497355),(487,127008090284239),(488,12549906462),(490,72846304013945589771821111),(491,8892389116448593272946),(492,1121528813870309583),(493,13824974879),(500,2332724718724998253256490438705158),(503,1121528813870399704),(504,23623073872),(507,118211795902578),(509,120410819158130),(511,1062978719843827884),(512,120410953375858),(514,118211661160562),(515,120410684416114),(521,1017933926738837618),(522,63140763971218915807341201539184787522),(523,50032745373715),(524,1121528813869506649),(533,465519862336850895076083253388),(535,73752592536779443454320793),(536,114907086028887),(540,1540279456911376406),(541,1540279456911474710),(546,1396179110094749715),(554,1058472916629209118),(558,9187564044875917443254),(559,8855256894083166822423),(563,124258908258418),(564,1121523315372531878),(572,616564568016476080483823935602),(573,3984911101120263831612),(575,50033617788953),(576,8121114712),(577,3691397142),(578,8121122904),(579,420),(589,8486470661086043594866),(590,1080966175620202544),(599,428),(600,424),(603,508963938672181296),(604,9187460451637516640371),(605,35063091961364546388115530),(607,12618090910408166268950),(608,481935193209544730),(609,1558295504352436253),(610,297137346941367964621597106216),(611,12617969311018801094687),(612,21475319825),(613,12281397278),(614,136351925076081),(615,8296332496021207130562548075782162),(616,846853145309220565352855535686),(617,2080587798),(618,1504253408134668358),(619,13651113095330338922551),(622,32040297801453765893636102),(623,194621209395299),(624,15705333875),(625,129208120270962),(626,15705358563),(627,15436898419),(628,1288077325875011610),(633,1085496716705276043),(634,224856839094306),(635,990912328639283339),(636,62129588371516),(653,59378997092381),(654,13282160193960348811304),(655,129206643695786),(656,487304290122605574901487157182466651111458),(661,1121528813869301820),(664,1085494518957547689),(666,1058470171944542378),(667,1117024664621220021),(671,7342531893376476957884493351698472),(676,1067482318263410859),(689,14905473674646081077292),(692,1058458625931436205),(695,131957301805228),(697,4243165518150721036314),(698,927843783927250975),(702,62129386946608),(705,282270278373146871828672757766),(711,11437508310083813433366),(714,720976),(717,1062978720179241074),(719,1080966175620202557),(720,136905640812658),(721,134155586650226),(722,134154512908402),(723,202317723697256),(724,842271545871089778),(729,16174940269),(730,136905641074802),(731,1062974317032202355),(732,986406529451376754),(735,134704335847539),(736,136355885252788),(738,63779392733266),(744,1121523865061326963),(758,172630506692658),(759,14351864145614343323654),(760,1035945575932575878),(761,14499438098204019736582),(762,14647012050793696149510),(763,14315123789751604543522),(764,29),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,3449143),(769,544999333566283856),(770,3514655),(771,3547451),(772,359),(773,11031603344631304355874),(774,1017933926604423282),(776,3416349),(778,3383583),(782,7785513052),(785,14315123807345938333762),(787,120960977133715),(788,14647165200672710262850),(791,3221569574),(792,63225878470678),(793,3481903),(794,3547439),(795,9187564043225643262066),(798,3350835),(801,8892389116448459006066),(802,1058473471284658290),(803,247718872306892822),(804,3547447),(805,3383611),(806,3416379),(808,5050894460773731803735194545209366),(809,80273610948675),(813,1049465171377447046),(814,986372986695770134),(815,3547457),(816,66528171753532),(818,103367400792108542871592982),(819,3285329),(820,14942313105852063088706),(821,15052993570294320398402),(825,193519885656144),(827,124259646742642),(828,3481935),(829,3514703),(830,1121528812863561843),(832,1085487920612253835),(833,3187027),(835,8080637788417044865139),(836,29922832695026112912244742),(838,3449175),(839,3514711),(840,1630365194696540234),(842,58827899101234),(843,3514715),(844,711649014735487006),(846,62129588273200),(848,925755),(849,1035908187906162790),(851,124259109585010),(852,1080944184179867760),(854,7261384920476589719399252239728646),(855,1121520566459342962),(856,3449191),(861,70427603765925104204365964),(864,517972787932512298),(865,3416427),(866,21476384816),(867,720925),(868,32989308600346),(869,9187564045425673175154),(870,1824012830908153922),(875,1288061931101593622),(877,1062978720179503218),(878,13355929156955920539687),(879,3416435),(880,3449203),(881,6107389983),(883,297140974714950986839901093940),(884,8338910223695174844530),(885,1116972981198831736),(887,925756),(888,1441283832623792176),(890,2454431560583041301546289728946210),(892,193521630543951),(899,990912328974688403),(900,132505044328583),(901,8121024600),(902,126034796857422979273547858),(903,544998783005163580),(904,17),(905,128657693171867),(906,986407080079966322),(910,118211393175753),(921,616566985978867816384903127154),(926,9187464955233519591538),(931,806238351946498182),(936,8117553798412569755763),(937,837768498281513018),(939,963870386419859479),(944,1035945575932190859),(949,1121515066753458290),(952,1117016964482875506),(960,13893214406),(964,986399381619105906),(967,819735405792378934),(969,837749804301860922),(972,927821796849270862),(973,7969961827575354515570),(975,11438062316066542846002),(976,981864992377716826),(977,13208386729564038815799),(978,972895727683526770),(980,8671010164368401842290),(983,21475319837),(984,1017933926738862194),(985,1121520564580032626),(987,414381199403401290),(998,986407080079450226),(1002,1117010367815032890),(1005,1085496168627699919),(1009,1099002568590942322),(1017,8338874179505261527154),(1019,986406527370879090),(1022,927840490828922958),(1029,193522167414871),(1030,193522167373904),(1032,1121520564311597170),(1034,1058472919582457970),(1035,1099007517198532722),(1036,1080993112984207494),(1037,1085496716772851885),(1041,1017933924591100018),(1044,1035926881885814886),(1047,1116972981198831730),(1048,990912328974811250),(1050,1116991675178483832),(1055,127243907139973097386860582),(1057,9187564043225643245683),(1060,1058473471284396146),(1061,1504246261309063238),(1062,1504264403250921542),(1064,13893189713),(1065,13893189833),(1067,3383655),(1068,176473696845846),(1069,127008023109834),(1070,981904029939548275),(1072,972895730904850567),(1073,94909310753744483003056154),(1075,129206509478033),(1077,3449209),(1078,3088705),(1080,1121520566325100658),(1081,1966224),(1084,1292580927314640918),(1085,8154429267762761384050),(1086,98416425255046),(1087,2892063),(1090,8043600154838469697559),(1093,8523382168583667310797),(1095,13208337187767973437495),(1096,75264303281175584350568562),(1097,3481959),(1101,1058466873409683663),(1104,118211393175687),(1106,1017931725836279922),(1107,119857371283486),(1111,3547423),(1112,1360143716006101034),(1113,13893156945),(1114,2621553),(1115,15052993573043099418649),(1116,1080949679992578107),(1118,1040450275608043655),(1119,129207784546474),(1120,120410416398475),(1121,1058472916428152946),(1122,74962256293718160368271494),(1124,21475319856),(1125,8338896712343852466290),(1126,118211527385238),(1127,972895731307700371),(1128,986407080079573106),(1129,13825720464),(1132,6863008549520195027115),(1133,968391028141899890),(1134,3514721),(1135,1121515066619011186),(1136,8892267487368991449233),(1137,2028404386284037923462673126735878),(1138,12483526717),(1139,119860592615502),(1140,707150362641645626),(1141,3383643),(1142,8117414163180929843339),(1143,972895730905047175),(1144,2580767),(1145,129207314800841),(1146,1040449725382910154),(1147,1044962121573064870),(1148,517973337956999210),(1150,66528171720763),(1151,1445703312833036319),(1154,8523382168583599734931),(1155,1117010367546597430),(1157,3416445),(1158,1058470170803470504),(1161,70730646787462470421659686),(1164,127008023118031),(1167,8486484121853924925523),(1168,1080977172749549626),(1169,8633787858466026315806),(1170,517972784979566618),(1172,8117553800061971415155),(1173,411077715929231053555777610326019267510278),(1175,9187564045425672847533),(1176,517963990832963606),(1177,132505111175335),(1179,8486322015906839584791),(1180,63779392602162),(1181,126454307012669),(1182,1058472370632253579),(1183,131957301846188),(1184,846853145309220564801958363154),(1185,127007553347719),(1187,2621457),(1188,120410080493651),(1189,118211460325511),(1193,517964540790104090),(1194,1080966170586767418),(1195,8892272009661792043039),(1196,108207753172555520635887714),(1197,15054128486197316149314),(1198,203417369329699),(1199,1116979576859156510),(1204,1117021362931564587),(1205,12483739702),(1206,9150638968851158327395),(1207,3959832618),(1208,745552),(1209,128103306305670),(1210,7852630096),(1212,1612345298024710199),(1213,1040455772025569414),(1216,129207784136843),(1218,810742502202261534),(1219,1085496168627437740),(1221,8120926295),(1222,1085497268072366281),(1223,517946396431851546),(1225,616566986015657720641381187614),(1227,986406529451647123),(1228,487304290122605574901487157185215698616354),(1229,990912328639144083),(1230,28790456400),(1231,3481963),(1232,66528037625943),(1233,995415378779332754),(1234,532377693172994132397702389900),(1237,8855274888140710928435),(1238,14631010397),(1240,8634112154473641828406),(1242,65289927304997658451706002),(1243,124806650757288),(1244,1058466323049865370),(1245,16107307057),(1248,972895730905194646),(1251,1040455773166624934),(1254,9150553451042148909206),(1257,1612398074918617126),(1258,58827899101210),(1260,1085496716369961130),(1262,114363102093451),(1263,9187577558973267247304),(1267,119857371389982),(1271,1058466322915647686),(1272,118211594494102),(1273,100065222246431),(1275,120410617782426),(1278,16175136849),(1281,1085497266461343889),(1283,6107578442),(1286,2621469),(1288,1121528813870227632),(1289,1121528813870252208),(1290,47834058006550),(1291,132505110650929),(1293,1040449725517127830),(1296,1657386792527921231),(1297,8892141388778314014750),(1298,193522167308361),(1299,23623065688),(1301,745560),(1303,1116992770998689846),(1304,118761685926023),(1305,113813010128967),(1310,8486475169637500305608),(1311,202317723697231),(1312,8634112156672665083962),(1313,8120885328),(1314,1121523315976634537),(1315,1121523315976364201),(1318,1040455772629557383),(1319,1121530463808970968),(1320,129206576603275),(1321,1121528814205984944),(1323,1058466873409683661),(1329,132506923425997),(1331,1121530461929537689),(1332,986403780672577675),(1334,1396163716932059167),(1335,8707921672962785788108),(1336,1121528814205984976),(1337,136354072559709),(1338,1414162721943052317),(1340,753752),(1342,1085496168627699916),(1343,1842027227269890082),(1346,1058466323049701515),(1352,8486430102296889712670),(1353,1396172513025007638),(1356,579425459663930110651060027592),(1358,1080993118353596618),(1360,1080993118353457354),(1361,990912328639144093),(1362,1338782651207984607975840436797446),(1363,753744),(1365,8855495625552529318092),(1367,15052930516600733884422),(1368,1035941176207327271),(1369,8892168412026620747834),(1374,1040450275608436886),(1382,1058466873409495179),(1384,1085496717980950733),(1389,127008761258150),(1390,136355885252797),(1391,1810512),(1392,1040450275608019079),(1396,1777755),(1398,118761684885527),(1404,1044962122311057576),(1405,1085496718383489169),(1406,1085496717980852429),(1407,126457662914662),(1409,8670987640872774353051),(1410,1121523315976560841),(1417,2621499),(1420,1612416766616059942),(1421,108208048433055081739894822),(1423,97318256050320),(1424,1630362445917470779),(1425,28790456408),(1426,132502963167313),(1427,1053944579600334891),(1431,130306826453197),(1434,129207314809039),(1436,1116994972370567226),(1441,1103511116020621519),(1442,13208918209852317950050),(1443,7896044219949998620695),(1446,8120918103),(1448,13208413748962376736809),(1451,413),(1455,1085496168627699915),(1457,1117019163639873575),(1462,1085495067438088337),(1463,132505044304017),(1464,132505849684173),(1467,16107814990),(1468,127007486197895),(1469,1044962121035997319),(1475,1396163716931960863),(1476,1121523315305160857),(1480,21475762236),(1482,720663362091008147),(1488,14362820694),(1490,1058472920723611783),(1492,9150404803113427607606),(1493,8120918041),(1501,113261911916575),(1503,132505044336785),(1504,2621493),(1505,1747451634491203618),(1506,122407096840658888262115334),(1508,1819509228529131554),(1509,819754099772031030),(1515,120960977551507),(1516,9187406391946964574286),(1518,65289927304997659861041304),(1524,1067467472507240593),(1525,238051180077078),(1527,129207314800721),(1528,91284894117785883143143462),(1529,1837523629790265410),(1538,1058466873409659027),(1539,1085496717511090321),(1543,1085496717511073962),(1544,1067482319001608397),(1545,432),(1547,491568),(1548,1035927979517337616),(1549,1612416773058781222),(1552,170434436194342),(1554,1823994135250722834),(1556,483359),(1564,59),(1565,483376),(1568,48),(1569,113),(1570,66497856761726133561598092),(1575,30225580694797579968569362),(1576,262473514573408822846990909467),(1577,21475172369),(1580,113260167282749),(1581,13208332681419566997559),(1582,131951999713392),(1584,14942272563556993196059),(1586,136353267253279),(1587,136349106503711),(1588,1121528812259319953),(1590,113261912768566),(1591,131955220676639),(1593,1085496717980688557),(1597,1121530462130839705),(1600,927828394455941254),(1603,119856431865872),(1605,7584055375),(1607,113262181204026),(1608,102264245534751),(1609,113262180384799),(1613,1121528813870317752),(1614,391843407372533791),(1616,21476802716),(1617,30226576909058900492615714),(1619,66196547657538609962229900),(1630,111829881506892948957519927),(1634,131955221053552),(1636,1080992565912535083),(1641,136349911810141),(1642,113260167405646),(1644,126457662455839),(1650,1022435325195247754),(1652,1117024663345430617),(1655,1058470170803527819),(1659,1040455771018895529),(1660,8670987639219748421766),(1661,963872585039945786),(1664,53198934889711963091337350),(1666,166033839439910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc1e783250411 0x5045d286528413 0x1c43f383d50286 0xac43e882730fde) (w 0xbc406682648563 0x127c3db426585ea 0xf3c22882f505e6 0xac43f582650fd2)) (q (w 0xac61e8826587b6 0x1594050819f07fd 0x138c32183c7014e 0xf1e15882730fde) (w 0x58c3f5811b0eb9 0x26405186770c1a 0x2843b880a704ce 0x7840cf820b041a))) (q (q (w 0x166c4c681cd07fe 0x1f44271828905e6 0x26613987ef0562 0xcb442483b11265) (w 0x25ec40a85270a62 0x1dc40dd88d902f6 0x46e2b3856509c6 0xfec3f5849f08f5)) (q (w 0x66c1c58af9033a 0xc5c16886cb0236 0xbcc04c85550aca 0x1fbc271828905ea) (w 0xf1c15887d104e6 0xb8c3e8406180c2 0x186132877700c2 0x6c404cc6090a05)))) (q (q (q (w 0xbdc17880610fda 0x46e62187f080c3 0x30442a6406180c2 0xd4a0b1c3731556) (w 0x1e04077419d89c6 0xa020ddc3cf064a 0xb843e841cd83be 0x1fbc03087bb074a)) (q (w 0x18417087ba83bf 0x8361fd88708417 0x99603082e50f75 0x206c153876b136d) (w 0xa061828b3484e7 0x1eec17281cd0eed 0xf7408d406180c2 0x1ddc02f8b350e46))) (q (q (w 0x1f4403087eb04ca 0x186132877707b6 0x46e1e780f111e9 0x1860ef820b00c1) (w 0x2be20e6c369014d 0x77e271819b04b2 0x77c48681b904cd 0x29a0dcc4e31092)) (q (w 0x4b424941df8b7a 0xdcc2dc412d87ea 0x9961ee894a8417 0xac622584231399) (w 0x2412178c649170d 0x1417480e381c6 0x8a413785fe85e7 0x3d424180890646))))) (q (q (q (q (w 0x1dc217ac0611882 0xc5c55e42f789c6 0x1c2c539432d814e 0x1c2c41243698f6e) (w 0x159436d835706d2 0x3fe322850f01fe 0x100407f85cf0345 0xbe422781bd07ce)) (q (w 0x1ea422883170c8a 0x138c0018ae10656 0x101446580d481ff 0x6e20dec4e30012) (w 0x23121b4c2670a6e 0xe5c1b487710336 0x1fcc1fb832d05fa 0xda607f81bd09c6))) (q (q (w 0xc5c19683f70895 0xe5c6778368865b 0xcb427185651032 0x1aea1b4c0ff037a) (w 0x1dc400581b919ee 0x23940a941b989c6 0x16ac56e828511da 0x11540dc82590b46)) (q (w 0x21ec2b2836905ca 0x1b6c1ce8a51008a 0x12402681f503ee 0xc0c07f81bd0316) (w 0x116271832d117e 0x138c52388110015 0x11041b28890809b 0x7dc026897b0fe6)))) (q (q (q (w 0x3fc004837103ea 0x114271832d117e 0x6fc0cc88d8809b 0x11e4233884904be) (w 0x62c20288a504c6 0x22fc07f8045009a 0x104a022c4e3065a 0x1143fb81c30e8e)) (q (w 0x138c07f832d117e 0x1bc03485ee808b 0x9bc5e1804d80c2 0xa3c1458c41011e) (w 0x20ac3d687cb03fa 0x121c3008b771886 0xb8c0e041538112 0x5f20cccb570caa))) (q (q (w 0x9bc5e48199184a 0x18043cf828f011e 0x7f424380891882 0x1843e587ad1056) (w 0x48413785f68333 0x884032828f0516 0x310430082290456 0x1eb441584870112)) (q (w 0x5520dcc0610f96 0x2e520dec0310172 0xc8c2ff41c182ea 0xbc207ac06101ea) (w 0x7d66098c410442 0x9660308c6102d5 0x145c27e83370b8d 0x98e030831084bf)))))) (q (q (q (q (q (w 0xbe2142c2e31989 0x8e07f80230656 0xf410385fb0ac5 0x17ac04880150712) (w 0x5ac261835b029a 0x185447586111216 0x18425186550cae 0x5362cf808881ff)) (q (w 0x1274103c21f0d91 0x454188c59f0fc2 0x2cd2099c1330282 0x13941a4889b0736) (w 0x27420988d10936 0x134a04ec0a50146 0x9c442240a3819a 0x29624c845108de))) (q (q (w 0xdfc29c8b570395 0xccc052879b1006 0x16942d58429014e 0x70c069809f0e9e) (w 0x12644fb882b0012 0x18420381330926 0x119c123896e813f 0x20f466480af09b2)) (q (w 0x188a052c7e11372 0x29440183bf009a 0x2a9c53c833b08a6 0xd5c41587ad010e) (w 0x204c2498499092e 0x1842038133013e 0x27c4dc8284813f 0x3172052c133080e)))) (q (q (q (w 0x169421484e5020a 0x119c052837f0926 0x2404f85a9080e 0x27c1718133000a) (w 0x29635f851c813f 0x1b02089c87d0225 0x26e441e88371992 0xcb609981788397)) (q (w 0x126446e88b307e1 0x3cc2fc87688667 0x2c1467443379336 0x1a3c21c833706cb) (w 0x204c3e58787019a 0xcde04f837309c2 0xcdc199c30b0665 0xd9405343379336))) (q (q (w 0xcdc1f383fd098e 0x27c1b3837309c2 0x204c3e587870d1e 0x5e2196c2e3065a) (w 0x17a219bc1330912 0x12ac47285ed0b1a 0x9221b2c7e10932 0x29c0828adb1376)) (q (w 0x1bec319864d06ca 0x2d5c258814b015e 0xd5c24989f71992 0x27c270883d092e) (w 0x92609989b905c2 0x92404f81330395 0x4cc24b835705c2 0x92607988b88397))))) (q (q (q (q (w 0x2c141dc84311089 0x124c24c82490636 0xbcc40987e10266 0xd5c2ef85408493) (w 0xf9c19b8939092a 0x1a54258899f0492 0x4cc41e84e11992 0x92604f87e104a2)) (q (w 0x92460283371371 0xb8c62e42498266 0xf9c066802485e7 0xff414d82e30f0e) (w 0xb843e584031026 0x313c317402585e6 0x88462042f380c2 0xb943c382f3066f))) (q (q (w 0x332441587ad010e 0x1f841f3883d049a 0x165a126c09f004a 0x1f2c128824901f6) (w 0x20f40a586df049a 0x27c01287e107ce 0x72c012c133060e 0x3ec16787ca81f7)) (q (w 0x944dc809f1992 0x74207dc7e10266 0xcb441b81fd0666 0x3ec170899b107a) (w 0x4cc01289b9095e 0x44c16441cb813e 0x136c05781e106aa 0xd5c0e582e9106e)))) (q (q (q (w 0x138407d82e1092e 0x1401289b9107a 0x31bc04f81330012 0x136c41e40258f0e) (w 0x1b5c4788a74813f 0x96172802481f7 0x1c2a089c0e10089 0x34c2254133867a)) (q (w 0x7ae03081ea8397 0x17ea124c0610be9 0x1842fe424d80c2 0xba60308628859f) (w 0x188a179c0610cd1 0x184335432d80c2 0xcf603085ee8667 0x133a1b2c0610be5))) (q (q (w 0x18420a436980c2 0xdfe03086e686e3 0x6a1c4c0611789 0x1840d9401b80c2) (w 0xe5e03086f48367 0x24aa1d2c0610d99 0x1845f943b180c2 0xf460308c24878f)) (q (w 0x238a090c0610241 0x18408e43d580c2 0x8160308204823b 0x19a1edc0610b05) (w 0x18445b406780c2 0xe6030803887c3 0x2a921f2c06112b5 0x18411a43f380c2))))))) (q (q (q (q (q (q (w 0x1860308ca2846b 0x7f63e581fd0551 0xa1417081550331 0x55405c81fc82ab) (w 0x173c422419985c2 0x69c2d588f7090a 0x1804123828f0b4a 0xf3c22884870906)) (q (w 0x1f2c0aa800f0172 0x556142819905c2 0x277202ac0551345 0x1e1c02f87310536) (w 0x66617283fb1886 0xdd40cc8195076d 0xdd40bc419987f6 0xaa61ba8852850b))) (q (q (w 0xff63f084f90fbd 0x240a2839b13b9 0x4dc170819905ca 0xa7c0d54409850a) (w 0x19dc05f84e5127a 0x5141548409014e 0xa140cc8009026e 0x193a05fc2e505c2)) (q (w 0x4541fe82b7133a 0x12440a88e50932 0x10a42d28247077a 0x2fc1db839b014e) (w 0x4dc0a282a906ea 0x66417282e10012 0x290c14c41ab850a 0x169412381ab149e)))) (q (q (q (w 0x3c41cd80a70852 0x216c1db8ba1077a 0x6640a282a9017e 0xb841728285026e) (w 0x132a05fc3750012 0x516340872100be 0x4540bc406380c6 0x18c39782d113aa)) (q (w 0x18e0a283750d02 0x5e20a2c3251181 0x18e1ba80630286 0x5e6390851b0e2d) (w 0x17c3ba851b0ea9 0x16dc1de855502f2 0x1a1c15c813713ba 0xa7417284e7028a))) (q (q (w 0xdd4004868100c6 0x1bbc1884063817e 0x18e472811500c6 0x5161ba80030be1) (w 0xe62031c0630509 0xeca0bcc3750e3a 0x3c16d8319119a 0x5160a2837502f2)) (q (w 0x2fc1ba80090571 0x51442d8063026e 0xa12031c37500c6 0x13a2031c0630286) (w 0x1f7a05fc0cd10f2 0x2b7c41841459626 0x2cd449e84e7077a 0x1d520bcc375053a))))) (q (q (q (q (w 0x7443964199848a 0x66402f872f1832 0x17c418583bd0686 0xc34083bb076e) (w 0x50c09b806306ea 0x5e42728285027a 0x13941a187608357 0x18c142814302f2)) (q (w 0x19d42ac8360848b 0x1ee41678b21015e 0x26c43e487cb164e 0x1b0c06680c50f1a) (w 0x45443142998296 0x50c6098607026e 0xa7e0bc8063050a 0xb3c2898aaf03a1))) (q (q (w 0x1f743c882750362 0x1d9a13ac9250fc2 0x30c13a87df131e 0x1ac400a8299053e) (w 0xe9c122848709a6 0x4dc08a803508fa 0xa140a181790356 0x544a0424580c6)) (q (w 0x17dc1ea86830626 0x804347822d0062 0x18bc1a1826f049e 0x249415d89d5095e) (w 0x1dd43c381e90362 0x1dfc3b787850f06 0x806272847d0ee6 0x802116c2530521)))) (q (q (q (w 0xd40bc81ab048a 0x4f40a1811500c6 0x155428d4035850a 0x45449287850aa2) (w 0x1dcc1db83bd0092 0x4dc3aa837500c6 0xa140a1813d0eea 0x26c16989d482f3)) (q (w 0x4543aa877502f2 0xd409e8143026e 0xb4c3644179850a 0x28c59387590f72) (w 0x5e40a18137022a 0xdd401a885b0062 0x226a09bc063050a 0x33405f83e70752))) (q (q (w 0xef41dd830b022a 0x216c0188179076e 0xa141ba813700c6 0x174c3e74179806a) (w 0xd245a181791486 0x154428f85050542 0xc41de8137053a 0xd442d83bb076e)) (q (w 0xdd403182850092 0xd46028cf8806b 0x1265eb8035031e 0xd0a031c4010925) (w 0x135401c4137914a 0x5e6063843706d2 0x45a0d5c58f0b95 0xfc15b420181d6)))))) (q (q (q (q (q (w 0xcf42fb403f856a 0x93e27187f2848b 0x1f2a13ac45306b1 0x3bc52742859356) (w 0x3bc64d42999422 0x9fc14c429d9422 0x56c2e4427f853a 0xcf427885f6853b)) (q (w 0x9440f181e70b26 0x138c57c41e38306 0xa7e1b2866c83cf 0x280a092c1250ae5) (w 0x6343b842a18ace 0x217422742a9831e 0x11441e742b5889a 0x2040eb8032856f))) (q (q (w 0x4ac1e5403380fa 0x75e4f880a68103 0xaee1fb85b50b49 0x126a169c4050895) (w 0x34c16942db81a6 0xc4618c80a685a7 0x1e4a134c2690591 0x3a2189c2e31872)) (q (w 0xf9c3ef84af06ba 0xcac15a844f0046 0x1132074c7d701ce 0xf7c0a9433d95d2) (w 0xfdc053805b00fa 0xb94073811702ea 0x26202dc3210042 0xc2c02d87f309b2)))) (q (q (q (w 0x1f740d887d7067a 0x4bc08b87d301d2 0x5d40738173022a 0xdf202dc2e50f72) (w 0x84489808d075e 0x16c15a84e70616 0x1f4c07487dd0362 0x4540978c390f72)) (q (w 0xc4c073811702e6 0x16e17182e502ea 0x16e02d80e10381 0x2d2019c9a50065) (w 0x2aa04cc17501e2 0x2d64b985db03b6 0x1f4120857f0155 0x25aa03dc0b500f6))) (q (q (w 0x2ce2055c2e505c6 0x36405c84990c62 0xb8c055805b0696 0x59421080808157) (w 0x100402a408182ea 0x3c040841d0156 0x16c1a580d90012 0x84402982de801f)) (q (w 0x5940b080b302ea 0xcc1de827915be 0xc1718175001e 0xd2c06c80510256) (w 0x264019400f80b6 0x14400181750886 0x3a019c34b01b2 0xc172817500f6))))) (q (q (q (q (w 0xcc1a580d900a2 0xd54215400f80b6 0x5d4004812b00a2 0x3402019c34b01b2) (w 0x3c019819b0152 0xc1a5805101b2 0x113a001c17500b6 0xe02007c44d0326)) (q (w 0x402019c04b091a 0x1972028c4d315da 0x2c943854053822a 0x314450340558b2a) (w 0x20608f84d280f7 0x5e00b801903a1 0x1aaa04cc3891791 0x12fc41240a985e6))) (q (q (w 0x12142f080888157 0x6ac21d40b394f2 0x2d643586010d1a 0x284a06cc9310fad) (w 0xcb2070c3bd044e 0x12941e084d10d06 0x1654346867909aa 0x39e24384b114f2)) (q (w 0x1b431b8423071d 0x2aa036c0590342 0x1aa2055c68d016a 0x279c0874025804a) (w 0x9bc15983da816b 0x4065e08bc281d3 0x3102087c2d70539 0x2462095c3d11792)))) (q (q (q (w 0x54e1e78451052a 0x1f920b0c2b71741 0x6244e341658902 0x6ae0b382e68327) (w 0x32420e0c0710ae9 0x7060e0832516de 0x1a6c0edc7d5144d 0x70637181c116ae)) (q (w 0x143c464886d0b8d 0x16b42c28581044e 0x232450b85c68423 0x1c14380865f10d6) (w 0xb4410885550bce 0x30e43eb42118b5a 0x4c1db41c18382 0xa760388b76852b))) (q (q (w 0x1f52159cc431041 0x2e8215ac451079e 0xade2288459079e 0x70462186e30fc1) (w 0x29a0e0c1c10566 0x129c1f842b390ce 0xf841f242df877e 0x2384653827885e7)) (q (w 0x1982189c17700b2 0xc863ad88e50952 0x1e5c08e81011875 0x197c038806b0ff6) (w 0x81c61d41019826 0x406649810105a2 0x1bb423282d5021d 0x1e445ab81650112)))))))) (q (q (q (q (q (q (q (w 0x2112087c7e50b5a 0xb7c01c411d8d42 0x81e08a83068073 0x180a196cc0718cd) (w 0x1241de8b7b0a1e 0x1c3a19ec373166a 0xcf424c80f311ca 0x8245d084590b5a)) (q (w 0x704196837304b6 0x2b4012432d8202 0x4041968c43006a 0x23cc07940ad8382) (w 0x2e8406680fb0eda 0x9445bc80490236 0x3ce1b987e50f9e 0x126408d898b1741))) (q (q (w 0x2de402440fb86e6 0x2b4079837301f6 0x4040ce81c10202 0x230c12740498382) (w 0x2b6271860d07f6 0x3102079c8e50111 0x13bc51040fb821e 0x11841f2410f89da)) (q (w 0x46e16f8a250666 0x12020cecc390fc9 0x38c0c4424f856a 0x38e5268035138e) (w 0x4040ce8c39049d 0x966218024849f 0x286a196c4cd1089 0xd420080e319ca)))) (q (q (q (w 0x1cd41ab8bbe81c7 0x13644b4805f015e 0x1baa199c0491082 0xcf601a8823149a) (w 0x319419e83330239 0x6ac3f2824f0382 0x6340c78412823b 0x56e0ad870a8667)) (q (w 0x38c5d084590165 0x14e02984d281c7 0x47408080e30381 0x34143d640e3849e) (w 0x38c0d5411d8302 0x14e22c805281c7 0x21120c0c20102fd 0x6ae5ab8655116a))) (q (q (w 0x20da0e0c4e706a5 0x29cc09242019886 0x1f941688353104a 0x11842328204824b) (w 0x1bec24f89711456 0x7043eb424f96ae 0x14e43ec85ad049e 0x38c27381251872)) (q (w 0x57a092c1010ae2 0x1f843ee85110b5a 0x1a84410415f8fca 0x1a8463741c18dc6) (w 0x57c0e084e702c6 0xf4a092c12501c6 0x22c553855d046a 0x199c1d2811b1882))))) (q (q (q (q (w 0x22e31c863b0c7a 0x11841cb838d154d 0x5942e482d700c2 0x22c12a82eb16a2) (w 0x2f0412f8593012e 0x1bb435886e10d86 0x52c2b8865f11ba 0x12bc2e28b57090e)) (q (w 0x29040af8c130b5a 0x1e443f287df0fba 0x38c0928c290fb2 0xcd419d82048117) (w 0x23bc0bf412587e2 0x6b60d6828a82bf 0x5fa102c1690cb9 0x3a075c1c301d6))) (q (q (w 0x6e211aca630622 0xa43c9424f9886 0xa601a8401013a 0x276233836f0319) (w 0x57a0c6cbef1019 0x30e43eb87d315d2 0x57e0ce80e300e2 0x1f5a12ac2d7182d)) (q (w 0x2d5c34d81db83b6 0x6d41ed43119852 0x13a45c38a6d0246 0x38c3ee87d70f72) (w 0x57c18841b58116 0x2a4c093828c82bf 0xf6c0d685f6851b 0x47c14680c90242)))) (q (q (q (w 0x114402841ad8246 0x6b4028c49f1456 0x1ee45e082eb05ae 0x1f643c887dd0fae) (w 0x2d5c32a84870c02 0x2c4c045815f01c6 0x6d20d6cb570caa 0x6b45d08b131782)) (q (w 0x121c32a86050c02 0x57e0af8b57095e 0x812075c0eb0fc9 0x3ac5d081150faa) (w 0x38c045815f022a 0x70c0148c8e81d7 0x19545e0812a8053 0x316062812b96ae))) (q (q (w 0x134c05c80291742 0x59c0af808b01d6 0xa607187910fb2 0xa2075cbc905d9) (w 0x24c03340299872 0x1e4425a81490906 0x4b43e980b90f72 0x18c4fb84e50416)) (q (w 0x38c20083430386 0xa4045815f08fa 0x2a4c0934067822a 0x120c30082d70126) (w 0x2e8406684870112 0x1e443ec808b00ce 0xa43dc80e30fba 0x1d6a049c4d300cf)))))) (q (q (q (q (q (w 0xdb43638831095a 0x23443a0845101a2 0x139404980b9017a 0x57c04580e30686) (w 0x2e82045c0290f72 0x1ee4033808b0146 0x732014cc390052 0x236c11a40678632)) (q (w 0x2704053408b8172 0x45406b409381a2 0x81c27440a382d6 0x29142b3800681af) (w 0x2124050831714de 0x1e291800109c6 0x1752071c2a30429 0xbba096c5a10556))) (q (q (w 0x25c43eb41498476 0x59e4aa87d282bf 0x5ae153876b0ea5 0x161c2b2852d0525) (w 0x11bc07641ad8b0a 0xdb407741b58612 0x6d424984951086 0x3bc2df844a839b)) (q (w 0x1252102ca110532 0x11bc13b4207953a 0x28f2105c2fd05fe 0x19f210ac3f508d6) (w 0x1c4558423588de 0x189c27b818e8477 0x2142258a310852 0x14a4053408587ea)))) (q (q (q (w 0x64a042c0850ba2 0x21fc0514193831e 0x9de2da8a668147 0xdcc0c684590145) (w 0x149429881e68147 0x34c06e819283cf 0xd24421889a81a7 0xdcc12d82fb0612)) (q (w 0x79e27181e68327 0x138c0568ad1014d 0xa4e028881c851b 0xa660388ab10521) (w 0x274a153c0510ff1 0xa543e043118362 0x30c14f8314852b 0x24a14fc0cd0192))) (q (q (w 0x29c18c80d1008e 0x1f5c33287d2808f 0x137465e40938fba 0xad45154319819e) (w 0x202c0b042b58fae 0x58625788dd14f2 0x1e4a19ec3eb140d 0xe6c418434b8f4a)) (q (w 0xba1aac88b06ce 0xef4071402f8466 0x29e45538451120e 0xc3c08783868467) (w 0x115c22983c30df2 0x33c0638274821f 0x24c1e08a2b140e 0x12bc34787d302be))))) (q (q (q (q (w 0x121c37083eb12ba 0x4f41bc82b88127 0x100c0e5413d8012 0x100c313844a8397) (w 0x39e51580e684eb 0x26b21acc45110c1 0x237419a859517de 0x257c26b435d895e)) (q (w 0xd863ba87831246 0x196a1b2c52d014d 0xc2010c0830042 0x20e228845b079e) (w 0x173437988dd02a1 0x30e43ba43698a22 0xd3a1bcc02906eb 0x16c0ed437d9872))) (q (q (w 0x13cc34d88e5166a 0x1c845ab808907ba 0xdf41bc8c390e22 0xe1e00187d480b7) (w 0x8e428c87210e16 0x1a6c472811b09ea 0x1f4c6208b570112 0x30e43c887d90fba)) (q (w 0x16e0ce805b06f2 0xc4208dc28905cd 0xdc0d1419d89b2 0x281c0918362806f) (w 0xc41f584e908a6 0x1e4c1fc82b28247 0x12e461082650896 0x1f740d88c130c92)))) (q (q (q (w 0x1f5c515845109e6 0x16c1be84e706a6 0x57c515833b0246 0x17c1a987210fae) (w 0x14e414487d90eea 0x139c60988af074e 0x48e5ab86551626 0xfe4280850f0ba1)) (q (w 0x113422587930616 0x304c32488611842 0x1ea11cc4870d62 0xc41f5895308a6) (w 0xcec2288a510472 0x57c24f8a2b077a 0x1f741a981b10fae 0xe9c29c82890fb2))) (q (q (w 0x2c4c091805b09ce 0x27ba03dcb570caa 0x1ac41828353033a 0x48e02d837d090e) (w 0x192461081170695 0x45e3ee81b11826 0xdc1c28433140d 0x114c09285ab06fe)) (q (w 0x114452881170062 0x28ac5e083bd0676 0x48c3eb849f12e2 0x14e43ec87dd0236) (w 0x1a6c32a85710b86 0x121c3588b570df6 0xdf402d807b0512 0x1ee5ab86551626))))))) (q (q (q (q (q (q (w 0x1d0467d80c101b1 0x176a08bc2890062 0x48e07e827706ca 0x29a092c33d0fad) (w 0x676077867d042a 0x27f2060c0c10c61 0xc3c447884b0a1e 0x12bc33d87dd0fa6)) (q (w 0xd5c61c84870d62 0x674018813d011a 0x1ec02d828915a2 0x23608d837d09ce) (w 0xc4390800301e5 0x1f5c0af8093078a 0x2c4c14487d90fa6 0x46c0468b570caa))) (q (q (w 0x5c44fb408d80f6 0xc2c38a844f01de 0xd0c20084d912f2 0xa2417384870d62) (w 0x24c61c87dc8127 0xc47282ec8127 0xf140d68721044e 0x1f4c3eb8971077a)) (q (w 0xb9c61c8b570caa 0x2341be82890126 0x2a202dc05b00f6 0x39c26f833f08a6) (w 0xc3c62d888f05be 0x1a6c3ec87dd0fa6 0x2c4c24386b116ae 0x1ec5ab86550a72)))) (q (q (q (w 0xa2402d8031011a 0x21cc001814c80b7 0x310c02d804902fa 0x1ec67488fc80f7) (w 0x1ee0d5834f1886 0x192430381fb1191 0x3ea046c2d10cbe 0x30e42b8805b09f6)) (q (w 0x4bc0ee407b80f6 0x192c01f83188127 0x23432a80c70dca 0xb441288b130c62) (w 0x2a606781ae807f 0x8c02281130405 0xb340ad40e789c6 0x2243d68ce90452))) (q (q (w 0x290a079cc431882 0x310c0798ce90266 0x2484079c2890062 0x3ee144803108b2) (w 0x3ec1a980f30569 0xa2407384e309f6 0x16c024807b08aa 0x99c17b40f3865a)) (q (w 0x14942038af90336 0x138c056828d01aa 0x22416881da815b 0x11540738b570d36) (w 0x1ec07980ad0092 0xffa024c28900b6 0x26040c4407b8ade 0x6d407781cd04ea))))) (q (q (q (q (w 0x64c283831d004e 0x12403d852302da 0x2c0c103402780b6 0x9e0138ad106da) (w 0x7242cb81151291 0x152c24386e104a2 0x154203dc4d903c2 0x2b601a837303f2)) (q (w 0x23244b7822b03c5 0x2a45ab86550b62 0xfb42c98c130c92 0x121c37082510b2e) (w 0x21607780848153 0xfa40d480c70ca1 0xc3428784c504c6 0x15f42b0806900de))) (q (q (w 0x28fc42680fd0ce6 0x7b43e981670462 0x170c3c887d90fc2 0x2a414480310092) (w 0x4f40fc855106ae 0x1b4433d82e7015a 0x13645ab84af0d36 0x9c04280310ade)) (q (w 0x2a6144805b0092 0x35642180ed091d 0x109c03b88e5182d 0x26dc02785bd149e) (w 0x89c1208309014e 0x29c4529830107c6 0x9c05481930a46 0xae2027c05b0092)))) (q (q (q (w 0x12d40df814f000a 0x11a41a889330486 0xabc07880790846 0x13c2a280d51252) (w 0xa240548523010a 0x13e013805b0092 0x323c05d80930eb5 0x2b403d87e10fa6)) (q (w 0xdb417e80270aa2 0x28fc3e94077809e 0x1b842cb828504a2 0xf9c5ab84870da2) (w 0xe7c49f8b2f1116 0x16c14480770aaa 0x9e027802709b2 0x295c3a8844103b1))) (q (q (w 0x2bec18480d5163e 0x9c2918c0f1422 0x13c17e830306da 0x31ea013c05b0092) (w 0x2e24021404f81fa 0x9c08b80fd1936 0x1241be83d905f6 0xaac135407780b6)) (q (w 0x1e607e8c9b1712 0x3043a4873b007d 0xbec03b803100f2 0x13ec29c828907b2) (w 0x16c024837d004e 0x11cc18185d0807f 0x1d0203bc52300f2 0x3d41518c9b0086)))))) (q (q (q (q (q (w 0xb5416b83bd08a2 0x127c2958aa714f2 0x1e443ec87d70fa6 0x12402d803f1872) (w 0x24ba013c37d004e 0x16c024837d0206 0x7d40184027804e 0x29c1a080e2807f)) (q (w 0x191405085b5062e 0xdf429180010346 0x16c024802709c6 0x11cc0e540018512) (w 0x10e04f8836804f 0x12612881e912dd 0xf3a02dc1830239 0xfec217407b88e6))) (q (q (w 0x4142da84ab08ea 0xf7401083b8810b 0xc6c053402196da 0x1c841c380548127) (w 0x79411488b080ab 0x16540708c40813f 0xc8400187208153 0x1f940b289470faa)) (q (w 0xa40a283610092 0x121c3708b570caa 0xb544cc40498002 0x2d5c32a82eb1882) (w 0x6c404f84870d62 0x1f643ef8a410fba 0x18d41be85710f22 0x170c04680011826)))) (q (q (q (w 0x432024cc130092 0xa2c14782d50456 0x2d5c32a82eb1882 0x2d7a046cc130c92) (w 0xd341db830b1632 0x6c404640ad832a 0x18d404f80490fb2 0x43ef87dd1826)) (q (w 0x2dc406d40498f22 0x12661c8048813f 0x15205dc20d013d 0x31044a388e5044e) (w 0x2d5c32a87e505d6 0x15661c837906fa 0x182052ca7f0149 0x15542f2845718a6))) (q (q (w 0x294c2d580310e42 0x89c527823d0e66 0x2a40448c4108a2 0x154024837d0512) (w 0x45ab86fb0caa 0x117427087d90f22 0x154144804906fa 0x5b2000cc390002)) (q (w 0x1dd2024c18f0312 0x29a02ac787016a 0x2a611a80ef119e 0x2d607783f50891) (w 0x5f2060c00101ed 0x30606082e50052 0x2e84405818d13cd 0x12bc46e878b0302))))) (q (q (q (q (w 0x35601480010ee6 0xedc1ab82870a81 0x2e8452183bd01b7 0x52c36181810e12) (w 0x1dcc3c580c102fe 0x3543c281e90002 0x1c7a06ac0290eea 0x4a40b981750e22)) (q (w 0x1ebc3ac40e18002 0x195400087b901c2 0xef40f840e196ae 0x2d5c3e78ba90b2a) (w 0x406a80c101c2 0x3104113802081c3 0x1c7a001c00302ea 0x241c1ae40218992))) (q (q (w 0x841ee894b0006 0xc2001cb570caa 0x1f3c521859506b2 0x2c9c3e480db077a) (w 0x38436187090006 0x30400087b90296 0xe06a82e501aa 0x1e2c00182b70165)) (q (w 0xef410840218052 0x1ee462185950f96 0x43e78003056e 0x101c09d84928053) (w 0x250c09f80350f1e 0x5842ca8499077a 0x43e782b70042 0x8417280030052)))) (q (q (q (w 0x86270845c8007 0xb9c01a80110049 0x7041a740258006 0xcd2012c02500aa) (w 0x2374485802986e2 0x1b6436983cd0792 0xdea02ac579096e 0x185447582590122)) (q (w 0x2ce035838907a2 0x1a6c37d83910051 0x144c0c880b30053 0xb5c16a80550a2a) (w 0x139c57e80a880ab 0xedc1ab81248153 0x13cc3c980a91742 0x25c402f83bd0e42))) (q (q (w 0xd4c17380110fae 0x30e400184e7004a 0x1c841ee89588153 0x943ee8a4100be) (w 0x30e405484870d62 0x10442d7870c8167 0xe341e9867f05d2 0x25c4515849f0676)) (q (w 0x1f7c52087d700be 0x30e436183a70fb2 0x2cc01285710296 0xf743ed40a98152) (w 0x30e4059c05f0e42 0x35600180c18a46 0xc01280a90326 0x2d1c67d80d881b7))))))))) (q (q (q (q (q (q (q (q (w 0x36c0e78c391742 0x9405483d905ce 0x9405480d50006 0xd4c1b982728153) (w 0xb9c00183050692 0x2acc15040d5804a 0x1144390876b02d6 0x941738a7900be)) (q (w 0x3543eb849f0006 0x30e4054802514c6 0x2ee27280ba81ab 0xaec1fb82970895) (w 0x2dbc2da865b0bae 0x1c8422887530342 0x2cc02f8a2b0a5e 0x2ec3eb82a50022))) (q (q (w 0x2a400182e7004a 0x1b2a008cc3901aa 0x4406080b387ae 0xdd40548003004a) (w 0xb94000896a8007 0xdd408080030003 0x4616f82f28007 0x1d7a000c0010005)) (q (w 0x241c51540038d8e 0x2a612e8000804b 0x2060c1f30001 0x16a400040d583ee) (w 0x36e0a1800081b3 0x2070c1410001 0x4d400040e78272 0x3ce098800081db)))) (q (q (q (w 0x7ba07ac2c90001 0xb8400040fb9872 0x40e17180008203 0x2082c2c30001) (w 0xb1c000410d858a 0x45e15f80008227 0x23a208dc2dd0001 0x2b34000411d9872)) (q (w 0x4a63c48000824b 0x2097ca690001 0x2a8c00041318f66 0x4d654280008267) (w 0x209ccc3917e1 0x86c000413b8ad2 0x4fe15e8000827b 0x20a0ccef0001))) (q (q (w 0x1c1c00041438506 0x5366398000828b 0xfca0a7c8a50001 0x95c000415b9872) (w 0x5864cb800082bf 0x20aac1550001 0x30e4093400184d2 0x23661c808c824f)) (q (w 0x23c04889b10b2d 0x444154408f8186 0x24620081370f62 0x1e0c3c5845906d1) (w 0xdba088c7870ef2 0x100404885c10cee 0x164209bc7b10fc6 0x20ea0b2c9b1145e))))) (q (q (q (q (w 0xc7c3e3416792da 0xa7c35c81c682d7 0x43c0a8416d8242 0x13c4277861c821f) (w 0x3b4079819682a3 0x3ce5a287da81db 0x5ac3e5417189b6 0x16d44ef416b8f92)) (q (w 0x38406d86a282e7 0x5d647f82ea81c3 0x1d6448384a90e1d 0x464260417f8f9e) (w 0x1f243de87c10eb2 0x1c400141198ee6 0x334055400388a2 0x93c0be40ab88b2))) (q (q (w 0xb2c12380f48303 0x63630581388313 0xec40f080870001 0x1ce1568072831f) (w 0x17c3968c6919b1 0x4aa0cbc8290323 0x140428184ed030e 0x2e4061800f0616)) (q (w 0xa3c0d884b11126 0x3e24386010362 0x31045e18121051d 0x18043fd87970496) (w 0x66e0328071090e 0xc1c00780ab0061 0x3e0d884870336 0xf443448bc904a9)))) (q (q (q (w 0xd5c18584170a06 0xf7441283b70772 0x1cd412581c5060e 0x20cc3da8835100e) (w 0x1c4032805f001e 0x139c0a681b100d6 0x180425888930302 0xcfc052400f890e)) (q (w 0x71424085c90157 0x20ec41485ad05d6 0x1bb400787a7104e 0x5342b88b570caa) (w 0x172a007c4e70302 0x1bb417585c90156 0x1343bc40ab8caa 0x143c12981a396da))) (q (q (w 0x18042fb85c90516 0x8a438c82d50dda 0x7145ab8487044e 0x6c462087110112) (w 0x1e0c4af878b130a 0x534007876f0efe 0x105a007c4e70302 0xf743e083b706ae)) (q (w 0x1c7c636812b060e 0x1e343e1877300be 0x1722007c181001e 0x1bb4047812b09da) (w 0x16b424386e116ae 0x1804147828b030a 0x201a047c1b1090e 0x1cd4185807116de)))))) (q (q (q (q (q (w 0x23c0b3805f12f2 0x2aa047c4b11126 0x59e2d68c410456 0x23c3d388271076) (w 0x9120d5cb570ae2 0x2bc00b855f007a 0x640f5401791f2 0x164c1258253002e)) (q (w 0x248c0d88b5112f2 0x1e0c4af878b0f0a 0x224c0d5876f0efe 0x121c37086010962) (w 0x9bc1e38660802f 0x1ac032815b059e 0x28bc2c9825f012e 0x1dcc0b289b10f9e))) (q (q (w 0x5c3c687c30f8e 0x121c37688930dc2 0x6040078b570962 0xce45c38314801f) (w 0x660d8897909fe 0x11342df830b1635 0x33401880ef0896 0x57201ec1b10172)) (q (w 0xee404bc3bd07ba 0xf414740af860e 0x18042588893007b 0x5340cb81b1090e) (w 0x139c0c0800f0142 0x18bc165818e82b7 0x1954125822f05da 0x1804258863316ae)))) (q (q (q (w 0x1dbc6348719090e 0xc20aec1c50efe 0x2a9c2ca819d02f2 0x288c4c983bd114e) (w 0x540ae88d30ef2 0x26143bf876f0142 0x12bc33d81b1029a 0x604007815b0f06)) (q (w 0x121c300828f09ce 0x560ad87830362 0x224c05683030079 0x6c424386010962) (w 0xce40b6828e807b 0x1e5c26d87a303a2 0x19401e88010ff6 0x170c2b881b100e2))) (q (q (w 0x121c30084b11126 0xcc40e58380807b 0x1400489730216 0x8645f4800100fe) (w 0x16141818217041e 0x6841db83b90fb6 0x20a407283dd047e 0x17c0c887ff0e5a)) (q (w 0x1712000c03d00e2 0x12ac4ba849307ce 0xd5c45381990a7a 0x2b40b883bb077a) (w 0x1e14258899f1126 0x229a004c7831246 0x15542c483df033a 0xeb41d580310a7a))))) (q (q (q (q (w 0x234c3bc8a911446 0x25e4287830b0012 0x1e1449181b10f46 0x224c4cf80010f06) (w 0x60400780150962 0x1c7c6348c6c8003 0x1dcc0a68bcb00be 0x27cc1ee81708013)) (q (w 0x224c00487c918da 0x43e387730962 0x60c084e7001e 0xa7a004c8b5106d) (w 0x6c4317400f8672 0x1fe33e81de802b 0x1941e881210459 0x2f0c24386010442))) (q (q (w 0x41368c411792 0x2863c188270f4e 0x13e07e807f009d 0xcbc12386c501e9) (w 0x2d5c32a801503c2 0x2db460d80ae80ff 0x94c3448978815b 0x9b4057832f0616)) (q (w 0x8ac032806b0002 0x12c4449805f0452 0x28403f84af11ba 0x94c14c40af8302) (w 0x2f245e183d10242 0x1fc05787970ff6 0x121c300800104da 0x1fe050806500e2)))) (q (q (q (w 0x562057c0c30459 0x22fc02780890312 0xf742a4404f89ce 0x111402640e59406) (w 0x1c6402780e50ef2 0x3104113822f1786 0x6c40c0800104da 0x1dbc05084870c02)) (q (w 0x68a026c07f0efe 0x2f0c12987190a1e 0xa2c4a385c9044e 0x1343c5895f1882) (w 0x9b403f876f0efe 0x19540d881810002 0x121c3008b570dda 0x18b409c404d8142))) (q (q (w 0x105c1c481b3009f 0xedc24f835706b6 0xb5c18383dd0f82 0x1c7c035806518da) (w 0x14e4136805f182e 0x1a5c3b987c30f1a 0x1fe2588633095e 0x1c7c63682210159)) (q (w 0x403f822700be 0x12bc46e87730302 0x1343e384b11126 0x3ec0ff82ec809b) (w 0x18ac337801909b6 0x1ac0388249059e 0xec0c181b1015e 0x13fc28789868033))))))) (q (q (q (q (q (q (w 0x19411582290d12 0x9b40cf80af00d6 0x121c30084b11126 0x148201dc2270362) (w 0x1dfc491822b0452 0x170c620803b0ede 0x15c4000826d002e 0x13425888930302)) (q (w 0x742000c0a10362 0xd5c18585430446 0x27cc1ee83b70772 0x1f1c258899f18da) (w 0x43e489b10ee6 0x2fa000c181009a 0x3fc0754017923e 0x21c3b2893b07a2))) (q (q (w 0xc413286a301da 0xee440e830b002e 0x17c39683dd166a 0x26042b8853904da) (w 0x1ffc41387a709ce 0x5e000811500e2 0x20ec5ab85ad0155 0x5c41481c50322)) (q (w 0x5342b887a7104e 0x1cac095401789ce 0x4aa026c05f0e36 0xc2c4bc818709d6) (w 0x224c02683dd0772 0x13626980c30962 0x1343fd87970255 0x1c400b84d30186)))) (q (q (q (w 0xd6a00bc001022a 0x14d41ab877d13ce 0x139c00081150aa6 0x8bc0728718809b) (w 0x1340f08015044e 0xe41f2404d8f06 0x1dfc3b780c7059e 0xa2c129824c8073)) (q (w 0x1a40378c411792 0x1804125804d0ef2 0x6c425784870d2e 0x5c3b7877f0f06) (w 0xf7459a8294802f 0x12bc3de871f0d2e 0x5c3b9807100be 0x13a00bc001022a))) (q (q (w 0x6e41e882d70462 0x18cc29c805b0112 0x45426980c30962 0x5c00082010362) (w 0x52416b818c809b 0x6c41258b910462 0x1dbc3bf87830f0e 0x2d5c32a8539009a)) (q (w 0x121c30084b10c66 0x4c550404d802e 0x27cc0b188670f82 0x1a5c026877318da) (w 0x4542738017095e 0x1b4408740138002 0x13fa00bc67b11ba 0x1eb40218979001e))))) (q (q (q (q (w 0x3e0d884b11126 0x1cb413280e10525 0x2d5c32a87ff0012 0x2608a805f00e2) (w 0xf401d80190029 0x224c5ab8655011e 0xc400486010962 0x454257860509d2)) (q (w 0x560008013090e 0x2400a8c43001d 0x134c27480650062 0x1814000811500e2) (w 0x662004c013095e 0x1c4c01983810266 0x1e041dc83bd0096 0x8942a1400f8776))) (q (q (w 0x267c0078779075a 0x74418584b11246 0x243c181b10f0a 0x140a000c0130002) (w 0x87c2bd83571466 0x5ac2ab86910446 0x1ac45ab86d10f96 0x26c40a586c3090e)) (q (w 0x3ca004c7c90f8e 0x1c7c3de800907ba 0x1dcc3e3805f00e2 0x121c35880011362) (w 0xcdc14740018026 0x6f2004cc130c92 0x304c45784d309d2 0x4e19b819a801f)))) (q (q (q (w 0x3c0b480b105dd 0x304c32a86490026 0x812007c00116ae 0x42200ac22704fe) (w 0x3042b3892f0426 0x10642c8401980ee 0x29a019c3eb097e 0x1a64607832b016a)) (q (w 0x7340a281250226 0xbd201dc235036a 0x5201ec77f0ede 0x1ce401e8c410172) (w 0x197c01d877d0032 0x3d200ac0011826 0x91c52980e70a8e 0x120c16582270eaa))) (q (q (w 0x197c0448c41141a 0xcc3be40199826 0x1b84257868f0032 0x6626c877b090e) (w 0x2d5c3bf876f02cd 0xe400c40338f16 0x1a400a877b063a 0x1de425788dd00de)) (q (w 0xcc009817d0002 0x13ec009817d0ae2 0x4c0be40158002 0x15c422e80328033) (w 0x138400980190067 0x4e00084fb002a 0x28c6698bef07e1 0x66007817c802b)))))) (q (q (q (q (q (w 0x11643aa84a904e1 0x1dec4af878b0286 0xdcc104819304b6 0x6400780010026) (w 0x257c138878a8073 0xf3c1ec89e708a2 0x6400780130002 0xd5c4ec403b8072)) (q (w 0x13642d580c10976 0x293c39c803d80f2 0x114404182fb07de 0x279c5a6801b0f16) (w 0x1dbc00983a709f6 0xfac00c85390002 0xe43be803b0ef6 0xcc00c4013801e))) (q (q (w 0x13ec007801309c2 0x4e636800f8002 0x5fa00cc00f01ed 0x96c0a1875905b2) (w 0x1041e783730326 0x293c01e873e8067 0x1f3c04182fb07de 0x127c5a683eb0036)) (q (w 0x1e3427d80330f82 0x1041e78031074e 0x241c07c401b8a72 0x6c0108b570dda) (w 0x10400983cf0032 0x262000c001001e 0x404000400f9782 0x4411581d48003)))) (q (q (q (w 0x502008c6550d36 0xb6427c401386ee 0xdcc0b040198952 0x608180008037) (w 0x86000829d08a9 0x70c0eb8113181d 0x8a404640338802 0xee0d880399882)) (q (w 0x1e5c3de82210119 0x310411480710ff6 0x44620403d8002 0x1de43bf876f16ae) (w 0x40c080803d0e72 0x310c22f81fc8023 0xedc03383b8807b 0xf601e80308083))) (q (q (w 0x552021c1530021 0x136000804b9886 0xc407b81f502f9 0x1cfc23f87c0809f) (w 0x19e0dd801080b7 0x13a034c4e302c5 0x27ca027c10100ce 0x31040fa822716da)) (q (w 0xf6401885230202 0x89c39940678202 0x19c3888c410e32 0x44080804f0166) (w 0x45442c404f8002 0x2cd40a1816f1942 0x1d5c00888f306e6 0xd409488191142))))) (q (q (q (q (w 0x44000810106e6 0x1e1c02e878280cf 0x22843ab80670ee6 0x4041b981291032) (w 0x13c00880350002 0xed4078883080bb 0x364077832706ce 0x10040a78413136a)) (q (w 0xf401a80010202 0x44080805d09ca 0x4140403d809e 0x401e80bb00bb) (w 0xaea01ec04f0022 0x3bc1c983f717ba 0x40402f871f10ce 0x5a402840678002))) (q (q (w 0x1d5c62181fc80df 0x13c00081010096 0x1ac03280e88097 0x404484d30906) (w 0x1ae037888480cb 0x2f2a032c10100ca 0x409886af0342 0x1dc03384e480ef)) (q (w 0x19402f871f18d2 0x31a403b40658202 0xf403240678202 0x12e008804f0096) (w 0x1dcc01dc03b0f05 0x12c032c76f0efe 0x12e0008101009e 0xea03bc101007d)))) (q (q (q (w 0x1dc03cc76f0efe 0x16c3b940778002 0xf4025803100ee 0x29201ec101009e) (w 0xc8c03a80890672 0x1f3c130870b1886 0x7d43c687c30e7e 0xf402180310eae)) (q (w 0x24a021c4fb0202 0x40406c897b0d4e 0x74c0bd404b8002 0x1ba432282f90152) (w 0x1602580050652 0x2342ef81a50db9 0x52c11480ab0d86 0x2241918b571886))) (q (q (w 0x1dcc04d878b1882 0x13ec021876f0efe 0x10e0008101007a 0xdcc00d88a1105d) (w 0x44025c001006a 0x1f04040812a809f 0x13c004878d0f86 0x226a027c101007a)) (q (w 0x1ac05c84010562 0x44080803d009e 0x2eac3e740118002 0xa3c39f87c1009f) (w 0x304c3248c410442 0x1cec093405b8202 0x2f406181590e96 0x13c39f406b8002)))))))) (q (q (q (q (q (q (w 0x8ac02d888500d6 0x4dc62080890452 0xf4021801109ca 0x4aa008c0010202) (w 0x98426981b7012a 0x1d5c0fa878d0f86 0x40401e80110062 0x1dfc3b780388023)) (q (w 0x6c401ec7730002 0x443b9804f8f06 0x4608181010086 0x20cc3da8b630071) (w 0x2fac3ff40398002 0x2062021cc1300e2 0xd41b9801b1142 0xd60518b628037))) (q (q (w 0x39c30a869b0029 0x10044fb8346802b 0x1a9a02dc0010416 0x82035c60d021a) (w 0x29a010c00100d2 0x138c0358ad103ce 0x8608080210002 0x9c00d81351901)) (q (w 0x4008873d0802 0x1ae17f817280d3 0x1d6118823b1939 0x5a03bc0210085) (w 0x322a00bc6b510ae 0x316c26f86ab074a 0x1e0c3bc8a15002e 0x11f429c80770efe)))) (q (q (q (w 0x8403480310002 0x1de400b86ac80ef 0x33449b80c7019e 0x11f429c800100ee) (w 0x5e03480310042 0x3312034c4ad02bd 0x154200bcc6d002e 0x11dc1ce816f0226)) (q (w 0x317203bc01101fa 0x1dc035829b1886 0xdcc00083b70042 0x4d41994017802e) (w 0x4439e8401004e 0x31640ba406b8002 0xc402e80711562 0xc4c392407f80d6))) (q (q (w 0x48c02f807117b2 0x4400080e700d2 0xda03fc07f00ba 0xfc42da869b10ae) (w 0x288c4c983bd04f2 0x4446f84a911a6 0x4f446940378002 0x1a409182ad130a)) (q (w 0x2a443c180370eaa 0x4400088df00fe 0x1ac018801700ba 0x1f201bc0210202) (w 0xe8401580cb020e 0x12544db8b1f0b9e 0x62c0ab85850b02 0x3540828113022e))))) (q (q (q (q (w 0x303c09d812900ee 0x3f4568856506da 0x2f2a015c0010022 0x1a60d082790546) (w 0x174015803718d9 0x320200bc101002e 0x420081350f9a 0x25e459186b48057)) (q (w 0x136406e844f0616 0x295c24c8091105e 0x2bfc015845101a2 0x420082db026a) (w 0xae01080170022 0x331408880750061 0x5c010802b0062 0x454323402b98da))) (q (q (w 0x33401a80cd060e 0x1e2a01ac01b0062 0xde3c187871342 0x1f1c2888851003d) (w 0xd43e789070f96 0xdcc00d8031006e 0x6e00b80210056 0x1f3406e846d0065)) (q (w 0x100416d8135105e 0x10a00fc0110002 0xce018802b819a 0x8400b801b003e) (w 0x31b4010800100f2 0xc1c00a80d6803f 0x13c0258031019a 0x5600b801f0042)))) (q (q (q (w 0x543b98957076d 0x40400d801f06e6 0x5e0b482a6802b 0x1f0200dc0710086) (w 0x1bc0a3401f804a 0x602010c83b104a 0x2cc00340258202 0x6843fe40078002)) (q (w 0xb0446f88d300e2 0x4008847300e6 0xcc00a8025000e 0x31b400a8025000e) (w 0xde11f8a02806b 0x20a402f85670e5a 0x25c46d80408097 0x12c0d88c2100be))) (q (q (w 0x12bc24388dd0c02 0x11cc46f8073000e 0x5401280010022 0xdc0a3872c8083) (w 0xaac02f827d0ace 0xbec0668123055a 0xd400880410062 0x540008025000e)) (q (w 0x2f2c2b380368083 0xef438f88df0546 0x28ac4b8805f08a2 0xd400880410f82) (w 0x19400a8001004a 0x9400a8001000e 0x1c447385e4800f 0x69c14886411216)))))) (q (q (q (q (w 0x91c2aa85271092 0x119c2cd85ab0016 0x111c06a88170716 0x53c05c897b105e) (w 0x138c0a680450046 0x2d34403400b8002 0x2c01880710ff2 0x31b40038025002a)) (q (w 0x2bf400980048017 0x138c0a6800b04f6 0x1601280150002 0xa2c2768185024d) (w 0x3364005c1b1107e 0x180406182290456 0x121c0218c410112 0x2eec01980010042))) (q (q (w 0x4e0038005002a 0x4008808b0011 0x14408f812a8043 0x1e343e187c10047) (w 0x4c01280150042 0x20ec5a6881c8027 0x7c010c0cd028e 0x5400280130062)) (q (w 0x11540274005800e 0x40400080050ee6 0x41698010800b 0x16c06d8048800f) (w 0x4008873d004e 0x41af80628027 0x70c018401581ce 0x13e200fc0b9019a)))) (q (w 0x1c44008c5919aa 0x44000807b02aa 0x88462186f0804b 0x2d5c609865505e2) (w 0xfa012c0250062 0x9c0250026 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,119310837317663),(2,1925278),(3,14497276051),(4,450582),(5,69956911124774277522619342653179101202),(6,981883686357368922),(7,792311851645661858155464974342),(8,152),(9,616564870247948983144718721055),(10,1121523315506864285),(11,8043748803312181567511),(12,7584178205),(13,8486484176836485373983),(14,995415378846400626),(15,66195403932360796061032471),(16,9150621008326839164959),(17,968328901573230623),(18,616566683747412912726266535967),(19,1121516718168154259),(20,8356649896772472015553574669451312),(21,1035941169831796767),(22,986406528108871734),(23,62129588363281),(24,14362787926),(28,1117019163639873591),(29,69519064312433806556807198),(30,100066161639454),(31,117659958435871),(35,968390482010407065),(38,1966295),(40,118203607146522),(41,986354844686344214),(42,1338199899448689532176488113241424631823613983),(43,72845898136035275971076235),(48,3689767689093768347682),(51,75264524619585921307779126),(52,616566985314699461338707664950),(54,616566985867926131068355354738),(57,1121528812796190873),(61,1121523315238363289),(66,616563963110808357464184070258),(68,60),(78,579424250811919991410277793906),(79,9187564044875112022223),(85,1020099166657345773390098923554),(88,170427993694230),(91,8892366588004559020166),(98,450407793774813207),(104,119311441690777),(105,8523364149783419871370),(108,98415552807026),(111,8892299034010014236811),(113,9187564043225643221106),(115,14698127515),(123,16107618358),(128,183),(129,159),(140,70730204155713533485744182),(141,12684992669),(142,86322065752154),(150,1121523862712033394),(151,120410617757835),(152,136904365744242),(155,74962034910267431640809586),(159,927827845304074318),(163,6912663574),(165,416),(168,827484),(170,131955824672880),(190,16107421726),(202,132505379938511),(256,16108011622),(262,1121520566727778418),(281,72846303991413845055471670),(283,66497856761726133561598091),(295,16107618335),(306,1085485721588998279),(316,132505379938449),(329,8486484176829505855514),(418,1049459124130234482),(426,8523382168583600185458),(440,7707612789455434058513330266013768),(465,127008023109785),(487,127008090284239),(504,23623073872),(512,120410953375858),(514,118211661160562),(521,1017933926738837618),(558,9187564044875917443254),(579,420),(626,15705358563),(636,62129588371516),(661,1121528813869301820),(671,7342531893376476957884493351698472),(723,202317723697256),(729,16174940269),(768,3449143),(795,9187564043225643262066),(846,62129588273200),(855,1121520566459342962),(865,3416427),(904,17),(906,986407080079966322),(921,616566985978867816384903127154),(926,9187464955233519591538),(972,927821796849270862),(976,981864992377716826),(1047,1116972981198831730),(1118,1040450275608043655),(1128,986407080079573106),(1129,13825720464),(1139,119860592615502),(1155,1117010367546597430),(1157,3416445),(1181,126454307012669),(1187,2621457),(1189,118211460325511),(1208,745552),(1243,124806650757288),(1273,100065222246431),(1275,120410617782426),(1293,1040449725517127830),(1301,745560),(1340,753752),(1342,1085496168627699916),(1356,579425459663930110651060027592),(1451,413),(1480,21475762236),(1501,113261911916575),(1509,819754099772031030),(1568,48),(1569,113),(1570,66497856761726133561598092),(1590,113261912768566),(1603,119856431865872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x4e0098015007d 0x27409783950969 0x1004013841301b2 0x410680110e7a) (w 0x20dc49d8b90802b 0x3345ab81470caa 0x4c27280150062 0xce0a38200804f)) (q (w 0x401380e7003e 0xd1453e40278026 0x5408e89f7016e 0x1cf423984010e2a) (w 0x1394106847d0022 0x27c01540158002 0x83401380150062 0x14000801309ca))) (q (q (w 0x17c042871e8027 0x1c43de80110002 0x1f243e580190eb2 0x12a416c852a802b) (w 0x1b412089b68033 0x4b422e873302ee 0x9e00880010a46 0xae00c875913e6)) (q (w 0x14540304015802a 0x1b441e685a70052 0x155c0448b570d3a 0x1e342e187cb0462) (w 0x1f1c00287c90f86 0x27c5dd40298002 0x54272820d0052 0x4e00280010026)))) (q (q (q (w 0x8da00ac0050049 0xbc27c87250596 0x4fc3fc88010f32 0x22f400e807111ce) (w 0x11cc03d800702aa 0x1401f80010022 0x234a00ac013002a 0x1ec31b80e304f2)) (q (w 0xfc000801108e6 0x3340194015802a 0x9600a804d0062 0x343d0836b00ad) (w 0xdc2006c499093e 0x29e40a8833b0b66 0x252c1c1800d07e2 0x170c00d8047032a))) (q (q (w 0x1cc23980070262 0x1a6c00086af0022 0x52c48584e516ae 0x4c00a8005004a) (w 0xac07b4007807e 0x15427c400d800a 0x1f2c118849f0aae 0x1f0c3c685c30002)) (q (w 0x311200ac7c70f82 0x46408a80590236 0x19c0288bcb003a 0x4c43e0801100e6) (w 0xc0c54c401b8002 0x6c636806905fe 0x25c438f8451077a 0x4c43e0805f1456))))) (q (q (q (q (w 0x1f2427280150002 0x140098007001a 0x1c62006c17d000f 0x643aa80270e22) (w 0xec0028007001a 0x1c3b7877f0ee6 0x39c00140078002 0x2405c801f11a2)) (q (w 0xd5406840038002 0x440008003079e 0x3140294003807e 0x1f3c0168031001b) (w 0x4001878d0f86 0x1c400b4003800e 0x321a004c0030012 0x2d5c53c8655128e))) (q (q (w 0x286c202882f04ca 0x114423680df01a6 0x4400483cf064a 0xc1278001000e) (w 0xe8c6364009807e 0x1f0424f82330022 0x412780030012 0x14c0a3883a8007)) (q (w 0x343e74009819a 0xc4004878d0f86 0x142728001026e 0xa4a004c0070006) (w 0x209c3d3881d001e 0x2a006cb570caa 0x32400686010002 0x8a411580b10186)))) (q (q (w 0xc401c8c4105d6 0x18045ab86550042 0x1c0018009090e 0x28ac01189068003) (w 0x43c687c30f82 0x14fa000c0070012 0x8a436180ab0bbe 0x310c0d481b1043a)) (w 0x3104044814b16ae 0x1dcc3bf876f007a 0x400287850f16 0x818101000e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h16 h23 h28 h32 h48 h55 h59 h61 h62 h95 h96 h97 h112 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4109,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2102,Z3333⟩,⟨(R Z403 u71 71),(R u82 Z1331 82),(R Z2297 u61 61),Z3692⟩,⟨Z594,(R u98 Z1737 98),(R (R Z2619 u55 55) u59 59),Z3876⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1903 u97 97),(R (R Z2906 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 (R u7 Z1135 7) 23),(R u98 Z2152 98),Z3489⟩,⟨(R u65 Z447 65),(R u95 Z1384 95),(R u48 Z2333 48),Z3762⟩,⟨Z632,Z1781,Z2673,Z3902⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4160,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1227,Z2198,Z3574⟩,⟨Z522,Z1478,(R u63 Z2396 63),Z3801⟩,⟨Z663,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨(R Z966 u87 87),(R u48 Z2016 48),(R Z3017 u126 126),Z4040⟩⟩,⟨⟨(R u7 Z309 7),Z1274,(R u48 Z2235 48),Z3620⟩,⟨Z551,(R u127 (R u95 Z1592 95) 127),Z2513,Z3837⟩,⟨Z721,Z1874,(R u62 Z2767 62),Z3950⟩,⟨Z1023,Z2056,(R u62 Z3196 62),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),(R Z2112 u97 97),Z3341⟩,⟨(R u1 Z408 1),Z1341,Z2307,Z3716⟩,⟨Z606,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R Z2911 u128 128),Z3978⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4142,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u32 (R u23 Z1184 23) 32),(R u98 Z2160 98),Z3517⟩,⟨Z455,Z1430,(R u62 (R u48 Z2345 48) 62),Z3771⟩,⟨Z645,Z1791,Z2681,Z3908⟩,⟨(R u23 Z922 23),Z1959,(R (R Z2964 u123 123) u125 125),Z4006⟩⟩,⟨⟨(R u65 Z237 65),Z1236,(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z529,(R Z1498 u125 125),(R u63 Z2402 63),Z3808⟩,⟨Z671,(R u98 Z1836 98),Z2736,Z3930⟩,⟨(R u18 Z982 18),(R u48 Z2025 48),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4045⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),Z1285,(R u48 Z2242 48),Z3639⟩,⟨Z557,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2539 u97 97),Z3849⟩,⟨(R u7 Z735 7),Z1881,Z2789,Z3957⟩,⟨(R u23 Z1038 23),Z2067,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨Z88,Z4119,Z88,Z88⟩,(R u82 Z1113 82),(R u34 Z2119 34),Z3452⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3733⟩,⟨Z616,Z1764,Z2652,Z3885⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨Z185,Z4148,Z185,Z185⟩,(R u32 (R u23 Z1191 23) 32),Z2170,Z3539⟩,⟨Z498,Z1447,(R (R Z2378 u112 112) u126 126),Z3787⟩,⟨Z650,(R Z1796 u97 97),Z2692,Z3914⟩,⟨(R u23 Z935 23),Z1985,(R u62 Z2972 62),Z4011⟩⟩,⟨⟨Z275,Z1248,Z2223,Z3596⟩,⟨Z541,(R u62 (R u32 Z1504 32) 62),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3826⟩,⟨Z702,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨(R u82 Z999 82),(R u48 Z2031 48),Z3117,Z4051⟩⟩,⟨⟨(R u23 (R u7 Z320 7) 23),(R u18 Z1297 18),Z2258,Z3661⟩,⟨Z561,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u95 Z762 95),Z1888,Z2859,Z3962⟩,⟨Z1057,Z2088,Z3318,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4125,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1121 82),(R u34 Z2137 34),Z3463⟩,⟨(R u65 Z440 65),(R u95 Z1372 95),Z2329,Z3756⟩,⟨Z622,Z1777,Z2656,Z3897⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z2946,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4155,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u32 Z1199 32),(R Z2191 u59 59),Z3559⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3793⟩,⟨Z654,(R u34 Z1802 34),Z2700,Z3919⟩,⟨Z952,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2995,Z4034⟩⟩,⟨⟨Z287,Z1265,(R u48 Z2229 48),Z3616⟩,⟨Z545,(R u62 (R u32 Z1516 32) 62),Z2488,Z3831⟩,⟨Z717,Z1854,Z2756,Z3944⟩,⟨(R u82 Z1009 82),Z2043,(R Z3121 u123 123),Z4057⟩⟩,⟨⟨Z399,(R u82 Z1322 82),(R Z2271 u112 112),Z3684⟩,⟨(R (R Z588 u16 16) u28 28),(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R (R Z826 u96 96) u112 112),Z1898,(R (R Z2881 u55 55) u64 64),Z3969⟩,⟨(R Z1070 u87 87),Z2094,Z3324,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),Z2103,Z3335⟩,⟨(R Z404 u71 71),(R u82 Z1332 82),(R Z2299 u61 61),Z3697⟩,⟨Z597,(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3878⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R (R Z2907 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 (R u7 Z1141 7) 23),(R u98 Z2154 98),Z3493⟩,⟨(R u65 Z449 65),(R Z1391 u123 123),(R u62 Z2339 62),Z3763⟩,⟨Z633,Z1782,Z2678,Z3904⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z4003⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4162,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1229 u87 87) u96 96),Z2200,Z3575⟩,⟨Z524,(R u95 Z1484 95),(R u63 Z2398 63),Z3803⟩,⟨Z664,(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨(R Z969 u87 87),(R u48 Z2019 48),Z3071,Z4042⟩⟩,⟨⟨(R u23 (R u7 Z310 7) 23),Z1277,(R u48 Z2236 48),Z3632⟩,⟨Z554,(R u127 (R u95 Z1595 95) 127),Z2525,Z3840⟩,⟨Z722,Z1875,Z2776,Z3951⟩,⟨(R u23 Z1025 23),(R Z2059 u112 112),(R u62 Z3197 62),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),(R Z2114 u97 97),Z3385⟩,⟨(R u1 Z411 1),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2311,Z3718⟩,⟨Z609,Z1746,(R (R Z2645 u119 119) u123 123),Z3882⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z2912,Z3979⟩⟩,⟨⟨⟨Z172,Z4145,Z172,Z172⟩,(R u32 (R u23 Z1187 23) 32),(R u98 Z2161 98),Z3521⟩,⟨Z486,Z1436,Z2362,Z3773⟩,⟨Z646,Z1792,Z2682,Z3910⟩,⟨(R u23 Z924 23),(R u7 Z1965 7),Z2965,Z4008⟩⟩,⟨⟨(R u65 Z238 65),Z1239,(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨Z530,Z1500,(R u48 Z2440 48),Z3809⟩,⟨(R Z694 u16 16),(R u98 Z1837 98),Z2745,Z3932⟩,⟨(R u18 Z983 18),(R u48 Z2026 48),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4046⟩⟩,⟨⟨(R u23 (R u7 Z317 7) 23),Z1286,Z2252,Z3641⟩,⟨Z558,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R (R Z747 u16 16) u31 31),Z1882,Z2795,Z3958⟩,⟨(R u23 Z1039 23),Z2076,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4120,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1114 82),(R u34 Z2122 34),Z3456⟩,⟨(R u1 Z423 1),(R u95 Z1368 95),(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z617,Z1766,Z2653,Z3886⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4149,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1192 23),Z2172,Z3540⟩,⟨Z504,Z1453,(R (R Z2379 u112 112) u126 126),Z3789⟩,⟨Z651,Z1799,Z2696,Z3915⟩,⟨(R u23 Z936 23),(R (R Z2005 u111 111) u119 119),(R u62 Z2978 62),Z4012⟩⟩,⟨⟨Z276,Z1251,(R u48 Z2224 48),Z3613⟩,⟨Z542,(R u62 Z1510 62),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3827⟩,⟨Z706,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3938⟩,⟨(R u82 Z1000 82),Z2034,(R (R Z3118 u123 123) u128 128),Z4053⟩⟩,⟨⟨(R u7 Z322 7),(R u18 Z1305 18),Z2259,Z3665⟩,⟨Z562,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨(R (R Z772 u71 71) u111 111),Z1892,Z2875,Z3964⟩,⟨Z1058,Z2089,Z3319,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R u98 Z2145 98),Z3465⟩,⟨(R u65 Z441 65),(R u95 Z1373 95),(R u48 Z2330 48),Z3758⟩,⟨Z628,Z1778,Z2665,Z3898⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z2947,Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4156,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 Z1200 32),(R Z2193 u59 59),Z3560⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3794⟩,⟨Z657,(R u34 Z1810 34),Z2706,Z3920⟩,⟨Z953,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3001,Z4036⟩⟩,⟨⟨Z288,Z1267,(R u48 Z2230 48),Z3617⟩,⟨Z546,Z1532,Z2499,Z3832⟩,⟨Z718,Z1860,Z2757,Z3945⟩,⟨(R u82 Z1010 82),Z2044,(R (R Z3122 u123 123) u128 128),Z4058⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1323 82),(R Z2275 u112 112),Z3686⟩,⟨(R (R Z590 u16 16) u28 28),(R u34 (R Z1729 u2 2) 34),Z2594,Z3873⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1899 u97 97),(R (R Z2883 u55 55) u64 64),Z3970⟩,⟨(R Z1071 u87 87),Z2096,Z3325,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),Z2106,Z3337⟩,⟨Z405,(R u82 Z1334 82),(R Z2300 u61 61),Z3703⟩,⟨Z599,(R u98 Z1740 98),Z2623,Z3879⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2157 98),Z3495⟩,⟨(R u65 Z450 65),Z1424,(R u62 (R u48 Z2341 48) 62),Z3764⟩,⟨Z634,Z1789,Z2679,Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,(R (R Z2961 u123 123) u125 125),Z4004⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1230 u87 87) u96 96),Z2205,Z3577⟩,⟨Z525,(R u95 Z1485 95),(R u63 Z2399 63),Z3805⟩,⟨Z665,(R u98 Z1828 98),Z2732,Z3928⟩,⟨Z970,(R u48 Z2020 48),Z3085,Z4043⟩⟩,⟨⟨(R u23 (R u7 Z314 7) 23),Z1280,(R u48 Z2240 48),Z3635⟩,⟨Z555,(R u127 (R u95 Z1598 95) 127),(R Z2537 u97 97),Z3841⟩,⟨Z723,Z1877,Z2782,Z3955⟩,⟨(R u23 Z1027 23),(R Z2063 u112 112),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1108 82),(R Z2115 u97 97),Z3437⟩,⟨(R u1 Z417 1),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2320,Z3719⟩,⟨Z613,Z1751,(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z2921,Z3983⟩⟩,⟨⟨⟨Z176,Z4146,Z176,Z176⟩,(R u23 Z1189 23),(R u98 Z2163 98),Z3524⟩,⟨Z488,Z1440,Z2364,Z3774⟩,⟨Z647,(R Z1794 u97 97),Z2690,Z3912⟩,⟨Z926,(R u7 Z1971 7),(R u62 Z2966 62),Z4009⟩⟩,⟨⟨(R u65 Z239 65),Z1242,(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z531,(R u32 Z1501 32),(R u48 Z2446 48),Z3816⟩,⟨(R Z695 u16 16),(R u98 Z1838 98),(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨(R u82 Z997 82),(R u48 Z2028 48),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4047⟩⟩,⟨⟨(R u7 Z318 7),Z1288,Z2253,Z3644⟩,⟨Z559,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u95 Z753 95),Z1886,(R Z2804 u126 126),Z3959⟩,⟨Z1043,Z2080,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4121,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3460⟩,⟨(R u1 Z424 1),Z1369,(R (R Z2326 u111 111) u125 125),Z3738⟩,⟨Z618,Z1768,Z2654,Z3895⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨Z194,Z4150,Z194,Z194⟩,(R u32 Z1196 32),Z2174,Z3543⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),(R (R Z2381 u112 112) u126 126),Z3791⟩,⟨Z652,(R u34 Z1800 34),Z2697,Z3916⟩,⟨Z937,(R (R Z2006 u71 71) u111 111),Z2989,Z4013⟩⟩,⟨⟨Z281,Z1256,Z2226,Z3614⟩,⟨Z543,(R u62 (R u32 Z1513 32) 62),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3829⟩,⟨Z710,Z1850,Z2753,Z3940⟩,⟨(R u82 Z1007 82),Z2040,(R (R Z3119 u123 123) u128 128),Z4054⟩⟩,⟨⟨Z353,(R u18 Z1306 18),Z2265,Z3670⟩,⟨Z563,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨Z805,Z1893,Z2878,Z3965⟩,⟨Z1059,Z2091,Z3321,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u23 Z1130 23),(R u98 Z2148 98),Z3467⟩,⟨(R u65 Z443 65),Z1375,(R u48 Z2331 48),Z3759⟩,⟨Z630,Z1779,Z2670,Z3899⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z2948,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4158,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 Z1202 32),(R Z2195 u59 59),Z3561⟩,⟨Z518,(R u95 Z1474 95),(R u63 (R u48 Z2392 48) 63),Z3799⟩,⟨Z659,(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨Z963,Z2011,Z3007,Z4038⟩⟩,⟨⟨(R Z296 u66 66),Z1268,Z2231,Z3618⟩,⟨Z547,Z1534,Z2511,Z3833⟩,⟨Z719,Z1866,(R u62 Z2761 62),Z3947⟩,⟨(R u82 Z1011 82),Z2047,(R u62 Z3194 62),Z4059⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1325 82),Z2276,Z3688⟩,⟨Z592,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1900 u97 97),(R (R Z2884 u55 55) u64 64),Z3971⟩,⟨(R Z1072 u87 87),Z2097,Z3327,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1095 18),Z2109,Z3339⟩,⟨Z406,Z1337,(R Z2302 u61 61),Z3704⟩,⟨Z604,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u98 Z2158 98),Z3496⟩,⟨(R u65 Z452 65),Z1429,(R u62 (R u48 Z2343 48) 62),Z3765⟩,⟨Z643,Z1790,Z2680,Z3907⟩,⟨Z917,Z1958,(R Z2963 u125 125),Z4005⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,Z2211,Z3578⟩,⟨Z528,(R u95 Z1487 95),(R u63 Z2401 63),Z3806⟩,⟨Z670,(R u98 Z1829 98),Z2733,Z3929⟩,⟨(R u18 Z974 18),Z2021,(R (R Z3092 u59 59) u64 64),Z4044⟩⟩,⟨⟨(R u7 Z315 7),Z1282,(R u48 Z2241 48),Z3637⟩,⟨Z556,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2538 u97 97),Z3848⟩,⟨Z724,Z1880,Z2783,Z3956⟩,⟨(R u23 Z1037 23),Z2064,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4118,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),(R Z2116 u97 97),Z3445⟩,⟨(R u1 Z420 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3722⟩,⟨Z615,Z1763,Z2647,Z3884⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z2922,Z3984⟩⟩,⟨⟨⟨Z184,Z4147,Z184,Z184⟩,(R u32 (R u23 Z1190 23) 32),Z2166,Z3536⟩,⟨Z497,(R Z1441 u96 96),(R (R Z2376 u112 112) u126 126),Z3784⟩,⟨Z648,(R Z1795 u97 97),Z2691,Z3913⟩,⟨(R u23 Z934 23),(R Z1979 u55 55),(R u62 Z2971 62),Z4010⟩⟩,⟨⟨(R Z244 u71 71),Z1247,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z532,(R u32 Z1503 32),(R (R u48 Z2456 48) u64 64),Z3823⟩,⟨Z701,(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z3936⟩,⟨(R u82 Z998 82),(R u48 Z2029 48),Z3111,Z4048⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),(R u18 Z1293 18),Z2257,Z3651⟩,⟨Z560,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R u95 Z756 95),Z1887,(R Z2805 u126 126),Z3961⟩,⟨Z1048,Z2086,Z3317,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4122,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3462⟩,⟨(R u1 Z426 1),Z1370,(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨Z621,Z1769,Z2655,Z3896⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4154,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u32 Z1197 32),Z2179,Z3553⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3792⟩,⟨Z653,(R u34 Z1801 34),Z2699,Z3918⟩,⟨Z951,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2994,Z4014⟩⟩,⟨⟨Z283,Z1260,(R u48 Z2228 48),Z3615⟩,⟨Z544,(R u62 (R u32 Z1515 32) 62),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3830⟩,⟨Z713,Z1852,(R u62 Z2755 62),Z3942⟩,⟨(R u82 Z1008 82),Z2041,(R (R Z3120 u123 123) u128 128),Z4055⟩⟩,⟨⟨Z395,(R u82 Z1316 82),Z2269,Z3680⟩,⟨Z564,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z814,Z1894,(R (R Z2880 u55 55) u64 64),Z3967⟩,⟨Z1069,Z2093,Z3323,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 (R u7 Z1132 7) 23),(R u98 Z2151 98),Z3488⟩,⟨(R u65 Z446 65),(R u95 Z1379 95),(R u62 (R u48 Z2332 48) 62),Z3760⟩,⟨Z631,Z1780,Z2671,Z3901⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2958,Z3997⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4159,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,(R Z2196 u59 59),Z3572⟩,⟨Z519,(R u95 Z1475 95),(R u63 Z2394 63),Z3800⟩,⟨Z660,(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨(R Z964 u87 87),(R u48 Z2013 48),(R Z3016 u126 126),Z4039⟩⟩,⟨⟨(R u23 (R u7 Z308 7) 23),Z1271,Z2233,Z3619⟩,⟨Z548,(R (R Z1548 u96 96) u126 126),Z2512,Z3835⟩,⟨Z720,Z1867,(R u62 Z2762 62),Z3949⟩,⟨(R u82 Z1012 82),Z2053,(R u62 Z3195 62),Z4060⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1329 82),Z2283,Z3691⟩,⟨Z593,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨Z830,(R Z1901 u97 97),Z2904,Z3973⟩,⟨(R u18 Z1081 18),Z2100,Z3328,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
