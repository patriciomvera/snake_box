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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92487031319405306755432466) (lf 8120901705) (lf 3473755)) (node (lf 14161191059) (lf 499771) (lf 1908965) (lf 1278104)) (node (lf 102814874558603) (lf 58829979639883) (lf 1657386792527921232) (lf 102266795671606)) (node (lf 12416524455) (lf 941365585509941392) (lf 3482023) (lf 133057014022256))) (node (node (lf 13355901063) (lf 12416622771) (lf 12765570287955624935450) (lf 3359083)) (node (lf 47832446984211) (lf 811075) (lf 62129454243913) (lf 16644243576)) (node (lf 121508719730829) (lf 1053962173398221003) (lf 134706483585203) (lf 126456320278586)) (node (lf 7181000715) (lf 133604958691475) (lf 3326245) (lf 7181000715))) (node (node (lf 11476770955) (lf 101717107957927) (lf 121510733455517) (lf 3342709)) (node (lf 118209782145159) (lf 56630687883271) (lf 136904835670185) (lf 12215107638)) (node (lf 1466531) (lf 14027432077) (lf 1103514964915290292) (lf 128656685744206)) (node (lf 12685025453) (lf 14832804051) (lf 3391803) (lf 12685025453))) (node (node (lf 114910844559501) (lf 33539064422427) (lf 761937) (lf 3473791)) (node (lf 972861642219094152) (lf 7047028807) (lf 129207784521898) (lf 13825064995)) (node (lf 6912548903) (lf 1712209) (lf 7852499005) (lf 131956025983066)) (node (lf 7583703081) (lf 12617996333166656798742) (lf 3244363) (lf 7583703081)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 119311441666201) (lf 3490145)) (node (lf 12013756563) (lf 103916399665309) (lf 1612345848116297798) (lf 12215058486)) (node (lf 120407194820755) (lf 99740291179273090748661770) (lf 132506990739664) (lf 119858981978166)) (node (lf 11879653513) (lf 63228026200147) (lf 3162391) (lf 11879653513))) (node (node (lf 92919001325703) (lf 12685090997) (lf 120960977617098) (lf 3506539)) (node (lf 87421443301523) (lf 1745097) (lf 66528037642313) (lf 12483526714)) (node (lf 990895282651873420) (lf 1053962173398212746) (lf 134156727763122) (lf 136351925076026)) (node (lf 129205167038635) (lf 133605361344659) (lf 3326251) (lf 129205167038635))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 121510666338460) (lf 3449251)) (node (lf 7896026202252887867526) (lf 113812943986823) (lf 1925227) (lf 14362591318)) (node (lf 1384611) (lf 8707854109071898132620) (lf 1693419988130267224) (lf 119861129461846)) (node (lf 15906349229) (lf 16443449557) (lf 3375425) (lf 15906349229))) (node (node (lf 936845489248239752) (lf 1414163272302936090) (lf 63229100089443) (lf 1278096)) (node (lf 972878684850651272) (lf 15638012103) (lf 7315742797) (lf 14630469667)) (node (lf 88859811120682653817520134) (lf 62127843434569) (lf 208914457788476) (lf 15704342629)) (node (lf 131953275011240) (lf 119311441649815) (lf 3457359) (lf 131953275011240)))) (node (node (node (lf 1105927) (lf 133603213598867) (lf 1117012018962530504) (lf 3342691)) (node (lf 86321931657363) (lf 1532063) (lf 128108608643271) (lf 14362542166)) (node (lf 8043618172539944263826) (lf 113813212455051) (lf 132506722107568) (lf 133053121708086)) (node (lf 15637749897) (lf 63228026183699) (lf 3244315) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 16443220149) (lf 120410617757850) (lf 3285391)) (node (lf 100615985504407) (lf 1876181) (lf 136905372803303) (lf 14631010394)) (node (lf 10671571094) (lf 7315529805) (lf 7852679253) (lf 15704342595)) (node (lf 1053936882281627786) (lf 1089990970819895442) (lf 3162419) (lf 1053936882281627786))) (node (node (lf 112709673787531) (lf 136901614297257) (lf 778327) (lf 3375485)) (node (lf 101715094462613) (lf 127008023109831) (lf 1630361895557480490) (lf 15436333158)) (node (lf 1482921) (lf 12322848423588720623686) (lf 136905641238745) (lf 128657222615126)) (node (lf 352295) (lf 16443416725) (lf 3522881) (lf 352295))) (node (node (lf 1204243) (lf 103916399648939) (lf 1053968771944571042) (lf 12483428410)) (node (lf 1270046982567772170) (lf 14027399305) (lf 110016382146554406048989228) (lf 15436374118)) (node (lf 127005875298439) (lf 132505178595533) (lf 3195139) (lf 16242221170)) (node (lf 32439284441139) (lf 118761685827734) (lf 3342675) (lf 32439284441139)))) (node (node (node (lf 10134560903) (lf 1482805) (lf 51133398278219) (lf 3539303)) (node (lf 117108525703317) (lf 21475328048) (lf 127558852591782) (lf 15436284006)) (node (lf 86322065875085) (lf 129207314800843) (lf 1666395641519816754) (lf 117660227125306)) (node (lf 7181017131) (lf 133605092925651) (lf 3195173) (lf 7181017131))) (node (node (lf 614411) (lf 170427993702422) (lf 761947) (lf 3482023)) (node (lf 118209782161559) (lf 56630151028807) (lf 136904835915945) (lf 16241623154)) (node (lf 417827) (lf 15906480331) (lf 136905641320661) (lf 119860592590926)) (node (lf 11879686315) (lf 6241853525) (lf 3408183) (lf 11879686315))) (node (node (lf 647179) (lf 833265998702641304) (lf 6376054863) (lf 3359103)) (node (lf 119309428007063) (lf 963883583378350214) (lf 129758144512170) (lf 16644292728)) (node (lf 1876149) (lf 114363102478534) (lf 136905573990584) (lf 14630559834)) (node (lf 401449) (lf 48934106587159) (lf 3293509) (lf 401449))) (node (node (lf 3422773267) (lf 846779546229620890) (lf 860261) (lf 15436218470)) (node (lf 102815008792731) (lf 8560262142083443769480) (lf 132507057627309) (lf 16107462768)) (node (lf 3288670247) (lf 132505178595473) (lf 3293443) (lf 133056342933606)) (node (lf 63225878470707) (lf 5973401673) (lf 3490135) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 100617462112403) (lf 136903762043093) (lf 3490139)) (node (lf 10403111059) (lf 4094124085) (lf 1941733) (lf 1294488)) (node (lf 120407060603019) (lf 50033081278475) (lf 1657386792527921200) (lf 12214362166)) (node (lf 11342766217) (lf 1728595) (lf 3547567) (lf 136355548954736))) (node (node (lf 13356032135) (lf 12685058227) (lf 12765570287405265141786) (lf 3391851)) (node (lf 47832446984199) (lf 630857) (lf 62129454243881) (lf 1294492)) (node (lf 846763051944411276) (lf 981897982156300426) (lf 133605898215603) (lf 128655343566906)) (node (lf 58827831861259) (lf 133605361377491) (lf 3162407) (lf 58827831861259))) (node (node (lf 13624254603) (lf 12416639143) (lf 121510733389981) (lf 3252619)) (node (lf 6715326495144419672198) (lf 98531217785703672605851654) (lf 8855486620552901755048) (lf 12483543098)) (node (lf 1859747) (lf 15906611405) (lf 1117027413064843444) (lf 131955220676686)) (node (lf 11879686285) (lf 16443416787) (lf 3473723) (lf 11879686285))) (node (node (lf 114910844559497) (lf 32439015923739) (lf 729169) (lf 3506559)) (node (lf 972878684850667668) (lf 7047094345) (lf 1941613) (lf 13825761358)) (node (lf 3691307015) (lf 5436465229) (lf 208914994790492) (lf 133055537627226)) (node (lf 132503030833297) (lf 12617996332616565440534) (lf 3293515) (lf 132503030833297)))) (node (node (node (lf 1335435) (lf 133602810945683) (lf 136903762043033) (lf 3514795)) (node (lf 14161240211) (lf 103916399599773) (lf 1612345848116297766) (lf 12483493946)) (node (lf 102815008776331) (lf 99740291233316286277107722) (lf 132506990739632) (lf 15369420854)) (node (lf 15637815465) (lf 63228026216531) (lf 3211543) (lf 15637815465))) (node (node (lf 92919001391241) (lf 12416622741) (lf 990912328639266970) (lf 3539307)) (node (lf 100615582834835) (lf 1876169) (lf 66528037642281) (lf 1278019)) (node (lf 8117414155484147122316) (lf 1679437) (lf 133605831098546) (lf 13825065027)) (node (lf 129204227498123) (lf 1089990970954121427) (lf 3359023) (lf 129204227498123))) (node (node (lf 909820593553113227) (lf 101717107974297) (lf 121510666272924) (lf 3539321)) (node (lf 7896026205551489900678) (lf 127008023060679) (lf 1630362445917470794) (lf 14631026778)) (node (lf 1417379) (lf 1695823) (lf 206716307144808) (lf 14362124374)) (node (lf 15906218125) (lf 14564368533) (lf 3408193) (lf 15906218125))) (node (node (lf 114361021636748) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 1294480)) (node (lf 1269787) (lf 13490512009) (lf 7315742765) (lf 14631067738)) (node (lf 100616656707719) (lf 7583965263) (lf 3129438) (lf 15705350250)) (node (lf 131953275011216) (lf 118211661586583) (lf 3490127) (lf 131953275011216)))) (node (node (node (lf 188423) (lf 6863008549520194945170) (lf 977398781112287384) (lf 3359079)) (node (lf 117108257235091) (lf 1499295) (lf 128108608643239) (lf 14630977626)) (node (lf 8043618172539944263818) (lf 129207314784459) (lf 1990771) (lf 136351656640566)) (node (lf 8560118009301034123400) (lf 102158438002440724053245970) (lf 3277083) (lf 8560118009301034123400))) (node (node (lf 1138699) (lf 16443154581) (lf 1810525) (lf 3375473)) (node (lf 118208171548823) (lf 125358554317000) (lf 132506789404873) (lf 15436316774)) (node (lf 1335331) (lf 7315628109) (lf 8121131093) (lf 16107044931)) (node (lf 1417261) (lf 1744981) (lf 3277107) (lf 1417261))) (node (node (lf 112710479093899) (lf 136901614297241) (lf 778319) (lf 3391869)) (node (lf 119307280507029) (lf 118211393151111) (lf 130307900334283) (lf 15704768618)) (node (lf 1876137) (lf 114912858300615) (lf 136904835801273) (lf 131955757547606)) (node (lf 166029477363750) (lf 9003002018649834406036) (lf 3547567) (lf 166029477363750))) (node (node (lf 1812127763) (lf 12550824107) (lf 1089997568963535010) (lf 13825605710)) (node (lf 1270064574753816586) (lf 15638143177) (lf 132507057873101) (lf 15704342563)) (node (lf 819747502366670982) (lf 114912858316945) (lf 3227907) (lf 16643981413)) (node (lf 63225610018867) (lf 118211594469526) (lf 3359063) (lf 63225610018867)))) (node (node (node (lf 11208302727) (lf 4094074931) (lf 50033349713947) (lf 3211625)) (node (lf 954862087250813074) (lf 581699) (lf 127008761233574) (lf 15704719466)) (node (lf 121506572230797) (lf 120410416439435) (lf 1666395090623021106) (lf 119859250413626)) (node (lf 58827831877675) (lf 118211795902611) (lf 3227941) (lf 58827831877675))) (node (node (lf 2885902347) (lf 170427993604118) (lf 6241869909) (lf 3539313)) (node (lf 118208171532435) (lf 56630687948871) (lf 136905372803273) (lf 16644276344)) (node (lf 811043) (lf 13758980237) (lf 136905641320629) (lf 13825253454)) (node (lf 12684992683) (lf 7852466261) (lf 3424567) (lf 12684992683))) (node (node (lf 647175) (lf 1116994424628740264) (lf 6376071249) (lf 3383707)) (node (lf 119307280490633) (lf 1035941177416278150) (lf 1062978719843958954) (lf 12215148598)) (node (lf 1026919682631073954) (lf 13960339658) (lf 1121530463204868280) (lf 15369715802)) (node (lf 7583703081) (lf 47834326425623) (lf 3342661) (lf 7583703081))) (node (node (lf 5570256915) (lf 1548349) (lf 893029) (lf 15704653930)) (node (lf 120407194837147) (lf 1663051) (lf 1067481769849749676) (lf 16241279011)) (node (lf 7046766631) (lf 132505178579089) (lf 3326211) (lf 136354877866086)) (node (lf 63225610002451) (lf 8120901719) (lf 3539287) (lf 63225610002451))))) (node (node (node (node (lf 1204359) (lf 133602945179827) (lf 119311441764505) (lf 3318163)) (node (lf 12013723795) (lf 499765) (lf 2007269) (lf 1245219)) (node (lf 120409073885339) (lf 58829174300683) (lf 1657386792527724592) (lf 113261912113206)) (node (lf 15637749927) (lf 50033618231379) (lf 3383707) (lf 136355683172466))) (node (node (lf 891803995751907463) (lf 12148170901) (lf 121510733439179) (lf 3441003)) (node (lf 1252030384766599174) (lf 11953940565911115726914) (lf 66527500755017) (lf 1335452)) (node (lf 990878240020267148) (lf 1053955576194228362) (lf 134156727894226) (lf 131953878499386)) (node (lf 90068884532266470469812234) (lf 120410953375891) (lf 3309863) (lf 90068884532266470469812234))) (node (node (lf 11476885643) (lf 12282388631) (lf 121510666338508) (lf 3375481)) (node (lf 7895918115861830975622) (lf 118211393167559) (lf 9150634525732254580904) (lf 1294403)) (node (lf 434217) (lf 14832738445) (lf 2039929) (lf 133054732320846)) (node (lf 15906250925) (lf 14295916693) (lf 3522875) (lf 15906250925))) (node (node (lf 96766755176584) (lf 1414163272303001642) (lf 1585318752055656528) (lf 3539327)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 7584194667) (lf 14362001443)) (node (lf 6912663591) (lf 62127843434573) (lf 208914994790460) (lf 136354072559706)) (node (lf 132503030800529) (lf 119311441748167) (lf 3359055) (lf 132503030800529)))) (node (node (node (lf 1335443) (lf 133603213631667) (lf 136903762026649) (lf 3162467)) (node (lf 14161436819) (lf 103916332548268) (lf 1612345848116068390) (lf 1245251)) (node (lf 120407194820747) (lf 120410416455883) (lf 1085497268139327664) (lf 128655075131446)) (node (lf 12416524425) (lf 50033618214931) (lf 3277079) (lf 12416524425))) (node (node (lf 110511187435657) (lf 16443187381) (lf 120960977617050) (lf 3244397)) (node (lf 118207768879251) (lf 1745101) (lf 108807456308923179341512744) (lf 13825704014)) (node (lf 990895282651824268) (lf 5436448843) (lf 2007157) (lf 14630469699)) (node (lf 129205167022219) (lf 981902380739747986) (lf 3457327) (lf 129205167022219))) (node (node (lf 86321394720907) (lf 136901614297269) (lf 121510263619740) (lf 3187075)) (node (lf 7896026205551422750854) (lf 118210990497927) (lf 1630362445917470762) (lf 1294437)) (node (lf 1482915) (lf 44535523139655) (lf 206716307144792) (lf 15369683030)) (node (lf 8707709976289488486540) (lf 16443482325) (lf 3440961) (lf 8707709976289488486540))) (node (node (lf 114361021636744) (lf 12685107379) (lf 106994141370980030466244642) (lf 1335440)) (node (lf 50031738707987) (lf 14564335817) (lf 7584194637) (lf 1876131)) (node (lf 127005875314855) (lf 7583965261) (lf 3162371) (lf 16107044965)) (node (lf 131953274978448) (lf 118761685926086) (lf 3162451) (lf 131953274978448)))) (node (node (node (lf 319495) (lf 8929043885775664726162) (lf 1117012018828214424) (lf 3424615)) (node (lf 99516339626131) (lf 12483739806) (lf 127558852821190) (lf 1245285)) (node (lf 8043618171440365453450) (lf 120410282221707) (lf 63228563054643) (lf 12482797626)) (node (lf 1400875) (lf 102158438020455122562727954) (lf 3326235) (lf 1400875))) (node (node (lf 221195) (lf 1499191) (lf 6241869909) (lf 3408241)) (node (lf 100615582834823) (lf 1630279) (lf 132506789404841) (lf 15704752234)) (node (lf 319523) (lf 14027432139) (lf 8121131061) (lf 16241279043)) (node (lf 4094009387) (lf 6241820755) (lf 3309875) (lf 4094009387))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 6376087639) (lf 3416479)) (node (lf 101715094462601) (lf 127007486173319) (lf 130307900137643) (lf 16107421808)) (node (lf 1482925) (lf 114363102478534) (lf 136905574121688) (lf 133055269191766)) (node (lf 1450033) (lf 1761367) (lf 3178821) (lf 1450033))) (node (node (lf 3422740499) (lf 12550824091) (lf 1089999767986790562) (lf 14362476630)) (node (lf 87421711769747) (lf 14564270217) (lf 132507057873069) (lf 15704809578)) (node (lf 1035920284480454790) (lf 132505178595529) (lf 3260675) (lf 128658296356966)) (node (lf 63225878454323) (lf 1777753) (lf 3408215) (lf 63225878454323)))) (node (node (node (lf 13355786375) (lf 7852171315) (lf 12765570287955625001034) (lf 3309929)) (node (lf 954862087519248530) (lf 614467) (lf 1908841) (lf 16107372656)) (node (lf 121508719730843) (lf 129206509461643) (lf 134706483716307) (lf 12483076154)) (node (lf 3959775243) (lf 133605361361107) (lf 3260709) (lf 3959775243))) (node (node (lf 5033385995) (lf 1396146124410372118) (lf 761941) (lf 3391859)) (node (lf 118209782145171) (lf 47834057990151) (lf 136905372803241) (lf 1294371)) (node (lf 1368227) (lf 14832771277) (lf 134706483601589) (lf 15369617486)) (node (lf 11611234445) (lf 7852499029) (lf 3522871) (lf 11611234445))) (node (node (lf 148439304323078) (lf 1531963) (lf 778321) (lf 3408255)) (node (lf 119309428007061) (lf 1035945575462789254) (lf 129758144315562) (lf 12482723875)) (node (lf 1368103) (lf 13960339654) (lf 136904768684216) (lf 126458467762266)) (node (lf 925745) (lf 12617996333166656897094) (lf 3162439) (lf 925745))) (node (node (lf 10403094675) (lf 4094124085) (lf 958565) (lf 16241524850)) (node (lf 102814874558611) (lf 50033081294923) (lf 1080994217999302828) (lf 16241680498)) (node (lf 7046832169) (lf 132505178546321) (lf 3350935) (lf 131957099724906)) (node (lf 63225878437907) (lf 66526426882121) (lf 3359067) (lf 63225878437907))))) (node (node (node (node (lf 1335431) (lf 102816485367955) (lf 136903762043081) (lf 3375457)) (node (lf 14161207443) (lf 499757) (lf 1892455) (lf 1335448)) (node (lf 102815008776339) (lf 58829979607051) (lf 1657386792259289136) (lf 117659958689846)) (node (lf 12416589993) (lf 63227757764691) (lf 3211535) (lf 12416589993))) (node (node (lf 84122371432583) (lf 16443154611) (lf 120410684874907) (lf 3457387)) (node (lf 1252047976952643590) (lf 1679561) (lf 66527500754985) (lf 12215091254)) (node (lf 990895282651873428) (lf 1053962173263995018) (lf 134156727894194) (lf 133053390143546)) (node (lf 102815948431499) (lf 133605092909203) (lf 3309867) (lf 102815948431499))) (node (node (lf 13624369291) (lf 12282290327) (lf 995415378645057692) (lf 3424633)) (node (lf 7896026205551489900690) (lf 127007486189767) (lf 9150666052578913616040) (lf 13825720398)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 66528306077785) (lf 136353267253326)) (node (lf 12684992653) (lf 14832836821) (lf 3350935) (lf 12684992653))) (node (node (lf 114358941221000) (lf 1414163272303001626) (lf 1859683) (lf 1245328)) (node (lf 972878684850667656) (lf 14564270279) (lf 62129722712109) (lf 14362632278)) (node (lf 6912532487) (lf 5436465225) (lf 208914994659388) (lf 15436914790)) (node (lf 97318323159184) (lf 119311441748119) (lf 3408207) (lf 97318323159184)))) (node (node (node (lf 89070240874630) (lf 133602945163411) (lf 136903761928345) (lf 3309923)) (node (lf 7748434236364146507923) (lf 1532087) (lf 1612345298024710182) (lf 13825671246)) (node (lf 120409073901723) (lf 129206509478091) (lf 132506990543024) (lf 131953610063926)) (node (lf 15637881001) (lf 63227757748243) (lf 3162395) (lf 15637881001))) (node (node (lf 110512261177481) (lf 12685058197) (lf 120960977551514) (lf 3309933)) (node (lf 87421443301511) (lf 1876173) (lf 108807751456828358694338600) (lf 14362574934)) (node (lf 10671579287) (lf 7315497035) (lf 8121131123) (lf 15435874371)) (node (lf 837764100167843978) (lf 1089988771796639890) (lf 3522863) (lf 837764100167843978))) (node (node (lf 95117487743115) (lf 101717107875993) (lf 778331) (lf 3219847)) (node (lf 84122774184073) (lf 127007083520135) (lf 1630362445917274154) (lf 1876126)) (node (lf 1417385) (lf 5436465227) (lf 206716307046488) (lf 126458199326806)) (node (lf 3288686631) (lf 14832803989) (lf 3473729) (lf 3288686631))) (node (node (lf 936845489248239752) (lf 12685107371) (lf 133606435250403) (lf 12214992950)) (node (lf 50031738707979) (lf 15638077641) (lf 7584194605) (lf 15435874339)) (node (lf 127004935774343) (lf 7583965257) (lf 3187075) (lf 16241279077)) (node (lf 1466419) (lf 118761685926038) (lf 3293523) (lf 1466419)))) (node (node (node (lf 4764917767) (lf 8929061900174174208146) (lf 1794139) (lf 3457383)) (node (lf 99516339658901) (lf 499761) (lf 127558852821158) (lf 1876120)) (node (lf 8043618172539877081226) (lf 129206375243915) (lf 1666395641519816786) (lf 113262180548666)) (node (lf 3959791659) (lf 120410953392339) (lf 3178789) (lf 3959791659))) (node (node (lf 352267) (lf 170427993702438) (lf 6241869901) (lf 3457393)) (node (lf 118207768879239) (lf 47834058006599) (lf 136904835915977) (lf 16107405424)) (node (lf 352291) (lf 14832738507) (lf 112434528969722038816768052) (lf 117661569302606)) (node (lf 7315267629) (lf 7852433491) (lf 3326259) (lf 7315267629))) (node (node (lf 112710479126669) (lf 136901614182553) (lf 6376087631) (lf 3506557)) (node (lf 119307280507017) (lf 127008023044231) (lf 129758144512202) (lf 16241639538)) (node (lf 1876141) (lf 114363102478534) (lf 136905574121656) (lf 136353804124246)) (node (lf 401453) (lf 48934106587207) (lf 3195205) (lf 401453))) (node (node (lf 5570224147) (lf 12550758555) (lf 827491) (lf 14630912090)) (node (lf 87421711769739) (lf 15638012041) (lf 130307900154029) (lf 16107044899)) (node (lf 1384489) (lf 114912858284177) (lf 3285391) (lf 131956831289446)) (node (lf 32439284424723) (lf 5973401685) (lf 3424599) (lf 32439284424723)))) (node (node (node (lf 11208417415) (lf 7852236853) (lf 12765570287955625000986) (lf 3342697)) (node (lf 1237015) (lf 680003) (lf 66528037642343) (lf 16241590386)) (node (lf 121508719730837) (lf 129207314768011) (lf 134706483716275) (lf 15369453626)) (node (lf 7181131819) (lf 120410819158163) (lf 3309861) (lf 7181131819))) (node (node (lf 10403029131) (lf 12416639155) (lf 761933) (lf 3424627)) (node (lf 118208171532423) (lf 56630151012359) (lf 132506789159081) (lf 1335454)) (node (lf 1400995) (lf 15906513101) (lf 136905641074869) (lf 126457662455886)) (node (lf 15906218155) (lf 14564368595) (lf 3359035) (lf 15906218155))) (node (node (lf 97316510998665) (lf 33539064487963) (lf 761945) (lf 3441023)) (node (lf 828746454143238280) (lf 1646665) (lf 1062978719843958954) (lf 12483584058)) (node (lf 3691323431) (lf 13893189830) (lf 7852630109) (lf 128657491050586)) (node (lf 7583703085) (lf 12617996333166656897046) (lf 3162443) (lf 7583703085))) (node (node (lf 12013707411) (lf 4094124077) (lf 1876195) (lf 16644178040)) (node (lf 120407060603027) (lf 58829979623499) (lf 1974385) (lf 16643981347)) (node (lf 11879653543) (lf 1080978823360118984) (lf 3449251) (lf 136355146301546)) (node (lf 92487031301390908245950482) (lf 8120901717) (lf 3391835) (lf 92487031301390908245950482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd423c3c3a307d9 0x1e2e1b5878988a6 0x1e3609a813b0915 0xd6a3c7c2ed0565) (w 0x184a3c8c35f05ca 0xdcc1ad47938cb6 0x17462c185d08f2b 0x1252323c6490c8d)) (q (w 0xbbc1ae479788de 0x1e6e20482b28f33 0x15222d5c65b0b55 0x19642b5479d893e) (w 0x196c32c479f8b0a 0x1e862b586070cb3 0x1e7424487930c89 0x196c2df4793893e))) (q (q (w 0x1764302859e8b7f 0x185a3d1c2a5028e 0x1e9624786178b02 0x15ac32cc6590c89) (w 0x10a23cec79d0f4f 0xfac1af47a98632 0x1eb60c284c68f57 0xd743d7c3350f1d)) (q (w 0x1ece19a835c8f63 0xaca3dac65b0c65 0x13623dbc37306ee 0x5940e947b9832a) (w 0x1ef628e84d68f77 0xd723dfc6630ad5 0x1edc1aa47c1856a 0x1f1605b83f08f87)))) (q (q (q (w 0x1f1e22784510e91 0x1b2a3d8c7b106bd 0x84400747c9889e 0x19342d847cb8282) (w 0x51c0ff85970b63 0x1f3e14082988f9b 0x140a3e8c22d0a85 0xfc20edc1db0956)) (q (w 0x184a3e9c2e505da 0x1ed628086138f6a 0xb9416d83710565 0x1f5e11082128fab) (w 0x3a3ecc40b0ab9 0x93c06f47db8dce 0x182630586088fbb 0x17aa2f4c6390bd1))) (q (q (w 0x15fc2dd45eb8c16 0x194c32a85ca8aff 0x172e22a86ca8b77 0x17023efc65b0bf9) (w 0x1bac00745c18caa 0x1b7e36f800e8dd7 0xd523f0c0f501ee 0x197c2b547e385a2)) (q (w 0x1e6e202879a8cbf 0x4422d6c5810b59 0x1b22088c1130012 0x3a089c6c708b2) (w 0x113c3ad46ed8dda 0x17de32485f68eb7 0x19142f9c65b0be5 0x1b6e36d800e8fcb))))) (q (q (q (q (w 0x1c4a2d7c5830b5d 0x194a3f3c70707f6 0x102c2ac47e98caa 0x8042bb85b28fd7) (w 0x1b9c0ad45778b3a 0x1754152459d8e9a 0x51c2be85a08b67 0x1686043842c8afb)) (q (w 0x1b9e23f84850a4d 0x13623f6c3a507dd 0x196c2f247ef88de 0x17fe32a85fe8bcb) (w 0x1d3a3f8c2c506b9 0x2723f9c7530962 0x47e11783cf023e 0x1b223fac3170095))) (q (q (w 0xc6c21445cb8b96 0x1b8e371800e8fef 0x1b4a3fcc4510d91 0x1ff636b87fb88d2) (w 0x1ffe23f84850a49 0x1014400c39b07dd 0x5d609e81749007 0x20160bf81850a21)) (q (w 0x155a331c60b0cc5 0x1442403c481090a 0x18da404c2ed05e6 0xcfc27e480b8b02) (w 0x196c310480d8906 0x196e16a835c8c43 0x18fa407c3830861 0x104032463f8c92)))) (q (q (q (w 0x204e169835c9023 0x20560a7815504b5 0x16e631e86550b71 0x13ea31ec18f05f1) (w 0x19342b648178906 0x51c00085971033 0x20760cc81a11037 0x240fc52f0db1)) (q (w 0xb722b6c56f0ada 0x1fa431a456f85ca 0x2086010835c8c6b 0x15be1af856f06b5) (w 0x1ce2411c19f0e51 0x8ea412c44f08a6 0xdd4159482782ca 0x160e2c185c49053))) (q (q (w 0x11ca2e2c165091d 0xd7a239c14308fe 0x11c270482b863a 0xc641af482d808a) (w 0x20c62288736905f 0x1b1a2c0c5810b9d 0x1f2418c85cf88a6 0x16062c086369067)) (q (w 0x20c241ac1f90a35 0x1afc007483188a6 0x20de31c86268d7f 0x67c26745c38b86) (w 0x133c2e182689073 0x188e32a86228b87 0x99241dc3c3075d 0x59411b483d8b06)))))) (q (q (q (q (q (w 0x2106227875c907f 0x17b62ea864d0bd9 0x177a421c52d0a99 0xc6421845df8c9a) (w 0x211e2728568908b 0x10c2424c49d0aa9 0x1394282484b8746 0x18563248614909b)) (q (w 0xfbc324c3c70565 0x1312427c33d0fa6 0x2146284850f0316 0x10b2429c2d307e5) (w 0xaca42ac2b3078e 0x8b42a048578782 0x7aa42cc5550aba 0xd6a0f5c1ed029e))) (q (q (w 0x63c26141ed808e 0x123242dc5550ab2 0x10c2309c5070c26 0x20dc267485d863e) (w 0x1a1e343800e90bf 0x1614430c6510ad1 0x440c85d48b0b 0x7dc40d45d5854a)) (q (w 0x8c42a1481983e2 0x5260a4800e90c7 0x21962aa848510b1 0x11c2433c3bf0851) (w 0xbc159447188fe 0xb9c16c402f82a6 0x1124156844a90d3 0x112e3cd87c48893)))) (q (q (q (w 0x10b43e2c3cd0a49 0xc641aa486b873a 0x15540c7855890db 0xfcc17383ee90df) (w 0x15de2bb814690e3 0x21ce19e834500d1 0x21d621883370859 0x19662b586590a99)) (q (w 0x17fc32e48778a5e 0x21ee2b5841d10f3 0x175243ec44f0872 0x126243fc2fd0606) (w 0x1492440c2ef05ca 0x11c192488388de 0x13ea192c42d0852 0x16142fe44fb8686))) (q (q (w 0xfa41e94585883a 0x139426543e987d6 0x7417580308bfb 0x221e2588510910b) (w 0x22261c683850ba9 0x18e4330c6610ad5 0x14240e284fa9117 0x18e430044fb8a22)) (q (w 0xc04268841d0c4e 0x142c27c82b28c4f 0xb441f946399012 0x223e21c8420911b) (w 0x1402448c2fb06b5 0x1402250c4a106de 0x12d424b489386d6 0x225e0bf8174912b))))) (q (q (q (q (w 0x198e2b586630bf1 0x197244cc65d0ad5 0x194e2b586530caa 0x176c15246558ac6) (w 0x197632885648bb7 0x56c27e816f1129 0x16ee2dd8568912b 0x17e23dac7b50911)) (q (w 0x6b43e545f98c16 0x22762c186649137 0x16f244fc56b04d6 0x8e433285bd8ba6) (w 0x841f745d38ad6 0xd841aa48a187da 0x1e863d084649147 0xfb2452c2530ab1))) (q (q (w 0x1572453c8a105b6 0xdac282425184a2 0x18de44586369153 0x1222445c66307b9) (w 0x6042ae48ab893e 0x125a456c4b9092e 0x149a457c4b902da 0x1e82458c53b040a)) (q (w 0x8c16c47a186d6 0x126a459c495092e 0x1eb424d48b585aa 0x12c42aa47ad892a) (w 0x22e618e835a916f 0x22ee0ca82fb09b9 0x130a45ec02700cd 0xad41ac48bf830a)))) (q (q (q (w 0x17662ec82a486b3 0x1492460c3130851 0x89c2a148c388ce 0x153a462c5250a56) (w 0xdc41ad47a78f4e 0x232615988c7861e 0x15622f6c5ed0549 0x182c30148cb881a)) (q (w 0x182e44e856a8c07 0xf4a44ec49d0911 0x182c13343d38132 0x135c02483228c17) (w 0x21e420f48cd89b2 0xaec3c548798ad6 0x9c40dd81ae919f 0x234616883ec84e3))) (q (q (w 0x11c2469c4b10a11 0x50410b44718286 0x5ce09e8172842f 0x11d22a0c4850a81) (w 0x50410a44758286 0x6be09f81ae842b 0x84a0d8c13f0361 0x12143e842138282)) (q (w 0x150e24285428fa3 0x131a261c4810985 0x120c27e44c78902 0x131624084c489fb) (w 0x218a3ebc1410fad 0x5041384863879a 0x12b623c84ac84e3 0xc22185c29d0615))))))) (q (q (q (q (q (q (w 0x4dc0d24309853a 0x12be23c84ae834b 0x80229bc47d0a6d 0x4e40ff42018272) (w 0x13c623d84f083ff 0xe4a1cac29f0729 0x4d40b44393853e 0xb0e14d82c282d3)) (q (w 0x11b2235c13b08d5 0x2b4401446d8276 0x223e227888e9007 0x20723e6c1390f99) (w 0xa7443f481d826e 0x222614f888890ff 0x244ac0071129 0x15ec00045798af2))) (q (q (w 0x15c62b880008af7 0x22b9c5730001 0x165c0a340018aea 0x165e2cc81468aeb) (w 0x51a2ccc59b028d 0x175c15241478b3e 0x15ae332856a854b 0x17722cdc64d0c19)) (q (w 0x19342c4459f8c9a 0x163e326858e8b13 0x15c22d1c64d0b45 0x193c2cb45718c9e) (w 0xa9632782a48b2f 0x16622b9c6430ae5 0x18c400045998c86 0x175e30285e28003)))) (q (q (q (w 0x15e22eec6050bdd 0x18142ec45798c0a 0x16562e385948bb3 0x16da2d4c5c70b51) (w 0x171c2bd45b78b8e 0x4f609e800e8af7 0x3a0a6c14d001d 0x4cc00741438286)) (q (w 0x4fe09f800e8267 0x3a0a0c141001d 0x1bc4007414b8296 0x178e37e800e8b8f) (w 0x3a2f7c6f9001d 0x1bd400746058d4a 0x3e336800e8c1b 0x56a003c00702b5))) (q (q (w 0x340ad400b8016 0x56e150846a801b 0x56a235c2a108d9 0x11dc235415b88ee) (w 0x11b623f847488d7 0x225223ac48510c5 0x5c410946318906 0x50416b83ac8c87)) (q (w 0x1314288464d811a 0x193e40b81c5029e 0x502332c01b02e9 0xd6a336c00b000e) (w 0x23429346a5866e 0xd0c28746f1875a 0x129425387a28deb 0x1bf63cf85c88df3))))) (q (q (q (q (w 0x16d2431c6370a09 0xf043e248958af2 0x149c1e1852a8f8b 0x14440e2881691ab) (w 0xa1c2be48d78a12 0x236e29c88b691b3 0x237615e82b70ba9 0xeb2461c3831185)) (q (w 0x119c29548df810e 0x238e1c1852891c3 0x2382472c09f0261 0x13ea470c1ef0706) (w 0x139443148e78962 0x23a61c8887e90c7 0x1612475c6530acd 0x143a476c4e50602))) (q (q (w 0x23be0ea856909c6 0x1384478c1bf09f9 0x187247ac4d711e7 0x176431748f78bb2) (w 0x186c256462f89e2 0xad441745978b2e 0x13bc27687a28c37 0x23ee272850091f3)) (q (w 0xfb247ac31911e9 0x1e2c20e82b50706 0xe4a2f2c5e50fbe 0xc0443d45ed8bda) (w 0x23f6304846490f7 0x4c247fc0b307dd 0x119c28d490181d6 0xfb404383b09207)))) (q (q (q (w 0x241e165890587e2 0x1252278c62d09e1 0x2426165862d8966 0xfc2483c2a9120d) (w 0xb2c1f8490b8172 0x24262378908921b 0x243e17482e50a11 0x183a488c0b307e1)) (q (w 0xe4e0ad83930bba 0xf82307c46f1189 0x4c215ec2bd0026 0x11bc26b49138166) (w 0xe4009857a922b 0x1dc1ca491786a2 0x17c248cc3dd07c2 0xf8403b8395122e))) (q (q (w 0xc7c217439587ba 0xe0c29245f18206 0x13cc18984d6922f 0x247605b83f29237) (w 0xc2e1a880390615 0x187a48fc33b00cd 0x40c42549218afa 0x249601581929247)) (q (w 0x249e24d82e9092d 0x11bc48a83371199 0x24ae16b83f09253 0xeba496c091011d) (w 0x1f3a497c42f0116 0x241d6493183c2 0xaec1ee49338646 0x23e40f08298926b)))))) (q (q (q (q (q (w 0x15a42b385350a66 0x135c0d484fc926f 0x13b4280493989c2 0x1104159436586ca) (w 0xd0c478493b8886 0x24aa478c4d709c2 0x23dc257493d817e 0x1254011817291ef)) (q (w 0xfd42ac493f892e 0x1574121893e9283 0x1422121c497115a 0x135a4a1c4f306f6) (w 0x12ec159494589e6 0x101c20182b2928f 0x13dc02281ae9293 0x12524a5c4d709c2))) (q (q (w 0xfdc232494d896e 0xb9c459494f887a 0x10341594951892a 0xf3442c4953881e) (w 0x255e25888b712ab 0x1e3e1e3833d0f1d 0x256615484bb10b1 0x2162497c92f0851)) (q (w 0x145a4adc2a905de 0x12324aec65f0c7e 0x9342ac495f893a 0x258e118854092c3) (w 0x95c4b2c02b01cd 0x25a60dc81e692cf 0x25ae26181510a81 0x23a226fc2fb09bd)))) (q (q (q (w 0xe2c49a43898712 0x14ec4b046638cc6 0x24d6456893e91d3 0x90a4b0c3a90a55) (w 0x9d4109424388de 0x9d61108089047e 0x25b61a183390851 0x23ea4b7c33d0565)) (q (w 0x82429448fb86d6 0x15403249718a76 0x1bc6378852492e7 0x25d6235859b0ae9) (w 0x1ec21acc2fb06b1 0xd6420e497785a2 0xd662f987df07ba 0xaca2f9c31906b5))) (q (q (w 0xb4424a497989e6 0x25f61df87a892f7 0x6ba4bfc30d125d 0xbec1af4981837e) (w 0x177c184498390fa 0xab44bf45df8b66 0x12743e0848892ff 0x261e49d842e930b)) (q (w 0xf7c1ee80170585 0xaa416289048587 0x25f61e3897c9313 0x23a4a2c30f1289) (w 0x14bc2b340938126 0x77c0f0857c9317 0x7861c5835883bf 0x19221acc3a10565))))) (q (q (q (q (w 0xe0c43e498d866e 0x264629c8524931f 0xc3c3ca49938732 0x265619c85088f2b) (w 0xd524cbc33906b5 0xdc44144999861e 0xdd425d88d69053 0xe9c1f7499b8566)) (q (w 0x90e2588242933b 0x10424cfc1870a21 0x193a4d0c2a7055a 0x88c109464f8672) (w 0x26564ca88d69347 0x14a2327c64f10a1 0xde41ae48439086 0x269e19b8856934b))) (q (q (w 0x149a4d4c1ef0a35 0x127446b49ab83de 0xd6c15a830d0912 0xe7c21648d786ba) (w 0x68e0d184d0935b 0xec245ac1711169 0xb4441549af877e 0x26ce0bf84989363)) (q (w 0x26d604580831119 0x26de24a82f30f59 0x26e625c82570ab9 0x125a4a6c2c71299) (w 0xf7a4ddc4b5100a 0x1e6c48849bd8716 0x26fe2de82369223 0xf724e0c0f50261)))) (q (q (q (w 0x160c13449c38716 0x271e2de823a938b 0x272615983430a11 0x23e24e5c3c90a81) (w 0x1eb24e6c5350a66 0x21c09e47ad88de 0xb4c1f849cf803e 0x274e07a86da93a3)) (q (w 0x1c324eac5290e21 0x2cc34449d789ca 0x11bc27047e78fce 0x1bf637e87ce93b3) (w 0x276e1af8373064d 0x214c169842706bd 0xfc41df87b0884f 0x277642982d30f63))) (q (q (w 0x277e25484ab11f1 0x27524e9c0f713a5 0xd6a4eac52d0a5e 0x7642ba49e186f2) (w 0x7640a349e383ae 0x2c36d49e583ae 0x279e003870b001a 0x27a61e483bf0a49)) (q (w 0xefc1d649eb88de 0x27be19f84dc93db 0x27c6217808b0851 0x279a46fc3bf11bd) (w 0x3f409349e78e16 0x1ac0c4888493e7 0x2544f9488580ce 0x4a403e812c812b)))))))) (q (q (q (q (q (q (q (w 0x245423788f280fb 0x27ce17982b291e7 0x27d6104853b0a4d 0x17f24fbc5470ac5) (w 0xd6c2e748c39186 0x27ee2de882693f3 0x173c186879b0d05 0x27f636787f90f92)) (q (w 0xe5c214893b0d45 0x1b3c3fc87c90566 0xd4c4fe83ec93ff 0xacc1cb85cf13fe) (w 0xddc3e487f90d9e 0x1ed24fec5cf06e6 0x11a440f879308b6 0x27e222dc6d9093e))) (q (q (w 0xb4c1ab479393fa 0xfbc4a4864e8f6b 0x20cc16883a50106 0x1b3c186835d058a) (w 0x1fe44fe88130d7e 0x173c3e487930636 0x235c4fd86188c9f 0xfbc04f80bd0d82)) (q (w 0x21ac3fe842d078e 0x20cc238830d0566 0xb1432782d10da2 0x204c35f83a506ba) (w 0x173c3c9831b13fa 0x186636787c90ff2 0x1fe405e80c10d7d 0x252422d86d68c9f)))) (q (q (q (w 0x20c04483ef0a56 0x1b0246bc3a509ca 0x1854327848f02ca 0x17f4201862507de) (w 0x21ac36b87fd08b6 0x1afc15983a511ae 0xb4c16286d108e2 0x1fe436782b505a2)) (q (w 0x1f2418d830d05f6 0x186436a84e50b9e 0x100e3c988330da6 0x27f4201835d0b9d) (w 0x116e4aa85548807 0x216a2e7c1f90a31 0xd5230cc85912d6 0x100c335462586ea))) (q (q (w 0x193e19f88b88807 0x8ea2f0c5990bc1 0x155429685170b72 0xfb44e783f08b73) (w 0x1f2619a83808f27 0x25ba3fcc0850281 0x1ff6218842f0782 0x1494419c2270425)) (q (w 0xb9c16d48598a56 0x14aa46bc3f307de 0x25561d18525044e 0x14aa4b5c1b51035) (w 0x25561d189550426 0x1baa42ac87510a9 0x5ca4b7c0bf0176 0x27e624a849b030a))))) (q (q (q (q (w 0x1d6c3d8c7b11119 0x22363e3882505a2 0x100c44680b30d25 0x2444349488d8f8e) (w 0x27ee1af835d066a 0x265e3ea899710a1 0x127c0ee845d0c25 0x102c3b289970ec2)) (q (w 0xad40b2879b080a 0x1c2434982c505a6 0x4c222ec9fb0526 0x3dc375461381ee) (w 0x2cc47f81310116 0xb4c22e86930d62 0x20943ad840313f6 0x117644688410f8e))) (q (q (w 0xb4c42983bf07e1 0x1176227845c8eb7 0x13f23e3c8e50475 0x260426b48258686) (w 0x21c442a484189c2 0x2ec343485387de 0xb4424d488d8d22 0x181421386ac9303)) (q (w 0x4c408680fb08a6 0x3ec357840308ba 0x114422e84030262 0x100c0578690884f) (w 0xb943fe499788a2 0x4344fdc35f06b6 0x1f6a4ffc31b13fb 0x20c43a689ff132e)))) (q (q (q (w 0x109c228845d0806 0x1144059888c8fb7 0x8f2418c0bf13fe 0x1eac21849978afe) (w 0x20c23d5c31b021a 0x1a3c05f87ab0dda 0x100c21387db0166 0x1a42213c45308ba)) (q (w 0x42409880bb0152 0x114422e8403084e 0x109e16889f88807 0x206a22ec31909c1) (w 0x1372376c16702c2 0x141a3d5c2fb09c6 0x16bc0e947db8c6a 0x27fe0fc82369063))) (q (q (w 0x11fc240897b0ecd 0x1ec616887b08ecf 0x280617982e907e1 0x21520e7c1cf04c9) (w 0x21561f983ef0596 0x322501c8090565 0xeba064c0030012 0x12c424b4a058782)) (q (w 0x7c41418264940f 0x2a405786ea9413 0x25e640489789417 0xb72506c89d0aa9) (w 0x12ec2844a0f85d2 0x5644f985569423 0x13f24f9c2130fae 0x9640a781870a22)))))) (q (q (q (q (q (w 0xacc3d782f30aae 0x1364270848312a6 0x2344f9827313ea 0x27ce4f485270a4a) (w 0x284e26c833909c1 0x22e44fc83e505b1 0x13cc26181af0006 0x5540a882a7067e)) (q (w 0x23450982730426 0x135c18b81ae942b 0x1f5c0aa8557142a 0x27cc50982730426) (w 0x27ce2938525011a 0x136250ac0690cd5 0xb644fc4a1789ea 0x38250cc3230006))) (q (q (w 0xb5424d89cf0036 0x96450c831d0282 0xacc4c9839d078a 0x13845098a1710b6) (w 0x88433687d70352 0x1554240886f0ab2 0x149c292808d13e6 0x1f5c1488a149327)) (q (w 0xbbc2938525011a 0x72c0e2899305ee 0x19b43eb81a909b2 0x120443785590442) (w 0x149404689f30aaa 0x77428149938a4e 0x13f415686f093e7 0x11447884d7085e)))) (q (q (q (w 0x20f42b54a198092 0x1b7a50dc281107b 0x3438f800b000e 0x1c00586be943b) (w 0x287e367800d0d9e 0x1444510c33f102d 0x249c16c4a238a16 0x289e237849a944b)) (q (w 0xeb2514c46f092d 0x28042624a2b8782 0x15f4308815a898b 0xd4618083509403) (w 0x1ac2516c3a711ad 0xbf44444a2f8872 0x14b44714a318606 0x28ce27286d291c7))) (q (q (w 0x28d61f788a10185 0x22fa51bc1bf143d 0x28e62ab855905e6 0xf2415488bf0ab9) (w 0x10ba45fca390a82 0xab41c04a3b8206 0x8b41108526947b 0x77424f8502947f)) (q (w 0x125417288049483 0x287a521c4bf092e 0x382522c1e303ca 0x12c42854a47805a) (w 0x267e25e899e9493 0x292e44c86230999 0xaca526c3010841 0x1fa42fa4a4f86fa))))) (q (q (q (q (w 0x2946082842c8beb 0xec4482800505b5 0x15644a489ec920b 0x264c293808d047e) (w 0x7fa529c4d30672 0x16942da8169028a 0x9a400a80790af2 0x16ac2df81d304ca)) (q (w 0x5160cf82990b92 0x17242df803504d1 0x5160cf8299028a 0x1b1a2d2c19f0999) (w 0x27ec20184330f42 0x13740d78045085e 0xf9c04383ad0626 0x28e4159814f0492))) (q (q (w 0x14a423783bf0986 0xfd42a885530a4e 0x154e36a828f0d9e 0x16ae293846f10b5) (w 0x19aa439c8730cd5 0x6440c581af1022 0x245426e84c3029e 0x1f6c2b34a39851e)) (q (w 0x1b1c365843906d6 0x77451c830f0626 0x1b0c140849d0daa 0x14e415987db851e) (w 0x1b3c2a985ab0a5a 0x16ae21c86ca8aa7 0xbce17982e70f2d 0x210251cc5e90f15)))) (q (q (q (w 0x29560b682130012 0x14ac29d889b143e 0x1afa52bc46f0a4a 0x286604685211432) (w 0x295c1c184031115 0x1b242378a1307ea 0xacc187891509ee 0x149a52cc6cf13d6)) (q (w 0x125a50cc5251432 0x251450c855114b2 0x11bc36789eb0566 0xb1c16a82d1056a) (w 0x29664568a1e9433 0x245252dc46f0a76 0xc74479831d0c9e 0x149c45b808d0d7e))) (q (q (w 0xb542378a1914b6 0x1afc18783588c9f 0x193c0df81ab122a 0xd6616382d50d9e) (w 0xc7415983a10d7d 0x1b3c1ac84e11426 0xd6616382d508de 0x295c50f84b9092d)) (q (w 0x284c187891509ee 0x149429c853b0566 0xb5423786cf06b2 0x4ac3514359858e) (w 0x1afa50cc08b0c9f 0x8c450c4a5b9172 0xea404086f10a86 0xd1c19f88c514b6))))))) (q (q (q (q (q (q (w 0xab418789150686 0x4aa50cc46f0d9e 0x99452dc6a304f6 0x10436188990b82) (w 0x13840ca889b008a 0xe842e586bf063a 0x7bc3e2839d078a 0x125a2e5c46f11aa)) (q (w 0x226c50f84b514aa 0x245427088f3037e 0x6f43274a5588de 0x287a138c1af04e2) (w 0xc741388a171376 0x72c0e4864e84e3 0x131c49f49bb89fa 0x26ec3f781af029e))) (q (q (w 0x1f2c107808904e2 0x29541a9831d0d7e 0x172c292853d07a2 0x286415987c511aa) (w 0xb4416a82c706b2 0x6ba138c46f0d9e 0xab446243598092 0xba416c88550646)) (q (w 0x2141ac814f127e 0x14046820f0112 0x124138846f0d9e 0x28660a781ae8b97) (w 0xc8c156864d1189 0x11bc13880490d9e 0x227c075864e8c9b 0x286450f81bd0376)))) (q (q (q (w 0xe74292853d07a2 0x193418982b30f8a 0x1afc16b82cf0226 0x11bc36786c30b96) (w 0x7bc024819504e2 0x141d645cb84e6 0xe9c35f464d85b2 0xc4c3264a1985ae)) (q (w 0xea435f4a5d8566 0x297415382cf119a 0x172c29588d51432 0x11bc36784d50092) (w 0xc7c35f45cb84e2 0x2314499c9330752 0x1b3c15482cb059e 0x11bc2e58a1304e2))) (q (q (w 0x21442a82d894bf 0x131a42ac0050112 0x18c4459814f142e 0x14f442a86bf05ae) (w 0x9c418f839d0a4a 0x297c15988d509b2 0x11bc36785cb1426 0x194452d856490ab)) (q (w 0x149429683d10f3e 0x10c02382d90732 0x1b2c19184570006 0x297c15987c510aa) (w 0x172c26c8a1309c6 0x9c4363846f0d9e 0x149429e8a548b97 0x11bc15688d50732))))) (q (q (q (q (w 0x8c4119864e90ab 0x131c49f82050a4e 0x285252ac34302a2 0x5b424b818b0322) (w 0x150c50f85270426 0xacc279833f14aa 0x6b402082d910aa 0x1b3c0018009008a)) (q (w 0x138448a81bf04e2 0x231252ac46f0b96 0x1b3c16b8a1910aa 0x231242ac5cb08de) (w 0x6ba326c46f0c9a 0x6fc31882098412 0x235415684e1122a 0x215416c864d08de))) (q (q (w 0x172c13886cf14aa 0x149429e86308c9b 0x285252ac2ad073a 0xd1c19f84c70316) (w 0x7452a82b31236 0x9c436788b305b2 0x172c2708915037e 0x215252ac64d08de)) (q (w 0x193452a884b008a 0x193623785cb09c2 0x74c33581d500d1 0x1a42d6866080d3) (w 0x172c27081950082 0x9c408982eb05ca 0x1934493815d0596 0xea4462406988de)))) (q (q (q (w 0x172e07286828227 0x23143e889cf0102 0x1a435f81130de2 0xb2c16782eb124e) (w 0x1b3c32682a905ce 0x6fc52c406988de 0xb3c499891509c2 0x9c423782a705ce)) (q (w 0x206034853b0a72 0x284c48a84b9146d 0x2041598a5d1166 0x9c423786cf1432) (w 0x206034853b0a72 0x12e424b802314ad 0x11bc48a81bf143e 0x226c0d7411380d2))) (q (q (w 0x287c25c84970046 0x1afa326c06908de 0x125c49f8023041e 0x22403f864e8fa3) (w 0x1f6c109464f8d7e 0x6a43e8864f000a 0x234c326814f0376 0xcd419b83390676)) (q (w 0x1b3c1598a130226 0x1a429d85390a5a 0x1f42089c46f0a56 0x12dc52c846f029e) (w 0x204295811305ce 0x206034846f0a76 0x44e29382051325 0x27ac52e464d88de)))))) (q (q (q (q (q (w 0x84c11f85591082 0x11bc2928527011a 0x193c10689928c9f 0x23435f82cf0c9a) (w 0x20429285271432 0x1a4138846f0d9e 0x1b3c52985248103 0x6ac26c84e1063e)) (q (w 0xb3e23780690102 0x12dc49382410ab9 0xb3c29c82b305ce 0x22bc50f81ab1426) (w 0x1a404086cf040a 0x12dc49a424188de 0x226c50982b305ce 0x1b3c29c853b0426))) (q (q (w 0x204004800308de 0x9044c9824100d2 0x2852120c06908de 0x287c406817f0306) (w 0x24ca020c1bf0082 0x138450982b30596 0x20400182710d9e 0x11bc12088d50a56)) (q (w 0x124020891484e3 0x6ac50f84b9092e 0x149c29d808104e2 0x10623780690482) (w 0x13cc15988091159 0x12e424b817f0082 0x1240d58915143e 0x149c46a853b04e2)))) (q (q (q (w 0x1b3c03480810482 0x12cc159404188de 0xa9c479406989e6 0x14ec040c069098e) (w 0x287c102852711aa 0x1240d5891513f2 0x126c0c286cf0006 0x906020879708de)) (q (w 0x149a138c9f5035d 0x14f404042098412 0x135450f82710412 0x126c0c286cf037e) (w 0x904020879708de 0xb3e14781ae8103 0x8042d889e303a5 0x16f411d823700ea))) (q (q (w 0x1af42a5864b0b5e 0x144c0d7825d0d9a 0x6540ae8797093a 0x1b0436c852d0432) (w 0x5541388209059e 0x11bc020849b0482 0x12c42a989f88413 0xeb42a18005096e)) (q (w 0x82404083c30a42 0x86623780410f2e 0x234138c6430d7d 0xc4c3c98218811b) (w 0x150c25b85510566 0x1b3c046852711aa 0x6a404089150482 0x126c0c28209143e))))) (q (q (q (q (w 0x206020879708de 0x9c4002820f13f1 0x204295408d8936 0x82450f81a9011a) (w 0x11bc24d81850482 0x2852040c0410f2e 0x61426382ef05ee 0x71402087970936)) (q (w 0x136450984fd0396 0x264a104c46f0102 0x1e5c25b82b30a72 0x11bc0408a130082) (w 0x11c4dd42198d9e 0xf1410c820d011a 0x14e43e288d50a4a 0x55410484b70566))) (q (q (w 0x1043cb86cf09fa 0x2042708a1309b2 0x6c2e5408d88de 0x89424d89f9003e) (w 0x27ac46a82050442 0x23450b8069143e 0x1e5c24d81850d9e 0x11bc04084d90082)) (q (w 0x20602381168083 0x23623487a50cc1 0xc220c2c6330a01 0x91441942098bc2) (w 0xe641f78525010a 0x1b5a106c8d513d2 0xf244bc42198082 0x8862ae8a230aae)))) (q (q (q (w 0x1552120c4bd1445 0x121415884810826 0xadc47b42458556 0x27ba138c4790536) (w 0x25c07442cf866a 0x104e4a982550613 0x384114812f0245 0x1b6a184c0970612)) (q (w 0x237a280c0a9015e 0xf344b1452187ce 0x140605885008aa7 0x19b204ac2890129) (w 0xdd450845b1801a 0x178622a89bc8b97 0x2562228c451129d 0x120c03446438556))) (q (q (w 0x192e3ff88c480d3 0x177a2f6c29f0bd9 0x115c33145df853a 0x9060a782408c9b) (w 0x104a138c2bb04e1 0x115c313415982b2 0x189e0ab86388827 0x23e215ec4590579)) (q (w 0x11e44ef463988f6 0x198e23d89cc8c9f 0x1be2336c1350dd9 0x1406546ed88f2) (w 0x11544e140c7818e 0x1be620389888197 0x21ea3d0c4530f41 0x11540f047a588ae))))))))) (q (q (q (q (q (q (q (q (w 0x115638f8a1c83c3 0x150e46a85430a4d 0x27ea3e8c4690915 0xaec24647db8632) (w 0x215619a83229067 0x142e24084830a15 0x131a43dc2db07e1 0x1aa44dc497124e)) (q (w 0xd6426b48c580aa 0x2484257435989b2 0x23ce118855691bf 0x13f23c8c3190f21) (w 0x1e1247bc4d91426 0x126a47cc779093e 0xc742b74921944a 0x14bc3aa49338006))) (q (q (w 0x253e18084d0926b 0x145a4acc2f70061 0x10941f649638716 0x2c0068142884b) (w 0x4f24bcc47f000e 0xf0c2a04989801a 0x18661e686189377 0x287a4dec105085d)) (q (w 0x2924e1c06d0056 0x13722c5c5710b16 0x18d44264825904a 0xb9c3244635908e) (w 0x1572324c3ef07e6 0x262a177c2ef05da 0x238c2b349cd8ca6 0x1e7c3018651083e)))) (q (q (q (w 0xaec36348e38f7e 0xe5615d839493bf 0x10636b80410da5 0x27be2ab89cb0ab9) (w 0x18e432783fd0a91 0x193e0fc82388c73 0xb644908a4302e5 0x2fc4464a1193f2)) (q (w 0x1c09f488d87aa 0x1c3714a19801a 0x287639e800d0016 0x1c1639f81650e09) (w 0x170a512c4b1127d 0x215c45045c3833e 0x20c6418856a90af 0x5943bd4a3782ca))) (q (q (w 0xde42884a538e26 0x295e1d1885294ab 0x1e1e17282ed0f0d 0x25ae0e9803712d5) (w 0x74a52cc7f907dd 0x7dc11e4a5b832a 0xd1e1a384fc94bb 0x297e05680b7027d)) (q (w 0xc12a824d0185 0x15c22240c38012 0x1902530c1270246 0x8740ff85370b6e) (w 0x16de296894083ff 0x121624284810aa9 0x7a22ddc5bb0f9d 0x13942d24941830e))))) (q (q (q (q (w 0x2996004821294c7 0x1ac033818903d1 0x72c0e2806a94cf 0x29ae219812894d3) (w 0x6dc297853512e9 0x1fa422f85670ad2 0xa1446c49759132 0x29b629985ec91b3)) (q (w 0x29be0e980370349 0x23da4d5c52d1355 0x14d45004a71832a 0x540b44a018a5e) (w 0x27dc232416983a6 0x29ce026812293ef 0x5a62ba85a302d1 0x168e3aa89350b9d))) (q (q (w 0x13322e7c1010285 0xc644f84935906e 0x29de0bf893e94eb 0x155a53cc3790be5) (w 0x16642784a7b8962 0x135626a835a89e3 0x15aa2ccc4e51495 0x100c50d49c5938a)) (q (w 0x167253ec1951497 0xc4c26e459d89ea 0x23541d64a7f89e6 0xcfc2f94a818a56) (w 0x2a16201856a9507 0x2440664a878ba2 0x2a2e20188989513 0x4b2546c2670b82)))) (q (q (q (w 0xc0439b4a8f8796 0x15741e486268e6f 0x1fcc5248a7b0442 0x8863a7874d0ea6) (w 0xf2618c89fd1081 0x278c2c48013014d 0x8dc11d81f103ee 0x25d443b458982ca)) (q (w 0x15a22d1c7550b46 0x143c3a484e30872 0xf263a683790792 0xe0c07d887d0e91) (w 0x210442c813105f6 0x28440018005015e 0x13242d1846f0792 0x75431f879f0ca2))) (q (q (w 0x19d40ee875303b2 0x16243a786af0d22 0x15ac2de865f0502 0x1d2c37284030dfa) (w 0x1c6438382950eae 0x3cc1bc87368793 0x1344271803d0a1e 0x166c2c7815b0b4a)) (q (w 0x9a40fc81f713c6 0x1d440cf8a1b1412 0x1d4c33a85890792 0x160c31181d503ba) (w 0x15ac44c86fd0b7a 0xa0438386e50e96 0x257a134c4030e32 0x162437e43c9856a)))))) (q (q (q (q (q (w 0x15ac2de86e50e96 0xdec46945898e9e 0x9542ce45a389e6 0x1d4c1108a4904ae) (w 0x1a4437e81d503ba 0x1692110c589090e 0x166c524815b09c6 0x7540ee89e30ea6)) (q (w 0x286c50481f90dfa 0x188c1108751033e 0x1d2c2b588990b06 0x9a42c484870dca) (w 0x88638387190806 0x143c40483430565 0x16260af823684d3 0x11922cec1d10479))) (q (q (w 0x8742b346278802 0x1abe0cf883c8ceb 0x1b960b1815f1035 0x9a237ec19703a5) (w 0xa4c3644269878e 0x1144fd47078442 0x1cde18c884109c2 0x1f3433681d903a5)) (q (w 0x6e40e284dc8e93 0x144427c89468e9b 0xdec52744f98a1e 0x99227cc4f90e9f) (w 0xb40724751833e 0x1fce17384988eaf 0x94c25b840f0ab9 0x226431184d09013)))) (q (q (q (w 0x83c4b0483d88d2 0x20e61808838928f 0x1d9244ac8950401 0xa2c4f349618872) (w 0x1e444a49758512 0x10e42b348958272 0x13de27b84dc93fb 0x2922508c2bb0b89)) (q (w 0x13da50dc1c90382 0x10e44754a4f8352 0x12f40f2851091d7 0x6a450b4a9186f2) (w 0x28660058a18942f 0x141a549c2550ab1 0xad406546378c6e 0x59415d808c952b))) (q (q (w 0x22a60ee88a8952f 0x19da54cc301111d 0x1e943984a9b8872 0x15b254ec29f0e5a) (w 0xd3c210841d00f6 0x182a1a7c05b00b2 0x11e42a44a9f83de 0x12c42ae4aa188fa)) (q (w 0x23160f188c49547 0x45a552c05700cd 0x2312553c003000a 0xb40334aa986f2) (w 0x2ab602b81249557 0x2abe1a4807d0101 0x110622080990249 0x1dfa558c09701bd))))) (q (q (q (q (w 0x93c4b248239046 0x2ace04b80e292cb 0x73255ac04d00cd 0x73602a81a909ea) (w 0x182a557caaf0251 0x15c42c3460b83f2 0x16440784ab780ba 0x119c24745738ae6)) (q (w 0x2ae605586be8b23 0x107a313c3670c4d 0x15621c4c4210712 0x20ca55dc2550a76) (w 0xfec2a7483382ca 0x2af615d848e8a9f 0x2afe1458289143d 0x2b063a084e50e85))) (q (q (w 0x2b0e206809901c5 0x2b160fc838b0a35 0x1bdc3b687330f45 0x19960c186648f47) (w 0x492563c4390ebd 0x2222564c28d038e 0x1752565c36306ce 0x1dc2c545d5870e)) (q (w 0x28622c5c3e107ba 0x2b3e0c58acd8372 0x226a3e8c1650fa1 0x16c45404ad182e6) (w 0x18c02f834895a7 0x1c940cf877c80bf 0x2b56241835880c7 0x2b4a56bc651108d)))) (q (q (q (w 0x2452569c00d12f2 0x15a256cc9d9037e 0xf3c04d4adb9582 0x12a56ec1230252) (w 0xcf42224adf866e 0x2b8e43b878095c3 0x1e0a572c4810929 0xb441f84ae395c6)) (q (w 0x2ba60d684e095cf 0x262600580071311 0x1e9a575c49d0f4d 0x157c0c24aed893e) (w 0x127c3ce87a10f3e 0xdac347418586d6 0x1e7601181748abf 0x195231bc49f0c6d))) (q (q (w 0x62c24b4aef89ca 0x4fc2704af182da 0x2bd6423876095e7 0xe8c08687ff14ad) (w 0x1ac17880308fff 0x6444ac42f180ca 0x72e0e5834692b3 0xd421a3c0b31119)) (q (w 0x78c0e6435188ae 0x2236155895a839b 0x18ba46fc47911bd 0x4ec500462f88f6) (w 0x13c623d84f092b7 0x13e240cc1391031 0x116454b44f982ae 0x22fe40388be9403))))))) (q (q (q (q (q (q (w 0x189a1a7c457069d 0xa2c0e6445388a6 0x189e22b8a4c839b 0x256a446c2ed1119) (w 0xa042dd495b88fa 0x9a628582688b77 0x23aa27cc1e309f1 0x115c1c4444f889e)) (q (w 0xe5622c83948713 0x286222bc2a91479 0x7d437641bf837e 0x146427484eb070e) (w 0x14bc23485a512ba 0x197c31f8661106e 0x23ae4ef86d088b3 0x1c620e4c1c911ed))) (q (q (w 0x21dc47c471987f6 0x10a24efcae30f4e 0x1f143254a3d8746 0x2a5e0cf889e949b) (w 0x1d4e3c183fb0ea5 0x23da571c7190e51 0x2f43f648f7827e 0x74e0ee81d28fdb)) (q (w 0x113a57bc2930d05 0xf342944af98a5e 0x2bf6024835a95f7 0x1bbc39788d90bb5) (w 0x127c25584ed139a 0x141c282847911f2 0x23e622f846303ba 0x23e257fc2930da9)))) (q (q (q (w 0x10041ff879f0c66 0x23e64ef82930daa 0x2bb44efc2930da1 0x18dc4ef4b0195fe) (w 0x277e58081dd08c6 0x6dc19781610f45 0x14d42b4848d0f9e 0x172432886150a8e)) (q (w 0x21f43cf865f089e 0xa043bb840107fe 0x277c3b084390e4a 0xfc41c183a3056a) (w 0xfec38380b907de 0xa3c47c8b0107ea 0xddc1ab416195ee 0x2c60588ab886af))) (q (q (w 0x41e08380f90c09 0x37a3d1c36b0c6d 0xfbc38348f98122 0x1a8a4efc3f507f6) (w 0x88c112829314e6 0x3f435f4ab9842e 0xa4c36c4b018d46 0xefc43d416182c2)) (q (w 0x21ee46b83b10552 0x50c0a681410a85 0x228e17d88a28283 0xd722b7c2fb0add) (w 0xbac0724b039052 0xbc17c42eb85ce 0xc0439f402f897e 0xb7617582dc85f3))))) (q (q (q (q (w 0xbae044808b0a55 0x12fe36986270d8d 0x1b0c40f8281089d 0xa4c14786cb0dae) (w 0x41e0858106960b 0x42e35181011601 0x1bb627586ed0f4d 0x18bc0b381d70df9)) (q (w 0x1b1c15d84530b16 0xcc437686d31266 0x113c2b485350a66 0x181c2d584650502) (w 0x197c2fb879f0ca2 0xfec019856b0b5e 0x1b0c35e86c50d96 0x1b4427f82350e0e))) (q (q (w 0xe0c4f088d68ddb 0x10e4447841f05f6 0x2c061bc88b88dfb 0x67c35784eb0e91) (w 0x164426b47498502 0x21fc17d8167057e 0x1b1c1c18453083a 0x1d243698b0111ae)) (q (w 0x3b429a853309c6 0xa0437e844f0ad2 0x194430385130b56 0x16bc32f86150f3e) (w 0xcc44c85ff0ad6 0x1af436286cd0d96 0x1afc37680b90d86 0x19ac3418161046a)))) (q (q (q (w 0x164614981678da2 0x417d80ef0845 0x1b1c2c6837906aa 0x1b2c35e86c3014a) (w 0xa6c15a82c10576 0x1c1c1fd83dd07be 0x2440478383074e 0x1644038820f0156)) (q (w 0x197c44c85f70bfe 0x19ac35186d1051e 0x58411a82930d06 0x42c0b34591960a) (w 0x22c4ef884282cf 0x19140b380890106 0x1644149810b0f3e 0xc544c34167960a))) (q (q (w 0xd522c8c4090f36 0xaec36383790636 0x4c2c546ed856a 0xcc1fd86ed07c2) (w 0x29122c5c6bd0d8a 0x131412485110496 0xfc44b287d502ea 0x162c38380b90b22)) (q (w 0x2ae4367865f0bee 0x1afc0268441051e 0x1a8c3358161046a 0x59c14986d10d06) (w 0x18bc0d9835882eb 0x1b4c21e843f09c6 0x129422c89cd0aca 0x13fc40f85490502)))))) (q (q (q (q (q (w 0x194432286bd0d8a 0x6ce1fd86c30f3e 0x10cc46b830d0855 0x27341d287ed0f36) (w 0x1b0c0d982810e0e 0x2ac14786cf0dae 0x1a0c0b0847302ea 0x5d60b382930da2)) (q (w 0x10c418f84710c95 0xfec376888a8367 0x6cc1c183a30e0e 0x19ac341804d0882) (w 0x24b20d9c6d10d46 0x1afc1d4820f0156 0x5840ba828f0366 0x59c14986a30d06))) (q (q (w 0x40c07f86be82c3 0xa4c351816102eb 0x1f14222416182ce 0x6ce1c785d482cf) (w 0x11ca1c7c2b51349 0xc64417884105aa 0x1d340d7443d8006 0x55c56a443f89ba)) (q (w 0xe9c295445988fe 0xf1407044c5841e 0x162e080804a8a93 0x24ba2c8c1091359) (w 0x14222eac2ad0672 0x26da376c4810906 0xc7c21446fd95ca 0x26c42364325864a)))) (q (q (q (w 0xb5c00f849a8e93 0x269c47847d59256 0x216a3f6c7c50c96 0x2ec4ce46198c32) (w 0x222e0a588f69087 0x23de238865b0285 0x2542445c1431115 0x5fc12049518962)) (q (w 0x90651284b1092e 0xa624cec2e507d9 0x11bc42c45818b02 0x8ac04e49ad914e) (w 0x1a6a04ec0e101ce 0xcdc19049b1833e 0x277e57a875e936f 0x1b1c55cc7a50da5))) (q (q (w 0x115c5704ad58d96 0x1c140cf883095cb 0x211a57ac4030e82 0x1944267862704c2) (w 0x1efc3cf88370c06 0x98620184e50cc2 0x195a4efc28113bd 0x1d844ef836b11fa)) (q (w 0x2a7c47146578806 0x29a440b48e38806 0x111240bc50f0686 0x2aca47ec2a70552) (w 0x2bd450e8491147e 0x205c0ea81e503c6 0xfc4149873d09f6 0xf04222833d0166))))) (q (q (q (q (w 0x1124339868f11fe 0x1344470841c8ce7 0x16fc180819f0ea2 0x16fe20186210fbe) (w 0x4bc109822314e5 0x1f141f785290286 0x215c1e083cf079a 0x142c40b833d088a)) (q (w 0xa4c42188fd0892 0x1cf62e48298879f 0x19ec2df865111de 0x1d46140843315ca) (w 0x1cf60ea879f0e79 0x9743398751079e 0x1cf21e7c4030502 0x1ac339c4030502))) (q (q (w 0xf04222833d068a 0xf3c349867711fe 0x1d4629d88b6879f 0x26b240bc3830f49) (w 0x1cf428748439086 0xf04222833d0686 0x23f412e82931086 0xf3e2018281079e)) (q (w 0x13a622984e90bd9 0xa5405c881707dd 0x97421986d30d06 0xf3c36583cf0d8e) (w 0x11bc1a181668bdb 0x13d450f41679252 0x1cf6288850f097a 0xafc0db81791035)))) (q (q (q (w 0x119c24482990916 0xcf423288cd0a8e 0x15a4271885106c2 0x185407780ed0a6a) (w 0x113c2e887e90c12 0x22643df865f11c6 0xa0421986d90ad6 0x1b3c35e86c50d9a)) (q (w 0xa5215fc4030da2 0x1cf2244ca4511d2 0xf044748445067a 0xafc24488a7052a) (w 0x17b40b388fd04ba 0xafe1e786c70cd6 0x1b2a244c33d0de9 0x15a215fc3cf057e))) (q (q (w 0x1824076853309d2 0x2b54471844f0fd2 0x1b3428988990f7e 0x29321e7c4030da6) (w 0x236c57044e988ce 0x100c54b454791ce 0xcf41a188508bdb 0x12f412846f5888a)) (q (w 0x1cf61408ada84a3 0x98240bc28111c5 0x100c47642618602 0x99c4d585669037) (w 0x215e32989de9087 0xe0c470c8ff0d39 0x24da474c7a509ca 0x1bcc3be877f08a6)))))))) (q (q (q (q (q (q (q (w 0x1b52476c56908f6 0x1e94272838311c2 0x2a74140856911da 0x17443f486090e7a) (w 0x100c2b588990f7e 0xafc21988570866 0x98436a48578806 0x1b54489869c84c3)) (q (w 0x826370820891c3 0x1bbc370c4530cc5 0x127c3c686e091db 0x107414e820911da) (w 0x11ec07788a70706 0x100c27684ef0a6a 0x159c07588e11262 0x15ac2e888e30ad2))) (q (q (w 0x182444c87e90bfe 0x100c32f86150f7e 0x244c35042098502 0xa0447180eb0db2) (w 0x10cc47e81670412 0x82642b84c9057e 0x1d742eb82b90615 0x13bc29a8929028e)) (q (w 0x159c151836909c6 0x17ac49889370ad2 0x22643df85d10fd2 0x1cb426484330ad6) (w 0xa0439c86e90eb2 0xa8e3b287610806 0x122c0bc86630a95 0xffc2d9859b08d6)))) (q (q (q (w 0x61444984530a0e 0x191430a836506d6 0x1e7c32f86090c66 0x132428984330f7e) (w 0x1ce437487590e5a 0x215c0b3875d093e 0x8243b282bf0ec2 0x23a43be41798806)) (q (w 0x100c44c87e90ad2 0x1394489869a8413 0x1fa414085690412 0x1b4a104c4031132) (w 0x1fa439e820904c2 0x10cc40b889901d6 0x59c104c403057e 0x216c28e88f084c3))) (q (q (w 0x107422282fb055e 0x10cc45383830782 0x23f410488990bfe 0x100c15f817904c2) (w 0x826242885a82f3 0x9862aa84910a49 0xfb215cca330da9 0x77431a430b84c2)) (q (w 0x10cc0b3836b0ebe 0xa0415f87610e72 0x22f416d42bf82f2 0x19dc34980b307e2) (w 0x111419e83450d96 0x23f415f88a70782 0x100c2f2417982f2 0xfd45758508857f))))) (q (q (q (q (w 0xda6201874706cb 0x10cc1b486530e79 0xf1c2228343067a 0xda6201816702f2) (w 0x244c36c8281079d 0xf3e1ea881701d6 0xf3a1ffc65113f9 0x23f420a81670866)) (q (w 0xda60bc83c706d2 0x195c20183650ec9 0xfd421983690e72 0xf1c2228343067a) (w 0x1a721b2c16702f2 0xa0434d85bf15ae 0x102c473868f0cae 0xfd4219816706ca))) (q (q (w 0xf1c222833d055e 0x214439e436582f2 0xda620188990fd2 0x100c3be81850ee9) (w 0xa0440d43cf8f4a 0x21441e787830efe 0x1b2c4808842879f 0xa0444c85c10fd2)) (q (w 0xe0c2908369079e 0x100c1fa84710c96 0x10cc48088e286d3 0x1b1c1e7c0b30502) (w 0x152e3d087828a43 0xf3e1e383cf0829 0x214436881850da9 0x14841e784030db2)))) (q (q (q (w 0xd0c19e82af07ea 0xa8a1e7c3c7082a 0x10cc1b483cf10a2 0xd0c19e82af11fa) (w 0xd940bc83c7088a 0x14b448b87a48547 0x11c4140844f0d36 0xa8c20583650d1e)) (q (w 0x102c349843302f2 0x1a221b4c1790546 0xa4c0ea8195146e 0x100c34c826909ba) (w 0x14863d0869c879f 0x102c1fa8433079e 0xa8c1b4840b0d1e 0xcf41a1833706ca))) (q (q (w 0x1a0c0bc83c7088a 0x5e60bc82a30816 0x17f2151c4e51071 0xb3422543658602) (w 0xf3e201879e86d3 0x11fc0a98481127d 0x2164042852a82a7 0x2b4070448187de)) (q (w 0xdac36a45bf8122 0x13444245c18d8e 0x17960ee82988baf 0x1b6436a88ab0da1) (w 0x188c29688c28ca7 0xc0444c8aef0f4a 0xa4436546578806 0x1b863de82088cc7)))))) (q (q (q (q (q (w 0x105422282af11cd 0x151a20ac8fd078e 0xf0457d4547890a 0x78c0f284548dd3) (w 0x111419e841488ab 0x10562a383c70816 0x213c1fa8aeb09f5 0x2cc3d2838311fe)) (q (w 0x1c8c394868b0d86 0x100c219871f0e2e 0x1ce614886c68a8f 0x8ec01980150ae5) (w 0x228404f80ad0d7e 0x1af4362868307de 0x19641958a6c8e7b 0x1ec39e83f50f36))) (q (q (w 0x15fc1c1862708a6 0x197c3d285ff0c0e 0x1b3436088990f3e 0x1a0c1ea86d30db2) (w 0x54c148807b8806 0x151c39c85130866 0x5e42a3828f02f2 0xcae331871a82a7)) (q (w 0x54e0bc841502a6 0x105638b87a50e45 0xe0c20a829115a9 0x1f140bc84330c96) (w 0x23fa229c15308e2 0xc04345840b131e 0x5e436187170e46 0x2b522a3c29108a6)))) (q (q (q (w 0x1a0c20588a70706 0x54c22988fd0866 0x54e0bc832b0a8e 0xd942b181db12b5) (w 0x1f7c40588370ca2 0x206c20e82870c02 0x76e20184e50602 0x18cc32889f711f5)) (q (w 0x139431486210c12 0xd92229c40306d6 0x76c1c1845309d2 0x1c5c39187250e52) (w 0x50a0edc4870866 0x1ec363445381fa 0x144c219829100f7 0x5e40a981db08fe))) (q (q (w 0x5e40a981db051e 0xa44289807a89d3 0x1f1422282af051e 0x5e421981db09d2) (w 0xa5c426407b82a6 0x76e1b586210c66 0x13a629588a10f95 0x7741b581db0c69)) (q (w 0x1c5c391872506ca 0x3f40d8827883b7 0x25e44dc8a350012 0x2b42e7812286cb) (w 0xd940a7825901a2 0xf3428f8445068a 0x1244148830b0aba 0xfbc45083ed051e))))) (q (q (q (q (w 0x112423381db12e2 0x1ec219817902a6 0xd9608084528617 0x6e40a7803110e5) (w 0x2410882790362 0x25c4148836515ba 0x11fc4a483450816 0x64033866a8363)) (q (w 0xb5c1f980bf0033 0x25243c783450362 0x76c23f88fd0616 0x54c224807b08ce) (w 0xfc20d8c43302f2 0x156424889790186 0x1b4a061c55510de 0x102c34781b98826))) (q (q (w 0xa440ca81a70186 0x119c1b2814304f2 0x24f400c892a8187 0x3e607c86828033) (w 0x9e414881950371 0x64205868f01f2 0x111419e83450186 0xe9c1e085230a3a)) (q (w 0x119c0ed81b10706 0x5e40a9844900f6 0xcf450a40198866 0xf344a0818d088a) (w 0x12e4148886f0aba 0x10cc233817903b6 0x102c14886828187 0x25e409080c301f3)))) (q (q (q (w 0x76c00c828b0512 0x5e40a9844908ce 0xafa00cc07b0866 0x2134319868b0816) (w 0x1c9418081dd06d6 0x9e2061c7170e46 0x13a43e583a7027e 0x2c0d3804a8243)) (q (w 0xa44456810b0242 0x10cc06189f5068a 0x2afa090c7d5055e 0x30c0908291115a) (w 0x111406180f90866 0x10cc03d80190f8a 0x54c4db844902f2 0x105200cc1790656))) (q (q (w 0x290439f407b8866 0x2ae43a38ac10e86 0xa44219879f0c66 0x1f14325838300f6) (w 0x5e40a9801908e2 0x1ee0bc832b0806 0x1c5c39184330cad 0x102c29040c38e4a)) (q (w 0xe0c45380f987ea 0x1ce414886d30f4a 0x5e403d80c30866 0x660a9801911fa) (w 0x6403dc1790655 0xc23388408033 0x269c15a82db091e 0x1bd2061c8a707e2))))))) (q (q (q (q (q (q (w 0x23f438f80c3078e 0x59411d809f0c2a 0x59c32f857f0e42 0x1c0420181790032) (w 0xa4c36140c382f2 0x30e0bc80c30243 0x30c39281dd0f45 0x1ca400c81670e42)) (q (w 0x30e20181790e2e 0x54e1e083c7114d 0x640b388fd0dea 0x8dc0b286d0831b) (w 0x100c32f857f0363 0xa1433a41b98d12 0x22643f481b9112a 0xad432941b98806))) (q (q (w 0x440dc8a5f07e2 0x107c445829d007a 0x229c1c183a7083a 0x185444c85ff0a26) (w 0x22520dcc4030cbe 0x222c14e803d0022 0xe0c1d3841d083e 0x144c296821d0a52)) (q (w 0x152c3a341db8806 0x19640ed81b0850b 0x9cc0dc83f5050a 0x1fb426e8467035a) (w 0x17fc14884330d82 0x100c32f857f1132 0x54c2228343066e 0x59c47e80c302f2)))) (q (q (q (w 0x11120c6c18d0032 0x6320d8c2af0562 0x30e06181b1051e 0x122426e81d514b5) (w 0x229a0c6c3370686 0x1c943d083f50dc2 0xd0c2198165031a 0x16bc3908717066e)) (q (w 0x30c0bc87010ad6 0x640b38153088a 0x29820c6c40311fa 0x102c34141b98456) (w 0x286429d81b90ab2 0x12f4137827712d2 0x142452784dd0522 0xd0c19e81b10912))) (q (q (w 0x20c20d8c445066e 0x100c3a1870503ba 0x1ddc0b2870e8373 0x229c28e820883b7) (w 0x13740ca81b901f2 0x11240d8843309ae 0x63419b83430186 0x23f40b38153088a)) (q (w 0x5e409040198032 0x1ec00c828f0032 0x1ee20188788033 0x6445381531209) (w 0x3e620183dc8187 0x107a090c4030841 0x100c20e41538806 0x5e6201846482cf))))) (q (q (q (q (w 0xf8a0c6c40307c1 0x100c1ef41b18806 0x9be20184228373 0x21da139c4030b09) (w 0x100c2e942778806 0xabe2018658850b 0x1efa158c4030cbd 0x100c33042bf8806)) (q (w 0xcae201889e8617 0xb0a1a2c4031231 0x100c04642c38806 0xd96201895c811b) (w 0x27321eec4030ca9 0x100c2cc43df8806 0xf8e20186ae87c3 0x20f2209c40310c5))) (q (q (w 0x100c41844158806 0x107e20189c4883b 0x2bb2210c4030c15 0x100c57744238806) (w 0x61620181848893 0x582229c4030f4d 0x100c31b41618806 0x11962fc818c8807)) (q (w 0xd6a11fc23f0fad 0x271c2fd4489932a 0x13a618687e28973 0x22dc551822d1375) (w 0x14760268124845b 0x274205ec0bd1001 0x2406240c18182 0x93c49240c58006)))) (q (q (q (w 0x221a127c16d096a 0x2922290c8d3038a 0x270435c452389ea 0xf3c30345478dae) (w 0x15ae1b0854b82f2 0x1424323849d0a9d 0x17343c282210b0b 0x1f3c4a9879b09c6)) (q (w 0x19c0ea80570b76 0x3841fa856b00da 0x19a2ccc7270ee2 0x26408c85cf8e9e) (w 0x174c21c85988ba7 0x17443e745998ee2 0x17ee0ee85d3950a 0x1d8c01385990f02))) (q (q (w 0x4c407b80fb0bc6 0xa4c14887270a8e 0x1b5c34f86b90cfa 0x9fc0fb86e48a8f) (w 0xa6411c823b04fa 0x1dbc54285d10b7a 0xcc04f86fb0e6a 0x1a7c05480af0bc6)) (q (w 0x8e63c081dd0dae 0x166606780990b9d 0x14241fd849d08a5 0xacc2ac83430f0a) (w 0x19c01680d701aa 0x16122e7c7710e9e 0x1f3c2dd85cd09c6 0x75406a85590f0a)))))) (q (q (q (q (q (w 0x20ca2c2c06b00ce 0x116c30b8779093a 0xfec3c2830b116e 0x16141bc856b0e8a) (w 0x10cc2a985cf078e 0x8e42cc81250246 0x13407b82910e4e 0x2bc05985e30eaa)) (q (w 0xa4c38885470152 0x1b5c34f86b90cfa 0xfec2a542398ee2 0x4943c780e88a8f) (w 0x3843c7806e8a97 0x46e08d80668ad7 0x482030c0610259 0x194449b45859462))) (q (q (w 0xa0454283cf0ba2 0x4b406d80668b33 0x17363f48a8a8b77 0x15c09280db00dd) (w 0x13407b81248b9f 0x18060a884c68bc7 0x21b2305c2f50061 0x1ea173c2ed05ce)) (q (w 0x71c03746278716 0xcdc19141c78382 0x18de2e588c88c53 0x1572323c1f90e49) (w 0x2bf4025464b933e 0xeae48283aa8ca7 0x2a2232ac4b11165 0x64c07480e7003e)))) (q (q (q (w 0x79412b802b0fb2 0x54a0c9c4bd04a2 0xe2c0d842518716 0x135c19a88cc8caf) (w 0x22cc17284948cb3 0x1986405830a8cbf 0x143a331c5f90361 0xa44364467586f2)) (q (w 0xc2a34fc7070cfb 0x2d43ee46af90be 0xdec03740298052 0x24409246b980ae) (w 0x1b8611488f28daf 0x7a2372c4910aa9 0xc2a37ac15102aa 0xf3c32e46fb906e))) (q (q (w 0x165a382c4e50cbb 0x17ac15f459782fa 0x1c9e30a82b08e23 0x8da357c3010d5d) (w 0x1c9c245473583de 0x88633e82208917 0x176a33ec5cd0ad1 0xafa39cc3f707f2)) (q (w 0x19f2232c2bb08ca 0x14bc1ee467d8502 0x1cf644480f887bb 0x1b2a268c6fb09a1) (w 0x5240f446fb8196 0x7e419541498296 0x18de279863683d3 0x19f42b283bd0a6d))))) (q (q (q (q (w 0x14de1e786510502 0x16823a2c335123d 0x77428345a18106 0xda615383688e8f) (w 0x9a23aac0fd0245 0xdac20942698f1e 0x1d8e0ee884c8ec3 0x1dc636a82b90a05)) (q (w 0xec232bc2bb0cad 0xc5c26e47798786 0x19ac080851c8f03 0x19433547858d46) (w 0x1d263a489808f1b 0x13e001804f05e1 0x91640382530489 0x236c53d840d04b1))) (q (q (w 0x53c0aa84f90a72 0x93429d8a7a84b3 0xbc63d9835e849b 0x1e741ae479f8566) (w 0x6fe24181be8f3b 0x93a058c0b50161 0xd0c2ea424f83ca 0xc963fb83248907)) (q (w 0x13a134c50b04d1 0x1bb427d404f829e 0x116e242845a89f7 0xba2cbc4790b2d) (w 0xa7c0d9402f8552 0x121624286188367 0xda20b0c54502c1 0xdf401742ab8556)))) (q (q (q (w 0xda615a81b0805f 0x292444382591441 0x17560eb859684b3 0xfcc08482d70285) (w 0x18661d187ff14ae 0x9bc0b380eb14d5 0xc8619a83208ddb 0x2332130c53904c1)) (q (w 0x2b3c284433589fa 0x284c27986590a1e 0x44401f812c8f43 0x2b240934111822e) (w 0x1e9e53281ae8f47 0x8461d382110a55 0x23e23d9c1290d45 0x1e6c2df47bd815a))) (q (q (w 0x1efe056808e8b7f 0x49a3eac2810d51 0xaec07c41118222 0x1a9619e86a48fb3) (w 0x10c62178a050861 0x1f7626b81bf09c1 0x27223efc2930cd5 0x248a3f6c3c70f1e)) (q (w 0xdac39247f7863e 0x11bc45687dc8fff 0x44e29d81129003 0x1d5240bc02701c1) (w 0x1fb44ab47558122 0x8ac07048318962 0x67c20f422b81ce 0x16062c085049073)))))))))) (q (q (q (q (w 0x7aa41ec1dd0a09 0x620f5c1c300ce 0x1451648439096 0x190e28986429097) (w 0x132a426c0a114b9 0x221a196c32d0662 0x18da427ca49067e 0x9d42ac4637855a)) (q (w 0x14e41ce897d0a52 0xc641ba88290ffa 0xdd623782ea84eb 0x21461cc840507dd) (w 0xb2c1798793124d 0x27a452c479388de 0x1e8242bc39911aa 0x1f3c34547a19236))) (q (q (w 0x1c8c234872090b7 0x218e0cf87ba90bf 0xb9e4be82e70565 0x281c524817f1449) (w 0x27ac17982b282ff 0x21b621c854685e7 0x4a2439c0af0261 0x24026809b045e)) (q (w 0x8be33085068137 0x1e62330c3bf01c1 0x258c3a547998592 0x11f423b87590ede) (w 0x1d6620186d08e97 0x1dbe36a86d903ba 0x1ecc01381c70519 0xc3419d8aa70cd6)))) (q (q (w 0x814147829306b6 0x71e05a82530492 0x71e0e383730fbd 0x1eca43bc30f1081) (w 0x130c1b8835b0676 0x2a9c153846d116a 0xb3c1ad433b851e 0x6bc2ab833b061e)) (q (w 0x5440aa82270446 0x140e3821712fe 0x2d412480030526 0xaca0e3c28f04a6) (w 0x89c10b85390f32 0x71c4a9855d0ab2 0x2d41248807000a 0xe3c28f04a6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(12,1094496220117393614),(20,824251650810216583),(23,72845750544066088493457553),(32,127004197142634),(39,792728652374745227),(47,71334740848004539675189385),(48,66498631664601462463430801),(49,1080992565912535083),(52,8892398125847945208020),(61,50583642456090),(62,990895282651816076),(64,8043694749126906568850),(70,517972787932479526),(73,64383048328715367900954771),(74,990894734506696851),(77,544757696146978173362172469387),(78,65289816381322892860866696),(88,100615582834826),(94,972895731307700371),(96,972895730905047175),(97,69521389070625237620080840),(98,963857191877664907),(99,963870386419859607),(100,963870386017198219),(101,12618090910408166268998),(124,1540279456911474758),(131,102815008776326),(133,102814941667462),(136,544759510679549846363074363538),(137,1121529913650462901),(141,8154397715624180719752),(143,121508719665298),(144,1558296054712582170),(153,80273610948643),(158,91819019944070),(159,94018043199622),(160,1117026308049682566),(161,124804368777350),(162,2312459644814741140348005534531618),(163,14905419600110310195234),(164,1080961227147001990),(165,95117554827398),(166,99515601338502),(169,1558296054712647706),(172,9187397382547679944840),(173,194621209362531),(176,126456119214201),(179,1558296054712647754),(180,50180425894264476946820392258879422498),(185,100066833784966),(186,986375190350094470),(188,193520221225040),(191,9187564045975429071030),(194,544997684231733327),(198,1540279456911376406),(201,616566985314505793359047762065),(209,13355924648406880313355),(210,10994736881380184383498),(215,102266125508746),(216,1540278906820018198),(217,2332724718724998253256490438705158),(220,1540279456911474710),(223,130304208887976),(227,616560638380336990791381753991),(228,8855504637700055998634),(229,16108069005),(230,8892389092256384262289),(231,11584825526706189508647),(233,166033839439910),(237,1080990366620844071),(239,15089945614031377539106),(240,1022601344229814078840305811543),(244,517946396431958042),(245,1080978271657894024),(246,114363102093451),(255,36272091640008663909163026),(256,11289920815357093109778),(260,9187577558973267247304),(262,1094498968695120058),(264,1094498968694907027),(265,837769598330101906),(266,1089971177462849682),(267,1089973376486105234),(268,129208119705714),(272,14362787926),(277,972877035583225992),(278,9187568552323835429075),(279,62129386946608),(284,1982578),(287,102266997989522),(288,9187564044875917443254),(289,9187573055923731357912),(290,136904567341239),(294,9187573055923462529205),(295,8892371075658583056529),(296,12765664863547799822362),(300,616567590700045578468744102033),(304,75264598429080764441837767),(308,132505983983792),(311,1558295504352788506),(312,297137346941367964621597106216),(313,3984911101120263831612),(314,616567590700050080421587329231),(315,8121114712),(322,3691397142),(337,13355951674953587875899),(338,14499591248083033849922),(341,118210990121095),(343,8121122904),(344,420),(348,131957100101741),(350,1540279456911450119),(351,428),(353,846849518089030855946956030024),(359,129206643695786),(366,569517102945257196904988704902),(371,8670996655769617293516),(373,133605830647955),(375,136903225057464),(376,13893214406),(377,8966176092744169758924),(380,8486430074260350001227),(388,65288672696703320975310984),(389,424),(400,1053962173599563979),(402,990912328639283339),(405,32438948806682),(406,1630361895557537869),(410,72544220164525770350887084),(418,846853145309220565352855535686),(419,118208171532426),(423,963221926042033300959302008866),(424,12322906976431257542726),(427,932356187030601873),(428,1062978719843827884),(434,63779392733266),(436,1540340479806816278),(442,1094503917570711699),(452,57491443542417847953778846112267059206),(455,132505043869767),(457,34458149440711615975153682),(458,3813882065134531181969828853543102339344777250),(469,599232500292505204447992463560),(484,1612416773058781222),(487,413),(489,73752592536779443454320793),(494,66528171884636),(495,66528171753532),(496,62129588420650),(497,58827899101234),(500,73752592532275843088703636),(511,226507180695612),(513,544997684231667760),(521,62129588273200),(522,517972787932512298),(526,3221569574),(527,32989308600346),(528,517946946456313882),(529,66528037625944),(530,8154447287659701821638),(531,8523413693780991590534),(536,8929210537655118545042),(542,8929282597998271348871),(543,8707921659766498533514),(544,8080633257327412322444),(548,63779258589276),(549,8412683683694915035271),(551,7785373756),(552,193519885656144),(553,8121024600),(554,8892168412026620747834),(555,117112015798416),(556,15772459194),(557,1121529363693281496),(558,1058470171944542378),(562,463919145969901590),(565,194621209395299),(566,16242262243),(568,15705358563),(569,16242229475),(570,136355885326525),(576,73450582442805770187129014),(577,1090001416650145997),(578,75264561576132710787383496),(580,1085496168627699919),(581,57181517660198),(592,1657386792527913033),(598,13282160193960348811304),(599,13282196222757367775272),(604,188569935462422),(607,104580717400720310513917978),(609,1080992019110232232),(610,1094498968694874259),(611,1117024664621220008),(616,58830449360938),(618,1067482318263410859),(623,1062978719843696715),(628,8523382168583667310797),(632,277331515939561726010775109666),(635,1058458625931321514),(636,1121528812594897041),(637,1085496168627806416),(638,131957301805228),(640,716156463526002742),(645,16175112368),(654,8117274542246028517515),(656,1121528813870252205),(657,9187564045425672847533),(667,13724918085474601885748),(672,134706416484532),(673,1117026313418735794),(675,66526628208720),(676,7969952822571901829256),(677,4624906904185382819165433150668936),(679,206716307046487),(681,134706416558269),(687,113259899134033),(693,4624936612328326437093035213947016),(694,14351864145614343323654),(695,1035945575932018763),(696,14499438098204019736582),(697,19949415999091163636252678),(698,14315123789751604543522),(699,2312442300355490579888528234397714),(700,14942159955973048975366),(701,15089733908562725388294),(702,15089887040847405711394),(703,3449143),(704,508966136889966640),(705,3547451),(706,470967413034733159802024464445375066095622),(708,170427993702441),(709,7453326872378002735243),(711,3186971),(712,990912328840241299),(714,3350811),(715,277330306866150144393750085666),(716,299615645351229325294250188834),(717,3187043),(718,1396146124410413078),(719,3187015),(720,120960977133715),(721,9187564045425673085073),(722,1630362445917470779),(724,3350827),(725,14631026781),(726,3481903),(727,3547439),(728,1026919683100868776),(729,14315123807345938333762),(731,136901546647641),(732,5050894460773731803735194545209366),(733,544759209185973712303393218700),(734,3547447),(735,68916704736806203980669064),(736,131955221053521),(737,3984978645767349035034),(738,1612345298024710199),(739,1035908187906162790),(741,1121528814205788361),(742,381),(743,4462667441652123926058495919726737),(744,3547457),(745,483376),(746,33853797224871843798065186),(747,7674741837310884716683),(748,14942313105852063088706),(749,15052993570294320398402),(750,3318099),(751,262473514573395310948597170186),(752,12618090910408166268950),(753,8117283551094550700171),(754,21475762236),(756,3481935),(757,3514703),(758,58827831918618),(759,1080944184179867760),(760,1058466873409249419),(761,129207314809039),(762,3121495),(763,3449175),(764,3514711),(765,925755),(766,1630365194696540234),(767,3416411),(768,1117024664621220021),(769,3514715),(770,85771705991302),(772,3514721),(773,977373488317800582),(774,1053922586415644778),(775,74962366992199753001500882),(777,87421711728779),(778,3449191),(779,3481959),(780,601708682971515293573735243926),(781,129207314800711),(784,3383659),(785,3416427),(786,1085481323207401670),(787,517964540790104090),(788,995415378242396298),(790,1085494518957547718),(791,277331515939597768003812868140),(792,71637378225854510466957447),(794,4169446096401391386672),(795,9187564045425471774925),(796,511804786775567017320404041085301027045410),(798,65289669010057027776749704),(799,3449203),(801,1121528812863561843),(803,8855274888140710928435),(804,8412710711340798935190),(805,9187564043775399035049),(806,4243215057748501389391),(807,1396179110363324438),(809,7674777890847049482379),(810,75264524642109967228846280),(811,103367400792108542871592982),(812,8707921672962785812686),(813,127007553347719),(814,7785513020),(815,8560329705974331482318),(816,7859263319044351230088),(817,1932092074401251350),(818,15436406921),(822,255045873673483131460744527882),(825,1450043),(826,1085497266461343889),(830,7248511035),(835,83572682735750),(847,1753174),(850,14832754893),(855,486447589735653418),(860,8892253978219175354504),(863,86871217619078),(875,8117274542246364078220),(877,819735405792378934),(879,837749804301860922),(880,136904768463029),(881,927821796849270862),(882,9187577554025263595719),(883,16309330098),(884,133605495578802),(885,981864992377716826),(886,104579020079579251822182474),(888,9003105606939157643476),(890,16107610289),(892,9187568539678377894089),(893,103371201069098900751310918),(894,9150666051479267909830),(898,63779258589244),(899,14362820694),(904,335),(908,963872582959571002),(915,359),(922,170436315242534),(923,8670996659618042208442),(924,15052993573043837698114),(926,465522895143708307142464802077541291606022),(930,112713566134408),(931,202317723664464),(932,8929264581400738447499),(933,1666464917665529957),(934,129206173704365),(935,1085492868750647441),(936,9187573055923462799541),(937,1117024663345430617),(938,6936818031167041331340),(939,65289410679054060817121425),(940,8486213909175555719216),(941,968391031765778567),(944,62129588265008),(945,202317723689040),(947,125908511481958),(951,1117024664419549264),(952,13577884630814263410736),(956,1103514964244193426),(960,1062978718434410635),(962,990894732963119243),(963,1094495120404390089),(964,1504246261309063238),(965,1504264403250921542),(966,96767627591816),(967,125359158403281),(968,129207314800841),(969,8966176092743297212554),(970,129206509478033),(971,1094503917638443206),(973,1026940026482163865),(974,1035942277397414055),(975,1026937277166190790),(976,72846451628441024945823924),(977,8117405160929477476500),(978,481935743771099215),(979,6863008549520195027115),(980,1058466873409683663),(981,129204025663563),(982,614091710584585833374241325254),(983,1026940026280878283),(984,1040456872678252694),(985,990895282718982284),(986,968388282987135111),(987,1026937277300465809),(988,129758144512043),(989,1360143716006101034),(990,7932928700348475007112),(991,64987511238522682488291475),(992,13960339527),(993,8412670174545569169553),(994,133605831188693),(995,1396203305994477606),(996,941365585442832528),(997,1094477525801844870),(998,282280554095039643588122443794),(999,21475319856),(1000,13208386729564038815799),(1001,118211527385238),(1002,12483526717),(1003,837771247731761298),(1004,12618036865563303231567),(1005,1058471271456170138),(1006,1058470170803470504),(1007,1499280),(1008,6862904954082770862138),(1009,1040449725382910154),(1010,3088727),(1011,9150404803113427607606),(1012,3416445),(1013,1121530462063755417),(1014,8892375604000712237256),(1015,1094504467595583658),(1016,118211460325577),(1017,1044962121707233446),(1018,8670893046035924484235),(1019,8966176086146227085451),(1020,98416425255046),(1021,1053929181941653603),(1022,8412701700842472407194),(1023,1080966170586767418),(1024,75264598447103409489789108),(1025,118211795427475),(1026,132505111175335),(1027,16711983288),(1028,1121523314298642585),(1029,3481969),(1030,131957301846188),(1031,120410080493651),(1032,792727552393306248),(1033,118211460325511),(1034,136351858475181),(1035,7969682573058819367047),(1036,2028404386284037923462673126735878),(1037,34156102421726247030218812),(1038,264949393987766173110248816646),(1039,136350046003315),(1040,114363102060679),(1041,1117021362931564587),(1042,8855495622802609111210),(1043,170431214968854),(1044,1085492868750647503),(1045,129206509420683),(1046,129207784136843),(1047,129207314800838),(1048,75264561580636860640370888),(1049,13208337187767973437495),(1050,13651108582383788974135),(1051,3481963),(1052,58827899101210),(1053,1103514963975757970),(1054,202317723697232),(1055,170431214968882),(1056,1058470170803519626),(1057,8966113033551817031834),(1058,1058466323049865370),(1059,1711429987989159996),(1060,136905573990505),(1061,8966153565948462940307),(1062,11437373171306787553299),(1063,1121528813870227632),(1064,1094492921246458006),(1065,8412701704141543784598),(1066,981899631557959818),(1067,8966135551550423122054),(1068,8966135548799832473746),(1069,175934343938096),(1070,1058466323049431179),(1071,8634112156672665083962),(1072,226506643832892),(1073,11142315362309506523184),(1074,1121529363693240532),(1075,990912329109119178),(1076,977398780709625990),(1077,1094498968963555482),(1078,66526561099856),(1079,136905573990569),(1080,118211594494102),(1081,87421510426759),(1082,120410617782426),(1083,8670987641972487307402),(1085,599232500292500697545736077446),(1086,6107578442),(1087,2028466290842674116885172300431366),(1088,127007620407462),(1089,1099011915513651410),(1090,936858134101762188),(1092,2028466291749516060052333485178886),(1093,1080993112984207494),(1094,136905439715529),(1095,190221619118106),(1096,13960339531),(1099,126455716831366),(1101,9150666051479267508390),(1102,1612416766616289350),(1104,118761685926023),(1105,113812741693515),(1106,1121530462130856089),(1107,8486475169637500305608),(1108,202317723697231),(1111,1121523315976364201),(1112,1121529913046130869),(1113,8560329705974331457736),(1115,1121530463808970968),(1116,129206576603275),(1117,129758143275051),(1118,936832844864520327),(1119,75264561576132708304060583),(1120,1058466873409683661),(1122,1085481871016698001),(1123,132506923425997),(1125,1121530461929537689),(1126,8707921672962785788108),(1127,12322934004626561294410),(1128,1040450275608510671),(1129,1121528814205984976),(1130,133605831123122),(1131,8486470663288824971398),(1132,1842027227269890082),(1133,9187573055923462799573),(1134,16617114724944771795730637837180223498),(1135,297137347494716228791800496162),(1138,10671570967),(1141,1035941174596788295),(1144,1080993118353596618),(1146,8855495625552529318092),(1147,8634098657974585278602),(1148,6789108968389319221384),(1149,1657386792460812367),(1151,972895731106177177),(1152,10671538203),(1153,1666456664415027250),(1155,8929264583050610270409),(1156,8966203116541158547657),(1157,972895730301067417),(1158,1040450275608436886),(1159,132506990485703),(1160,8412683683694915084441),(1161,118208171557017),(1162,1094504467595583690),(1165,1085496717980950733),(1166,968389381894381703),(1168,8523413693231168536710),(1171,127008761258150),(1172,73450951463264434129682638),(1173,1040450275608019079),(1174,63475173277808086433841299),(1175,8929215044004330766538),(1177,1058472370632253579),(1178,1914089222441812010),(1180,8855495625551522644155),(1181,1026942225773822109),(1182,1040450275608092807),(1183,1044962122311057576),(1184,131953811923116),(1185,1085496718383489169),(1186,1085496717980852429),(1187,1094498968963309715),(1188,1121521666105204940),(1189,8670987640872774353051),(1190,1121523315976560841),(1191,13355924648408021327914),(1192,75264524642109967430238414),(1193,1121521666105114777),(1194,73450582456316567458594962),(1195,75264561580636860640370904),(1196,128103306305670),(1197,4464639043075850993704),(1199,1612416766616059942),(1200,136354072559709),(1202,7969817691493336531089),(1203,9187451419145870164113),(1204,97318256050320),(1205,411077715929231053555777610326019267510278),(1206,130306826453197),(1207,8043748777478558138458),(1209,792728652710289544),(1210,6973711533059362496566),(1211,8523422702080295076047),(1212,124806650757288),(1213,1044962122311327951),(1216,1040455773166624934),(1217,113812741775442),(1218,13208918209852317950050),(1219,8412701696994047139994),(1220,1026919682631073959),(1221,1711434386572542012),(1222,1026942225639629000),(1224,1121529913046376658),(1225,9187577560622870315190),(1226,1085496168627699915),(1227,1896045683048497174),(1228,1058460275534569670),(1229,75264524655621865488376012),(1230,972895731106586825),(1232,136354006221005),(1233,851282596369686674),(1234,132505044304017),(1236,1666430276136091730),(1239,1089990971155439762),(1240,128653061480491),(1241,1044962120431968425),(1242,1040449725315375251),(1244,1121523315305160857),(1246,990912328102273181),(1247,238047958810662),(1248,87421711728787),(1249,62870784240555355544952977),(1251,238047958712342),(1253,134706416525492),(1255,116009685147786),(1257,6715331001493094449206),(1258,7748452263954849112118),(1259,1053942375947018294),(1260,1094503917571096746),(1261,70730204169238078947467402),(1262,1026938926433222791),(1264,132505044336785),(1265,1747451634491203618),(1266,1819509228529131554),(1267,819754099772031030),(1269,1094503917571219669),(1270,981904030141407378),(1271,1121529363692978356),(1272,120960977551507),(1273,202317723697256),(1274,1121529913046163637),(1276,1040455772025569414),(1277,1026941125456904346),(1278,208914994651196),(1279,1396179110363324454),(1280,4243233078744013463607),(1281,8892357583554284716208),(1283,1121528813870399654),(1284,1414162722278776874),(1285,8043496572600890507354),(1286,108208048433055081740124230),(1287,1049465171377447046),(1288,13208332681419566997559),(1289,129207784546474),(1291,1085496717980688557),(1292,1026919682631098536),(1293,1121528813870096557),(1295,98967590600862),(1297,1085496168627437740),(1298,9187564043226314096808),(1299,1094503917571063974),(1300,1094503917638443174),(1301,995415378779332754),(1303,14631010397),(1304,2028466291749516073564784185065478),(1308,1914091969341636678),(1309,990912328102027403),(1310,1094495670428688586),(1313,1085494518957547689),(1314,1085466478122352785),(1315,7969898747490334834833),(1316,1121528814205984944),(1317,3959832618),(1320,990912328639144093),(1321,1117019163639873575),(1322,1085495067438088337),(1323,8966144560948835467414),(1329,1630365194696540219),(1331,1080978271322120332),(1332,130306087952529),(1335,91284894117785883143143462),(1336,1080993118353195051),(1337,6936682921528617214091),(1338,1058466873409659027),(1339,8560329705972183736487),(1340,1085496717511090321),(1341,1121530463808970936),(1342,11476099122),(1343,1085496717511073962),(1344,8966135553199758000274),(1345,1067482319001608397),(1346,432),(1347,321),(1349,416),(1350,32989308665882),(1351,8117544790661948219532),(1352,1121528812259319953),(1353,1121530462130839705),(1354,12618469225971206258775),(1356,1558304301049831450),(1357,14630912093),(1360,206716307021912),(1361,1121528813870317752),(1362,936861432972189832),(1364,1085481321260884113),(1365,936859233680498828),(1366,8117490716677812420753),(1367,39216688545572550453213186462703657100),(1368,6789217056979600720008),(1369,7969822201690302128278),(1370,936835043887767688),(1371,2877989331767002218502),(1373,1121529912375025817),(1374,13208332681419566997542),(1377,9187437916593593720982),(1378,111829881506892948957519927),(1379,128657491050589),(1381,2028466291749516082574179912728582),(1382,1026919682966642856),(1384,74962256293718160368271494),(1385,73450656238788712510881960),(1386,8634058124475138539602),(1388,1094503917571096749),(1391,8154384211972057038987),(1393,1117010367815032890),(1395,1040450275608486038),(1396,1058470170803527819),(1400,1040455771018895529),(1401,8670987639219748421766),(1403,1499288),(1404,66528171745340),(1407,16107626608),(1408,1085496716705276043),(1409,1085492868750631110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d415982f701cd 0x15641e6895304a6 0x71c35289530aba 0xaca0e3c253100e) (w 0x89e177855907a2 0xbc4122895301ca 0x5c412980b50f3a 0x71c00d802302d6)) (q (w 0x71e0ee822e81cb 0x2bdc072840b0181 0x1edc3a287b48183 0x1b3c01382d30896) (w 0x39605a875b0526 0x182122c24b1561 0x1edc04c80e1078e 0x25cc02a81c100ce))) (q (q (w 0x26416484108497 0x5ac0148965004a 0x1b3c122824b000e 0x9c07282930d46) (w 0xa605a80c10fbe 0x2bda072c3c50cc1 0x20c42240298052 0x1443294083810e)) (q (w 0x226a028c1ed0622 0x131a0b5c497031e 0x158a0c7c2f70322 0x176c29982af0772) (w 0x19442e4829911b2 0x18cc28184a9079e 0x72426c4191879e 0x42408789548393)))) (q (q (q (w 0x14a2087ca570c32 0x281a0f6c9a308ea 0x125a125c98912f2 0x12f432542c994ee) (w 0xbde4ce88a685a7 0xcee16887670f3d 0xfb21b8c8d10732 0x124424043b98dca)) (q (w 0x2141f943d187da 0x21629285290922 0xfb41e884910421 0x2a02042c0850aa2) (w 0x253c37943d1840a 0x14da208c1370276 0x1ca20efc1df0c82 0xe143d2444b8bf6))) (q (q (w 0x2440a4443b8876 0x106620c87888293 0x26ca23ac2c70c49 0x119c37e418b8316) (w 0x12f629787048903 0xd42263c4d70d35 0x289c11c45258e22 0x118c51887888a6f)) (q (w 0x11940d8856387f2 0xafc2fc85eb0576 0x1a742af87468bb7 0x12742a786a10962) (w 0x186634c855f8932 0x189622f83d902a5 0x19063c484610241 0x192e20f82970839))))) (q (q (q (q (w 0x117c0b3805b10fd 0x16ca1fbc3f907ee 0x189221ac435086e 0x1f641fb81b100e6) (w 0x16c2ed40738576 0x17e4301807307b2 0x10640bc4073857e 0x11841a785b28833)) (q (w 0x182420c836706c6 0xaec1c282bf0c06 0x1a3434282bf0bd6 0xe2411c434f8d2a) (w 0x119c1b3846110b2 0x59415a848f0832 0x4c434480eb07e6 0x1405f82930522))) (q (q (w 0xd8e1c186950d0a 0x1a241c2c09f104d 0xd2c1c1829311ae 0x1a0c54285bd090e) (w 0x17ac1a7869106c6 0x185c15f86090c06 0xd3e02d86830616 0xfb417b85d7068d)) (q (w 0xfd4039869107de 0x1a543428487069e 0xe0c33386830d02 0x9fc40c40738696) (w 0x192c20f832b02be 0x106c02d804b032a 0xafc2f5878905f6 0xad444283610066)))) (q (q (q (w 0xa4434586950d1a 0x1a0c07b82930d12 0xbde3408667009a 0x3dc2f183cb0135) (w 0x1ac0c5860a8137 0xfb404d878f00ce 0x1a5c001804d05ee 0x1a0403986990706)) (q (w 0x1a1a17bc6830cce 0xfcc16b832b9382 0x1a0c34082f7068e 0xbde03986990706) (w 0x1062064c0c90c25 0x16c02c85631596 0xf3c30386950d0a 0x8ea1a7c2bf0bd6))) (q (q (w 0xad41ed855f02ba 0x1cc34c834b069e 0x19143198a850b7a 0xbdc3488689079e) (w 0x59c1a6817880e7 0x5c15b856d086a 0x180c1fb81b901f2 0xafc02c86070bf2)) (q (w 0x7e41424017879e 0x5c076807a85ef 0x75c0ec84f081db 0x174c50481dd069f) (w 0x1a6c27184dd032a 0x19f42c182fb05fa 0x1a14542887d0f4a 0x1cc148868b0872)))))) (q (q (q (q (q (w 0x1ce34182930d12 0xdcc17880571109 0xb442e2869886c7 0x1e3c04d4389856a) (w 0xfcc1ae83ed068e 0xe6410684670712 0xa4414986890d2e 0x1edc3f882b28137)) (q (w 0x1341a3832a8797 0xcae1ae8813110a 0x1a642398469098d 0x8e4168838906a6) (w 0x1eec3dc869a85a3 0xe264bd869910c6 0x11cc18e83470f61 0xb441af838908da))) (q (q (w 0x8bc41e849d09c6 0xd841bc869d03ba 0x1a5c1e5809b0656 0x18cc54285af0d12) (w 0xa4c1858617079e 0x298c34e409b86c6 0x1a6c193835b06f2 0x2ada168c46708de)) (q (w 0xde434e81d3033a 0x123c15a82c106ba 0xb4434c8165109a 0x1a142338ac50472) (w 0x16bc34784170d1a 0x20dc30b8a850b7a 0xb46158863f0616 0x20f41b08a6909f9)))) (q (q (q (w 0x65434d84d909c6 0x13fc0ee81d310c6 0x19f2195c68902ca 0xc9c26c84e30872) (w 0xde4554835b035e 0x6321c4c363082e 0x4c441e809f08c6 0x1541ac80f509c6)) (q (w 0xad444283270d0e 0xd8c1ae835b0cb6 0x135c4d843278d06 0x12540ae835303a6) (w 0x20f424e84e3092e 0x1a641938361045e 0xe2434e81dd0656 0x26c34880c905a2))) (q (q (w 0x1a24148868b06c6 0xf3c3198a850b5e 0x1cc34782bf0bf2 0x199c34186810526) (w 0x139434d4073882e 0x164204dc6970fb6 0xba434382b31276 0xde4284835d1042)) (q (w 0x133c271809b0d3a 0x67c17d830b106e 0x1a6c4fd83630d16 0x1a5c3ed81310522) (w 0x324039869301f6 0x199c34186810526 0xad415d86188137 0x1a3c1c189cf0362))))) (q (q (q (q (w 0x7543e742d1813e 0xdf4271850f05d3 0x10b4219893b0cfa 0x18cc32285f905a2) (w 0x2a141e782bf0ba2 0xb4634180fb0d2e 0x73e0fc81cf13fd 0x4c2193c4e30cf9)) (q (w 0xb4634180fb05a2 0x77454285d110b5 0xa4434582d10d3a 0x1a4406480730d26) (w 0x199c34186810526 0xd1c098409b8136 0x6540fc8a4a8193 0x1fdc18f804b0472))) (q (q (w 0x1a744ac8a2285a3 0x7540ee804f00ca 0x13416880030ba6 0x26c148868b0192) (w 0x1a24039869301f6 0x199c34186810526 0x26e2958238809f 0x26a064c81904c9)) (q (w 0xb461c184670a2a 0x1fca195c9290471 0x212c11c4347896e 0x14843a8824a86c7) (w 0xe26254845286fb 0x1c8c38b87610e49 0x10663e786c287ef 0x106e307853d1105)))) (q (q (q (w 0x44a21bc7ef0471 0xe8c11c44c788de 0x85e28982168747 0x8e2102c2050471) (w 0x14ec11c420b8416 0x13c62938238899f 0x8e2284c5290471 0x144c2a0446f88de)) (q (w 0x149e3e582388a2b 0x8e2236c51308d9 0x144c10a451f8a3e 0xec628983b0842b) (w 0x8e21ccc3990471 0xe8411c439d873a 0xebe28983ae8743 0x8e21d4c3a90471))) (q (q (w 0x14e411c43a7874e 0x83e10782388a53 0x11ca295c5131075 0x144c43244738a26) (w 0x14ee43582388a73 0x8e229ec60f0471 0x242411c454191b6 0x158e3cb82388abf)) (q (w 0x8e22c8c7c50471 0x144c4ab45d791aa 0x90e12182388c17 0x241a307c9150471) (w 0x144c49746198a26 0x1986289888c8ca7 0x8e2340c6f10471 0x144c37c46858f5a))))))) (q (q (q (q (q (q (w 0x1a364f582388d0f 0x8e2347c9930471 0x144c22d469193ea 0x154e289855288b7) (w 0x8e234ac513117d 0x83411c45438a86 0x1a5e42c8238841b 0x272a34cc7870471)) (q (w 0x22c411c46a18a26 0x1b9654082388d4b 0x8e2378c9d90471 0x131411c46f995b2) (w 0x1bf64a38238898b 0x8e2241c5130905 0x144c43d41418282 0x10f6289843c8e0b))) (q (q (w 0x8e2175c2eb0471 0x28f411c40198032 0x121628984848e23 0x8e2116c5130459) (w 0x144c1d5474795a6 0x1d4651482388757 0x8e2126c24d0471 0x144c4f7425984b2)) (q (w 0x1d9e28989ae8eb7 0x8e23a4c5130e91 0x144c3bc46e78dce 0x98613082388ef3) (w 0x10c23c3c9910471 0x210c11c44318a26 0x1e6640082388f2f 0x8e2089c1130471)))) (q (q (q (w 0x84411c427584ea 0x1e4e3c982388423 0x8e23cec5131061 0x43c11c43d187a2) (w 0xdd61ba8238821f 0x8e2179c2f30471 0x144c3a541ed83da 0xdc61b882388a27)) (q (w 0x8e23a5c8570471 0x21411c479f90a2 0x1ba63748238810b 0x8e21bec37d0471) (w 0x106c11c47ad9576 0x8e626382388837 0x253a207c40f0ead 0x11a449a44c788d2))) (q (q (w 0x11c435247578616 0x23439047b5849a 0x45c09447b98e46 0x1f44380407d80fa) (w 0x17b23e2c7230e42 0x219c32945ed83f2 0xab418986528f97 0x1f7e2fb82b08fb7)) (q (w 0x4c4033804d0a01 0x1fc654382988fdf 0x1fce06f85010d81 0x1fcc08c87ef0d81) (w 0x1fbe3538067009a 0x24436d88730d81 0x1fcc353804d0232 0x14023f9c6a7009a))))) (q (q (q (q (w 0x37c3c786c10bc6 0x37e353870b01d2 0x1fde0e082910519 0x89c11085470e25) (w 0x10cc3c7833d0166 0x1a9c38581290262 0xcfc21f480186c2 0xbb431a82b30e1a)) (q (w 0x1c2442a80e70872 0x200407b80fb0a02 0x1fdc14887010502 0x1edc3a7870f0d82) (w 0x75406f8099012e 0x1fbc1b087f300ca 0x250206fc6a70e16 0xbb603280670e9e))) (q (q (w 0x18221fc0d91381 0x19c176878f0382 0x1a9c38582ad00ca 0x2752030c0df01ba) (w 0x1f5c17682af077e 0x1c4c40a8291087e 0x1c2c03089530d82 0x18606f83f50d4e)) (q (w 0x23a21fc7d713a9 0x3d43d181270446 0x3741e383bf087e 0x280c35380d90522) (w 0xa642f281d50e1e 0xa041e782af0b92 0x1b0438982910e02 0x1c2c030805712a6)))) (q (q (q (w 0x18606f83f50d4e 0x24408c88730db5 0x134030850101c2 0xa3206cc6c10d4e) (w 0xc24091828d8382 0x140407b80650522 0x36403086a70d82 0x275a184c0df01a2)) (q (w 0xa0442a85810e9a 0x184c098870101f6 0x279c38786c10522 0x61c1b087b70e9e) (w 0x1c2c032806703aa 0x26411580d901be 0x1a9c030830901c2 0x70419e806a80c3))) (q (q (w 0x8c429489e70566 0x268c385850903da 0x262c2fa85e081b3 0x154c2ac87130fce) (w 0x24ec3848a2b01b2 0x8842f1804d0866 0x33c05985010152 0x4c404f80d701aa)) (q (w 0x9ec4ba86c113a6 0x9c01686a70e16 0x140206cc0610056 0x274c09880cf14e6) (w 0x36403080270d4e 0x1422030c66f0d82 0x18434440d983de 0x37e487862c80c3)))))) (q (q (q (q (q (w 0x108a0f6c9ff0d85 0xa4c030430987f6 0x36629680d8877f 0xd92065c7c10195) (w 0xb0a1c3c387077a 0xac2161c59f0716 0x198c15f43bd8c7e 0x19544a886428847)) (q (w 0x14062e68846887f 0x1c2a2acc4e50ead 0xa4436745818526 0x1c7c339850a8b3f) (w 0x1604367450b8b3e 0x292a2c0c3e303f2 0x16043b545cd94e2 0x116638f828108b2))) (q (q (w 0xa0437381ef07c5 0x17322c0c4590e3e 0x16043b586e703de 0x55c285847f08b2) (w 0x1a0a0abc59f0e3e 0x1f7c0dc44598162 0x316062845888ff 0x116636c83fb08fd)) (q (w 0xf0c452847f8d92 0xe0c04f89ed075a 0x17dc1b4450b810e 0x142c18d82b106be) (w 0x2c43648383013e 0x2e434140c5818a 0x22041b840c5818a 0xaca1b4c4870e92)))) (q (q (q (w 0xbc42368881073a 0x55c24d882f1042 0x10c023812486e3 0x16060ab87c28a17) (w 0x19bc33c87d10cf5 0x254c15886151092 0xbc4417852b018e 0x31404380cd0042)) (q (w 0xde4104459f82ae 0xebc29582a90b3e 0xbc406389531042 0x31404380cd0042) (w 0x1edc33540c782ae 0x33441080c7073a 0x31e0ab80c5010e 0x8841c1809f08b1))) (q (q (w 0x7c1b880c7018a 0x31404380cd0042 0xe0c4c186ca818f 0x31c06280cd0042) (w 0x2dc35f40c7810e 0x20ac04380c70d06 0x1122066c0c707d6 0x16f41c242a98b56)) (q (w 0x31436086d1150a 0x273c440833a85e3 0xdc61f5835d090e 0x5741c2c9c71509) (w 0x27c1cc837106d2 0xf9c1ae80c50d82 0xda606382f107d6 0x11b44c0801f084d))))) (q (q (q (q (w 0x31c06282f106d2 0x142c351401f819a 0x31e0678ab4818b 0xc440218aab0565) (w 0x10e0ab87b70b02 0x27ea066c293003d 0x4be0ab801f025e 0xad41c1809f0845)) (q (w 0x265a178c3eb0442 0xa4436f82b103f2 0x3340308165013e 0x3a188c01f010e) (w 0x50c3fc85d70f6e 0xc460ab8311010e 0xc4406682f106b9 0xc4615a842285e3))) (q (q (w 0x171c213822113f2 0x3341c1809f05e2 0x13a178c0870286 0xbc600f82f1015e) (w 0x28bc30181670d61 0xd7c17d850b057e 0xeb451583c50622 0xbc40438383013e)) (q (w 0x7c02780b30442 0xc6c097401f819a 0x6200fc2f1003e 0x2b7c09440878762) (w 0x55c3d0405380a6 0x55c15940cd928a 0xace0ab87ae825f 0x14f2178c1570f35)))) (q (q (q (w 0x55c006436982ae 0x2e0ab800a801b 0x266a003c157000d 0x55c305437182ae) (w 0xf160ab8948875f 0x24ea1f3c1570f1d 0x55c4a943eb82ae 0x11660ab8684884f)) (q (w 0x2442285c15710a5 0x55c4ee452b82ae 0x16060ab87b08a7b 0x27ea2cfc1570ff9) (w 0x55c2d845cd82ae 0x178e0ab88288b63 0x19222fac1571319 0x55c50c460b82ae))) (q (q (w 0x19260ab89768c5b 0x1d3a32ac157130d 0x55c2b5466382ae 0x19be0ab87468ad7) (w 0x2b322a5c1570a95 0x55c3db468582ae 0x1a9e0ab89888d13 0x18da367c1570fd9)) (q (w 0x55c13a463782ae 0x1b6e0ab879c84eb 0xbca087c157021d 0x55c12542f382ae) (w 0x1b9e0ab8b028497 0xb9a384c1570e6d 0x55c11342e782ae 0x106e0ab841a844f)))))))) (q (q (q (q (q (q (q (w 0xf2a1bec15706f9 0x55c17643cb82ae 0x55e0ab85be85db 0xd342dfc0a30319) (w 0xd9c03d81211462 0xafc30185f908c2 0xa740cf84d0869b 0x2b9a1b3c7150542)) (q (w 0x1b12385c8d1003e 0x1c7e1b387138522 0xef414f82a11069 0x3340aa83588e6f) (w 0x157c106812f09e6 0x1c4c38f873108de 0x164409586aa8abf 0x4bc109807f0112))) (q (q (w 0x6ec0de80cd0a86 0x37c0bf835902aa 0x1c4c2378235086e 0x201203fc71f0e62) (w 0x290c16c875106a6 0x16c44fc86f1096a 0x11bc2a186310f4e 0x9ca06fc4f509e6)) (q (w 0x1a41ce872d0872 0x37c0a8841b127e 0x13cc17982810486 0xa7c14e807f09c6) (w 0x1c7c398846f046a 0x1cdc2af87130e2a 0x1a4148871480d3 0x1cdc38a40698d8a)))) (q (q (q (w 0x594393848e80ff 0xa8414d80690e5e 0xa8414d85c480d3 0x23d454184d681bf) (w 0x28e4185412b8632 0x1a4399829d0536 0x1fe389807e80d3 0x11bc384887d0e59)) (q (w 0xac430a80df0e5e 0x1a4395829f053a 0x1c4c1b3873100fe 0x1fe1ce878680d3) (w 0x1a603482930e05 0x1b1206fc2750be5 0xf9c3f1406980d2 0xcfc49c417f8e16))) (q (q (w 0x1e1a0dec46f0c1e 0xc3c09742738742 0x81449f4275858e 0x84a102c46f02a2) (w 0x1d4410287dd02da 0x198c287416d88de 0xa6e1d2850a840b 0xe9c1f982c506c5)) (q (w 0x24e1cd8092853b 0xa7e22283c10c15 0x2432150c46f0a85 0x143a187c12f05e6) (w 0x183c32c874512d2 0x11bc509845909e6 0xd4c2a8868e86a7 0x5c400d816f0746))))) (q (q (q (q (w 0x19242b1853707e6 0xb5c3c9868d05e6 0xd4e23780031256 0x241d3874b06d1) (w 0x18040b6436388de 0x544568416d8426 0xa9c19c816d0a86 0x11bc34b8399061e)) (q (w 0xfba0b6c35306c6 0xc3e179830f0732 0x222c19c8ae902d9 0xd8c187846f09e6) (w 0xa4c10c416d86a6 0x4fc024860f02da 0xc3c509835306c6 0x1a94005404988de))) (q (q (w 0x1e620b6c46f115e 0x27e434b83e50226 0xc5c0d581ad02da 0xc3c50983530012) (w 0x1e9a0b6c04908de 0x1d441058173029e 0x84426280850136 0x1240b6813f074e)) (q (w 0x11bc1878a1306a6 0x16c02c856c8093 0x14b4278408580d2 0x2af4377416d83de) (w 0x2372108c1350276 0xcf4028430f80d2 0x22e219cc019088e 0xa4436a43538d12)))) (q (q (q (w 0xd9e30f84ac86c7 0x182a1d0c0570245 0xe7c09743c1815a 0x106e1f5842d0fb6) (w 0x1ada21bc0a90261 0x240a21bc43701ea 0x10dc34e44458706 0x111e1d387be886f)) (q (w 0x222cc0691039 0x1a42bc400180d2 0x12d6034857a895b 0x16ca262c0690bb1) (w 0x1a415244d780d2 0x13c6034856c854b 0x19b2285c0690ae1 0x1a40a2454380d2))) (q (q (w 0x157e034862e828b 0x25aa2b6c0690c71 0x1a41ca457180d2 0x15e60348818872b) (w 0x16622b9c0690ae5 0x1a439c457b80d2 0x64603481908b33 0x5a076c06901d9)) (q (w 0x1a4064401780d2 0x1a603484348193 0xe1638781db0709 0x36615780d90509) (w 0x28aa083c1070215 0x40c3514087810e 0xc6e18d85cc886b 0xc6e18d810d0869)))))) (q (q (q (q (q (w 0x50c18d8a7515e5 0x10b221ac9f10636 0x7bc04745b18746 0x16ce0818654811f) (w 0x99a0d1c3050345 0x1a5a132c2650076 0x2a44e0430588de 0x17364bc87dc8153)) (q (w 0x17e435e82770729 0xfec43682bf0bd6 0x176622f8626872b 0xf722f9c6470e1d) (w 0x13cc09743dd8872 0x2dc013822a8c03 0x13c423e85748c17 0x7e40cb819d0a32))) (q (q (w 0x6742bc4575826e 0x160c133841f032e 0x11bc49f4197950a 0x2742a483ee84cf) (w 0x107e18a8654813b 0xfca2a4c0e50761 0x19fa307c3f10ece 0x22841fa840b04ee)) (q (w 0x14307801d0a92 0x2fc098866901f6 0x8fc55882128a93 0x14b4157867e847f) (w 0x228428483f50816 0x19dc54d807a8c3f 0x8fc30f862f8706 0x19a40758005003a)))) (q (q (q (w 0x187c31783f28c3f 0xa4c33480fb0a92 0x2fc09880eb0522 0x86c03a85708a93) (w 0x4ec23b80630946 0x1eec24682370476 0x1dd223bc165091e 0x11dc39f875d0a4a)) (q (w 0x16bc2de86150fe2 0x7543a68a850562 0x1d1440a84f906c2 0x4bc176806700ca) (w 0x39415a811901f6 0xfc440b80e7013a 0x4c4008800511fe 0x14f42a480270556))) (q (q (w 0x2fc14980610522 0x15c1748064813b 0xf3c2e486b30e42 0x42c680a68233) (w 0xf5441f823b00ea 0x1eec09b803702ca 0x18454285bd0b5e 0x1b41a0806485d3)) (q (w 0x44174811888ef 0x274178847703aa 0x152401382910526 0x1d42558570813b) (w 0x18c11d87f10436 0x198c550823708a6 0x16bc2de81371046 0x2a1420e80670c8a))))) (q (q (q (q (w 0x12408a8057079e 0x440028003021e 0x102c20283f50262 0x940ae829300c2) (w 0x9c23b81d505ae 0x27449e82f10a92 0x1082031c0bf0522 0x3ec354810f8faa)) (q (w 0x27416b80630c1e 0x4c4030829101d6 0x13c05f80050526 0x1c166863c80c7) (w 0x27602b8055025e 0x1a0c03188bd0cd5 0x18c34140bf80c6 0x38404c809c8233))) (q (q (w 0x19ac013860b01ce 0x18c05f8119016e 0x2a9204ec0630d46 0xbc4351866b004e) (w 0x18c341809d00c6 0x2fe031866a813b 0x18c05f80270d05 0x104c26e86d2817f)) (q (w 0x75419f874506c2 0x182c07381870d0a 0x1b54155812f08ee 0x2dc07080990cc6) (w 0x2743518683017e 0x100a08cc0630cd6 0xb5c23b86d103aa 0x102c36c80bf06c2)))) (q (q (q (w 0x101433186d505e2 0x27433586830232 0x2474341421b80c6 0xfd40c242ab80c6) (w 0x1a24363840b0db2 0x46420286630daa 0x18c04e866b0d06 0x25c1468476859b)) (q (w 0x1a8c05f8117024a 0xf9c001866b0682 0x4641788005013a 0xd9208bc0630d06) (w 0x45c388852f0902 0xaac1c182cd0da2 0x102c36c83e70436 0x46420286630566))) (q (q (w 0x18c04e866b0d06 0xb5c0b78024822f 0xfd405f81850da2 0x198c36a840b0db2) (w 0x101433586890d8e 0x1a0c05b809d0232 0x45c144828b000e 0x1bb2003c0630d46)) (q (w 0x1b4c18082bf0c06 0xfcc1c183b1037a 0x1b2c0c286d105ae 0xfd405b8005137a) (w 0x1b54159840b0db2 0x101434486c70cc6 0xd041f380070cd6 0x464351809d05e2))))))) (q (q (q (q (q (q (w 0x1c42012c0630d06 0x1c012807d04ee 0xbc436c82b30682 0xfd41f3840b080a) (w 0x27434186a30232 0x12f2003c00300c6 0x40c369812904f6 0x19ac351804d0be2)) (q (w 0xe9407f842a804b 0x18c51d86be80c7 0x12a031c6a3000e 0x19ac351804d14fa) (w 0x1c35f86c303f2 0x2e43e980668097 0xb4026804b00c2 0x1e5c335868307d6))) (q (q (w 0x1afc08180630636 0x291a025c6a3000e 0x2b404883eb05e2 0x18c221804b013b) (w 0x12e33586a30d06 0x147409480970519 0xb942128063809a 0x4bc016806700ca)) (q (w 0x13418a844105e2 0x2de33586a30d06 0x1e8a04ec4430139 0x1efc04e81270446) (w 0x2dc35f8091074a 0x19ac3518683000e 0x1c351804b02ea 0x2ec084829a8097)))) (q (q (q (w 0x12c489804e813b 0x43407d8604816f 0x1c025809d016e 0x18406c86ba8097) (w 0x164000858d014e 0x1c41ba841100b6 0xc2c41b86b10116 0xf5435688d7021e)) (q (w 0x3ac354804b000e 0xbaa04ec08b00c2 0x16043ca8471021e 0x4bc1fa840b013a) (w 0x184438880311fe 0x2cc33486a90526 0x45404580eb009e 0x13c05981310096))) (q (q (w 0x15d41c8851a813b 0x20b40af816308ce 0x18fc13e86b513fe 0x7a454282b10b7a) (w 0x3ac2f681f90842 0x2de344835a814f 0xf3c3ea8a2f10c1 0xb4097834909c6)) (q (w 0x20e435a40bb80ce 0x4bc19f84dd0faa 0x1e7c19c80bb0fa6 0x1aa402586b1014e) (w 0x11c075829300c2 0x2740988045007e 0xfe02780b30cd2 0x50c30685ed0419))))) (q (q (q (q (w 0x4c407580f50fc2 0xfc1498061000e 0x2cc039896e808f 0x17bc31989f2813b) (w 0x155451283cf093a 0x136c12d84e30e0a 0xf0c0a1813f029a 0x38c47f802b0736)) (q (w 0x1e7c202809901c2 0xab41918293000e 0x1cc34940a7813a 0x27402380a70177) (w 0x2ea023c03f0096 0x11c30980a78166 0x29a023c03f0096 0x7e44df40a78096))) (q (q (w 0x59410680bf950a 0x27042e387e10286 0x29c30985810262 0xa4c0308007008e) (w 0x1e543064047807e 0x59432583cb033e 0x27042e380eb0fc2 0x1c30985810262)) (q (w 0xf2a053c29300c2 0x29c04e868900a2 0x624018409d8096 0x13a018c06700d6) (w 0x1c01840a78166 0xc601f8057054e 0x1aba06cc0f50dad 0x18341a4819f09c6)))) (q (q (q (w 0x1b7c3718a130652 0x3643758143027e 0x184c04e804b000e 0xf8c30640e180ae) (w 0x1b7c26d81f90502 0xd0c4e08143027e 0xc407086290032 0x184c1498061000e)) (q (w 0x12c023809d014e 0x3643454031807e 0x17ec2f740e18dbe 0x2ea07ac613000e) (w 0x198c07080f501b2 0x1c02b8031067a 0x12c02380a70c26 0x21c40974031807e))) (q (q (w 0x1794197834e8177 0x19f443e87cf0f4a 0x8dc0f884390502 0xf3c54285c90b7a) (w 0xb2c1c185c702ca 0x1cc29580bb025e 0x270437581330dc6 0xa4c030804b000e)) (q (w 0x1b7a04ec613013a 0x184c003809d1382 0xc401f8047014e 0x184c4e0800e8063) (w 0xc433380b3000e 0x16ac0b3400f807e 0xd4418085e70bfe 0xd0436b83b08063)))))) (q (q (q (q (q (w 0x1afa01fc2ad067a 0xa7c05e80990a3a 0x1a8c003803f025e 0x11e34180b90cd6) (w 0x1b6404ec5ab07bd 0xec4156837f045a 0x1b4c02480470116 0x1b0c1b082810062)) (q (w 0xad4363804b0d96 0x2e4172800705b6 0xf941c1800f0d06 0x1b2c1b085248063) (w 0x3c15a86c70096 0x1241408af8808f 0x102c36c80470da6 0x1a0c05c803107de))) (q (q (w 0x3c02586cb0d86 0xc6172800705b6 0xfe01f808b0761 0xc6018800f0529) (w 0x12436985ab1035 0x61436883830d96 0x1b641fa82810daa 0xfcc01f86830816)) (q (w 0x101433586630d46 0x1e3201fc68305e2 0x44413d87f103aa 0xfc06b80ad01a6) (w 0x1b1c36186a30096 0xbc41a083e70062 0xfb201fc00f0d06 0x27c17b40478732)))) (q (q (q (w 0x198c053c04707e2 0x19ac341890b00c2 0x44413d85e48167 0x15e205dc3cf0b92) (w 0x11e40bd827f02c6 0xcc0ea822f0532 0x1b5405d80cf00ca 0x1a8c02686c30d06)) (q (w 0xa141e785c90cd6 0x16f4030809f0476 0x1a0c4858361150a 0x1b0c00386bf0166) (w 0xfc1f6808707e2 0x29c0258031001e 0xfc48580610d86 0x21e00786830062))) (q (q (w 0xfc04380ad07e1 0xc600786830062 0x114c22f84010af5 0x1af436686d9093e) (w 0x82201fc6d10daa 0xfc140844f0a5a 0xddc178870b0d96 0x19ac361837306f2)) (q (w 0xc4007804b0d06 0x1c0b082948063 0xe9c1f7403f801e 0x3c01f86d8810f) (w 0x1b542968448807f 0xb40058aa90412 0x22e455a86d30056 0x10cc33586a30d06))))) (q (q (q (q (w 0x1afc0568086814f 0x1c00c87ad014e 0x32043c6830816 0x200c07184f904aa) (w 0x2ce20580ad0122 0xdc429f82550fd5 0x1afc45c80a700a2 0x1a1c2428a910166)) (q (w 0x102c33586a3000e 0x182053c0870d06 0x1c1404f80b905ee 0xa9c01681570167) (w 0x1c04380a70186 0x1a0c205866b0d46 0x29e00380b2810f 0x200c46b8a470755))) (q (q (w 0x1c05380ad0122 0x1a0c205866b0d46 0x4bc0458aac814f 0x2b4048880307de) (w 0x1de415a8a0c8167 0xa3205dc3ef07e2 0x33c3f581110462 0xac430a80bb01aa)) (q (w 0x2ad403586d308d2 0x2cc35f804d1172 0x1a8c00380a70d0e 0x1a0c20586d10cd6) (w 0xc401f86c3010e 0x4ba053c04b001e 0x2040e2809900be 0xa34031800b025a)))) (q (q (q (w 0x2ad4035802b005a 0x1a8c34186bf009a 0xa74059405f8cd6 0xa340354081815a) (w 0x2f602681110177 0x29c3d6808100bd 0x1a8c0258007010e 0x1a0c20586c30cd6)) (q (w 0xfe01f800f0062 0x22c09182290175 0x2b401883ef01c6 0xa041ef405f8122) (w 0x17c20586d90103 0x15c19b817f0032 0x3c025812f0d86 0x17e219803f1006))) (q (q (w 0xe4a043c409148d 0x48413784cb076a 0xafc54586030c46 0xca4180834909c6) (w 0x2424383750da6 0x1b1c36580eb00e2 0x30e27183dc814f 0xafc2f586030c81)) (q (w 0x29c061834905f6 0x1b641f986c7056a 0x3ac04589b50d96 0x15c05981250816) (w 0xf54043812f00be 0x2b4018800f0096 0x19ac048803f1006 0x17e00786a3001e))))))))) (q (q (q (q (q (q (q (q (w 0x170422d849d038d 0xf7c36c86db0daa 0x186421986c30502 0xfc025870b0032) (w 0x33c1f74087801e 0x22e04c83b1156a 0x38c08882290179 0x2e41f783b10132)) (q (w 0x19ac35180310096 0x1c007805f0d7e 0x9ec21040a7810e 0x22c092811101d6) (w 0x13436180310096 0x1a8c003805f0d7e 0x184043800f0cd6 0xfa4023408b814e))) (q (q (w 0x29e27185c2808f 0x38c023812f0692 0x2c18082310452 0xac01681c10da6) (w 0x9ec033806b0de2 0x31408880eb008a 0x1b2c3618031024a 0xfc38586c70096)) (q (w 0x1c02f86bf009a 0x21c007866b0d46 0x61c07340458116 0x2ea023c02b00de) (w 0x17c35f804d0062 0x11404b866b000e 0x2aba037c00f0d46 0xb4005812f038a)))) (q (q (q (w 0x1bc033806b0056 0x21c02280970132 0x1a8c33586bf009a 0xc4007804b000e) (w 0x16ec351404580be 0x10cc040406b8cd6 0x5fc00c840b0db2 0xfc018806b0bea)) (q (w 0x13402586c30812 0x1a8c003805f0d7e 0x1ae00780450cd6 0x173a037c4331315) (w 0x2a2c3f4806f00c6 0x29a031c66b0d46 0x1b4c07583490602 0x64024851d018a))) (q (q (w 0x19ac351804d0d96 0x3141a440498d8e 0x1be33586a3009a 0x30c037811d00c5) (w 0x19c06b80db0092 0x134035827b0676 0x1b2c35f812f0db2 0x102c351866b0d86)) (q (w 0x17c02284050812 0xc4007804b000e 0x3c341803f090e 0xb434c8ab4801f) (w 0x21d41e083eb0d7e 0x1c08283a30b62 0x3c33586a30d06 0x13400c81288063))))) (q (q (q (q (w 0xfe007810106a6 0x149c07e8091088d 0x1a0c00780070d7e 0x1d6436a40458d46) (w 0x198c0ea86d90542 0xbb40328361044e 0x134178866b00ce 0xac1a980190f0a)) (q (w 0xfc14582890016 0x1a8c33586830062 0x1343fa800f008a 0x1a8c0228101035a) (w 0xfc136866b001e 0x1a8c022866b0062 0x2c04412403f801e 0x48c00c828b063a))) (q (q (w 0x6b401f80990f0a 0x3c08080310d06 0x19ac3518045009a 0x1342c5800e807f) (w 0x12633586a3008a 0x12e04b82890245 0x1ecc13d85ab0c69 0x152c04c86890032)) (q (w 0x7940c3836106c6 0xac408806703aa 0x1b4c01881a70016 0x19ac026804b007e) (w 0x1a0c35180450202 0x2642a5405f801e 0x19419081870d12 0x4ba031c02b00ce)))) (q (q (q (w 0x6404c8043058a 0xa2c094812300a6 0x17c02480630016 0x404026803f0096) (w 0x1a0c0078031008a 0x9e200cc66b0d46 0x69c018c28f042a 0xa2c3aa86bf0202)) (q (w 0x3c003815500aa 0x6433586a30d06 0x3c0258030807f 0x10e0f286b88063) (w 0x107c3c080c30d95 0x10c1b184bd0da6 0x102420582f10db2 0x2c01581010032))) (q (q (w 0x9ec3358683007e 0x1972022c6a3001e 0x12f4369878109c6 0x21bc36c40498a5e) (w 0x10c1b180190092 0xfc00586830056 0x145400786a30cd6 0x1e12021c019055a)) (q (w 0x1a0c2a985150132 0x61c3c640498d46 0x19ac341802b01d2 0xb94063804680a7) (w 0x10c0298099025e 0x2c018827b008a 0x19ac00c8009007e 0x1a0c35181010096)))))) (q (q (q (q (q (w 0x9404e4047801e 0x9600783630032 0x1b6412b84c10ab5 0x4bc023802f004a) (w 0x1240298099023e 0xc413d80450086 0x2c00480190cd6 0x1a0c35181010096)) (q (w 0x104a00cc03f001e 0x7540f2836306c2 0x6b440886d300ce 0x12c005802b0032) (w 0x1a8c341800f0202 0x15aa005c03f0cd6 0x3401587bd030e 0x2b4048804b024a))) (q (q (w 0x1c00586bf01fa 0x19ac3518683001e 0x81c049400b807e 0x291c015812f001a) (w 0x55c07e80ad0122 0x13402b86bf05e2 0x1a8c335803f0016 0xa4400780070d06)) (q (w 0x88c0914007801e 0xd3456381788017 0x1d7c38687690de6 0xa4c15f86090e82) (w 0x3e00386d30d3e 0xfe422f858501d9 0x1d0415f8603001e 0xa4439187690de6)))) (q (q (q (w 0x1d7c36980070d3e 0x6616a89da801f 0x1b94238800f11ee 0xa4411f80110006) (w 0x21cc07d80eb0526 0x19ec01386b5000e 0x9634d86d3015e 0xe00180190cb5)) (q (w 0x663ba8165017d 0x1d0417b80a1002d 0x941c580190006 0x1bcc43980fb0ebe) (w 0x1c8c149870d0ed2 0x1a6c33d86b50522 0x5e36980070d3e 0x58c14c81d70af1))) (q (q (w 0xa1411d825f02be 0x2a142de83cf0b92 0x8ec0b1800e8033 0xa4c3868a850b7a) (w 0x1c343b480190da6 0xcc14887230526 0x1b4c35a8613013e 0x84c1128122801f)) (q (w 0x1a2403340199346 0x159a012c099019e 0xbe13d84330a5a 0x48c01782f70a11) (w 0x2a2c3f480250a3a 0x1c8c386800f003e 0x13400c8613013e 0xa4400b860d01ee))))) (q (q (q (q (w 0x19ec35a86d30526 0x1bd4146400f8d36 0xb403380650cc6 0xbbc3bf401987d6) (w 0x6e4097806707f6 0xe0c18a80cf01a2 0x27c216842f0a3a 0x3dc02684410c26)) (q (w 0x183400782bf0bf2 0x1a6c33d86b5002e 0x9600386d30d3e 0xd8417785470efd) (w 0xb4091806701a2 0x9421983eb0032 0x134309800f0882 0xa4400b860d01ee))) (q (q (w 0x1a7c34d867b0d6a 0x1ad405486d3000e 0x1342007c6d30d36 0x227200bc03b007a) (w 0x7bc168401988ce 0x960b28a11047a 0x1b44363864d0d95 0xf1c547402f8d92)) (q (w 0x15427c8a1b0a82 0xee12a8ab28063 0x140201fc3bb10fd 0xb62021c5ab0502) (w 0x3fc4964045854e 0x11e1d4820f0156 0x12623584b50c21 0x1f2025ca990e45)))) (q (q (q (w 0x9dc39440538376 0xf4437c85cc80bf 0x18e2378009063a 0x16442eb820b0f45) (w 0x21041ba809104ea 0x11bc580814113f2 0x1c1a032c3790cb6 0x1ae1fa83fb0e16)) (q (w 0x198a037c4ad0b69 0x1f602a88c50882 0x74a040c4ad0b4d 0xdd4182408782ba) (w 0x22e237853b073a 0x24e21982811315 0x39204cc2c706ad 0xfac21a409d804e))) (q (q (w 0xe1c0fa856c814f 0xf3c322852f0a32 0x1e0a056c2b10c7e 0xe7c04740b38896) (w 0x9ec02b812f07c6 0xd740938125058e 0x2ac1e786510126 0x1a0c04886d30d86)) (q (w 0xde432d86bf01fe 0x23e351831b0cd6 0x24e09a81d30ded 0x8f2023c0470d7d) (w 0x7f42a140b984c6 0x66c27584cc8177 0x11f423d8564817b 0x4843d58568817f))))))) (q (q (q (q (q (q (w 0xe22061c5010da6 0x316003869f07fa 0xdf204ec09d0d7d 0x9542ab40c785a6) (w 0x92414a40cf899e 0x1ffc38b40d18a3e 0x1b6c20383ae81a7 0x8b418983c481ab)) (q (w 0x35e06a842d085e 0x98206cc8f1085d 0x14dc493812f073a 0xbcc121888b02e2) (w 0x1a943ee8313063e 0x36e23788af0dfa 0x50a072c103083d 0x22841e685a1064a))) (q (q (w 0x3b61cb83b907de 0x3b429c84b7025d 0x4ec1f086f281db 0x14a446540f5826e) (w 0x3f64d082f281ef 0x1b6c173822d0f51 0x3fe18c84750c6e 0xc641f580990cd5)) (q (w 0x22c48d812e8203 0x4ec024410f88de 0x44630d848e8093 0x45600383090d3d) (w 0x45e0fa828307c5 0x1ea08cc4bb0c01 0x10e425082ff1112 0xf3c31984e5111e)))) (q (q (q (w 0x116203dc2bf0c06 0x7ec0f985590582 0x1f1411e87b90946 0x1c04390871d02ca) (w 0xac430a857f0e46 0x1c6c32b8716823b 0x142c2c3411f8e42 0x496009812380ba)) (q (w 0x10c2093c38b10f9 0x4a6004810d063e 0x4ce1d285a107dd 0x12405180250845) (w 0xaec5088059109a 0x2a142de84c902ca 0x137a09ac2b10c2a 0x1c34f413b89c6))) (q (q (w 0x50625d812e827f 0x76036801d141d 0x55e38484450f51 0x55c18c809907d5) (w 0x119c562846e82af 0x27e4022832282df 0x29e433540459082 0x1294198855e82eb)) (q (w 0x114c33e81b70a66 0xa043f8844f10da 0x1b2c2d5813f07f6 0x1b4436c84c902ea) (w 0x14320bac6d50d86 0xe541b08461064e 0x1f6424e82af076e 0x4fc0ea854f07f6))))) (q (q (q (q (w 0xafc3f886450bf2 0x1b540ba86c7079e 0x1b643688281022a 0xc2439241158d86) (w 0x5d6394813f0e42 0x65a088c4670221 0x222c051887301d6 0x17940ec8437070a)) (q (w 0x13c55082810f9e 0x24cc09f823507f6 0xf3c32285c9000e 0x12b20bfc11502ea) (w 0x51c42680590146 0x1bdc0ed8743070a 0x14d42f281d703b2 0xabc55082810f9e))) (q (q (w 0x5d409f823507f6 0x16f41e786450b92 0x51e059817f150a 0x5d614381d70fe1) (w 0x8dc11d80750aee 0xabc2de84a70a6a 0x594542845304ee 0x5fe36e871d0e42)) (q (w 0x28c0c2c901032d 0x16f40b2823b013e 0x61e3f881d9150a 0xb8c2ee886d0689) (w 0x1bbc2cb89e505c2 0x14cc29a81d7030e 0xabc3f885f908f2 0xfec15f845304ee)))) (q (q (q (w 0x13fc0bf81898502 0x4540a3813f07f6 0x5fe1d4892c828f 0x27c05181d90309) (w 0x2a142de823b0fe2 0x1dcc1408a53027e 0x8d408a81470e52 0x51e0b68236822b)) (q (w 0x5b601d8967143d 0x616368816503d9 0x6d40d280750101 0x8ec01b8013026e) (w 0x5943dd89ff046e 0x3a60a480e88103 0x17920a4c1650915 0x1324040c1dd0102))) (q (q (w 0x29e18c80a6832f 0x21f433e81950275 0x1b2c1c585ab1496 0x1eca09dc1f9027e) (w 0x138c0e5867d0866 0x65407584d90392 0x7e41408a4b0842 0x1c920cdc4730d86)) (q (w 0x172426487210102 0x2a142de85af079e 0x3ac4728284834b 0x69e0fc82810842) (w 0x1c220cdc19b034a 0x2e406141118222 0x74c0ca819d024a 0x213436a85ab0d7a)))))) (q (q (q (q (q (w 0xa04365813f02ca 0x59409a86c70222 0x4fc0cd86d10d86 0x16f42d783cf0ca2) (w 0x185415f8603150a 0x138c45d40b98562 0x22a446781d30187 0x1c84392871702ca)) (q (w 0x2a142d783cf0c66 0x1dda088c2bf0bd6 0x1d411d41358bca 0x1b7c0088123046e) (w 0x5940e980a9006e 0x1c8434586a90e4a 0x2a142de85af0dba 0x1c05c89330696))) (q (q (w 0x61e0c3813e8337 0xa0405f85c9026a 0x66c09ac3cf0ca2 0x4d409f81110172) (w 0x5944ff40b98172 0x4d61fc85de8223 0x109c07b81410ab9 0x11cc09d86c28283)) (q (w 0x49e093871a8337 0x49c17d89e10ce1 0x2404210419d827e 0x69634982811416) (w 0x292c43e80c30cf9 0x10e409f838b03f2 0x6740038933034a 0x2e423987090336)))) (q (q (q (w 0x19e455486b28187 0x1554233849d0292 0x172c09785290d1e 0x95c12a866f09ea) (w 0x8d40038141084e 0x30c463804f01be 0x164a061c1150172 0x28405180f30002)) (q (w 0x160c1428a8d04ca 0x2a436f40df950a 0x1aa409480fb10e6 0x6120a4c0070d86) (w 0x16720c2ca850b7a 0xa0421080eb11ca 0x5240fc81851496 0x5260278a850b7a))) (q (q (w 0x28c05085730c4d 0x49c08f84390606 0x47e36e87170e36 0x108407588e50c9d) (w 0x5240cd811f0502 0xafc2fc8a850b7a 0x1c5a08fc0c3027e 0x1cfa0a4c7211422)) (q (w 0x14420c2c73b030e 0x44c29484550cc6 0x119c338849d0d1e 0x1c8438b81491066) (w 0x45415886150172 0x30c08f813f046a 0x103437483d28227 0x14420cdc529073a))))) (q (q (q (q (w 0x66c33182050232 0x4fc0ea80df03de 0x1e2208cc7f1082e 0x157c17e816707ae) (w 0xecc1b0817907f2 0x7540eb82050a1e 0x19f43f884e309fe 0x1acc08c875d0872)) (q (w 0x6140c382110cf2 0x17ac30384c9009e 0xac430a82bf0c06 0x194414080bf027e) (w 0x47c14a8113079e 0x30c05c8115046a 0x30e0808a748173 0x10c2080c3fb04ed))) (q (q (w 0x73c3e741138632 0xa042e885bd0b06 0x1c571805e822b 0x47e080813e8233) (w 0x46408f81a70db1 0x45608a8a848233 0x2bc0c682b513f1 0x84c15040af813e)) (q (w 0x12cc1d4893f02a2 0x11bc045810f06d2 0xabc2de8146821f 0x12743a8411f950a) (w 0x11bc08f845302ba 0x1d440c1893e823f 0x1a9a0a3c46f031e 0x39c11588150302)))) (q (q (q (w 0x27c25c80ae8303 0x60611a815d0302 0x39c2a787e5015d 0x6043a8816b093a) (w 0x4fc23783fb009e 0x1c07e8235028e 0x2cc05c81190432 0x4fc1fd811e815f)) (q (w 0x1a02059c0b90232 0x14b403288cd055a 0x19f422786bb09c6 0x1d944b0828100e6) (w 0x43c05987290cfe 0x4642378235015e 0xd62032c0070172 0x20b409e407389fa))) (q (q (w 0x3541e280d70266 0x3fc24a843f0046 0x19403984b1140e 0x252c06c40238172) (w 0x8e011891b0626 0x7a428d80eb101d 0x2be158863f03f2 0xc6c18c81af09b9)) (q (w 0x3561e280ec8167 0x6cc0af80a10b71 0xadc24e8271061e 0x8bc276805900b6) (w 0x22a43c5842708a2 0x1a2c38b80d303ba 0x151436e871d0e4a 0x69c11a822100ca)))))))) (q (q (q (q (q (q (w 0x4a40d784dd05f6 0x18cc2f582950166 0x119c1e782bf0c0e 0x19401180d509fa) (w 0x10a2059c2350172 0x13a06bc22d075e 0x25e429f88b7084e 0x19841c081e5025e)) (q (w 0x2cc07f88d31492 0x3b605c80650046 0x5cc08d80050861 0xbd440281e7089a) (w 0xf9c13483c7068e 0x134c06b87cb0d9e 0x2cc25880d501da 0x8c05c8065046a))) (q (q (w 0x2bc2d986a88167 0x119c26e8195035e 0x2cc18982a70046 0x7e44548716815f) (w 0x18cc31f851b0be6 0x13a41c183cf0562 0x138c241880d12da 0x119c05c8235015e)) (q (w 0x62a011c0b30046 0x25a4460865307ca 0x213c4a186db01ae 0xc4c01184b114fe) (w 0x19405982a7055a 0x109c54940238172 0x4ec0b786ca815f 0x1b0c158863f027e)))) (q (q (q (w 0x27c18840b38172 0x3ac17d813106be 0x10e41c58627024e 0x45406ac13f0e36) (w 0x57c25740b38166 0x13142d4861d14de 0xbf427783f90b32 0x22a42288179045e)) (q (w 0x34c09381dd0872 0x454392871b0e2e 0x18fc003813f0a26 0xac430386330b5e) (w 0x132405983cf150a 0x1942a280b9090e 0x95412540238046 0x35e2138aa31372))) (q (q (w 0x1a2c06b85a30ce1 0x19405c8023022a 0x10f43c880a68047 0xef40ab40ed8d52) (w 0x4c207ec66b0d46 0x10f40a580830212 0x3b40fc831b01fa 0x116a041c0b90046)) (q (w 0x38424e841b068e 0x8bc02a81730dbe 0x3ec0ee867110e6 0x1b0c34586a90252) (w 0x1c0a7872501a6 0x8c0328235022a 0x1d3202ac0830172 0x148c33081e30f92))))) (q (q (q (q (w 0x19404180550a42 0x2cc02ac0230172 0x3c40fd851a8107 0x166449f859508ce) (w 0xbf41818251093a 0x10e41c581790a0e 0x1c5c069812703ba 0x45428987250e36)) (q (w 0x181c31986030c7e 0x8d41e782bf0562 0x1c011814f0172 0x1560418055027e) (w 0x145429c80dd14f5 0x199c3348457025a 0x19840f181c30db6 0x12c429085231436))) (q (q (w 0x8c0aa808300aa 0x4ba011c0b900ca 0x156004827310ee 0xeb40aa82ad00e5) (w 0x15418286e50426 0x20e237812b129a 0x2ce18f810d01b1 0x12dc133814f00e5)) (q (w 0x2cc4208313025e 0xcd2039c46f0116 0xeb410982ad02aa 0x22e23783050dca) (w 0x22c00280090089 0x1cc14a400988de 0x19400380830012 0x2601182350172)))) (q (q (q (w 0xbcc09782e5018d 0x1a3c2b180cd0a52 0x11bc00484b10472 0x8d405c80650046) (w 0x146c10e83648013 0x2840e983db08b2 0x5942e284a30146 0x1f143918725023a)) (q (w 0x8d438e872110be 0x18fc30a8a850b5e 0x1dd2011c0090562 0xf3c2e4877d0102) (w 0x2454285bd0b5e 0x3ac47286d0808b 0x1142f6811105ee 0x2a142de813f0046))) (q (q (w 0x1160cf8a4a8047 0x4dc049406583f2 0x2a418d813c80e7 0xfdc32d80d5092e) (w 0x11b4361868b0d52 0x12743b183610046 0x1c8c27281dd0a06 0x1c9400483cf0c66)) (q (w 0x24022800e8047 0x492011c02303f2 0x1d8411d823700ea 0x1c840b2841d0342) (w 0x16f439281dd0dba 0x1160048723150a 0x632040c36d0321 0x196c15a87e111ca)))))) (q (q (q (q (w 0x104c1b0846306ba 0xafc2fc804507ee 0x2439186c30d52 0x11639281dd027e) (w 0x4fc36883090db1 0x6243c140838daa 0x4fc04180450bf6 0x22e2fd80448107)) (q (w 0x5c25682e10b7d 0x27940fb895b0b2e 0x15340eb81d91072 0xa045048a4b0a9e) (w 0x1db43c187530ba6 0x67c09f80070116 0x160c32282bf0bf2 0xf3c041848700e6))) (q (q (w 0x2a142d78045001e 0x7c406f40738012 0x118421c841303be 0x2fc07a84e50a02) (w 0x4fc1e786510502 0x22e0b1823a8107 0xcc30980c9013e 0x3ac21b88730bde)) (q (w 0x75c0ec86b70daa 0x174c0418839017e 0x3c0cf804f0502 0x160c2de83cf0ca2) (w 0x1140398545150a 0x22a011c0090046 0x741ae40338146 0x19c200eca5506f2)))) (q (w 0x217c2e28149071e 0x75c20e40458e42 0x1d4051857708b2 0x129c11b823b043a) (w 0x2b8c2a78165055e 0x191436e871d0e42 0x1ce54285bd079e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,8634116677870652891271),(3,215),(4,15772106807),(5,6678527585338155761804),(6,98967590600851),(7,1917034),(11,58830448975883),(12,1612416774937829446),(14,8892366589103936241809),(15,14161666199),(17,16107651127),(18,886458763679773548575596142614),(20,13893034119),(23,69521278372140895469199448),(24,75264524642080826345005170),(25,170430141227015),(29,9187451425743208390806),(31,19441987904646748472609581715368853510),(32,127004197142634),(33,981871587769540667),(34,7261699395936880352528088900780087),(35,542273051393122206246176342130),(36,4206335084793312657414),(37,104580717310611483454291994),(39,152),(40,936862535705043083),(41,4462669910881929874800419665969290),(42,616565172294882412767007105138),(47,1116994969887506490),(48,1490998),(49,4766938251050645703121184612245618),(50,63229099728951),(52,1747451637243011144),(53,1040445325859299417),(55,1382623778508455942),(57,41210733353435788273595899674878230583),(61,18777515913335402029479592717096927238),(62,72845861084894750093549713),(63,1121520566727778418),(64,299615645646413264217216188450),(66,213860313481234),(67,166037463900202),(70,517972787932479526),(71,40047740028862339638365795960820277363),(74,990894734506696851),(76,1040445326933696657),(77,124258908258418),(78,527426233402416929304369832074),(83,8670956116774759932038),(86,20106906193158668242829997537984053282),(87,1121530461325533337),(88,100615582834826),(91,116562125734033),(93,2332732150293357327472211335110666),(94,1630361895557357613),(95,25502195772),(96,136903090692231),(97,71032915284523646278934675),(98,8121098313),(100,52174227224088951577941800193437548550),(101,103370832354893808502767703),(102,1085496717980836020),(103,1121523862712033394),(104,606659232653117013927694352498),(107,9187564043224837619865),(109,9187537021628080119922),(114,986401031759044747),(116,4868313150590490742850395346894982),(123,1121513417552896114),(124,1540279456911474758),(128,8121114711),(131,12550627462),(133,102814941667462),(137,71032472540147878844317811),(138,7718002743),(139,63229099728949),(144,1558296054712582170),(145,351299463840612358),(146,351299464176222218),(151,14228750536),(154,2150183032896743739232967813849098),(159,86),(160,9187564028380088311922),(161,124804368777350),(162,282282671486147433461031764002),(166,99515601338502),(169,1558296054712647706),(172,9187397382547679944840),(173,194621209362531),(176,126456119214201),(179,1558296054712647754),(180,50180425894264476946820392258879422498),(182,616559427904770183294339956881),(185,100066833784966),(186,45),(188,193520221225040),(191,542271540198940689014212157554),(195,5866528541180864978999),(196,69519101237453750584959031),(197,127006882013353),(201,616566985314505793359047762065),(203,792375328036555339358983217207),(209,13355924648407215857675),(211,87418892410935),(216,1540278906820018198),(217,2332724718724998253256490438705158),(223,130304208887976),(230,8892389092256384262289),(233,166033839439910),(240,1022601344229814078840305811543),(245,1080978271657894024),(255,36272091640008663909163026),(256,11289920815357093109778),(266,819754100241612915),(267,837768498751094899),(268,129208119705714),(279,62129386946608),(284,1121525515335147634),(288,9187564044875917443254),(290,6752323568832181616776),(293,9187564043223227007144),(294,9187564043223428407410),(295,8892371075658583056529),(296,12765664863547799822362),(300,616566985978867816384903127154),(312,297137346941367964621597106216),(337,13355951674953587875899),(338,1769969634775760968),(340,981871587970916459),(343,8121122904),(344,420),(348,131957100101741),(350,1540279456911450119),(351,428),(353,7890704121567751854611087714009160),(356,1044962122311057585),(359,129206643695786),(366,569517102945257196904988704902),(380,8486430074260350001227),(389,424),(391,2028456387322359838346022978994186),(397,14698537099),(405,71335294367430789385797746),(406,1630361895557537869),(418,846853145309220565352855535686),(428,1062978719843827884),(435,15053047625036465766440),(464,7564011833272860573841),(468,120410684416114),(479,1302582),(484,1612416773058781222),(487,413),(497,58827899101234),(501,121510733349021),(511,226507180695612),(519,75263048690874751508447377),(522,517972787932512298),(524,175934343987248),(525,581898015048859899945064489075),(526,3221569574),(529,47834259308566),(531,136903761952921),(536,8080637785666051260531),(541,481935193746874447),(543,75264524642109967228846195),(548,63779258589276),(551,7785373756),(552,193519885656144),(553,8121024600),(554,8892168412026620747834),(558,1058470171944542378),(562,463919145969901590),(566,15705333875),(567,129208120270962),(568,15705358563),(569,15436898419),(575,1117010365935927318),(580,1085496168627699919),(607,104580717400720310513917978),(609,1080992019110232232),(611,109412029908202684592807978),(615,136905640812658),(616,58830449360938),(618,1067482318263410859),(619,1747451636638908488),(632,1751918947952836614),(635,1058458625931321514),(636,1121528812594897041),(637,1085496168627806416),(640,62129588371516),(644,134154512908402),(656,1121528813870252205),(659,842271545871089778),(675,66526628208720),(679,206716307046487),(695,1035945575932018763),(697,2139975449782253600774),(699,2312442300355490579888528234397714),(702,15089887040847405711394),(703,3449143),(705,3547451),(708,170427993702441),(711,3186971),(715,277330306866150144393750085666),(717,3187043),(719,986403230916870298),(722,1630362445917470779),(725,14631026781),(726,3481903),(727,3547439),(729,986399382491603083),(731,136901546647641),(734,3547447),(736,131955221053521),(745,483376),(746,33853797224871843798065186),(748,517963990900072474),(749,255045874595977980374298050566),(750,3318099),(751,262473514573395310948597170186),(752,12618090910408166268950),(753,132505379938511),(756,3481935),(757,3514703),(763,3449175),(764,3514711),(766,1630365194696540234),(767,3416411),(769,3514715),(772,3514721),(778,3449191),(779,3481959),(784,3383659),(785,3416427),(786,12765556775507206553623),(787,517964540790104090),(790,98967590625448),(795,1121528814138679501),(799,3449203),(801,1121528812863561843),(810,986399382491603098),(811,103367400792108542871592982),(813,127007553347719),(815,8560329705974331482318),(817,132505379938449),(818,15436406921),(825,1450043),(826,1085497266461343889),(830,7248511035),(832,9003029041347177382002),(836,116562259992721),(840,1121520564580032626),(842,75264487744095128156168307),(848,134704738500723),(850,1121520564311597170),(851,98967590600871),(863,86871217619078),(871,1085495068377948360),(877,9187564043225978699891),(880,136904768463029),(883,132505379922118),(890,16107610289),(893,103371201069098900751310918),(894,1017933924591100018),(900,1058470171944542394),(908,963872582959571002),(922,170436315242534),(926,465522895143708307142464802077541291606022),(930,112713566134408),(941,1121523862913581171),(944,62129588265008),(945,202317723689040),(951,1117024664419549264),(952,13577884630814263410736),(964,1504246261309063238),(965,1504264403250921542),(966,96767627591816),(978,481935743771099215),(982,1121515066619011186),(986,9187564044872695849074),(989,1360143716006101034),(995,1396203305994477606),(998,282280554095039643588122443794),(1004,12618036865563303231567),(1016,491568),(1021,1053929181941653603),(1028,1121523314298642585),(1029,3481969),(1039,136350046003315),(1041,1117021362931564587),(1046,129207784136843),(1049,13208337187767973437495),(1051,3481963),(1052,58827899101210),(1054,202317723697232),(1056,1058470170803519626),(1070,1058466323049431179),(1076,977398780709625990),(1078,66526561099856),(1086,6107578442),(1096,13960339531),(1099,126455716831366),(1101,9150666051479267508390),(1105,113812741693515),(1108,202317723697231),(1111,1121523315976364201),(1113,8560329705974331457736),(1116,129206576603275),(1127,12322934004626561294410),(1129,1121528814205984976),(1132,1842027227269890082),(1135,297137347494716228791800496162),(1141,1035941174596788295),(1148,6789108968389319221384),(1149,1657386792460812367),(1165,1085496717980950733),(1168,8523413693231168536710),(1177,1058472370632253579),(1183,1044962122311057576),(1185,1085496718383489169),(1190,1121523315976560841),(1199,1612416766616059942),(1212,124806650757288),(1218,13208918209852317950050),(1226,1085496168627699915),(1228,1058460275534569670),(1234,132505044304017),(1236,1666430276136091730),(1249,62870784240555355544952977),(1265,1747451634491203618),(1266,1819509228529131554),(1273,202317723697256),(1276,1040455772025569414),(1278,208914994651196),(1280,4243233078744013463607),(1284,1414162722278776874),(1288,13208332681419566997559),(1289,129207784546474),(1291,1085496717980688557),(1295,98967590600862),(1314,1085466478122352785),(1316,1121528814205984944),(1317,3959832618),(1320,990912328639144093),(1322,1085495067438088337),(1329,1630365194696540219),(1331,1080978271322120332),(1340,1085496717511090321),(1341,1121530463808970936),(1346,432),(1349,416),(1352,1121528812259319953),(1354,12618469225971206258775),(1361,1121528813870317752),(1377,9187437916593593720982),(1386,8634058124475138539602),(1400,1040455771018895529),(1407,16107626608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x20e0cc81d70f75 0x185409f80450045 0x3c03280090562 0x257c4ca40458012) (w 0x178c373835b056a 0x114039872880cb 0x24007813f000e 0x4c01a84f080e7)) (q (w 0x20e40fb89e30476 0x174c5258a0902ca 0x1b4435e86cd0502 0x67c54285830b7a) (w 0x61c0c4877a8027 0x1cc0098281017e 0xf3c328802309fe 0xd6004800f027e))) (q (q (w 0x19426782ad015d 0xac430a801d08aa 0x11401180070012 0x265421740658e42) (w 0x1fc07d866309f6 0x1e9403b857280e7 0x1c6c21c85db0096 0x16402d849d00e6)) (q (w 0x19c403287171066 0x1b0c34586a902ca 0x8c36e871d0e42 0xafc301804508e2) (w 0x3c09f82b10c2a 0x3ca01ac0350012 0x7400b84d105f2 0x166c2c7867902b6)))) (q (q (q (w 0x4e40fb89e3030e 0x292c504883903aa 0x4c14080bf0ba6 0x8c0078035033e) (w 0x160c1e78651008a 0x4e0038009150a 0x57c229817d0839 0x17741708344803b)) (q (w 0xd60eb89e50b2e 0x1f1a022c8d906cd 0x151c171804502be 0x3ec01a87f10ac2) (w 0x17e454285bd082e 0x14cc29a854f057e 0x12e1e786450a9a 0xcb439e830f0245))) (q (q (w 0x68423380a30142 0x57c00e893f0476 0x17543f8804502ee 0x12c38d886d05c6) (w 0x153424e85350a66 0x1aa438c854f00be 0x8d436e871d0d86 0x1914009848709fe)) (q (w 0x17e454285bd079e 0x8c5458623057e 0x24007813f000e 0x5c01980c88097) (w 0x15f4308801782b6 0x76441c80bf0272 0xa045258a0903ae 0x12c0cf81150ba6))))) (q (q (q (q (w 0xf3c3288013090e 0x4fc54285830b7a 0x5a019c009001e 0x75c0ec88390b36) (w 0xa0450481a713c6 0x1b6437f88230ba6 0x3c01987290ee6 0x160c2de8013090e)) (q (w 0x5e09f8009150a 0x33c338845504b1 0x90423684b10d16 0x5c11a80130046) (w 0x19cc52440338012 0x188c01985a509c6 0x904233800f1516 0x4c0048023046a))) (q (q (w 0xa40b04009802e 0xa4c00480610db2 0x135a007c00900c2 0xccc25486cb0586) (w 0x151c11780a70766 0xd841bb8689107a 0x17e40ee86cd0696 0x4e1e78633057e)) (q (w 0x30c00bc0cb0d95 0x1ac00988b90d7e 0x121c35180290cd6 0x3c10c813f0db2) (w 0x2436082bf0bf2 0xa040f083fe8027 0x1ac36585ab103e 0x1b64335837914f2)))) (q (q (q (w 0x3c10c813f0d86 0x8ba009c0130daa 0xac24e806d06c2 0x8e44d849715e2) (w 0x161c11784a90549 0x2dc02e83610766 0xbec01c832f06b6 0x8c23384d10b4a)) (q (w 0x1b641a586830cd6 0x77454586230d9a 0x1b540e9801502ba 0x3c54285af033e) (w 0x1b0400986d30d86 0x23c00b40158012 0x4c15f85f9027e 0x19ac1bc80090d82))) (q (q (w 0x1b64007806b002a 0x1afc058817e801f 0x76420c40158636 0x19f410e84eb0f9a) (w 0x5436585ab089e 0x7bc0758079001e 0xa41408a4b1072 0x67c36686830d46)) (q (w 0x1b4c1e785c90d86 0xa4c00486c10026 0xefa007c00900c2 0x266409740138012) (w 0x2b0c01682dd0d12 0x1afc05588f90122 0x1a8c00380c11266 0x5634182530cd6)))))) (q (q (q (q (q (w 0x1c2418d80c30285 0xa5400a86a30182 0xfe40bc4017801e 0x182407785df06de) (w 0xafc3138531065e 0x16ac227887d0cfa 0xe2c14086cd0daa 0x1b0c09f84c90696)) (q (w 0x1afa011c0170d96 0x22bc4a6805500c6 0x5400b802308de 0x1c00782950182) (w 0x1b442b78414802f 0x67c14a80070182 0x3c00b86c30da6 0x1a0c18d80468047))) (q (q (w 0x125c24e87708053 0x1074319815d0046 0x1b540ee846d079e 0x1b0c00b86d3033e) (w 0x1b4c02186d48047 0x8c06086a30052 0x1b0c00b800f052a 0x8e4488414802f)) (q (w 0x14427c800d0d7d 0x8c0a080f70f6a 0x1b4400a86d3033e 0xde434182530182) (w 0x4b2006c66b1522 0x92c11980570dc2 0x2a8c53d86cf01ae 0x3425885211012)))) (q (q (q (w 0x1b0c12983791522 0xa5434186a30cd6 0x241df800f002e 0x342e0876e801b) (w 0x125423380ac801f 0x16c0d980f9056a 0xccc24e84ab00b2 0x17e40ee88a9045e)) (q (w 0xafc06285470c66 0x1af43618219079e 0x342e086c70d9a 0x1fc200ac13f07f6) (w 0x139c255816904fa 0x774454819f045e 0x1b4c185880b0b5a 0x1b6400485c1002a))) (q (q (w 0x1b1c36686bd0d86 0xa4c0078487001a 0x182007c00900c2 0x3e007800915fe) (w 0x5633288970f19 0x108c365838310b9 0xafc2fc82bb0cae 0x8940054017827e)) (q (w 0x5c04f8249042e 0x34363882d002a 0x1a0c12986d10d46 0x1afc239800900c2) (w 0xbec08184308017 0x67c26384150d96 0x1afc026800b0da6 0x1a8c00686c7000e))))) (q (q (q (q (w 0x1b4418588370d86 0x85c34a82488017 0x2c05a8027048a 0x18434182530d46) (w 0x1d6a005c00f0012 0xac12484c30406 0x24447c840f0cca 0x94c351800b0156)) (q (w 0x3c00480610d06 0x136c27188a88017 0x6540cf84670da6 0xaec36181d3091e) (w 0x5609f800d0d8e 0x5e0f781d11495 0xe0c2ae80190135 0x27c232842307ea))) (q (q (w 0xc2c30b82bb0492 0x540ae80170047 0x185c00588cf05f6 0xc2c40585ad0bd2) (w 0x1a0c36186d104a6 0x24030813f0d8e 0x26a2005c00d001e 0x56490824908ce)) (q (w 0x65416784f714cd 0xe2c00a815d03a6 0x4bc18b80e50d96 0x16b412980071586) (w 0x4fc158863f0616 0x240308809001a 0x1a0c00786d50016 0x5e33586a3009a)))) (q (q (q (w 0x77424e836b045d 0x1afc00b82470932 0x18440482d90d8e 0x3c36a800b0012) (w 0x1c00686830cd6 0xe2c20d86ca802f 0x3412480150112 0x4fc12986a3000e)) (q (w 0x1a0c00480610156 0x155c0aa86a0802b 0x284c167849314ce 0x540ae81d3032a) (w 0x2b0c071812f00ae 0x1a8c00b80ab0122 0x18fc18585ad04a6 0x2403088090562))) (q (q (w 0x19ac00786d50016 0x91410b40158d06 0x5c405a80270492 0x160048061000a) (w 0x11b40cf80870935 0x1416c80150da6 0x1c18585ad1012 0x1b0c351866b0016)) (q (w 0x1a0c12986d5001a 0x16007800900c2 0x18b419581ab00a5 0x8e450988af037e) (w 0x18400680db08de 0x127447d40158012 0x18cc0e9815d0932 0x1b1c31586210b5e))))))) (q (q (q (q (q (q (w 0x1b0c369819f001a 0x1bf407286be802f 0x298c15184670d96 0x18400382d9002e) (w 0x1a8c00686c70012 0x9aa014c6d30d86 0x140c075863b0b06 0x19c3a281d50b3e)) (q (w 0x1c459849d0f1a 0x1a8c02b800d0d86 0x2d412481ef004e 0x1840b8868304a6) (w 0x124400b402d8012 0x119c06885a50aae 0x18434182530d86 0x1b5436984e50012))) (q (q (w 0xb42a88680802f 0x9c07380171166 0x13940148171016a 0x15c00a86d3033e) (w 0x1440480f7025e 0x1a0c35186c304a6 0x240308007001a 0x19ac00786d50016)) (q (w 0x16400040058026 0x1f6403b80a50b1a 0x2415f84650bf2 0x5841fd8011027e) (w 0x1af400486c10db2 0x1b4409f800d0d8e 0x2e08086d88003 0x7643e6400f827e)))) (q (q (q (w 0x51410e807903ae 0x107200ac3e31072 0x9f414b816902f6 0xabc229801504fe) (w 0x1040cf8a850b5e 0x1b6400483fb001e 0x4fc36686bd0d86 0x2ea000c001090e)) (q (w 0x190c2d940158346 0x448d8841084e 0x2b0c0974017800a 0x109c18f86430162) (w 0x94c239891b002e 0x1a8c00480610d06 0x27f200bc0050002 0x1c365802f0b6e))) (q (q (w 0x94c00683cf0ca2 0xa0400480610d06 0x541f140298d86 0x1fec0468117017a) (w 0xa0401480170da6 0x1b4436386cd0d86 0x34545862311d6 0x4b200ac001027e)) (q (w 0x109c370809700ae 0x2024551875b0db6 0x18434186a304a6 0x1400a84b10012) (w 0x93c12540158002 0xd6200bc24d0062 0x13cc27c89430032 0xaec12980f70282))))) (q (q (q (q (w 0x34363830b0c2e 0x18434180170da2 0x19ac00a86a30012 0x6609f80050002) (w 0x1afc522801b00d9 0x39437e86a50046 0x1843418253027e 0xdec35182a70012)) (q (w 0x34363866b000a 0x27f421d81fe8037 0x7bc03c801b0d96 0x1b4c238883907c6) (w 0xf3c14086510032 0x94c0a080170da2 0x1a8c36386830d86 0x4fc030866b002a))) (q (q (w 0x3400480010a8a 0x974000c013000a 0x261448000800b 0x2006c1a90001) (w 0x149c0004013835a 0x5e0828000802b 0x80200cc2790001 0xa3c000401b800a)) (q (w 0xa614880008047 0x2016c28b0001 0x1a440004033812a 0x10652880008073) (w 0x15ca021c1cd0001 0x42c0004047800a 0x1600285768097 0x2029ca170001)))) (q (q (q (w 0x26142444001820e 0x7bc00c405588d2 0x17240cb86d480bb 0x15fc18585ad079e) (w 0x17e03086d10562 0x17f415a88a311d5 0x1fec0b2808d0ec6 0x18cc02f86d10da6)) (q (w 0x4fc54583cf0c46 0x17202fc6d500c2 0x109c0c9405d832a 0x33433586a30d06) (w 0x11cc0298a1f001e 0xd741bc866a80a7 0x280404686c7056a 0x1b440b280530da6))) (q (q (w 0x14e02f813f00c2 0x135202fc1650839 0x2952031c67506f2 0x1cd400c40658792) (w 0xe84213803a80d7 0x40400480970db2 0x8ec04f86830d46 0x594158866b0afe)) (q (w 0x18409f80530da2 0x1b2c2d581208013 0x3ac270845d05f6 0x19aa01dc4730012) (w 0x65402f81d500c6 0x6c201dc6d10076 0x4c26e4025804a 0x250c06b4013863e)))))) (q (q (q (q (q (w 0x12c421f846d0086 0x5c04c865480a7 0xe7c00f809c80c7 0xc6c1f5812f0082) (w 0x7e34186a30cd6 0x44a020c0230011 0x1ce00b80070186 0x36006802d0031)) (q (w 0x1441a180330299 0x234c29080d70496 0x661bc865b1522 0x106c04282df09ad) (w 0x25e2016c01700e2 0x1b416481eb0316 0x340bb86a68067 0x85415a82710932))) (q (q (w 0xbec3a281590f16 0xb435f8431004e 0x1af409f80070a8a 0x2c24e80170d9a) (w 0x22a427184ed0026 0x17ac304863308a2 0xafc1e7822f0da6 0x1a8c335813f0ec2)) (q (w 0xfa006c1dd0d06 0x3e43c482df03f6 0xad416c85170a36 0x5cc49f849908ce) (w 0xafc2fc85eb0716 0x3a2009c2b10c7e 0x299c0368869009a 0x189a016c0070066)))) (q (q (q (w 0x146c0fd80470b56 0x1af4003865f08ce 0xac431f86cb0716 0xac016403f827e) (w 0x4c0a8814f04ae 0x19ac36686bd000e 0xfc36586830d46 0x8bc24e805900b6)) (q (w 0x170400681dd027e 0x4e36a80610d8e 0xcc213802102d9 0x19c37a81eb00ae) (w 0xfc009802700da 0x18434186a30cd6 0x8bc24e805b00b2 0x1b540ee85c1001a))) (q (q (w 0x21403440138d8e 0x11fc06285470142 0x1b2c1c580130db2 0x4fc0038061001a) (w 0x1b1c36a86cd0d7a 0xba006c0230b82 0x3ac00b86cb0bb2 0x7a009c13f000e)) (q (w 0x1cc186846d129a 0x7e351866b00c6 0x11440bc84ed0269 0x2a541aa40218a0a) (w 0xf4010836108c6 0x16ac43e815305f6 0x17e40ee86cd0992 0x18cc15f86090c06))))) (q (q (q (q (w 0x1b2c1c5834b079e 0x59a010c13f003e 0x117c3128047060e 0x6c437d80a10146) (w 0x1b4c00189f9056a 0x1af4030802108da 0xafc30185f90cd6 0x4fc00f86cb0716)) (q (w 0x1b54006800f0046 0x1a8c0098040801b 0x1782009c00d001f 0x944091845f0142) (w 0x12c01b86cb0022 0x2402f80eb002e 0x77435186bd00c2 0x1b5415f86030bf2))) (q (q (w 0xd2c00686d1027e 0x2a004c0230026 0x1e09f800700a6 0x1a0c00380190015) (w 0x4fc004866b0d46 0x1b4a005c00f000f 0x8c030803b00aa 0xac430a82bf0c06)) (q (w 0x2c1bc80070da2 0x92003c66b0012 0xa400340098576 0x2e02287f0800f) (w 0x122006c7ad143d 0x24508805b0142 0x284092400f800e 0x74c01b800f0476)))) (q (q (q (w 0x109a007c165027e 0x27c24e816d1286 0x1b4402780091066 0x4e02180070432) (w 0x18dc54884270019 0x1b5402180130d8e 0x17dc30a85ad001e 0x13c158830b0afe)) (q (w 0x18433586a30992 0x86436886bd027e 0x5d4002400d800e 0x14d411b823b00ea) (w 0x114c157857f094e 0x3436c83fb0562 0x1b3410c86d102ca 0x4fc00380610d7a))) (q (q (w 0x7944bc400d8046 0x33c12082590062 0x3e02780070962 0x5429683a90a11) (w 0xc6c32d84490d7e 0x1d8c1b085c108c2 0x19ac351800f0daa 0x1b4c1e78633000e)) (q (w 0x9ec0354013801a 0x74c23081950a02 0x561e786330ec6 0x198c522807d1385) (w 0x1fc0b280150daa 0x4c23886d10072 0x1c351804f002e 0xac42bf866b0da6)))))))) (q (q (q (q (w 0x34030830b0b5a 0x57c00080148027 0xdbc14388df0006 0x14044f9821f0b82) (w 0x1b5415c82a90ec6 0x19ac3518487001e 0xf3c31986bd0a8a 0x16b4158857f0da6)) (q (w 0x4c2d5800d0616 0x4403d400180c2 0x74c075804b0342 0xac42bf86d3002a) (w 0x3409f830b0b5a 0x164023400382ca 0x241c683d9057a 0x1af43638ad5097e))) (q (q (w 0x17dc2bf8a8b0bfe 0x3409f82b10c2a 0x2692004c5ab0d96 0x1b54522800900ca) (w 0x1b4401c81650006 0x4c365800108e2 0x1af436682b10c2a 0x184006866b000e)) (q (w 0x1d8c25580808003 0x1af436a82b903ba 0x4fc1fd84530d9a 0xe36983cf0c66) (w 0x1142c4805d0039 0x9ec2b0854705c6 0x105c00b80350fe2 0x17dc2bf8453000e)))) (q (q (q (w 0xabc29a85330562 0x28c037400987f6 0x8ec03a801b0342 0x1c0af8589003a) (w 0x2a007c2b10afe 0x1b2c43682e30baa 0x114c36686a30012 0x14d4007800309fe)) (q (w 0x1b6435e83fb055e 0x3436980610002 0x1d40024003827e 0x59404182370476) (w 0x16b429a800f0006 0xac418582af0afe 0x1b6435e86cd07f6 0x4fc00380610002))) (w 0xa4011800d0da6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h16 h23 h28 h32 h48 h55 h59 h61 h62 h95 h96 h97 h112 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u32 (R u16 Z787 16) 32) 48)
  have u14 := (R u48 (R u32 (R u16 Z793 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z796 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z797 16) 32) 48)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1260,(R u48 Z2240 48),Z3738⟩,⟨(R u65 Z441 65),(R u62 (R u32 Z1504 32) 62),(R u98 (R u82 Z2583 82) 98),(R (R Z3918 u12 12) u14 14)⟩,⟨Z652,Z1866,(R (R Z2880 u55 55) u64 64),Z4034⟩,⟨(R u82 Z998 82),(R Z2059 u112 112),Z3335,Z4162⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1316 82),(R Z2300 u61 61),Z3801⟩,⟨Z528,(R u34 (R u1 Z1669 1) 34),Z2653,(R Z3938 u12 12)⟩,⟨Z717,(R Z1899 u97 97),Z2948,Z4059⟩,⟨(R u23 Z1039 23),Z2100,Z3496,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z226 65),Z1369,Z2362,Z3849⟩,⟨Z558,Z1766,Z2693,(R Z3964 u15 15)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R Z3016 u126 126),Z4109⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3591,(R u82 Z1113 82)⟩⟩,⟨⟨Z395,Z1455,(R u48 (R u16 Z2450 16) 48),Z3884⟩,⟨(R Z613 u80 80),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3993⟩,⟨(R u23 Z924 23),Z2011,(R u62 Z3196 62),Z4129⟩,⟨(R u32 Z1200 32),(R Z2195 u59 59),Z3665,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,Z2258,Z3762⟩,⟨(R u65 Z449 65),Z1532,(R (R Z2615 u55 55) u59 59),(R Z3923 u12 12)⟩,⟨Z657,Z1875,(R (R Z2906 u119 119) u128 128),Z4040⟩,⟨(R u82 Z1008 82),Z2070,Z3422,(R u82 Z1008 82)⟩⟩,⟨⟨Z175,(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3808⟩,⟨Z539,(R u98 Z1736 98),Z2664,(R Z3945 u14 14)⟩,⟨(R Z721 u80 80),(R Z1904 u97 97),(R (R Z2961 u123 123) u125 125),Z4063⟩,⟨Z1058,Z2109,Z3525,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R Z1391 u123 123),(R (R Z2378 u112 112) u126 126),Z3861⟩,⟨Z562,Z1779,Z2700,(R Z3970 u15 15)⟩,⟨(R u82 Z901 82),Z1955,(R (R Z3092 u59 59) u64 64),Z4114⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3614,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1471 u31 31) u61 61),Z2499,(R (R Z3896 u8 8) u14 14)⟩,⟨(R Z617 u80 80),(R u98 Z1828 98),(R u62 Z2761 62),Z3997⟩,⟨Z941,Z2017,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4143⟩,⟨(R (R Z1230 u87 87) u96 96),Z2205,Z3684,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z1280,(R Z2270 u112 112),Z3774⟩,⟨Z486,(R u127 (R u95 Z1595 95) 127),Z2623,(R Z3929 u12 12)⟩,⟨Z667,Z1882,(R (R Z2910 u119 119) u128 128),Z4047⟩,⟨(R u82 Z1012 82),Z2083,Z3445,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z544,(R u98 Z1742 98),Z2678,(R Z3951 u14 14)⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u34 Z1917 34),(R u62 Z2971 62),Z4093⟩,⟨(R Z1072 u87 87),(R Z2115 u97 97),Z3553,(R Z1072 u87 87)⟩⟩,⟨⟨Z277,Z1429,(R u63 (R u48 Z2388 48) 63),Z3873⟩,⟨Z594,Z1789,(R (R Z2726 u55 55) u61 61),(R Z3975 u15 15)⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),Z3111,Z4119⟩,⟨(R u23 (R u7 Z1141 7) 23),(R u98 Z2163 98),Z3619,(R u23 (R u7 Z1141 7) 23)⟩⟩,⟨⟨Z406,Z1478,(R Z2537 u97 97),(R Z3902 u8 8)⟩,⟨(R (R Z639 u14 14) u15 15),(R u98 Z1838 98),Z2776,Z4006⟩,⟨Z963,Z2040,Z3319,Z4148⟩,⟨Z1236,(R (R Z2221 u111 111) u123 123),Z3706,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1288,Z2281,Z3792⟩,⟨Z498,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),(R Z3934 u12 12)⟩,⟨Z702,Z1892,(R (R Z2934 u59 59) u61 61),Z4054⟩,⟨(R u23 Z1027 23),Z2093,Z3489,(R u23 Z1027 23)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u62 (R u48 Z2332 48) 62),Z3830⟩,⟨Z548,Z1752,Z2682,(R Z3958 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z2994,Z4104⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3574,(R u82 Z1103 82)⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),(R Z1441 u96 96),(R u63 Z2399 63),Z3880⟩,⟨Z601,(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),(R Z3979 u15 15)⟩,⟨(R u82 Z914 82),(R (R Z2007 u71 71) u119 119),(R (R Z3120 u123 123) u128 128),Z4125⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2174,Z3639,(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),(R Z3912 u8 8)⟩,⟨Z647,Z1850,Z2795,Z4010⟩,⟨(R u18 Z971 18),Z2047,Z3325,Z4155⟩,⟨Z1248,(R u48 Z2228 48),Z3722,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1264,Z2252,Z3739⟩,⟨(R u65 Z443 65),(R u62 Z1507 62),(R u98 (R u82 Z2586 82) 98),(R (R Z3919 u12 12) u15 15)⟩,⟨Z653,Z1867,(R (R Z2881 u55 55) u64 64),Z4036⟩,⟨(R u82 Z999 82),Z2064,Z3339,Z4163⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),(R Z2302 u61 61),Z3803⟩,⟨Z532,(R u34 Z1719 34),Z2654,(R (R Z3940 u14 14) u15 15)⟩,⟨(R Z718 u80 80),(R Z1900 u97 97),Z2958,Z4060⟩,⟨Z1043,Z2102,Z3498,Z1043⟩⟩,⟨⟨(R u65 Z227 65),(R u95 Z1372 95),Z2364,Z3854⟩,⟨Z559,Z1769,Z2696,(R Z3965 u15 15)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R Z3017 u126 126),Z4110⟩,⟨(R u82 Z1114 82),(R u98 Z2151 98),Z3594,(R u82 Z1114 82)⟩⟩,⟨⟨Z398,Z1464,(R u48 (R u16 Z2453 16) 48),Z3885⟩,⟨(R Z614 u80 80),(R u34 Z1811 34),Z2753,Z3994⟩,⟨(R u23 Z934 23),(R u48 Z2013 48),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4130⟩,⟨Z1224,(R Z2196 u59 59),Z3668,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1271,Z2259,Z3763⟩,⟨(R u65 Z450 65),Z1534,(R (R Z2616 u55 55) u59 59),(R Z3924 u12 12)⟩,⟨Z658,Z1877,(R (R Z2907 u119 119) u128 128),Z4043⟩,⟨(R u82 Z1009 82),Z2076,Z3424,(R u82 Z1009 82)⟩⟩,⟨⟨Z184,(R u82 Z1328 82),(R Z2324 u111 111),Z3809⟩,⟨Z541,(R u98 Z1737 98),Z2665,(R Z3947 u14 14)⟩,⟨Z722,Z1905,(R (R Z2964 u123 123) u125 125),Z4079⟩,⟨Z1059,(R Z2111 u97 97),Z3536,Z1059⟩⟩,⟨⟨(R Z244 u71 71),Z1423,(R (R Z2379 u112 112) u126 126),Z3864⟩,⟨Z563,Z1780,(R (R Z2721 u55 55) u61 61),(R Z3971 u15 15)⟩,⟨(R u82 Z902 82),Z1958,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4116⟩,⟨(R u82 Z1121 82),(R u98 Z2158 98),Z3615,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R (R Z1473 u31 31) u61 61),Z2512,(R (R Z3897 u8 8) u15 15)⟩,⟨Z618,(R u98 Z1829 98),(R u62 Z2762 62),Z3998⟩,⟨Z951,(R u48 Z2019 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4144⟩,⟨(R (R Z1232 u87 87) u96 96),Z2211,Z3686,(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1282,(R Z2271 u112 112),Z3784⟩,⟨Z489,(R u127 (R u95 Z1598 95) 127),Z2624,(R Z3930 u12 12)⟩,⟨Z668,Z1886,Z2912,Z4048⟩,⟨Z1021,Z2088,Z3446,Z1021⟩⟩,⟨⟨Z194,(R u82 Z1334 82),Z2329,Z3826⟩,⟨Z545,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,(R Z3955 u14 14)⟩,⟨Z830,(R u34 Z1922 34),(R u62 Z2977 62),Z4095⟩,⟨Z1076,Z2117,Z3559,Z1076⟩⟩,⟨⟨Z282,Z1430,(R u63 (R u48 Z2390 48) 63),Z3874⟩,⟨Z595,Z1790,Z2732,(R Z3976 u15 15)⟩,⟨(R u82 Z909 82),Z1985,Z3117,Z4120⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2166,Z3620,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),(R u95 Z1484 95),(R Z2538 u97 97),(R Z3906 u8 8)⟩,⟨(R (R Z640 u14 14) u15 15),(R u98 Z1839 98),Z2782,Z4007⟩,⟨(R Z964 u87 87),Z2041,Z3321,Z4149⟩,⟨Z1239,(R (R Z2222 u111 111) u123 123),Z3716,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1293 18),Z2294,Z3794⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),(R Z3935 u12 12)⟩,⟨Z706,Z1893,(R (R Z2938 u59 59) u61 61),Z4055⟩,⟨Z1032,Z2094,Z3491,Z1032⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u62 Z2335 62),Z3832⟩,⟨Z551,Z1763,Z2690,(R Z3959 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z2995,Z4106⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3575,(R u82 Z1107 82)⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),(R Z1442 u96 96),(R u48 Z2440 48),Z3881⟩,⟨Z606,(R Z1795 u97 97),(R Z2749 u119 119),Z3984⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3121 u123 123),Z4126⟩,⟨(R u23 Z1189 23),Z2185,Z3641,(R u23 Z1189 23)⟩⟩,⟨⟨(R u1 Z424 1),Z1500,(R u34 (R u18 Z2560 18) 34),(R Z3913 u8 8)⟩,⟨Z648,Z1852,(R Z2804 u126 126),Z4011⟩,⟨(R u18 Z974 18),Z2053,Z3327,Z4156⟩,⟨Z1251,(R u48 Z2229 48),Z3724,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1265,Z2253,Z3756⟩,⟨(R u65 Z446 65),(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2587 82) 98),(R Z3920 u12 12)⟩,⟨Z654,Z1868,(R (R Z2883 u55 55) u64 64),Z4038⟩,⟨(R u82 Z1000 82),Z2065,Z3341,Z4165⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1322 82),Z2307,Z3805⟩,⟨(R (R Z533 u12 12) u15 15),(R u34 (R Z1729 u2 2) 34),Z2655,(R Z3942 u14 14)⟩,⟨(R Z719 u80 80),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),Z4061⟩,⟨Z1048,Z2103,Z3505,Z1048⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1379 95),(R (R Z2376 u112 112) u126 126),Z3858⟩,⟨Z560,Z1777,Z2697,(R Z3967 u15 15)⟩,⟨(R u18 Z891 18),(R u98 Z1949 98),Z3071,Z4111⟩,⟨(R u82 Z1115 82),(R u98 Z2152 98),Z3596,(R u82 Z1115 82)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R (R Z1469 u31 31) u61 61),(R (R u48 Z2456 48) u64 64),Z3886⟩,⟨Z615,(R u98 Z1826 98),(R u62 Z2755 62),Z3995⟩,⟨(R u23 Z935 23),Z2014,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4131⟩,⟨Z1227,Z2198,Z3680,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1274,Z2265,Z3765⟩,⟨(R u65 Z452 65),(R (R Z1548 u96 96) u126 126),(R (R Z2619 u55 55) u59 59),(R Z3926 u12 12)⟩,⟨Z659,Z1880,(R Z2908 u119 119),Z4045⟩,⟨(R u82 Z1010 82),Z2077,Z3427,(R u82 Z1010 82)⟩⟩,⟨⟨Z185,(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3813⟩,⟨Z542,(R u98 Z1739 98),Z2670,(R Z3949 u14 14)⟩,⟨(R Z723 u80 80),(R u34 Z1906 34),Z2965,Z4083⟩,⟨Z1069,(R Z2112 u97 97),Z3540,Z1069⟩⟩,⟨⟨Z275,Z1424,(R (R Z2381 u112 112) u126 126),Z3866⟩,⟨Z564,Z1781,(R (R Z2722 u55 55) u61 61),(R Z3973 u15 15)⟩,⟨(R u82 Z903 82),Z1959,(R (R (R Z3094 u28 28) u59 59) u64 64),Z4117⟩,⟨Z1126,(R u98 Z2160 98),Z3616,Z1126⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u95 Z1474 95),Z2513,(R Z3899 u8 8)⟩,⟨Z637,(R u98 Z1836 98),(R u62 Z2767 62),Z4004⟩,⟨Z952,(R u48 Z2025 48),Z3317,Z4145⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z2217 u111 111) u123 123),Z3697,(R (R Z1233 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1285,(R Z2275 u112 112),Z3787⟩,⟨Z491,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2641 u119 119) u123 123),(R Z3932 u12 12)⟩,⟨Z669,Z1887,Z2932,Z4051⟩,⟨Z1023,Z2089,Z3449,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1341,(R u48 Z2330 48),Z3827⟩,⟨Z546,Z1746,Z2680,(R Z3956 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R u62 Z2978 62),Z4097⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3560,(R u18 Z1081 18)⟩⟩,⟨⟨Z287,Z1436,(R u63 Z2394 63),Z3875⟩,⟨Z599,Z1791,Z2736,(R Z3977 u15 15)⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4121⟩,⟨Z1182,Z2170,Z3632,Z1182⟩⟩,⟨⟨(R u1 Z420 1),(R u95 Z1485 95),(R Z2539 u97 97),(R Z3907 u8 8)⟩,⟨Z645,(R u98 Z1840 98),Z2783,Z4008⟩,⟨(R Z966 u87 87),Z2043,Z3323,Z4153⟩,⟨Z1242,Z2223,Z3718,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1297 18),(R Z2297 u61 61),Z3799⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1666 1) 34),Z2647,(R Z3936 u12 12)⟩,⟨Z707,Z1894,Z2946,Z4057⟩,⟨(R u23 Z1037 23),Z2096,Z3493,(R u23 Z1037 23)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1367 u31 31) u59 59),(R u62 (R u48 Z2341 48) 62),Z3835⟩,⟨Z554,Z1764,Z2691,(R Z3961 u15 15)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z3001,Z4107⟩,⟨(R u82 Z1108 82),(R u34 Z2134 34),Z3579,(R u82 Z1108 82)⟩⟩,⟨⟨(R (R (R u7 Z322 7) u8 8) u15 15),Z1447,(R u48 (R u16 Z2444 16) 48),Z3882⟩,⟨Z607,(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),Z3985⟩,⟨Z917,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z4127⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z2191 u59 59),Z3642,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨(R u65 Z437 65),(R u32 Z1501 32),(R u34 (R u18 Z2561 18) 34),(R Z3915 u8 8)⟩,⟨Z650,Z1854,(R Z2805 u126 126),Z4012⟩,⟨(R u18 Z983 18),Z2056,Z3328,Z4158⟩,⟨Z1254,Z2231,Z3733,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1267,Z2257,Z3758⟩,⟨(R u65 Z447 65),(R u62 (R u32 Z1515 32) 62),Z2594,(R Z3921 u12 12)⟩,⟨Z656,Z1872,(R (R Z2884 u55 55) u64 64),Z4039⟩,⟨(R u82 Z1007 82),Z2067,Z3384,(R u82 Z1007 82)⟩⟩,⟨⟨Z172,(R u82 Z1323 82),Z2320,Z3806⟩,⟨(R (R Z534 u12 12) u15 15),(R u98 Z1735 98),Z2656,(R Z3944 u14 14)⟩,⟨(R Z720 u80 80),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z4062⟩,⟨Z1057,Z2106,Z3524,Z1057⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1384 95),(R Z2377 u112 112),Z3860⟩,⟨Z561,Z1778,Z2699,(R Z3969 u15 15)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),Z3085,Z4112⟩,⟨(R u82 Z1119 82),(R u98 Z2154 98),Z3613,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R (R Z1470 u31 31) u61 61),Z2488,(R (R Z3895 u8 8) u12 12)⟩,⟨(R Z616 u80 80),(R u98 Z1827 98),Z2757,Z3996⟩,⟨(R u23 Z936 23),(R u48 Z2016 48),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4142⟩,⟨(R (R Z1229 u87 87) u96 96),Z2200,Z3682,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1277,Z2269,Z3773⟩,⟨Z455,(R u127 (R u95 Z1592 95) 127),(R (R Z2620 u55 55) u59 59),(R Z3928 u12 12)⟩,⟨Z660,Z1881,(R (R Z2909 u119 119) u128 128),Z4046⟩,⟨(R u82 Z1011 82),Z2080,Z3441,(R u82 Z1011 82)⟩⟩,⟨⟨Z186,(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3816⟩,⟨Z543,(R u98 Z1740 98),Z2671,(R Z3950 u14 14)⟩,⟨(R u95 Z762 95),(R u34 Z1911 34),(R u62 Z2966 62),Z4091⟩,⟨(R Z1070 u87 87),(R Z2114 u97 97),Z3543,(R Z1070 u87 87)⟩⟩,⟨⟨Z276,Z1428,(R u63 (R u48 Z2385 48) 63),Z3868⟩,⟨Z593,Z1782,(R (R Z2724 u55 55) u61 61),(R Z3974 u15 15)⟩,⟨(R u82 Z906 82),(R u7 Z1962 7),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4118⟩,⟨(R u23 Z1130 23),(R u98 Z2161 98),Z3617,(R u23 Z1130 23)⟩⟩,⟨⟨(R Z405 u80 80),(R u95 Z1475 95),Z2525,(R Z3901 u8 8)⟩,⟨Z638,(R u98 Z1837 98),(R u62 Z2768 62),Z4005⟩,⟨Z953,(R u48 Z2028 48),Z3318,Z4147⟩,⟨Z1235,(R (R Z2219 u111 111) u123 123),Z3704,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1286,Z2276,Z3789⟩,⟨Z497,(R u32 (R u16 Z1620 16) 32),(R (R Z2642 u119 119) u123 123),(R Z3933 u12 12)⟩,⟨Z670,Z1888,(R (R Z2933 u59 59) u61 61),Z4053⟩,⟨(R u23 Z1025 23),Z2091,Z3488,(R u23 Z1025 23)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u48 Z2331 48),Z3829⟩,⟨Z547,Z1751,Z2681,(R Z3957 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z2989,Z4103⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3561,(R u18 Z1089 18)⟩⟩,⟨⟨Z288,Z1440,(R u63 Z2396 63),Z3878⟩,⟨Z600,Z1792,(R (R Z2747 u119 119) u125 125),(R Z3978 u15 15)⟩,⟨(R u82 Z912 82),(R (R Z2006 u71 71) u111 111),(R (R Z3119 u123 123) u128 128),Z4122⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2172,Z3633,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨(R u1 Z421 1),(R u95 Z1487 95),(R u34 (R u18 Z2551 18) 34),(R Z3908 u8 8)⟩,⟨Z646,(R u98 Z1841 98),Z2789,Z4009⟩,⟨Z970,Z2044,Z3324,Z4154⟩,⟨Z1247,(R u48 Z2224 48),Z3719,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1306 18),(R Z2299 u61 61),Z3800⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),Z2652,(R Z3937 u12 12)⟩,⟨Z716,Z1898,Z2947,Z4058⟩,⟨(R u23 Z1038 23),Z2097,Z3495,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z225 65),(R u95 Z1368 95),(R u62 (R u48 Z2343 48) 62),Z3837⟩,⟨Z556,Z1765,Z2692,(R Z3962 u15 15)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),Z3007,Z4108⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3589,(R u82 Z1109 82)⟩⟩,⟨⟨Z391,Z1453,(R u48 (R u16 Z2448 16) 48),Z3883⟩,⟨(R Z612 u80 80),Z1799,(R Z2751 u125 125),Z3986⟩,⟨(R u23 Z922 23),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u62 Z3194 62),Z4128⟩,⟨(R u32 Z1197 32),(R Z2193 u59 59),Z3661,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1502 32),(R u98 (R u82 Z2577 82) 98),(R Z3916 u8 8)⟩,⟨Z651,Z1860,Z2859,Z4013⟩,⟨(R u82 Z997 82),(R Z2058 u112 112),Z3333,Z4160⟩,⟨Z1259,(R u48 Z2235 48),Z3735,Z1259⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
