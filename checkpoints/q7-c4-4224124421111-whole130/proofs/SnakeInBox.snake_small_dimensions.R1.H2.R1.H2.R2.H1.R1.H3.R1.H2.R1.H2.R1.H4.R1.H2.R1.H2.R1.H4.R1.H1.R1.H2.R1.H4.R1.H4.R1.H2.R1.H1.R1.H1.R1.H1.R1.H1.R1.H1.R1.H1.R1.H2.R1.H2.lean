import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569185 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 32439284441139) (lf 1558296054712647754) (lf 3162411)) (node (lf 14161436819) (lf 1414163272303001642) (lf 131407143526567) (lf 3457387)) (node (lf 121508719730837) (lf 7047028807) (lf 16175194343) (lf 126454307012636)) (node (lf 11879653543) (lf 120410953375891) (lf 1693423836756508760) (lf 131957099724906))) (node (node (lf 13355901063) (lf 133603213631667) (lf 6241869901) (lf 3178813)) (node (lf 84023517546404981246148614) (lf 35738222026781) (lf 13282196226605859799080) (lf 3252619)) (node (lf 270361) (lf 1486246156249423882) (lf 132507192107185) (lf 131953610063926)) (node (lf 10994736881380184383498) (lf 16443416787) (lf 139104597278908) (lf 10994736881380184383498))) (node (node (lf 13624254603) (lf 30239992635415) (lf 139103053652125) (lf 3162439)) (node (lf 7969714099905612644488) (lf 106115557138589) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 105563922071704) (lf 14832771277) (lf 134706483585203) (lf 126456722931776)) (node (lf 1360113478899417126) (lf 119311441748119) (lf 3162371) (lf 1360113478899417126))) (node (node (lf 936845489248239752) (lf 16711688373) (lf 194620672491619) (lf 3473755)) (node (lf 102814874558603) (lf 1745097) (lf 1941613) (lf 105563317338136)) (node (lf 96218610196615) (lf 131955422757008) (lf 13724936103172250435636) (lf 128657222615126)) (node (lf 35737416572945) (lf 5973401625) (lf 3162391) (lf 35737416572945)))) (node (node (node (lf 9799024774) (lf 63225878470707) (lf 122610379350227) (lf 3522863)) (node (lf 117108525703317) (lf 103916399648939) (lf 8781695141208057757862) (lf 3309933)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 16040911023) (lf 136349911810076)) (node (lf 11879653513) (lf 1089988771796639890) (lf 68727329366109) (lf 133057014022256))) (node (node (lf 92919001325703) (lf 1089971177462849682) (lf 8389369941) (lf 3375425)) (node (lf 118207768879239) (lf 68723570860061) (lf 136904835915977) (lf 3187075)) (node (lf 35736342732825) (lf 119860459298954) (lf 1085498367919390896) (lf 1523770)) (node (lf 129205167022219) (lf 16443482325) (lf 1958111) (lf 129205167022219))) (node (node (lf 86321394720907) (lf 1396146124410372118) (lf 1135028616763637916) (lf 3244363)) (node (lf 3959660571) (lf 864795044787683484) (lf 131407546245347) (lf 105562780467216)) (node (lf 1474728) (lf 15906480269) (lf 134156727763122) (lf 136352327729216)) (node (lf 130853696299178) (lf 122609976631447) (lf 3260675) (lf 130853696299178))) (node (node (lf 1812111379) (lf 16711688345) (lf 15705358563) (lf 3318163)) (node (lf 120409073868939) (lf 56630687899719) (lf 68727060930605) (lf 126454038577176)) (node (lf 127004935774343) (lf 63228026200147) (lf 139104664576213) (lf 138552827412566)) (node (lf 97318524493969) (lf 8120901705) (lf 3359007) (lf 97318524493969)))) (node (node (node (lf 319495) (lf 11289920813158069854226) (lf 121510733373595) (lf 3359031)) (node (lf 3691192343) (lf 846779546229620890) (lf 1908841) (lf 3457393)) (node (lf 270359) (lf 15638077641) (lf 62129722695729) (lf 131953073193006)) (node (lf 1400875) (lf 5973385299) (lf 14020102025498824769596) (lf 138554706460786))) (node (node (lf 110512261177481) (lf 1482931) (lf 8389369885) (lf 3506497)) (node (lf 819738705199775878) (lf 95509714816837451367415836) (lf 136905372803241) (lf 3416479)) (node (lf 2214797329) (lf 6241755211) (lf 64329148424243) (lf 128655343566906)) (node (lf 3288703019) (lf 1761367) (lf 1056893) (lf 3288703019))) (node (node (lf 139271) (lf 12282405017) (lf 6241853473) (lf 3277139)) (node (lf 6107127827) (lf 1441222253865304112) (lf 130307900334251) (lf 128652524994576)) (node (lf 56628540153895) (lf 5436448785) (lf 68727597867123) (lf 1884262)) (node (lf 35737416622125) (lf 999917878962176150) (lf 3350935) (lf 35737416622125))) (node (node (lf 5570256915) (lf 1116992775226982552) (lf 57731273482311) (lf 3514795)) (node (lf 981886983818403978) (lf 127008023060679) (lf 139104396091627) (lf 136349643374616)) (node (lf 127005875298439) (lf 63228026183699) (lf 139104664330421) (lf 133055537627226)) (node (lf 132503030849681) (lf 119311441764505) (lf 3522847) (lf 132503030849681)))) (node (node (node (lf 4765048839) (lf 102816485367955) (lf 999920078253801626) (lf 3359035)) (node (lf 5838659603) (lf 102816283967642) (lf 66527500755017) (lf 3506547)) (node (lf 2214830105) (lf 1663051) (lf 13577380161132188991536) (lf 117659958689846)) (node (lf 58827831894059) (lf 7852466261) (lf 139104664395965) (lf 58827831894059))) (node (node (lf 614411) (lf 1548469) (lf 139103053766861) (lf 3195205)) (node (lf 10330573015638421454868) (lf 139101174472891) (lf 1117020816129196200) (lf 3441023)) (node (lf 106113677893785) (lf 7315628109) (lf 1666395641519685682) (lf 138550948364346)) (node (lf 7315365933) (lf 1540279456911474710) (lf 8658034753) (lf 7315365933))) (node (node (lf 1215997189231296518) (lf 12282306713) (lf 1585337443753263136) (lf 3424599)) (node (lf 50031738707987) (lf 106115489988768) (lf 1071986469458690218) (lf 138548129792016)) (node (lf 56628540137479) (lf 132505178579089) (lf 68727597867093) (lf 2031736)) (node (lf 35737416622097) (lf 1777753) (lf 3547567) (lf 35737416622097))) (node (node (lf 12013723795) (lf 33539064487979) (lf 1612345848116068390) (lf 3424615)) (node (lf 121506840682651) (lf 126457260597382) (lf 131957302051020) (lf 105563585773596)) (node (lf 1384489) (lf 120410953392339) (lf 66528306077785) (lf 131956831289446)) (node (lf 132504104607889) (lf 1117012018828214424) (lf 3326245) (lf 132504104607889))))) (node (node (node (node (lf 1138823) (lf 63225610018867) (lf 1558296054712647706) (lf 3309867)) (node (lf 7748434236364146507923) (lf 1414163272303001626) (lf 127008828350631) (lf 3539307)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 16175194287) (lf 128653330300956)) (node (lf 1384615) (lf 133605092909203) (lf 16712016089) (lf 133056611369066))) (node (node (lf 13356032135) (lf 133602945163411) (lf 8389369947) (lf 3277117)) (node (lf 100615582834835) (lf 68723839311931) (lf 136905372803303) (lf 3375481)) (node (lf 4362346513) (lf 129207314784459) (lf 1085498367919587536) (lf 136351656640566)) (node (lf 102816082649227) (lf 14295916693) (lf 139104060407996) (lf 102816082649227))) (node (node (lf 11476885643) (lf 170427993702438) (lf 1135028616763703500) (lf 3211591)) (node (lf 1269787) (lf 139101174472885) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 434217) (lf 15906513101) (lf 133605898215603) (lf 128655746220096)) (node (lf 97318524510375) (lf 122610110881991) (lf 3187075) (lf 97318524510375))) (node (node (lf 936845490254913676) (lf 16711590041) (lf 194621209362531) (lf 3490139)) (node (lf 120407060603019) (lf 1745101) (lf 68727060930667) (lf 1245208)) (node (lf 127005338443943) (lf 131955422724240) (lf 139104933028083) (lf 131955757547606)) (node (lf 62126769446953) (lf 66526426882073) (lf 3375385) (lf 62126769446953)))) (node (node (node (lf 1105927) (lf 63225610002451) (lf 122610379350171) (lf 3277107)) (node (lf 954862087250813074) (lf 103916399648923) (lf 1044962122311188646) (lf 3342701)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 1080995317913796782) (lf 138548935098396)) (node (lf 15637815465) (lf 1089990970819895442) (lf 68727329235005) (lf 136355548954736))) (node (node (lf 110512261111943) (lf 1089973376486105234) (lf 6241820701) (lf 3408193)) (node (lf 118209782161559) (lf 68723839311925) (lf 136904835915945) (lf 3219847)) (node (lf 2214830105) (lf 128656552321162) (lf 1085498367650955440) (lf 117660227125306)) (node (lf 102266259726474) (lf 14832803989) (lf 1949918) (lf 102266259726474))) (node (node (lf 112710479126669) (lf 12282388631) (lf 14967070935) (lf 3342667)) (node (lf 6107144219) (lf 1135012671898681500) (lf 131407546245323) (lf 1179664)) (node (lf 1368103) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 138551351017536)) (node (lf 130853696299174) (lf 118211661586583) (lf 3285391) (lf 130853696299174))) (node (node (lf 3422740499) (lf 16711491737) (lf 16242229475) (lf 3375457)) (node (lf 837755303000948874) (lf 56630687883271) (lf 13429734148749316948012) (lf 128653061865496)) (node (lf 100617059360903) (lf 63227623530515) (lf 139104664576181) (lf 126458467762266)) (node (lf 132503030849705) (lf 5973286937) (lf 3408159) (lf 132503030849705)))) (node (node (node (lf 581639) (lf 11289920815357093109778) (lf 122610245066955) (lf 3424567)) (node (lf 5838675991) (lf 103366643826858) (lf 66528037642343) (lf 3482023)) (node (lf 221207) (lf 15638143177) (lf 62129722499121) (lf 102266795671606)) (node (lf 32438747504683) (lf 6241820755) (lf 14020102025498287898684) (lf 138555109113976))) (node (node (lf 1138699) (lf 12685058227) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 963853893275631750) (lf 95509714830349899516968988) (lf 132506789159081) (lf 3359103)) (node (lf 4362346521) (lf 7315497035) (lf 63228563054643) (lf 131953878499386)) (node (lf 4094009387) (lf 48934106587159) (lf 8658067521) (lf 4094009387))) (node (node (lf 385041) (lf 16711606453) (lf 5973352481) (lf 3293523)) (node (lf 3959644171) (lf 1441222253865304096) (lf 130307900137643) (lf 131951059927056)) (node (lf 30239724199943) (lf 7583965257) (lf 66528306159701) (lf 1917034)) (node (lf 62125695688749) (lf 972895731106496662) (lf 3449251) (lf 62125695688749))) (node (node (lf 5570453523) (lf 1116998272919339160) (lf 56631493189671) (lf 3539297)) (node (lf 981886983751221386) (lf 118210990497927) (lf 132507057873101) (lf 138548666662936)) (node (lf 819750800968704134) (lf 12470404365078758055954) (lf 1117027414004367540) (lf 136354072559706)) (node (lf 106114751733905) (lf 136903762043081) (lf 3178789) (lf 106114751733905)))) (node (node (node (lf 10134560903) (lf 133603213615283) (lf 999919527894007962) (lf 3391803)) (node (lf 3691175943) (lf 1548349) (lf 66527500754985) (lf 3178869)) (node (lf 4362346525) (lf 58829979623499) (lf 13577380161132188794928) (lf 119858981978166)) (node (lf 58827026554891) (lf 6241820693) (lf 139104127525053) (lf 58827026554891))) (node (node (lf 5033517067) (lf 2007221) (lf 121510733389981) (lf 3227973)) (node (lf 10330573015638421454856) (lf 103916399665309) (lf 1117024664621220008) (lf 3473791)) (node (lf 106113677893777) (lf 14027432139) (lf 1666395090623021106) (lf 1572928)) (node (lf 1433647) (lf 1540279456911376406) (lf 1056881) (lf 1433647))) (node (node (lf 5436219409) (lf 16711606441) (lf 1585337443484827680) (lf 3490135)) (node (lf 85232590957988797898440714) (lf 630857) (lf 1071986469458493610) (lf 85772107743256)) (node (lf 10847144907794660253702) (lf 132505178546321) (lf 68727597867061) (lf 2064508)) (node (lf 62126769446959) (lf 5973401685) (lf 3383707) (lf 62126769446959))) (node (node (lf 14161207443) (lf 33539064487963) (lf 1612345298024710182) (lf 3457383)) (node (lf 121506572230797) (lf 1646665) (lf 138554371817676) (lf 1277980)) (node (lf 3288670247) (lf 133605092925651) (lf 13872528070710125199448) (lf 133056342933606)) (node (lf 864788446912512144) (lf 1794139) (lf 3162407) (lf 864788446912512144))))) (node (node (node (node (lf 1204359) (lf 63225475784723) (lf 1558296054712582170) (lf 3359023)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 1071984270166999238) (lf 3178861)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 16040943847) (lf 131951865233436)) (node (lf 15637749927) (lf 133605361344659) (lf 136905574121688) (lf 136355146301546))) (node (node (lf 891803995751907463) (lf 133603213598867) (lf 6241869853) (lf 3309885)) (node (lf 118207768879251) (lf 68723570860085) (lf 132506789404873) (lf 3424633)) (node (lf 270353) (lf 120410282221707) (lf 1085498367919587504) (lf 138550679928886)) (node (lf 129205167055019) (lf 14832836821) (lf 1139544861982818492) (lf 129205167055019))) (node (node (lf 13624369291) (lf 170427993702422) (lf 995415378645057692) (lf 3342663)) (node (lf 1946378259) (lf 139101174472861) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 160532187676712) (lf 15906611405) (lf 134156727894226) (lf 131954281152576)) (node (lf 96768768688294) (lf 122610110881943) (lf 3195139) (lf 96768768688294))) (node (node (lf 7674638256168252833928) (lf 12953395353) (lf 194621209395299) (lf 3244381)) (node (lf 120409073885339) (lf 14228750536) (lf 62129722712141) (lf 117657945423896)) (node (lf 100616656707719) (lf 1728595) (lf 136905641320661) (lf 133055269191766)) (node (lf 62126769446929) (lf 8120901717) (lf 3490073) (lf 62126769446929)))) (node (node (node (lf 73735) (lf 63225878437907) (lf 121510733439179) (lf 3309875)) (node (lf 1237015) (lf 103916399583387) (lf 1071984270166769830) (lf 3285391)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 1974385) (lf 105564793733166)) (node (lf 1384585) (lf 1089990970954113170) (lf 14020102025498824900700) (lf 138554572243056))) (node (node (lf 92919001391241) (lf 4094074931) (lf 8389369933) (lf 3440961)) (node (lf 118209782145171) (lf 68723839311917) (lf 128108608430249) (lf 3375485)) (node (lf 2214830097) (lf 1679437) (lf 1085497268139327664) (lf 119859250413626)) (node (lf 128654538793098) (lf 16443416725) (lf 8658067577) (lf 128654538793098))) (node (node (lf 112160656171146) (lf 100617260679318) (lf 14967062742) (lf 3211601)) (node (lf 50031738724379) (lf 1581121) (lf 131407546245291) (lf 119856431841296)) (node (lf 30239724216359) (lf 1712209) (lf 133605831098546) (lf 1753174)) (node (lf 130853629149350) (lf 122609976533143) (lf 3293443) (lf 130853629149350))) (node (node (lf 5570224147) (lf 864791196094234776) (lf 16242262243) (lf 3440993)) (node (lf 981870491076804746) (lf 1468220762355195910) (lf 13429788191944845393964) (lf 131951596797976)) (node (lf 127005875364007) (lf 63228026216531) (lf 139104933028053) (lf 128657491050586)) (node (lf 106114751783057) (lf 8120901657) (lf 3440927) (lf 106114751783057)))) (node (node (node (lf 2617434119) (lf 102816619602099) (lf 999920078253867210) (lf 3506487)) (node (lf 47832447000599) (lf 103366643826842) (lf 62129454243913) (lf 3391859)) (node (lf 157232310468630) (lf 14564270217) (lf 62129454063665) (lf 105565330604086)) (node (lf 58827026571307) (lf 7852433491) (lf 139104664527069) (lf 58827026571307))) (node (node (lf 221195) (lf 12148170901) (lf 139103053766869) (lf 3547567)) (node (lf 963870386017198226) (lf 106115557187765) (lf 136904835670185) (lf 3383707)) (node (lf 4362346513) (lf 6241787981) (lf 1666395641519816786) (lf 133053390143546)) (node (lf 4094042157) (lf 47834326425623) (lf 8658034801) (lf 4094042157))) (node (node (lf 385035) (lf 12953510057) (lf 1585337443753328720) (lf 3342675)) (node (lf 6107127819) (lf 11806492703664571285536) (lf 131407411962027) (lf 133050571571216)) (node (lf 56628540203047) (lf 7583965201) (lf 66528306159669) (lf 1966192)) (node (lf 35737416622121) (lf 999917878962077846) (lf 3482023) (lf 35737416622121))) (node (node (lf 12013707411) (lf 1116998272785121432) (lf 1612345848116297798) (lf 3309923)) (node (lf 1286173) (lf 127008023044231) (lf 139104127639757) (lf 100066027552796)) (node (lf 1035923583082487942) (lf 12470512451469814947858) (lf 1135043461982617780) (lf 138553095848026)) (node (lf 132504104607913) (lf 119311441666201) (lf 3260709) (lf 132504104607913)))) (node (node (node (lf 11208302727) (lf 133602810945683) (lf 1810525) (lf 3506491)) (node (lf 5838659591) (lf 35738222026805) (lf 66528037642313) (lf 3309941)) (node (lf 270365) (lf 58829979607051) (lf 13577380161131920359472) (lf 126456051843126)) (node (lf 58827831861259) (lf 14564368595) (lf 139104597410012) (lf 58827831861259))) (node (node (lf 10403029131) (lf 16443220149) (lf 139103053766813) (lf 3293509)) (node (lf 10268876937) (lf 139100906021045) (lf 1925227) (lf 3506559)) (node (lf 106113677861009) (lf 14832738507) (lf 134706483716307) (lf 117660629778496)) (node (lf 3288719403) (lf 1540278906820018198) (lf 8657969217) (lf 3288719403))) (node (node (lf 792721505079361672) (lf 16711606425) (lf 1859683) (lf 3359067)) (node (lf 102814874558611) (lf 178126521466952) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 10847144912192706764806) (lf 131955422757064) (lf 13724918087124272185396) (lf 119861129461846)) (node (lf 62125695688721) (lf 5973401673) (lf 3162383) (lf 62125695688721))) (node (node (lf 12013756563) (lf 33539064422427) (lf 128108608643271) (lf 3178857)) (node (lf 121508719730843) (lf 5436416071) (lf 138554573168844) (lf 117658213859356)) (node (lf 7046766631) (lf 118211795902611) (lf 1693423836756607080) (lf 136354877866086)) (node (lf 1080969475564880040) (lf 51133398212635) (lf 3211559) (lf 1080969475564880040))))) (node (node (node (node (lf 1204363) (lf 32439284424723) (lf 1558295504352788506) (lf 3457327)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 1071984270166999206) (lf 3244397)) (node (lf 8117414157133615939732) (lf 5436416009) (lf 16040943791) (lf 133051376877596)) (node (lf 1450153) (lf 981902380739747986) (lf 2072701) (lf 138554169589866))) (node (node (lf 84122371432583) (lf 837769598330101906) (lf 68725718605853) (lf 3350935)) (node (lf 100615582834823) (lf 68723570860077) (lf 132506789404841) (lf 3449251)) (node (lf 532513) (lf 129207314768011) (lf 8892402629997261095088) (lf 105565599039546)) (node (lf 129204361715851) (lf 16443449557) (lf 3129472) (lf 129204361715851))) (node (node (lf 13624500363) (lf 170427993604118) (lf 1135028616763703452) (lf 3162443)) (node (lf 1946378251) (lf 139100905971869) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 1482921) (lf 14832738445) (lf 134156727894194) (lf 133053792796736)) (node (lf 1071953480082866342) (lf 122609976631495) (lf 3227907) (lf 1071953480082866342))) (node (node (lf 1204243) (lf 16711688361) (lf 133606435250403) (lf 3342685)) (node (lf 120409073868947) (lf 1630279) (lf 68727060930637) (lf 119856968712216)) (node (lf 127005875314855) (lf 50033618231379) (lf 136905641320629) (lf 136353804124246)) (node (lf 106114751783081) (lf 5973385241) (lf 3244315) (lf 106114751783081)))) (node (node (node (lf 188423) (lf 11289668611578937106450) (lf 121510733439131) (lf 3326259)) (node (lf 1677910035) (lf 102816351084699) (lf 1071983720075411622) (lf 3375473)) (node (lf 270363) (lf 14564335817) (lf 62129722695761) (lf 1425454)) (node (lf 1908905) (lf 1744981) (lf 14020102025498824900668) (lf 136355683172466))) (node (node (lf 110511187435657) (lf 7852236853) (lf 6241755165) (lf 3473729)) (node (lf 118209782145159) (lf 68723839311901) (lf 136905372803273) (lf 3391869)) (node (lf 4362346525) (lf 5436448843) (lf 1990771) (lf 126456320278586)) (node (lf 128655344099466) (lf 9003002018649834406036) (lf 8658067569) (lf 128655344099466))) (node (node (lf 139275) (lf 12953510069) (lf 6241853521) (lf 3162451)) (node (lf 3959644179) (lf 35738221944865) (lf 130307900334283) (lf 126453501706256)) (node (lf 56628003282983) (lf 7583965261) (lf 2007157) (lf 1785946)) (node (lf 1450033) (lf 999917878962176198) (lf 3326211) (lf 1450033))) (node (node (lf 3422773267) (lf 1116998272919437464) (lf 1892455) (lf 3490145)) (node (lf 981886983818403986) (lf 1468229558448218118) (lf 13429788193594314162220) (lf 133051108442136)) (node (lf 127005338427527) (lf 50033618214931) (lf 139104933028021) (lf 131956025983066)) (node (lf 132504104607919) (lf 136903762043093) (lf 3490079) (lf 132504104607919)))) (node (node (node (lf 4764917767) (lf 133602945179827) (lf 999920078253867162) (lf 3522871)) (node (lf 3691175955) (lf 103366643761306) (lf 62129454243881) (lf 3424627)) (node (lf 1318945) (lf 8560262142083443769480) (lf 13577380161132188991568) (lf 1490998)) (node (lf 32438747488267) (lf 6241853525) (lf 139104664527037) (lf 32438747488267))) (node (node (lf 352267) (lf 16443154611) (lf 121510733455517) (lf 3178821)) (node (lf 963870386017198214) (lf 106115557187741) (lf 1080992019110232232) (lf 3408255)) (node (lf 88521223381137) (lf 7315529805) (lf 1666395641519816754) (lf 136351925076026)) (node (lf 7315267629) (lf 1540279456911474758) (lf 1056889) (lf 7315267629))) (node (node (lf 385031) (lf 16711688375) (lf 1585337443753328672) (lf 3359063)) (node (lf 6107389979) (lf 1441222253865205792) (lf 1071986469458690250) (lf 136349106503696)) (node (lf 56628003266567) (lf 12396716465226405969936) (lf 68727329415253) (lf 1982578)) (node (lf 62125695688745) (lf 999917328870719638) (lf 3514795) (lf 62125695688745))) (node (node (lf 10403111059) (lf 1531963) (lf 1612345848116297766) (lf 3342691)) (node (lf 51131384569883) (lf 126458200129735) (lf 139104396091597) (lf 102265050841116)) (node (lf 1035927981128999046) (lf 12470512453668838203410) (lf 2039929) (lf 128658296356966)) (node (lf 132503030800529) (lf 136903762043033) (lf 3309861) (lf 132503030800529)))) (node (node (node (lf 11208417415) (lf 102816619585683) (lf 6241869909) (lf 3522875)) (node (lf 5838921751) (lf 35738222026797) (lf 66528037642281) (lf 3342709)) (node (lf 4362346521) (lf 1486237360156401674) (lf 132507192107217) (lf 128655075131446)) (node (lf 10994520702001000833034) (lf 14832804051) (lf 139104597409980) (lf 10994520702001000833034))) (node (node (lf 11476770955) (lf 1499191) (lf 139103053717661) (lf 3342661)) (node (lf 14563942553) (lf 139100906021021) (lf 59930565173323) (lf 3539327)) (node (lf 88521156264080) (lf 15906480331) (lf 134706483716275) (lf 119859653066816)) (node (lf 3288719399) (lf 122610110882003) (lf 1056833) (lf 3288719399))) (node (node (lf 936836693155217544) (lf 12953493657) (lf 63229100089443) (lf 3391835)) (node (lf 120407060603027) (lf 1679561) (lf 1071985919098699946) (lf 102264782405656)) (node (lf 100617059377319) (lf 114912656949392) (lf 13724936101522781667380) (lf 126458199326806)) (node (lf 62126769446957) (lf 8120901719) (lf 3244303) (lf 62126769446957))) (node (node (lf 14161240211) (lf 32439015923739) (lf 131407143526599) (lf 3391851)) (node (lf 121508719763613) (lf 5973286983) (lf 16175194347) (lf 119857237147676)) (node (lf 7046832169) (lf 133605361377491) (lf 1693423836756607064) (lf 138553901154406)) (node (lf 1466419) (lf 50033349713947) (lf 3309863) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c323cac37f079d 0x1b220eec1dd03ca 0x7760ee86c503b6 0x17a2362c30f05c9) (w 0x1c3631485e98d6a 0xfb43744797822a 0x1e6e35a86288f33 0x1e763c583ed0dd9)) (q (w 0x49c3cfc0d70229 0x18ca3d0c7730e6e 0x1e643be46338bb2 0x1e8e35386a48f33) (w 0xb5c2be87a58c5a 0xfd61fa82e48f4f 0x19b2302c6b50c09 0x116c336c6a50d4e))) (q (q (w 0x1ea6093845a8d4b 0x1cba3d5c4930af5 0x19aa3d6c76b01ae 0x1acc2d347af8bd2) (w 0x1ad435145db8bb6 0x1ece35a86b28f63 0x1ede2d387b58cd6 0x1ad430c47b988b6)) (q (w 0x18f433485f68c33 0x19ea3ddc2dd028a 0x1ef623d867b8baa 0x169c3d9c7b30d45) (w 0x18423e0c7ab0f7f 0x61425d47b18f62 0x1f162ec85f08f87 0x13b431d86a10d0d)))) (q (q (q (w 0x6940e644ed85ba 0x1f260aa81c08f8f 0x169a3e5c1db05ad 0x176435f47cd8d7a) (w 0x17c62f887cf8b4e 0xf523e8c2a10e09 0x18a416b47d38152 0x1f5e11280088fab)) (q (w 0x15d23ecc2a305a1 0xc2417c47db8476 0x1f7e11882268fbb 0x148a3f0c6190c51) (w 0x158c2a447e389e2 0x1f9e27884d68fcb 0x1fa63a582b70e71 0x1c9a3f5c25f0291))) (q (q (w 0x1fa63f482c5057e 0x19ba3f6c2bf0529 0x1fbe318866f8ce2 0x174c30947f188b2) (w 0x37c07180088ba7 0x197635a865c8c27 0x186a30ec5d70c39 0x1874331461b8d62)) (q (w 0x37407080088c3b 0x1ae635c85a68fe7 0x1faa3e7c7cf0c2d 0xfc41fa47f584ca) (w 0x181e2ea860687eb 0x3ba3fbc2c90b3d 0x1842077c0f1000e 0x1ec412340f18d6a))))) (q (q (q (q (w 0x1fe63d2857e8c23 0xa0a3fdc0f10c51 0x175c30a47fd83fe 0x20062f782470fff) (w 0x195a32cc6a70cb1 0x174c2f646578d6a 0x18262ec86088bdb 0xb9235ac16d0499)) (q (w 0xf7c39148038872 0x1ac435748058e32 0x175e2eb85ee900f 0x5222f7c1850291) (w 0x172c305480983ce 0xb722e5c5f50426 0x9940a4460b8c6e 0x5142e885f89017))) (q (q (w 0x17e60d181cc8ba3 0xa4a406c2b90529 0xb52407c2950086 0xe041e848118fde) (w 0x20560d281c69027 0x151a40bc1a509b5 0x5b40e548198ac6 0x2076358865e9037)) (q (w 0x207e2d985ad0e91 0x1d22410c5630b09 0x1d22411c5b50b7a 0x1c2a412c5bf0b6e) (w 0x1aca413c2a30542 0x1ace2d382d50f36 0x17e23cdc49308f1 0xdf41e845f98b52)))) (q (q (q (w 0xc4425c437d87e2 0x1c02414c5290a4a 0x1af2415c72f0192 0x16dc3c546bd8ce2) (w 0xc4c295482d8b76 0x1754348482f861e 0x9cc0a3826e9063 0x9ce0e781ca84df)) (q (w 0x17234bc6a70d2d 0x61c0fd4833807e 0x1c6c0aa876a83f7 0x8c411c8294906b) (w 0x20e631482d2906f 0x170241dc1870291 0x42f9883d8d52 0x6540cd883f828a))) (q (q (w 0x21061f6857e832b 0xb5234ac6b10d29 0x170400048438c52 0x154429c45c18b86) (w 0x91c3d885808b87 0x17662ec861e8f63 0x11ea30fc5510b21 0xa8c39d484582aa)) (q (w 0x10c02284de908f 0x212e33685809093 0x18ba426c4f109b1 0x153c2ce45d58baa) (w 0x21460c881cc909f 0x175434848538296 0x215614d85a08bab 0x13c42ce48578a9e)))))) (q (q (q (q (q (w 0x200e21a880290b3 0xe0420d485b882a 0x1fec122485d81ce 0x14d4270884e8ff7) (w 0x217e2078296909f 0x218620e854f0b41 0x722340c6930d01 0x8f42b948638302)) (q (w 0x1682432c5a30b3a 0x82414148678586 0x19fe358867e90d3 0x131a435c1e90395) (w 0x13842d1486d88be 0x21c62ec828090df 0x18dc327c6a90c9d 0x191e354864690e7))) (q (q (w 0x168243ac5510eb5 0x76436948778572 0x7660dd81db0e22 0xa62388c4e30b25) (w 0xdfc20d48798322 0x19e6353867890f7 0xf5a308c6110af9 0xb92353c01f0046)) (q (w 0x8c1ea487d874a 0x14a40c584b890ff 0xc5417248818a46 0x7fc1264883874e) (w 0x1d0422f8742910b 0x222642784c0910f 0x12da445c23104d9 0x5d225bc585031e)))) (q (q (q (w 0x223612681758306 0x18da447c23905b1 0x18de16e8001107a 0x20f6284850708d1) (w 0x22461008207107d 0x1664449c23d0ae9 0xb640c38270912b 0x226622e8546912f)) (q (w 0xa6244dc2210499 0x73c296489d8442 0x22861d3859c913f 0xb92451c4b50b09) (w 0x16fc3a540318062 0x204422b48a58b62 0x111c17184489023 0x11261aa845a888f))) (q (q (w 0x1f4a453c37f07a1 0xea42a247d387ea 0x12d41f985849153 0x22ae0c78584896b) (w 0x22b61eb830b07a1 0x222e5c5cb0289 0x115a457c0ad015e 0x105a3d7c1150f5e)) (q (w 0x1532458c41b067a 0x1ac42f548b38442 0x169c3d9857e8bd7 0x115a45ac5510f67) (w 0x207435b48b78f6e 0x108c2d384011173 0xabc41c48bb8b62 0xcaa41cc5b90236))))) (q (q (q (q (w 0x22f620b8415008a 0xb4a45fc2390291 0x15ca460c5b3055e 0xb4a461c2370a82) (w 0x13ea3fcc5b90ff2 0x9fc29d48c5868a 0x153c2bd48c7898e 0x7d429248c98922)) (q (w 0x233627184c09197 0x197a467c4a30a55 0xd9c31b45eb8bd6 0x1aec2d3436786de) (w 0x148a32fc69306df 0x8f41494693918a 0x32408a46bb846e 0xfb43528580918b))) (q (q (w 0x108c20246a58926 0x218e43181cc91a3 0xc842e786270c95 0x8842a348d38002) (w 0x12541a9851691ab 0x235e3e78244892b 0x15223ffc7ff0cb5 0x236e11d88d98462)) (q (w 0x52246ec5f10229 0x238645588df8462 0x2272471c425116d 0x107445b48e58352) (w 0x23a635b85a691cf 0x163c475c6af0d62 0x169c35e865a91db 0x17c43cf46bd8776)))) (q (q (q (w 0x23c621888b691df 0x1632479c2f907a5 0x23de21188f591d6 0x1ada47cc423116d) (w 0xb72357c6af0d62 0x27c35e463f8c7e 0x1ade45581488d63 0x164a32dc6710cb5)) (q (w 0x1f5a357c5a70d5e 0x176435f48fb8352 0x23fe2d3828711fb 0xf4230bc6350c2d) (w 0x22da010c3cf0042 0xbe41e746358266 0x197c34849018042 0x1a4606b88fe8cbf))) (q (q (w 0x452481c4ff0b55 0x1efc2c04905813e 0x241e24984748f7f 0x16aa484c2610d6d) (w 0x60c243490b8a0a 0x121a487c4ab121b 0x18ec16e491182ce 0x237e46f85468c77)) (q (w 0x1f0e24287c3091d 0x1612489c23d0529 0x158c2ce49158946 0x246606b8286922f) (w 0x101248dc02700bd 0x2ac1fc491d81ae 0xb7248fc3cf07ae 0xc8c20a463d8c7a))))))) (q (q (q (q (q (q (w 0x153411b85749243 0x6dc27649238a8a 0x19b6336857a89db 0x11d423d817d0941) (w 0x21ce43982dc82fb 0x106a331c6710cc5 0x23f42d3492581d2 0x249e09088b691fb)) (q (w 0x2202494c09f0489 0x2241d7492b89fe 0x135c02383288113 0x23f414143af89b2) (w 0x169c3da8458925b 0x100a497c4230f6b 0xa5245cc5a71172 0x128c2914931856e))) (q (q (w 0x21ee225887a9267 0x1eaa44ac3a91129 0x16fc3d447ab8b6a 0xdf6052837c8f53) (w 0x1122420c5b71081 0x16fc40844498b76 0x1a962db86a49023 0x23eac5b90fa9)) (q (w 0x173c00045cd8b9a 0x17162e280008b9f 0x22e3c5c70001 0x17cc0a240018b92) (w 0x17ce2fa81448b93 0xb720a2c5f70289 0x1afc2d342dd8c72 0x179633885e48b4f)))) (q (q (q (w 0x17722fac6a90c81 0x1aa42f045dd8d52 0x17de35485fa8bc3 0x17122fdc6a90c01) (w 0x1aac16e45c58d56 0x171e35085c685bb 0x2300c6a10c75 0x1a342f940018d1a)) (q (w 0x18e633486528be7 0x18f22e6c6690b99 0x189c307463b8cd2 0x173e31385ce8c1f) (w 0x1f62313c3a11185 0x16c447c463d8b66 0x194e2d8892e8c83 0x15f2125c24b0fbd))) (q (q (w 0xb4a334c5db0d46 0x207447446718542 0x1a861a285288d1b 0x1aa61c380810a8d) (w 0x1aae24c849b0f75 0x223235fc0430359 0x3b23ecc00500f6 0x23e614a88c38086)) (q (w 0x1fc497c1ad0531 0x176c3144935800e 0x197e32f851a926f 0x18322eac5d50a35) (w 0x13dc44049398b9a 0x22a61cf88a89277 0x24f62a383a10a99 0x16aa49fc5010b55))))) (q (q (q (q (w 0x17424a0c3cf08fe 0x159448a4943855a 0x251e03d8386928b 0xb5a2eac5d505a9) (w 0x1e942c04949926e 0xd942a4494b85ae 0xa4a4a7c1ff129b 0x9d24a8c2950d7e)) (q (w 0x22624a9c89b02ce 0x128c349489983fe 0x255615c85a28d27 0x105a32fc4e30cbd) (w 0x6b444e495786ca 0x256e1c183d692b3 0x16424aec2f507ad 0x99c0a4495f91d6))) (q (q (w 0xb4a4b1c26112c3 0x12fc2c64965926e 0x100640384010a6a 0x23724b3c36d1171) (w 0xafc2d04969811a 0x25b614d896492d7 0x1a224b7c54f0a69 0x6e4275c4eb0c76)) (q (w 0x13a427387ba8373 0x173c32282ee8d13 0x25ce27c859c92e3 0xd941e849758ada) (w 0x25e615186b292ef 0x109e06584270805 0x168a3ecc0810fb1 0xcf426b497b847a)))) (q (q (q (w 0x2046097881092fb 0xb92439c87306e9 0x2224bfc43f0882 0x1a2a044c56906f6) (w 0xe9445049818ba2 0x260e09982d29143 0x16324c2c3c70f85 0x1ec1c5498789c6)) (q (w 0x12124c4c3d5079e 0x262e1788501094a 0xb624c6c3650805 0xc24291498f83f2) (w 0xc442924991861a 0x119c26b43118a52 0x26560e786b29327 0x265e2b4837b0a89))) (q (q (w 0xdda4ccc56b0a8d 0x266e1db83bb00da 0xb624cec33f0655 0x1994219499f8276) (w 0x1cc1b946658c02 0x135a039c5370a6a 0x16aa4d0c4f30646 0x13fc3f149a38896)) (q (w 0x2576057895c8fc7 0x145c28e833909d9 0xcc426044ed8926 0xbc41e743318672) (w 0x26963f784568673 0x21ea4c3c551130d 0xc3424349a781c6 0xae414b49a9891e)))))) (q (q (q (q (q (w 0x26b607282949357 0x148a408c2a11021 0xcf41d749af869a 0xf524c9c4671326) (w 0x8cc11449b185ea 0xf3a4d9c299052e 0xc4c3f149b59322 0x13c44da89b7861e)) (q (w 0x14f42cf49b589fe 0x26ee07082969373 0x26e41d749bd8352 0x106403f83889373) (w 0x24d60408934937f 0x145a4e0c6bf0529 0xbc44c449c389ce 0x2344bb49c585c2))) (q (q (w 0x7fc1b28538938f 0x272e19584189393 0x22f41c4800700fe 0x1ecc42b82d2939b) (w 0x10ec21b82e490af 0x273e01181728877 0x10641b283191111 0x273c2424889882e)) (q (w 0x8c411549cf890e 0x1404349422b849a 0xfcc1f782e48d27 0xe941a086c493a3) (w 0x26fe4df84148d8b 0xb4a4e9c4f505c9 0x37c20b49d58546 0x276615182d493af)))) (q (q (q (w 0x1824edc2c50b45 0x1f4114404d809a 0x1324eec293052e 0x1414235404d9106) (w 0x17242fd819e9107 0x1ae434b85348bf7 0x9324f0c45f13bf 0xd941e949e3843e)) (q (w 0x279e06188dc93cb 0x27a625881870a49 0x4524f5c4f109fe 0xcfc20a49ed8122) (w 0x10e448b49ef868a 0x112c4f789d093e3 0x88414a49f386fe 0x27de1df890293eb))) (q (q (w 0x27e62b3821b0a91 0x27c64e889f313e1 0x245c2cf82bf0889 0x1aa42a249f38ac6) (w 0x27ee00180b08d53 0x12da16dc2db05dd 0xc824fec2e10ada 0xb92190c60b0c8e)) (q (w 0x5c177464792ea 0x169200bc3b9076e 0xb7432142ef8c4e 0x27fe161814892eb) (w 0x1742500c2e10889 0x11da501c1df03c6 0x11d20a8c49b02a2 0x1a742ae4a0585ce))))) (q (q (q (q (w 0x157611783990c76 0x281e1c180ad07a1 0x28261bd85650a89 0x15762c9855d0b19) (w 0x13c44db88a105c9 0x26de04f879e9143 0x89a293c4e10a4d 0x129c4654a0b8466)) (q (w 0x283611282989197 0x14ea10ec21d0a91 0xe144eb4a0f83fe 0x28461ce838a93af) (w 0x284e24283130f85 0x116a50ac6a30af5 0x13dc432466d8cda 0xb8c27c4a1785c6))) (q (q (w 0x160428a82d69433 0x19bc3d1862908b6 0x14563e686b90bb6 0xeda50dc36d0771) (w 0x1f5c14a4a1d86da 0x187630e8284943f 0x83e107860f0c7d 0x100a307c617048d)) (q (w 0x1ec00440cd819a 0x68c14b4a21803e 0x108c3f889d89447 0xa140c881c88fe3) (w 0x127424f8688944b 0x33c06985ce893b 0x28a615582d2944f 0x28ae0e881d50b91)))) (q (q (q (w 0x28b606880d50b99 0xb4a408c4251021 0x7540a24a2f853a 0x8cc14c4a3183a2) (w 0xa844214a33852e 0x154429a48438bb6 0x28de0728296946b 0x151251cc4d10391)) (q (w 0x149251dc3a7073a 0x69414b4a399472 0x28fe1ce8386947b 0x732520c2330b41) (w 0x7c40e541af835e 0x29160b184869487 0xa4a4a3c39d128d 0xcfc1944a478436))) (q (q (w 0xa52524c4df09b2 0x16fc3e64a4b844a 0x76c249894a949b 0x86c2b385469297) (w 0x29462bc858c949f 0xa4a529c163038d 0x220252ac29700fa 0x200c20b4a57868a)) (q (w 0x296e27084c294b3 0xf5252ec2370451 0x89a510c3cf1442 0x297e2a68545046e) (w 0xf5c1e8830b05f1 0x298e1bf854c94c3 0xdfc2a282370a99 0x299e0d9883e94cb)))))))) (q (q (q (q (q (q (q (w 0xdfc53282270a99 0x26ce0d189b294d3 0x1214247818502e5 0xb92536c2f114d7) (w 0x5d41154a6f85e2 0x55c0a7883e94e3 0x167c1a2844494e7 0x117c29a4a758b42)) (q (w 0x25d64ba82ec94ef 0x70253cc6950a71 0x8241214a7b8c12 0x29fe18c84c694fb) (w 0x2a06189830d07a9 0x1062541c5510af9 0x24964928389073e 0xa02437c86f0989))) (q (q (w 0x2212542c201054a 0x117c3b848858296 0x2a2622f8536950f 0x89a545c4af0a45) (w 0xcf411984dd0512 0x2a3627a859d0b3e 0x167c206828909b9 0x166c42f440d8b3a)) (q (w 0x137c2d4841890bf 0x132c20985aa951f 0x16841458a8e8827 0x10242d044cb90be) (w 0x132c26682890b56 0x1aa43ef840d0826 0x15140408a8d13a2 0x238451d85630a8e)))) (q (q (q (w 0x137a204c5630a8e 0x1b2a206c4d9067e 0x132e030841380a6 0x1b2242fc09f0771) (w 0x9ac0a446c9824a 0x1ca406486fa91c3 0x1ccc0648704951b 0x2a462de878c951f)) (q (w 0x1cea549c4130e1d 0x13f426c4a9583b6 0x21c42d344fd881a 0x67c2e6860290e3) (w 0x103c1cf838a833f 0x167c1d48572952f 0x24f43ed4a998b46 0x141c0e447db8a8e))) (q (q (w 0x14ac1a184fa9537 0x119c2434a9d8a4a 0x2a8611c8292953f 0xe1a551c07f0a91) (w 0x140c27c4aa5873e 0x16842cf81ad068a 0x2aa60c181ca954f 0x8c45504aab830e)) (q (w 0x61c0c181c49543 0x2abe1aa8754955b 0x2ac621184250e15 0x1b6a559c83d0a8d) (w 0x1b9a55ac70907da 0x1bda55bc77307da 0x14245304ab9884a 0x2af627885249577))))) (q (q (q (q (w 0x298255fc67708c5 0x22c41954ac18706 0x5ac126432b8836 0x2b162838a489587) (w 0x1dd2563c5050919 0x2b2655886ff0862 0x1dfa565c8750ead 0x2b362a885550d56)) (q (w 0x1b52567c5510f05 0x11a2568c6d90aa2 0x1c72569c4ff0a02 0xd1427c4ad588be) (w 0x16842cf81a515af 0x2b6e11d8aa115b3 0x72a56ec2bd0525 0x6945624adf82c2))) (q (q (w 0x1f1e28387c6958b 0x218a4a6c54f1299 0x2a8c5254ae1834a 0x167c56b85a09547) (w 0x2b6e15a8ada95af 0x2b8e1e880210161 0x712572c16f0395 0x72a573c1e902c2)) (q (w 0x200c2224ae9803e 0x2bae1d4897f0682 0xd861b082df06c5 0xd7a1b1c5bf1291) (w 0x124c28c4aed85c6 0x28de15f8a3695df 0x25ee278897b10b1 0x2bae2cf8aeb0b45)))) (q (q (q (w 0x2bc625185010a49 0x12e2579c04501d5 0x2bd6294852d0a02 0x2bde2b782bd0b3d) (w 0x14b231ac5bf0c69 0xd343da4af9830e 0x10c55180ec95f7 0xb92551c293052a)) (q (w 0x39420b4afd86b6 0x2c0616385a095ff 0x121a581c1990985 0x62c0e54b058956) (w 0x168a583c163090e 0x16dc3c94b09883a 0x4cc1b14b0b8b62 0x117c3de836e961b))) (q (q (w 0xf7c1f086f08f7b 0x1d9c1f686e4961f 0xf843a64b0f961e 0x16aa589c6e31623) (w 0xc344804b158a12 0x6440e24b17879e 0x2c6e28385aa9633 0x2c760c581850395)) (q (w 0x5224f6c11913d9 0x58c0a44b1f84c2 0x522591c4691643 0x7cc0a44b2583ea) (w 0x18fc02a85ce964f 0x15c62b882e49653 0x2a5a1e0c3c1128d 0x112c3ca494780fe)))))) (q (q (q (q (q (w 0x268627f89a08f2b 0x24ca40bc507102d 0x49c36449338a02 0x232e28088ca8d93) (w 0x187a4ecc5b313b1 0x16bc388461f8b5a 0x294e2848a528e23 0x2b0a54bc4ff1579)) (q (w 0xfc40444abd815e 0xfc62d68a288113 0x260a55dc5a91575 0x16d43e04ac38b7e) (w 0x22d62d688b48f83 0x19b2514c5b31451 0x154c566466d8b6e 0x2cae2d68668959b))) (q (q (w 0x2d605a8005016d 0x22205bc5bb0929 0x16d44c34089887e 0x261e00389b2892b) (w 0x264a4d9c5bd0f95 0x16fc3f849938a0a 0x25e62d989788fe3 0x13b24a5c5bd1295)) (q (w 0x177c02c44ed8b6a 0x15d42a34b2d8b8e 0x5ac1154b2f927a 0xc00280ea9663) (w 0x2cce20e841681d7 0x52259ac45f08ed 0xb7c27d424f849e 0x2cde28185aa89f7)))) (q (q (q (w 0x72c59cc15f0291 0x93e12a824e9677 0x20a259ec2f907a9 0x2cfe281816d02be) (w 0x13ec25c4b418396 0x13ee03f854c8973 0x2d0e24389a90975 0x2d163bf84930f25)) (q (w 0x136426b80470355 0xd9e174836689b3 0x1e3e3bd84930f1d 0x2d1e3bb84930f09) (w 0x1da25a4c2c90b41 0x3b25a5c7650aa2 0x37414a4b4d80ee 0x2d4603b8294969f))) (q (q (w 0xa4a3edc2210fb5 0x5225a9c4c30322 0x15443c44b55842a 0x17cc3114b578f1a) (w 0xa5c02280ec8be7 0x124c2be462394aa 0x2d6e40481c896b3 0x151254dc1a51535)) (q (w 0xdfc0104b5d86fe 0x31c06285ce96bf 0x31e0728418818b 0xa4615d82150521) (w 0x220e26d888309b9 0xa625b0c2210525 0x280c31f4b6380ee 0xf5c185887c96cb))))) (q (q (q (q (w 0x103c1c3487d87a2 0x2a6450c857296cf 0xbd42464a1995ae 0x28625b4c469107a) (w 0x3841484b6b8476 0x137e28384de8523 0x106a25cc4b91539 0xd945994b6d8632)) (q (w 0x16b4475861e9667 0x100c4a685908c3f 0x176c33186ad129b 0xf7c45b4b6f8f9a) (w 0xf8c04a87b096e3 0x2dce10482448f63 0x94c5bac25b0291 0x2de615e829496ef))) (q (q (w 0x21ea489c91311a9 0x5225bdc043008e 0x93411c8b7d8306 0x2e06225874e96ff) (w 0x2e0e3a881550e2d 0x2e1606b80c90dfd 0xa4a5c3c501139d 0x13fc4264b898572)) (q (w 0x2e2e15c859e909b 0x104a5c3c4a3170d 0x2443724b8d8276 0x16dc3da46e5813e) (w 0x16dc1f688b6971f 0x1b025c9c6ef1723 0x1ee2095c12d0256 0x32c37b412d8b6e)))) (q (q (q (w 0x1b740498718972b 0x24437446e58dca 0xc64262471982aa 0x29ec2d34b9789c2) (w 0x1c8c0aa877c94f7 0x22c443e84169733 0x1e525cdc44b06fe 0x1e525cec30d0626)) (q (w 0xdba187c309061e 0x27c1234b9f8b5e 0x70401b8a669743 0x11dc2a7889894cf) (w 0x174c33c857d0486 0x86c4cc48998f46 0x2e960ed82d49747 0x1d12213c5eb084d))) (q (q (w 0x7f20ecc1d903ba 0x16e43c541dd830e 0x138c5814ba78b7a 0x17c0c481fc9753) (w 0x7b416c418980c6 0x2eae13188e083fb 0xf425d6c2210a91 0x13540d64baf80f2)) (q (w 0x52c5a14bb1907a 0x2ed6214863a9767 0x270a4a1c2ab1285 0xfa431d49c3869e) (w 0x280c34f4bb787ca 0x15f41f2822f0abe 0x18fa5dcc2d30b02 0x2ed25ddc42d0852))))))) (q (q (q (q (q (q (w 0x19d42314bb5885a 0x704008815c88c7 0x5600a815a8023 0x220adca5108a9) (w 0x64453f415d81ba 0x29fe56f800894a3 0x1a225dec6810985 0x1062344c3e507d2)) (q (w 0xa12528c29914a2 0x34c2e04bbf91fa 0x2c160b18b049783 0x2f0e2718bbd173d) (w 0x5225e2c2630291 0x49c4b24bc783d6 0x2f2e0e781c89793 0x2f362a6893d070d))) (q (q (w 0x2536403881d1299 0x28925e7c1630395 0xc0c19048fd91fa 0x28960a581c48643) (w 0x267a5e8c09b0b81 0x21cc20141ed83da 0x2f4e2538a96933f 0x146c22c84e11611)) (q (w 0x18bc31888310cde 0x26364c685488c5f 0x2d92584c4930cd1 0x16e44a44bd5869e) (w 0x2f66188880297af 0x332591cb230395 0x16fc3594bdb884a 0x15861ca856097bb)))) (q (q (q (w 0x16822fbc5f70b91 0x8244964bdf8ac6 0x2f8e2818aaa97c3 0x12825f2c5b516b1) (w 0x128623b847b0602 0x14a4417834505c9 0x2fa60a6824297cf 0x2f025f5c1130491)) (q (w 0x54c0a685c9019e 0xa045428beb054e 0x169c2ec861711fe 0x54e04b8bd0829b) (w 0x91a140c19910e1 0x158429d4871811a 0x155429b45618a6e 0x2a1633a814508c2))) (q (q (w 0x2f0602b80550b99 0x14a25e8c081044d 0x2f9a5f6c4f109fe 0x2f040a24be7874a) (w 0x2b1c236848a97df 0x108c06b894c958f 0x2fc62df8bc8929b 0x25325f9cbb51461)) (q (w 0x2bf23fec0d70ffa 0x7dc0a4435986b2 0x2bf62df8964929b 0x167a5e1c45f1785) (w 0xb5a5fac23b0472 0x63c4884bb99772 0x1f2e49b87ca9223 0x157a10bc2171331))))) (q (q (q (q (w 0xe662be85810732 0x13ba2afc98109dd 0xd6c29549378666 0x76c5ee4981894a) (w 0x23a433f84c69333 0x23f25fcc45f17ef 0x2f0451848fd839e 0x18a447e82d497f7)) (q (w 0x24e410948fd8bb6 0x16e02d82d68427 0x24e63c984230ee5 0x2ff63c986410ee5) (w 0x1d625ffc1e50d65 0x68c0044c0187be 0x26ee0d189ba9807 0x19025bfcb7f0529))) (q (q (w 0x9640a44c0587be 0x36a604c251180f 0x28c206dc5c70bce 0x2ed40a245e78b9a) (w 0x30360e5870e9817 0x303e0e7814b037e 0xac2109c06f0425 0x108c2c842b18be6)) (q (w 0x30461578afc8be7 0xb2a609cc030e1d 0x10c43ad4c15842a 0x2abc3654c178df6) (w 0x306e2518a9c9833 0x123260ec8090e1d 0x3e414a4c1f8956 0x9645aa4c2181fe)))) (q (q (q (w 0x309601288fa9847 0x115c613c4230e9d 0x257e211895e9853 0x72a1aec35d00c1) (w 0x1aa2615c15f030e 0xecc20146a98ac6 0x158c35b43b38cc6 0x1540a9860a985b)) (q (w 0x100c2028391065e 0x1ed445b881d0606 0x32c21288dd11d2 0xcbc02b8b28985f) (w 0x100c20283710722 0x1ed445b881d0606 0x2ca6065842511d2 0x238a618c7830e06))) (q (q (w 0x303c16b48e387be 0x2372619c5a90c66 0xece45b87cd0766 0x30d615e823b0b3d) (w 0x30de2d1840b0529 0x16a425881f70a49 0x1ecc43088b69873 0x30ee259852a90c3)) (q (w 0x134e02384d31339 0x1cea4cec32709b5 0x30f6339863305aa 0x10ae217842b0c7d) (w 0xeca217c2af0c3d 0x2a3446e43b381ae 0x31060ff892c987f 0x2efa4cdc2fd1335)))))) (q (q (q (q (q (w 0x6f45df4c438332 0x311606b82a312f2 0x311e3aa8bed0ea5 0x6e2624c1810a49) (w 0x6e62c68591066e 0x2e82625c21b12a1 0x16fc2d38ba18c2e 0x49c2df85a71866)) (q (w 0x28ac0a982469867 0xaac30b81bf189b 0x16fc4b285a71292 0x1012627c055024e) (w 0x1ed440e8c51865e 0x1c5a629c42111d2 0x1bf2619c74d1866 0x31563b2875d1652))) (q (q (w 0x315e001800501d9 0x31660a48b5516f1 0x316e07480e70011 0x522619cc091865) (w 0x35c3894c5d857a 0x416025810498bf 0x318604382c7020d 0x90a631c12706c5)) (q (w 0x6fc632c2b1045a 0x7446178bc9189e 0x185c093894903aa 0x2f2613b85bf0b4e) (w 0x2e045e48c090e2d 0xb5a5e4cc330e1e 0x237431981531456 0x15409385bf0b4e)))) (q (q (q (w 0x35c38b870f053a 0x2f245c0872917e2 0x9743ac4c2f9866 0x2edc4304c2f985e) (w 0x1d6c6318a3118a6 0x35c14d81270b7e 0xa8c14e870f1702 0x30cc5e48c2f0e52)) (q (w 0x16e43e5486197e2 0x2d3e10f8b4e976f 0xa4a5e4c5b31889 0x63c4864c2f89a2) (w 0x16a4524490d8b52 0x30ce10d82949493 0x31163a984e30ea9 0x210a627c2bb0291))) (q (q (w 0x18fa097c5bf025e 0x1db2421c421083e 0x1f7a631c7870846 0x319e2a285470102) (w 0x2f462a28bd10a8d 0x1cea3f4c7e90df1 0x7fc46b486190c2 0x103647d840c98d3)) (q (w 0x44c2e78c530c7d 0x31ae02a80570222 0x88439381990d21 0xd9c1dd469183fe) (w 0x12642c043678772 0x22dc2e7841f0c7e 0x1541b381110132 0x176c35183df00ae))))) (q (q (q (q (w 0x3142088c6b90cb2 0x108445b8455021e 0x23a4335881d0222 0x1be2088c3df0bb6) (w 0x66448c4367823a 0x314621286f89233 0x31b606a831d080d 0x2cd2637c18b0291)) (q (w 0x47437d4c7182aa 0x31d60c889dc98e7 0x1d3263bc3df0f65 0x2d643c24b819702) (w 0x1d6263cc7770f02 0x4943614c7b8b6e 0xb0c56b4c7d823a 0x32060fc8a9298ff))) (q (q (w 0x1e3211ec23d0a8d 0x1d32641c5bb0b62 0x4744624c858156 0x21863fa8860990f) (w 0x30fa1bac64f06e9 0xc9c0044c3f98e6 0x322e2b58ad69913 0x323614a880f01d9)) (q (w 0x323e09381210dc1 0x1b6a648c5a9121d 0x1d62649c121023a 0x1cda64ac6e307da) (w 0x1cda64bc77301ae 0x325422b4c9987da 0x3276127873a9937 0x4ac36d81310d85)))) (q (q (q (w 0x1bcc1f687928257 0x1b0e56488b68263 0x2ada64ccc990dbd 0x1d6a64fcb0f0896) (w 0x4c2650c4570846 0x32866508c9b0846 0x326a651c0cb0df5 0x4843604ca58f6e)) (q (w 0x31143ad4ca7824a 0x1d6c62285929953 0x1d9c5a585909957 0x143c2bd47678ed2) (w 0x32b635c87a311ea 0x283445984d512b1 0x2cc00387d900ee 0x124c3d1858092b3))) (q (q (w 0x13c426c45818d72 0x28ec49144d989fe 0x1ca43cf874e941b 0x1dd455b8c28995f) (w 0x4ec0314c299942 0x1ce406b87749943 0x32646438ab49963 0x32ce1a08442990f)) (q (w 0x1e2265ac2e307f1 0x1e1a65bc78d116a 0x29c265cc7390332 0x32ee3ec822b0046) (w 0x1e2a65ecacb0f65 0x305c45b4cb7996e 0x2b4c10b8148997f 0x27045c44cc18b56))))))))) (q (q (q (q (q (q (q (q (w 0x59c0a449c18572 0x1ca406b874e9987 0x11fc4cb83f8998b 0x331e1e883d70616) (w 0xfe2664c5f1195d 0xc2e1e883d70616 0x2a7255ccab90e59 0x1152665c1f5094e)) (q (w 0x32b63e6866f195a 0x2b3a666c0d70505 0xaa46214acf89c6 0x23143cf86fe8553) (w 0x222622f8888999f 0x1252668c4e311e9 0x1c443b74cd38862 0x2d7e2258b5e99ab))) (q (q (w 0x26020ecc1bb03b1 0x16a461549818a02 0x2d4603c8b509857 0x270a489c2151225) (w 0x142440d49c38b5e 0x2bbe2da8aee9037 0x257a66bc5a90395 0x16dc0ad495f8b62)) (q (w 0x18be2dd862e82b7 0x197a2f9c5b10be5 0x16c43fe465f8b5e 0x2ca608e8b288ffb) (w 0x1eaa576c2e115d9 0x33663aa87511596 0xe241cf82e31395 0x251c43e43898656)))) (q (q (q (w 0x207434a8400928f 0x10541118af28803 0x2d124e5c54d082e 0x2bfa66dc7bf116a) (w 0x6ec2854cdd86ca 0x57c283881499bf 0x5b42848b42902b 0x1cae1ef872a9687)) (q (w 0x336e3df8cdb0f1d 0x13f628381a509f9 0x32da25cc4b91051 0x20f43ed482999b6) (w 0x1ce447886f6996f 0x33861ef876899b7 0x25d2671c5810efd 0x1eea00cc4770032))) (q (q (w 0xdfc20a414f829e 0xce619c82e492eb 0x248a4bbc3d912ed 0x272e1bf89cb1152) (w 0x1d8e3c583df0ec5 0x1d42395c72b0e6d 0x52c3cd4ce58b02 0x221423d4ce785ce)) (q (w 0xf541b282e70a76 0x494224488587a2 0x33ae22f888499d3 0x1bbc541c4931505) (w 0x1e64098879d0d46 0x33b641485db07da 0x2b42a483a70615 0x33be1c18a070446))))) (q (q (q (q (w 0x702409c0ad1025 0x2c3c4144a95952a 0x11a44898b2e9053 0x226a489c22111ca) (w 0x32dc4ac8cf182ea 0x2b0a414c8290b56 0x1ca43ad86e30546 0x25662ed86290e76)) (q (w 0x2232414c24f1052 0x244a679c21f015a 0x2234046800913ce 0x8846478cb719de) (w 0x20a41278ced0b56 0x20a412789589053 0x5d60ba89e29053 0x25662ed86a319b1))) (q (q (w 0x1aca0bac0a302e9 0x2eec5da89431462 0x272444649e3916e 0x15444e4c0ab07a2) (w 0x33663a587470e7a 0xf6466c81db0fa9 0x1a542ed870f07be 0x250c31f4ced91d2)) (q (w 0x2d1424f84e70c3e 0x76c28e851b0f1e 0xf7c1ec8cd88a37 0x1144229851a8a3b) (w 0x1c3c1f483e519da 0x1a5428e85db0d1e 0x1d8a28dc24f11d2 0x146c5ab87891392)))) (q (q (q (w 0xf6441488e90d2a 0x2a0c3a3451b92b2 0x2bba4e4c7410e96 0x2b3c4e1877b16ca) (w 0xfa41f285790aa2 0x1e3e3c78b2a9507 0x31e45018bbb0929 0xfc4541878f05ae)) (q (w 0x1a8c347862907d2 0x33aa24ac5db0d5a 0x33843c3878f8156 0x272424a877f0f22) (w 0x1a8c1ec824f1636 0x19e447486950bb6 0x49c4e444958d72 0x93c24a85db0d46))) (q (q (w 0x1e041b289e0892b 0x1d8c58d80ab07a2 0x12543bc8b570f12 0x20a44ac83d90a36) (w 0x244c07086f8892b 0x146e0938009023a 0x244c07080e90d85 0x146c64283df0012)) (q (w 0x16ac65b8cf102ea 0x5d6414824f092a 0x146e0ed85db0fa9 0x154416982a30e69) (w 0x934040822a8ec7 0x25662c087408f13 0x78c0ef83f11815 0x4b44bc862906a6)))))) (q (q (q (q (q (w 0x338c39485db116e 0x93c0ba8959024e 0x4dc024806292b3 0x73c4eb80091832) (w 0x10741a687050ede 0x4b4478864112f2 0x1e343998127116e 0x20a412789590e8a)) (q (w 0x17024acc49502ea 0x100c305815701b2 0x19ec33189c30f36 0xcc21187cd1062) (w 0x2439f8493173e 0x3663a0874b0e4e 0x1c3c06c81270a35 0xd9450383e907ca))) (q (q (w 0xf441bf83d505ce 0xf641ef874d0156 0x20a40ba849512b2 0x280c16b40d9849e) (w 0xfc424989c30c7e 0xa8c211871082af 0x20c6397876b0eee 0x1ab4418812702ad)) (q (w 0xf942ed86290d1e 0x2c6c39d875b07d2 0x2ac1e8837f01b2 0x25641ec83df0e9a) (w 0x93c4148175092a 0x6dc199814e81b3 0x156c2c984790c7a 0x18a435686790af2)))) (q (q (q (w 0x22ec2ed86b912be 0x1de41f483e50e1e 0x53e21187330546 0x15e42c984bf08e9) (w 0x1ae44af86ad0cf2 0x2c6c3c088bb0bb6 0x1dbc1518423029e 0x1d143c687790e66)) (q (w 0xd941bf82e701b2 0x1d3405583d107aa 0x12544ac83d907be 0x366127882902ea) (w 0x23545e685990831 0xa5414c8469008e 0x2d3c004414f91ca 0x5220abc2bf1376))) (q (q (w 0x2d8415e8175955a 0x8840a744798346 0x2ca4377414f800e 0x1dea24ac6db0dce) (w 0x18f6380876b1652 0x20a614a821f0011 0x1daa418c25918b1 0x1cea4acc72f11de)) (q (w 0x12fc27649c3824e 0x101c201844f0a2e 0x27261f483e50926 0xf641ef83d10e99) (w 0x1cec28d870e9507 0x93c39d8127049e 0x2ab61dc874c8a37 0x71228dc51b0ea9))))) (q (q (q (q (w 0x259439d4acf932a 0x93c0d182970536 0x107c2ee860a9653 0x22dc224805906a6) (w 0x11262ed866b025a 0x1dac224800f12b1 0x1126096834f0b02 0x177604680ab190d)) (q (w 0x2ac64c879f156d 0x14bc5dc4b45811a 0x124c3cd814b0456 0x280c14e8282969f) (w 0x18fc2e087d500d6 0x35c0078c530c16 0x2d3c397876b12b2 0x1d345a283d505ce))) (q (q (w 0xf641ef83e507d2 0x18a401980070892 0x1f342eb85db0d46 0x1ae433c85a70bb2) (w 0x1bbc22f88c68893 0xc9c1b2837f0dd6 0x237420c84170632 0x2ac2ee8c99087a)) (q (w 0x19fc3e685d7011a 0x2d3a463c8e90d2a 0x161c46383d505ce 0x176c3518629000e) (w 0xfb41ec86b90cf2 0x33943a883df0e9a 0x93c39d85870892 0x146c06c8b290376)))) (q (q (q (w 0x1a8c33c8b4e8893 0x2ca62ed86b90c52 0x1f1c44d8a870ed9 0x1e6c483814b1392) (w 0xf441ea836505ce 0xf641ef89690e9a 0x1a3c33186790b02 0x1d442ed87cd0d72)) (q (w 0x1f1e061858701d2 0x25a41ea82e71651 0x16041ec83df0e9a 0x93c3e3873b0ea2) (w 0x1c28d80d90b0e 0x152206cc4490186 0xa6c169444986f6 0x18a439d88290f8f))) (q (q (w 0x1e224e4c24f0bb6 0x281c54183d519ce 0xf7c3a68009015a 0x1ae433c858107b2) (w 0x3644e487898ea2 0x69410f82989393 0x2a1e628873e940f 0x17840504b29916e)) (q (w 0x314c46e860b001e 0xfa41e880a18eba 0xf641ef83ed07ca 0x1d7a2f0c23f0b02) (w 0x2aec2d54b4f96e2 0x1dac3808425169e 0x30c07380dd0bc2 0x2403f807700ce))))))) (q (q (q (q (q (q (w 0x1e244e4851b01b2 0x49c1b3406781b2 0xd9e21e841681b3 0x270a28dc1270e81) (w 0x19e03385e1849e 0x316414d815f159d 0x1aaa3c4c1a3052e 0x2b0c51787bf053e)) (q (w 0x16a4e4c5db0c52 0x1d5202dc5db0c52 0x19c2033c75900ce 0x21ca55dc5db0c52) (w 0x25dc2014acf80da 0x25de3e68663116e 0x25da5a7c14f1225 0x22325abc8dd011a))) (q (q (w 0x42a5b2c07700fa 0xe7459e410b875a 0x15ca1cec38b05c2 0x109437d410b8216) (w 0x31541ef88b7075b 0xa6460a8296967b 0x1c3a5b8c1a9109a 0x238c37c4b3d967a)) (q (w 0x1e2456448e38e7a 0x20e43c48ce0973f 0x2e7c45b83df0dfa 0x93c59e88e30bb6) (w 0xba44214839969e 0x26450e84570b9e 0x1cf41ef8a1b013a 0x19bc32d87410e8e)))) (q (q (q (w 0x26417486369087 0x238e50d8a1d013a 0x27404c82fd0c6d 0x4443bd8a1b143a) (w 0x108420f812d0cb6 0x1dee3e6866f08ae 0x168c52dc19114b5 0x1da422f82bf052e)) (q (w 0x1dec3af87650ec2 0x19bc22b8641083a 0x1dee474867f0f9a 0x14dc1b88337041d) (w 0x2d2c155840111ea 0x1a5c474876719c2 0x1d942ed86ad0d72 0x51c52d8a98841f))) (q (q (w 0x100662c82bf052e 0x3384211820f0ca5 0x1d943b0845f0802 0xf7c1f283e90ebe) (w 0x23a433f88430ef6 0x9dc11f870f0f9a 0x1a6451a477b8066 0x210c1b6845f0e96)) (q (w 0x1d1c39e874302ae 0x1e243c841578e82 0x210e3c4877e8d33 0x210c47187890ed1) (w 0x190420f84210d32 0x1f3432d8033116e 0x2d2c27088f68d33 0x1e240e58b3f19c2))))) (q (q (q (q (w 0x140c34c83df178e 0x1dec0d1829102ae 0x2d3c0198067049e 0x18e09b80628067) (w 0x1d9a0abc6410eb5 0x55c1ef8ce10846 0x213414d85db0d5a 0x20e401981a9137a)) (q (w 0x1d3c5a7846b00ce 0x12543c787068067 0x2d5c1ec83ed0196 0x19e434b83ad116e) (w 0x1c3c35c863d1862 0x10945cf86f882af 0x1c1c3c78702875b 0xfb406586db0e02))) (q (q (w 0xeb445b8b5707b2 0x2dc435c86790d2e 0x93c5b8815708d6 0xeb6235803300ce) (w 0x1d6a24ac45f0801 0x23a433f845f0802 0x51c08585a08803 0x42e62c82bf0092)) (q (w 0x51e20e8c630da2 0x18f63c8810b0da9 0x10043bf810b0d9d 0x107402981470c7a) (w 0x42e38788b70c82 0x117c44280ab1929 0xf6435c86970cf2 0x1ed42a881b8828f)))) (q (q (q (w 0x14340a38c630f0e 0xfa41f285db0d5a 0x1b4403186ea828f 0x2a6428f8521092a) (w 0xa5c14a803f042a 0x19fc0a382bf0b56 0x18e02983ed11d2 0x51e0558c231119)) (q (w 0x51c3cc44018dde 0x42c1f6840100c6 0xeb401980670e1e 0x1d0c3c786e08067) (w 0x732031c7410e8e 0xa4403385031672 0xce1d680330346 0x42e1f6851d0dc1))) (q (q (w 0xca016c02d00c1 0x2372019c0671206 0x68c678808d1946 0x244c14a8299057e) (w 0xce3a780330442 0x1dd437f8ac9085d 0x1d8422f820e80c3 0xf7c1f283e90ebe)) (q (w 0x51e56488b70f6a 0x83e004821f125d 0x83a148ccf30011 0x2cdc03389030066) (w 0x281c004403380ce 0x1d1c45a874a841f 0xb5c0da82d2875b 0x18a42108791159a)))))) (q (q (q (q (q (w 0x22dc32087bf0f66 0x33221d6c3ad0bb6 0x2344ac4401811a 0xe761ce8a60885f) (w 0x1b6224ac90300cd 0x1904096874b00b6 0x1476348874280b7 0x1d4438781110e99)) (q (w 0x148648c87868a3f 0x23fc14d83fd10dd 0xa0620e81990502 0x2ac44681ff0a41) (w 0x107c3a589c90de6 0xa043a943fd8842 0x100444681ff0c7b 0x190445b872907fa))) (q (q (w 0x23a433f85a70bb2 0xff612780330e1e 0xc6c31d8a3105ad 0x176c31483f11176) (w 0x100606b89768637 0x176420084230a41 0x18f420046918b4e 0x22340ff87290d22)) (q (w 0x1f342eb851f168a 0xcc38788e90cfe 0x22340ff82808803 0x1cbc3bb842f0efe) (w 0x100432088b707fa 0x1c3c474867f0a3e 0x24ec17240338066 0x23bc0358c6a8503)))) (q (q (q (w 0xff62d385d90a42 0x14ac200c94d0825 0xf543ee82811502 0x2cdc019428187b2) (w 0x23243f1403380ce 0x1e8c20e834d10b2 0x10be35c88b7025a 0x1532019c4950065)) (q (w 0x147e00482230fb2 0xfc430f83e917e5 0x18a415188b512f2 0x18e44cd45218bb6) (w 0xfc40ea8a3113c6 0x1ee445b89790852 0x196c2ed862907be 0x153c63b46398f9a))) (q (q (w 0x259414d85a10c7b 0x22dc20e86390eea 0x1a461ef852f0e5a 0x1a4434ccb370e1d) (w 0x215a348c73f0e9a 0x2752368c5db0c52 0x1d3a383c5db0c52 0x240c3a140338066)) (q (w 0x11c00389248ecf 0x1dde51188288ed3 0x277c37c841d19b9 0x117c3bdc8f1116e) (w 0x93c3a387410e86 0xd9423883b68f13 0x1a8c32d8aff0af6 0x1f343bd86f9083a))))) (q (q (q (q (w 0x1cf447888b70bb6 0x13fc4d187470aa2 0x1d0401980670f12 0x1dee12787470aa2) (w 0x240c3a089e10e85 0x1b8405583d106ca 0xf641ef83ed0e7a 0x1d1c3a585510ef6)) (q (w 0xa5a3bdc067049e 0x243c4c04712da 0x107420b8419126a 0x26540e4478f916e) (w 0x1c49280471073 0x124429348438a06 0x21e2293c57b0b1e 0x1e0c00484c5043e))) (q (q (w 0x73c29385510b12 0xd3435186ad0cfe 0x1ee42ed88e90d66 0x1dec20c8319116e) (w 0x1ddc14d80670a06 0x29422c4c8e70066 0x87c22f841d0cfe 0x1e443c388b711d2)) (q (w 0x210c2c480090efe 0x19c3c787770536 0xa5a2c4c77b0066 0x149a3b4c8290ed2) (w 0x1a8c35681cf1596 0x1ee42ed86b3069a 0x1da414d875b09fe 0x1dec01980670b12)))) (q (q (q (w 0x10743c484188a4f 0x1dec0198291116e 0x68c41c45898a4e 0x105c1c080090f07) (w 0x1ddc14d88b7083a 0xcc03385890a06 0x1aca293c5270ef6 0xfc414d859117e6)) (q (w 0xf7c67087691696 0x176c356862907d2 0xb60fb802c8b13 0x1b560a486d51726) (w 0x524568802d0261 0x14c36a85390b86 0xd9420e87b5069a 0x7fc10a841b0832))) (q (q (w 0xa5c14a8047007e 0x149c35c869700ce 0x162414887c70066 0xcc38785db0c52) (w 0x277a016c5270ef6 0x187c22f841d12ae 0x1d7c3b28b4b0ec2 0x140c3c1403f99c2)) (q (w 0x19e434b88848b13 0x162400446d588be 0x1ddc14d803f1026 0x1dec0198067005a) (w 0xfe29383df07b2 0x83c0d2832709bd 0xcc235803f005a 0x19fc4448742805b)))))))) (q (q (q (q (q (q (q (w 0x23a4217841d0d2e 0x1d043a388b70d72 0x14ec22f8c46807f 0xa640ff87510eae) (w 0x1acc0e78365008e 0x2402382970536 0x1a5c20b8419126a 0x1ee435c841d069a)) (q (w 0xb401f850d116e 0x10bc12780670066 0x1ae2107c02d00ce 0x1b843b380ab0daa) (w 0xf643a087470e7a 0x137e4b68768885f 0x14ec22f82590dd5 0x1f1c14a81ff16aa))) (q (q (w 0x1ae434b85db0c52 0x149c41887988a4f 0xfb420d83650eae 0x1f1c14b45279206) (w 0x176c3148527008e 0xfb421784df0522 0xcc127820f07be 0x2f62016c067005a)) (q (w 0x2cdc016420f8b36 0xe04004402d80ce 0x1d0c1db83270e9a 0xd944ef845f08e2) (w 0x15ec20e84170832 0x176c3518551116e 0x1d2c08587cd0cb6 0x1d0435c86970e8e)))) (q (q (q (w 0x27641f88bf28217 0x1cc21c0c72f0efe 0xa8c397873514ee 0x28121dbc7630b22) (w 0x2ac4ef83d50af2 0x1e443c386f308be 0xd9420e83b70efe 0x18a41ec841b0832)) (q (w 0x1a5c33c85db0d5a 0x1484398442f8d72 0x1cd226fc53508be 0x137c1c045218e0e) (w 0xfa43b183b70a42 0x1a5c2ed86ad0c52 0x21b43c343818d72 0xede3bf87911972))) (q (q (w 0x2ac30f82a31931 0xd9420b8a83083a 0xc641db85210702 0xfb4474867f085e) (w 0x106a1dbc3df0e9a 0xf7c3a688131912 0x1d8c2c6442f87b2 0x10743ad86ad0c52)) (q (w 0x13fc26b841909c2 0xedc00483270bb6 0xf641ef874d1026 0x42c387846b197a) (w 0x93c0338033005a 0x1ca2085c067166e 0x11c0e481cf12f2 0x1f6453840478a06))))) (q (q (q (q (w 0x137e11b8a40876f 0x148645b841d0da1 0x19c0858033007e 0x231c3cc403f849e) (w 0x204c0048a710156 0x10f42ee452787b2 0xf7c3a684171506 0xfb4293874c8a6b)) (q (w 0x42c016803f07be 0xb60338b370066 0x1ca201fc9130011 0xfec3ad873b0c72) (w 0x1cea085c70f0e9a 0xfc004875b008e 0xfc085824f00ce 0x105c20c838506fe))) (q (q (w 0xcc016852f049e 0xe1444a8bac808f 0xfe110803f052a 0x177423484371245) (w 0x1d341bf83d1085e 0x1f341ec83df0bae 0xcc016803f116e 0x53a01fc047083a)) (q (w 0x2274481892f16f6 0x1b4439d40478442 0xdfc3a683df049e 0xcc016803f082e) (w 0x1d341bf85348217 0x1f3445b85d707be 0x19c023810b083a 0x2cdc019802d007e)))) (q (q (q (w 0xc418b402d80ce 0x25a41e840318966 0x22dc1ec83df18aa 0x30c0708ac90e1e) (w 0x2406e86c28067 0x1d740a38764807f 0xfc1ef87f30e7a 0xb4127823f0522)) (q (w 0x1843b8403f84ee 0xcc1c681570e7e 0x93c01f800701c2 0x2d143a64033805a) (w 0x1dd201fc3df1506 0x11e1d68771116a 0xfc3a68b45076d 0x1f342eb804707be))) (q (q (w 0x19c59b824f0066 0x11e320874a8067 0x1be2030c0e90011 0x1c0a085c74b0862) (w 0x2efc0cc8cb911e2 0x336c45b810b104e 0x53e0718cbe828f 0x22dc085882711f9)) (q (w 0x51c387850319b6 0x30c0a7800901be 0xaa437c410b98b6 0x55e393874b0e86) (w 0x1ce465c8827177d 0xb5a0abc1570702 0x18c148c1c9039e 0xd940ab870f0a06)))))) (q (q (q (q (q (w 0x18a433c86971506 0x30c2ed86b912d2 0xf7c3a683ed07b2 0x24071824f0086) (w 0xf641ef874d1026 0x93c0198c5b0216 0xce24a802d00ce 0x2ca2031c9690739)) (q (w 0x24070810b8a42 0x55e019802d049e 0x55c06e824f0215 0x100a019c033005a) (w 0x109446e866300da 0x1d7437e87cd0142 0x2407080630143 0xf7c01680c3047e))) (q (q (w 0xcc1f483e507da 0x3741e880a080c7 0x8fc031807700fe 0xf7c1ec802d0186) (w 0xcc1f483e507da 0x2232019c02d18b6 0x25a453840638a06 0xb22050cb370186)) (q (w 0x2d9405040dd8472 0x19c59b8033005a 0xc40fd852c8067 0x2861a582e50966) (w 0xd34085cc950f71 0x2ac1e083cb0142 0x11e42cb80630292 0x1aec44a8b2f0b56)))) (q (q (q (w 0x11401e804316c2 0x24f403f83870012 0x93c11088b311aa 0x11a4019802d00ce) (w 0x446088877e8143 0x2f340abc6d10a39 0x107432084690222 0xf7c3878691116e)) (q (w 0x18f42a541118e9a 0x11a4088807d00fe 0x19c1278b370e9a 0x4460508033005a) (w 0x4dc02f80bd0219 0xa1402d86f30536 0x32e420e841f1392 0xd3401e87390efe))) (q (q (w 0x22dc0a380470bb2 0x1ee462980090c82 0x11e38780c30b4e 0x10744b481571119) (w 0x11c38780c3116e 0x93c01680a10e9e 0xff439c40478066 0x189c42a892c80b7)) (q (w 0xfc031872903fe 0x108c02d8067083a 0x169c3e28b4512ee 0xfa401680c30222) (w 0x284387874f07ca 0x108c02d82170502 0xfc5a2837b12ee 0x30c03385a70f8a))))) (q (q (q (q (w 0x1d3c0888469005a 0xf94050870f0066 0x147a01fc04707d2 0x11a4019803f000e) (w 0x13ea01fc067166e 0x184016404780fa 0x53c004405b807e 0x189c5a4406187be)) (q (w 0xd941dc808d00c6 0x2402280e3082a 0x1ae445b8659083a 0xfc030821707be) (w 0xcc1278067005a 0x16c3a685ab08d2 0x2ad409786e080b7 0x73c45b83ed1932))) (q (q (w 0x2e74187852d0156 0x10e4401859510fa 0x38c20a89cb083a 0x2d744598009008a) (w 0x19c127805b06fe 0xcc234803f008e 0xb62f08495005a 0x1aaa019c8a90885)) (q (w 0x156422a88d1065e 0x1efc335881d0ab6 0x108c2ed88e90f66 0x16e0168758807f) (w 0x18630d82a30ff9 0x1bda031c83b0395 0x15a422440a1855e 0x38e1c1854c817b)))) (q (q (q (w 0xc9420a41118446 0x24457895a825f 0x4bc45e414788da 0xcf41a284d6825f) (w 0x55e5c28284829f 0x1e520fdc2af0e21 0x222c2a3421794de 0xea42a542239156)) (q (w 0x255c2e14281873e 0xaa627883ae850b 0xc3e2da85ad0f19 0x1e2a192ccd50ed9) (w 0x72a1a5c5ad0b5e 0x35c20143818906 0xe363cf85eb070b 0x32ca1cec68d0709))) (q (q (w 0x49c3a143ad95da 0x1be408c86e0876f 0xf0608f86da8233 0x1e5a1e5cc4116dd) (w 0x110a1fec9830122 0x1a62217c2df05c2 0x18431544498826 0x35c1e5448393b2)) (q (w 0x1d3c15188a5083a 0xd1401944958e76 0x1a82019c99308ce 0x18741c244b38682) (w 0x251465944fb81ae 0x21cc1c2451d8d26 0x207404b830307ca 0x23bc329864118a6))))))) (q (q (q (q (q (q (w 0x1c5a28fc0d711d2 0x1d6428f8521849e 0x147e20e852f0762 0x1b2c1e5829b131d) (w 0x147c08b8125083a 0xd941ce451f81ae 0x7e40f78a928a4f 0x12cc2d48b568a6b)) (q (w 0x14d606b841d0a6a 0x4842a5c2690dc5 0x7e43f58ca68ab7 0x22a422184b303ea) (w 0x149c480457988d2 0x110c29a85790b52 0x147c28e84691152 0x16c424a842f083a))) (q (q (w 0xd041a2892a8a6b 0x15ee0c785248af3 0x194c3208c530641 0x4944c786ca8643) (w 0x23fc01d8321022e 0xea448e854903fe 0x207414d838f073e 0x15e447483cb0886)) (q (w 0x35c25e842f083a 0xee24a85350066 0xe142ae839109d5 0x207440382a70606) (w 0xf2c329864118a6 0x156c06b852f11d2 0x107401d85770a1a 0x16c429a84bd092a)))) (q (q (q (w 0x1403c88f28077 0xd040fc8ca08643 0xec3a7438f868e 0x211c1e5403b8eb6) (w 0xd2c275c41d01ae 0x4e461445358076 0x156e3e6866f022e 0xb640c388db0291)) (q (w 0x100c14d83650ab6 0x2074223841d0796 0x326a2adc34b11d2 0x156a2c4c6e30242) (w 0x1d3c01d853501ae 0x156e03c824a8a6b 0x16362d785b30e89 0x1ff201dc03b09d6))) (q (q (w 0x11f42a244eb8c36 0x258c01d45dd8b0a 0x159c4b0403b8a6a 0x17741e74535896e) (w 0xee01d874e8bc3 0x1d6a187c30f0f25 0x46c1e0403b8076 0x6ae0d584da8783)) (q (w 0x31a22f5cc8f116d 0xd4c305854902a6 0x153c2ac831d06ca 0x32b448e838508aa) (w 0x1f343aa881d0cde 0x1d4c38b851f11d2 0x93c221832d0eb2 0xf6424a85b1074a))))) (q (q (q (q (w 0x147e3a7841d0076 0x45404882570e2d 0x35c22b86730f8a 0xf6420e86e30242) (w 0x1b9a12bc3f70b62 0x147c1fb8257124e 0xec1ec841d0b62 0xa9c01f4257892a)) (q (w 0x1d643a880d70796 0xfe1ec8b0b0e9e 0x16c4153c9270dc5 0xfc20e83d907ee) (w 0x95c20e803b0066 0x2e9c3a2403b8eb6 0xbcc3e9403f9046 0xf2e55b88b684af))) (q (q (w 0x1bea24ac6350dc5 0x2aea28fc74f17b6 0x209439d86fb1386 0x297c03c854c8ab3) (w 0x1e8439d461b87a2 0x2ac234861a8c3b 0xe141b283d10672 0x1f3440e866f1936)) (q (w 0x110420e827711d2 0x20944e1803b087e 0x23122acc74f0ab2 0xe4437d887300da) (w 0x116422b8c530606 0x20742eb866f070a 0x189e06b88e90f9a 0xec4412852f083a)))) (q (q (q (w 0x18e640081148c6b 0x20741f28acf0709 0x23a466488b718a6 0x1d644bf80d705f6) (w 0xec297841d0762 0x18d631a882504ee 0x322a31ec1f11301 0x1740f48149058e)) (q (w 0x29405480090092 0x20741c2836507a6 0x45c178863d11d2 0x323c017886101b2) (w 0x302024c6c9104a 0x297a31ec085014a 0x15142b5863d180e 0x23a440e838506ca))) (q (q (w 0x25fc017804908d2 0x9dc01d841d191e 0x3643648117104a 0xbe3a785590c6a) (w 0x12627884ff0621 0x119c1a289970889 0xb7c50043119326 0x2344f283848ab3)) (q (w 0x18d63e688ef0cc6 0xe4007806d11a5 0x23bc1c2891d18a6 0x12f43e6866301ae) (w 0x15ac0a4463d904a 0xbc20e863c8d1b 0x198c28f402f8e9e 0x1a461b2863d8f9a)))))) (q (q (q (q (q (w 0x29d2017c9c3005d 0x1a861cf80dd81ba 0xec01785630bc2 0x8c416445e184ee) (w 0x11a44cb854714ea 0xec01785630bc2 0xe0c12545e184ee 0x2a042348b170a8e)) (q (w 0x9dc2f0897f0952 0xec01785630b0a 0x158c13b80dc8497 0x16fc3a240dd873e) (w 0x2341c645e18b76 0x2f14647438d8e9e 0x3744bf8a81071a 0x92c4858b1706ca))) (q (q (w 0x158c2c288ab083a 0x1f9206ec03b005e 0xf4a125c3c90ab6 0xe36633847d0d42) (w 0x29d22adc5dd07a5 0x94c2ad839f0592 0x92c2b18585071a 0x11a446f424b84ee)) (q (w 0x158c455824b0593 0x25fc25482c88497 0x158c2c288ab0496 0x37606e803b005e) (w 0x13c4125cbf50291 0x22ac2ac8311096e 0x18d43a742c98ac6 0x30b41318c8f0bc2)))) (q (q (q (w 0xb244bf84af061a 0xbc2b1858501ba 0x189a017c03b083a 0x89a06ec74f0a5e) (w 0x265c53a82c3049e 0x11a42a283830a8e 0xec0178277127e 0x152405282268593)) (q (w 0x9944ff430d87a2 0x324c186839f14ea 0x9dc20e83b101ba 0xb2463f882d049e) (w 0x1d3a06ec03b005e 0xd9441682c9873a 0xce619c8468861b 0xe3617082df0a8a))) (q (q (w 0x1074164cc7b0591 0xec4bf838d06ca 0x63c29640dd81ba 0x11fc291438d95ea) (w 0xf3c480861b08fa 0xb261b282c888fb 0x165420e8aeb08fa 0x9dc01d80dd112a)) (q (w 0x954660447d8ab2 0x95623e803b005e 0x2344168277187d 0x954416869107a2) (w 0xb2419c861a84ab 0x11042b48277083a 0x93c06e803b04aa 0x7c53540dd805e))))) (q (q (q (q (w 0x119c17889a907aa 0x20b431e42558a0a 0x1564188890106ca 0xb2601d80dd1206) (w 0x13fc4dc89b505c9 0x241c3a8433989e2 0x1ae433c87590eaa 0xf3c30d82e708ba)) (q (w 0x95419c882d04ee 0x110421f82c505ca 0xec0178b1b0592 0xb1419c830d01ba) (w 0x10741648441087e 0x93c01d802f01ba 0xe041e940dd805e 0x2f4118822700f2))) (q (q (w 0x7bc25984451152 0x324c31342558b52 0x218463d874f0593 0x14bc20e83b104aa) (w 0xc842a6425584ee 0x9dc12a846914be 0x31ec65242558ab2 0x7e40f78c7d10c2)) (q (w 0x9541cf84450966 0xec2d4802f083a 0xc8411341f981ba 0x2bac1cf80bd0586) (w 0x13c42bc892b088a 0xbc13b81f90622 0xb220fcc5590076 0x14bc3a7882d0fea)))) (q (q (q (w 0xbc0fc83b1083a 0xd9432e838483f3 0x8c464d85490cd6 0x52408b81390ad6) (w 0x10740f782d917c6 0xec01781f9058a 0x232c2ca854884ab 0x7c058817300f2)) (q (w 0x129417883d3091a 0xf4a0b9c8610b52 0x15342ca80791322 0x5cc234854514be) (w 0x95429385a912fe 0x374017803b083a 0x1d3c63d827703f2 0x45c0fe8ca682e7))) (q (q (w 0x202c0fec82d1936 0x20b416285db0cd6 0xb0e5c6889684ab 0x322c12a870f10c2) (w 0x37420e8173058a 0x5ce01d802f03f2 0x1242cf81f50d19 0x1edc0fe425589e2)) (q (w 0x9543fa882d083a 0x7f601d82c512fe 0x20b42ed866b0b11 0x10740fe88610593) (w 0xec162897f04aa 0x37401781f902e6 0x25fa06ec02f049e 0x24220b9c2c504aa)))))))))) (q (q (q (q (q (w 0xec01780dd0ac6 0xf6406c88b6805f 0x37620e802f104a 0x7e62ac83110af1) (w 0x17aa0fec4950e75 0x11041ec841d07ea 0x374017803b104a 0x1e040ed881081bb)) (q (w 0x1d1212ac7430e06 0x16642a2430d8fa2 0xe1463e8365131e 0x23a445b881d022e) (w 0x24fc23483d9083a 0x31ec01d802f01ba 0x21840f78be68673 0xfe406e83390b52))) (q (q (w 0xe9422283410ab2 0x31cc45b4339805e 0x107419c8381905a 0x329a19cc02f07b2) (w 0x107445b8117131e 0xbc63d82c507b2 0xfd406e803b0672 0xbc19c803b0882)) (q (w 0xce422083f50592 0x37601d802f083a 0x107422281f90701 0xbc1d283d90076) (w 0xfd416441f981ba 0x3740fc84411142 0x376017803b083a 0xf6420e811d116d)))) (q (q (q (w 0x37437f87730b6e 0x4841e541f9805e 0xfd437387730b6e 0xbc20e81f90882) (w 0x1fda06ec0dd0076 0x24cc23488190466 0xec2b18a7504ee 0xe9422283450682)) (q (w 0x55a0fcc02f01ba 0x55e0cc86730bb2 0xb262f080d908ad 0x100a0abc15704a9) (w 0x176406b8ccd129e 0x956335865d0ce6 0x11a42a283650a3d 0x19740ab870f162a))) (q (q (w 0xf640fc82c90cd6 0x158c1d28a750536 0x107401d802f01ba 0x11a449982c882af) (w 0x55c1df854504aa 0x11141a2834107b2 0x158c1d28a750536 0x107401d802f01ba)) (q (w 0x25fc3a780dd12c6 0xbc06e83f30076 0x8cc4fb854882af 0x158c3f184b10292) (w 0x7e412a82c883f3 0x258c14d856307b2 0x111453a83410e9e 0xec2b183a5083a))))) (w 0x25fc0ab802f01ba 0xec01780dd07e6 0x5f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,747804643539490373091471999016),(10,10847144907794660253719),(11,103375185313602399407587400),(12,7261360160768925175141195842125895),(16,999917878962176135),(22,74961887318280646809354361),(23,1094496220117393467),(24,4888595568657767060404891605606545),(25,9298253517067185266906),(31,136355549544577),(35,133605830647955),(36,1139543212648112304),(38,606656211150314794087949148298),(45,9150621010532305518720),(48,15385679000908801253435),(49,130853964734630),(51,74962256289212361784475776),(57,916177787583101432530488442964),(68,9335146994218279608473),(80,6862891425685662310458),(90,117659959230615),(91,1657386792527913033),(94,1139544310817661106),(98,224852074258438),(99,8191345281055143190685),(102,12765561280206010277917),(108,12886179873),(109,27202970889757340920266758),(113,1094498968694833299),(117,102265051635847),(119,119859250954395),(120,3383607),(130,66498483964537087903039633),(133,1116976279062183968),(136,1094498968694874259),(140,864776900563173409),(149,85772108693537),(150,66526359715872),(151,8634076146574324023435),(152,1135043455740772441),(162,222104838832168),(163,579424553117143850369313489030),(166,38690238179429178918953002),(167,1071985919098855629),(168,13208413748962376736809),(169,213858702778378),(173,940940819941246109653683372112),(174,842259452384067718),(185,76473524293741835787444381),(186,12081029290),(190,891425031574052344718489616454),(196,72543223887199210361200780),(202,32340684347767820887670790),(207,17531121683048928624328710),(213,71939794188730202393526410),(215,8781704123664878059658),(220,63140926257732844179407098236942032968),(236,1080969473349263407),(238,131954281685166),(246,869298093920854161),(253,114852565058373786924490781),(254,105563317567576),(263,76473450493247045351481520),(265,34456525915544701768908806),(267,73450766923757856256327884),(270,1099011913835520147),(273,616567893005251421378190950552),(277,8929061901822569136274),(286,1094498966950027442),(293,16980476072),(295,1581239),(299,8191322754810601742471),(311,136352328237208),(313,130853629116465),(320,1094498969097773234),(322,7505041265227561212034497792335922),(328,96722847007572821591728160),(339,83571474399320),(340,76473450493254742402875596),(344,37478951172067865624117276),(353,614076597093140548021201862703),(365,1468229558783762438),(366,216059672625224),(375,76473708738656327737770163),(389,74961592138866218084008086),(390,8855301932278463569979),(391,1135043461646393468),(392,626471110792954175489398464668),(397,174245343505391141320182932238781177520160),(400,69521204589670402100715667),(402,940906974040123966614305194044),(405,8634076146023963771018),(408,1630361895557636173),(421,136355549028477),(428,132505379938449),(430,72543076349276516208705672),(432,16107839632),(433,4362469408),(435,9335052420824926757018),(439,3473536),(442,14352080346988189212690),(446,999917329071677587),(450,1558296054712647739),(452,599233709365912283561411625098),(454,9150670557826466250928),(455,8892326051758547902609),(460,931043344366755122988932988980),(462,576511335945879611),(470,1135028616763678864),(471,8781713157805590659276),(473,4722780864068981317664),(475,128655746220065),(480,85772108046369),(485,74961444281140664475533344),(504,11806479223652350337056),(506,119311441690777),(510,38688024574643932191997977),(512,132503232192559),(516,9335174031210683580598),(518,601710798849949524908637053062),(521,1179695),(531,1292601818639646749),(533,224306613780509),(535,138553297944777),(541,121510733349021),(547,138553297944732),(548,16175054992),(561,222109000056931),(572,9335146978823103701131),(577,73446855637470453929738272),(590,37783396483989687744757812),(592,891425031574052344718489354278),(601,1085498366912733360),(602,1121530462063894697),(603,9187577558973267247304),(604,623996742093050394455605379240),(613,936845488912662575),(617,15906463915),(620,9335137998015013798062),(623,139102986346675),(629,15385679000908801212475),(630,61147003124512628533347499552801423432),(637,3394610782212651966506),(638,9298240006267967332527),(650,4722911480552870125600),(653,126456722931745),(654,5111783787710920992413178685767896),(656,1581110),(666,75264598469620857870811329),(677,16711688216),(684,121510666248348),(685,616567893005273939377871536278),(686,63140926257734053179022696360545189960),(687,37480832969660159670714408),(688,921139219441970303187357696050),(696,1139545409590984885),(700,74962293205222907937661128),(701,1085498367919128745),(704,576527280341049432),(708,1585403418477854812),(710,131954281291901),(723,3539072),(736,213856219643910),(737,13651153631026661179442),(738,216055242899462),(739,218254266155014),(740,213308745809960),(741,34456525915544702910005266),(742,222652312666118),(743,224851335921670),(744,224853617901608),(745,3449143),(746,316946806196318507277968867360),(747,3514655),(748,3547451),(749,3383424),(750,75264635376620353927921863),(752,16107700353),(754,3514649),(755,19646963250823611354791942),(756,3383583),(758,2547999),(759,15637840039),(760,2351232),(761,1711436585662898236),(762,3187015),(763,162181455118376),(764,1004405532986228875),(765,17531343052985563827470346),(768,218258695880776),(770,3383599),(771,3481903),(772,3547439),(773,213310893555784),(775,238047958712342),(776,38690090862208706373009430),(777,120407060603014),(779,3547447),(780,3383611),(782,86447346669396830295359510),(783,563016481593065532),(785,8043694750228364476572),(791,97025631923314146025013280),(793,3547457),(795,3099395317538511470598),(796,247718872374001686),(797,222656742391880),(799,224306009833544),(800,68725584363552),(803,76473745650166570851860680),(807,3187027),(809,68725584298016),(811,3383639),(812,3449175),(813,3514711),(814,3383643),(815,563012083009585200),(817,3514715),(818,37480131907821365445066780),(820,70376865300584),(822,4464634540574997348384),(823,3514721),(824,11806492703664504045597),(828,3449191),(829,3481959),(831,3416427),(832,3481963),(836,37783396483989686670753832),(841,76171514199766513923891408),(842,3416435),(843,3449203),(844,16175054894),(850,4464621029225822158873),(851,999917328870465671),(852,76473745663672971553325268),(855,576529479028670524),(856,576509136654090295),(857,576496490458251296),(858,1040432131183337622),(859,136905573990580),(860,3440768),(861,134702725243050),(862,576509136654090262),(863,128654538793115),(866,14832836817),(868,12886081569),(872,76472675234545006165893152),(882,117659959230487),(902,2629919),(904,14020088508102268911676),(908,8486186851289478258711),(917,1117010367815032890),(973,13208413754460270542886),(974,1117024659184681049),(975,1288079525166710806),(977,3449209),(978,3088705),(979,38690090862208707044180000),(980,193519952724033),(981,13872496542763753201752),(982,1035947773545725979),(983,4722780862416022618134),(984,38690090808156164995727385),(985,70376865300568),(986,70374918848544),(988,70374650413088),(989,3099395317540793450536),(990,4722884455657577693222),(991,70376865202264),(992,544999334170386520),(993,74962256325246109491986630),(994,3547423),(996,11142297321521979711530),(997,576522879072854048),(998,3506304),(999,2547840),(1002,1855549571292594208),(1003,1094477525801844870),(1005,9298276039463032807607),(1006,126457864577158),(1007,102266796662930),(1008,2629947),(1009,1139543212648366288),(1010,1139547611231568050),(1011,9335137999664885547210),(1012,7084400972808057208860),(1013,12953387161),(1014,1139513522008596634),(1015,2892097),(1016,37782289530702285125320736),(1017,102814874558598),(1018,1581209),(1020,4464634531777360658464),(1021,176475307655190),(1023,2810167),(1025,139103053766856),(1026,1117010367546597430),(1027,3416445),(1028,106114953126063),(1029,12953485465),(1030,1139516821147631770),(1031,103366643826827),(1034,8670811988390934077609),(1035,1062978718233223343),(1036,1139547611231699122),(1037,127005875372207),(1038,3416411),(1039,136352327803005),(1040,1139547611231748312),(1042,16644571265),(1043,1134992872366907451),(1045,1035930179346415643),(1046,16644964481),(1047,1085498366644265136),(1049,6494024117452704669832),(1050,8486484158686758821927),(1051,12550840474),(1053,1474737),(1054,16040878255),(1055,1918659564040838266886),(1056,206716307144729),(1058,13208332681418425950255),(1060,1071985919098314891),(1061,1589841045326987352),(1062,1139543212648317098),(1063,111834973357709642949214290),(1064,130853629116459),(1065,130853628108839),(1068,1139544862318485724),(1069,9335052420824927125704),(1070,8191340775256492564627),(1071,1540279456911474743),(1072,14966702233),(1073,130853629149353),(1074,9335169527061367455956),(1075,1139544860908855477),(1076,11585073225236054728730),(1077,1071952929924366481),(1080,170434436194342),(1081,34457559077345613054541842),(1082,138546586230899),(1083,1139544860908855483),(1085,1094495120404332698),(1086,8191349782456284315798),(1087,8191327264455261339783),(1088,74962293218737005958660296),(1089,1090000867967975594),(1091,8634112159971199967296),(1095,106115020226720),(1096,17833685210871661313736710),(1097,1135043461982617789),(1098,136355885326525),(1099,74960522106096258303393944),(1100,1042418960044743255793500348454),(1101,1094477526070509718),(1102,1094477526070542490),(1103,1085497268139327537),(1104,1139543212648243404),(1105,1121530462131003561),(1106,16913006721),(1107,8966117539351138853014),(1108,133605831188693),(1109,136905573990569),(1110,999917328870744214),(1111,118209782145162),(1112,999919527894032538),(1113,1094498968359362743),(1114,68727597850712),(1115,70374918914080),(1116,576511335945879578),(1117,68725584314442),(1118,8634076146574324023500),(1119,1548456),(1120,1441220604597633053),(1121,981878737481195666),(1122,1288061931168702486),(1126,13356005721448725102666),(1127,9187564047074940551344),(1128,1558314196654440474),(1129,3911052058430999183366),(1130,1099011914909311159),(1131,70372435574806),(1132,134156727763125),(1134,70370891874326),(1136,16711581849),(1138,8966176068551893532811),(1140,3408000),(1141,3121280),(1142,576529479565672508),(1143,576510784042172438),(1144,576529477686001693),(1145,69521204589670402100478086),(1146,576529479565672540),(1147,576529479565672539),(1148,65893393987040003142942866),(1149,8966176068551625236614),(1151,576493191252230170),(1152,8486502191785355919560),(1153,16175161566),(1154,1288077325875019802),(1155,13208413754460270772294),(1156,136905573990593),(1157,15772475614),(1158,127008761438377),(1159,1121527164602957993),(1160,1071983720075288745),(1162,1121530463808970968),(1163,1139547611231781084),(1165,7674566194725924208775),(1166,1558296054712582203),(1167,614085362801592058547415859383),(1168,8670969634721743126733),(1169,9298276039463033012434),(1172,170430141227058),(1173,74962293209729256948105416),(1175,8633918497494601515146),(1176,869297544366366874),(1177,1121528814205984976),(1179,13429788193594314154028),(1180,1135043460169924701),(1182,133605831123122),(1183,16175128798),(1184,8523418201229513908434),(1185,1842040971433844776),(1187,73148203436467520950984854),(1188,70373106647072),(1189,36574175471422335386771488),(1190,132503232192657),(1192,1053945679448522926),(1193,5030639290387257434695406313472150),(1194,1139540462862344379),(1198,8523395679382683443335),(1199,68727262109756),(1200,16711688372),(1201,2040001),(1202,70373106745376),(1203,4722884447410435317786),(1205,1139544860908806301),(1207,1666466560019808338),(1208,3763460089243790032902),(1209,9335151511563212128460),(1210,8966117539901095993546),(1212,562985691509030944),(1213,1139543212648267957),(1214,8781713157805590683853),(1215,139103053611165),(1218,5030631864864080928439485368787144),(1219,8929066404873044705419),(1220,73148203422957272563351750),(1221,1085494518957662409),(1222,104581086502245966033936410),(1227,1139544311555875029),(1228,508942496047685664),(1230,8781713157805120503947),(1231,57491423240200901257642513571950837778),(1232,1085496717980950733),(1233,15973703895),(1234,1445725855304843296),(1235,8966104026352293486731),(1236,1071983720075436198),(1237,1139516821147566234),(1238,986391685037965469),(1239,1085498367919587409),(1240,8523395679932774531207),(1241,1441214007527989280),(1242,76473450479736795956920521),(1243,10551947485560669921312),(1245,846779546028187787),(1246,1058449279075721355),(1247,73148203431966121018425546),(1248,9335106449725260710062),(1249,1572897),(1250,73148535482366097423524041),(1251,999917878961135639),(1254,599233709365916789913845137612),(1255,71939646596776408078729384),(1256,136903762043084),(1257,1139541013624946888),(1258,11806492736650255753248),(1259,8966117539901095518355),(1261,1139540462862344349),(1262,8929070911221921120426),(1263,576524531696156754),(1266,972895730300797011),(1267,85220741349398),(1268,1121528814340243625),(1269,1139547611097555113),(1270,1288059731944095769),(1271,1067475172176052429),(1272,9335174031209609765079),(1273,626472924476854018960980017339),(1274,1094478076094898330),(1276,1121529911972421813),(1277,819738705199775883),(1278,9335174029561080512725),(1281,1842034374364004401),(1284,1121529913046393045),(1285,851282596369686674),(1286,9298276039463033053394),(1287,1666430276136091730),(1288,1089990971155439762),(1289,74962256325246109492125894),(1290,15200693644017212915800),(1291,9335169527061703000269),(1292,76473708765688922161774772),(1293,12618090910408166268950),(1294,12618090910408166268998),(1295,8965964399367460831366),(1296,8191327264457341853834),(1298,96768768688167),(1299,224854087524358),(1300,1441220604597805088),(1301,1747432393037717551),(1302,222657211752454),(1303,11806492703664504217632),(1304,1819489987075645487),(1305,102816485294234),(1307,1139531114798727325),(1308,72846562340433964538658991),(1309,133605831155925),(1310,1058449279075868826),(1311,981904030141407378),(1313,1085498363825406097),(1314,8781695141208057569449),(1315,1094478076094881962),(1316,8670987650769452613770),(1317,1094478076094660755),(1318,3506241),(1319,1121529913046163637),(1321,1040428282691272873),(1322,103366643761299),(1323,614091106047866526267778638024),(1324,9335052420824927109274),(1325,1630433368712503394),(1326,1103514961828012178),(1327,8966135548799832473746),(1328,8486502191235264069766),(1329,1094498968963571890),(1330,1094498968963571893),(1331,6125438744705404038538038238920710),(1332,73450582456316567458594962),(1333,71939609680754869359984774),(1334,589329282504820461436558229638),(1337,31131758528153741401669642),(1338,9335151499467107565724),(1340,1878064824006098994),(1341,576487143736950822),(1342,1396179110363324454),(1343,8781442908838773801098),(1344,1049460773398061206),(1346,8195009592078595304595239553302568),(1347,981890282352779328),(1348,13651113095330943262770),(1349,9187564047075276095689),(1350,12483526683),(1351,1080966175620202523),(1352,1135039056150757441),(1353,1425552),(1354,11142698173774585741350),(1355,1139543212648366256),(1356,9335169527061367193780),(1357,129205167063215),(1358,9298244511517399384240),(1359,8966189605742343676070),(1360,12550840490),(1361,73753441096000287909757084),(1362,995415378779332754),(1363,76473561178222231981219978),(1364,130853696299177),(1365,15973343401),(1366,1540348726211133462),(1367,16106790929),(1368,138548934844507),(1369,1099011915781652655),(1370,1116978479696125980),(1372,981886983817895994),(1374,968374537145409671),(1375,224308023312483),(1376,73450730043779953600913542),(1377,175926223011865),(1378,8670987648018593210506),(1379,1089998668676251814),(1380,138553096110173),(1381,138554706436213),(1383,34457559077345613054541847),(1385,16175194339),(1386,8486321992267675230262),(1387,1139544862251368636),(1388,76473561182700542774075563),(1389,9335133471323024957615),(1390,1139513522210095274),(1391,1071953480082858119),(1392,1071985916481233065),(1393,67103352950441142543122578),(1394,1071983716719779975),(1395,788223404620783751),(1396,1071953480082710663),(1397,1139540462124204220),(1399,13577348635934797389872),(1400,1121528814205984944),(1401,914332989407846546),(1403,1139547610761617589),(1404,1085497268139327657),(1405,114907555790880),(1406,4362567712),(1408,1139544860908757149),(1409,13355929156955920621615),(1410,9187550532427431927977),(1411,1071983720075223209),(1412,576527280542457959),(1413,16913465473),(1414,4362469401),(1415,136353804386393),(1416,14362026009),(1417,14362542169),(1418,15503966383),(1419,8597218688323234226386),(1420,96768768655403),(1421,15772401839),(1422,130857521504425),(1423,16711688360),(1424,127005674037415),(1425,8781704146205202055343),(1426,132504104632497),(1427,106114953126033),(1429,68727597858920),(1430,207175479537516550),(1431,9298276039463032750258),(1432,73146875099735434166681735),(1433,999919524135018579),(1434,13208386729564038815782),(1435,16175055023),(1437,1071957328709157039),(1440,74962293218737002804281519),(1441,74962256293718160435437736),(1443,9150639029324163661929),(1446,981870491076845706),(1448,103366643605651),(1449,109414723493166649204105314),(1450,102816619585704),(1451,67103315665074950248857626),(1452,13872528070710125273191),(1453,1071962826267287722),(1454,1099011914909573335),(1455,1094495120471548039),(1456,1094478076094898346),(1457,842270998262898835),(1459,8154424767462272884882),(1460,70730720759141332610760839),(1461,76473708779200820958544060),(1462,999919527893614667),(1465,1396179110363324438),(1466,16711606452),(1467,2039991),(1468,1139513522210095258),(1469,1094495120404078731),(1470,1474727),(1471,842273747578863766),(1472,14966014038),(1473,126456051392551),(1474,119857236893723),(1475,75264524642109965081100456),(1476,1139516821147631786),(1477,1139544861982597307),(1478,106113677893679),(1479,66526628151328),(1480,66526627758105),(1482,837755298705260571),(1483,1630433370859986986),(1484,9150620988537844391975),(1485,1094495120403939478),(1488,238050106335270),(1489,1139544311555645621),(1490,96718788444595699669393440),(1492,109412398870107956040917039),(1493,2039961),(1494,1099011913835569335),(1495,8191327264458147258515),(1496,131406874632330),(1497,74962256325246109491724327),(1498,222659493994568),(1499,544997681681260576),(1501,224308761436232),(1502,1914089222441812010),(1503,576493741612023834),(1504,27179474962),(1505,4612203994514123972650),(1506,16711483545),(1507,132503232192687),(1508,4612095881731566329888),(1509,130853629149233),(1510,8966135553199758000274),(1511,1071983716719780009),(1512,9003105606937009897652),(1513,9335137998015349260457),(1514,34155253821948813988233265),(1515,66524815949856),(1517,1558295504352665629),(1518,35738154827808),(1519,1139547611231649980),(1520,4722884429816101527578),(1522,1693419988130340967),(1523,8892402621749917253808),(1524,1396146124410445865),(1525,1396146124410372123),(1526,1139543212648169648),(1527,234213022099636242),(1528,532540),(1530,16980476085),(1531,576519582752784426),(1532,4722884455657577725994),(1533,292762566370123794),(1534,9298276025712023109664),(1535,4722875425365692776465),(1536,16643727447),(1537,842269349062525062),(1538,563016479982411808),(1539,12282396825),(1540,1499289),(1542,130853696225326),(1543,15972311079),(1544,68723839074333),(1545,842267148361449518),(1547,16912711773),(1548,16107307089),(1549,76171514199768713148555440),(1550,106114953125934),(1551,9187550532425552830630),(1552,995398333932773533),(1554,4929207425354548001194448855941256),(1555,14630756445),(1556,106394770402113081545064480),(1557,122607828852905),(1558,1139547611231617204),(1559,8744815161657947283634),(1561,1094478076094881946),(1562,139104060137653),(1563,76473265958251212253388978),(1564,9187564045974891733137),(1565,8892402614602017669289),(1566,13024266077540169678880),(1569,4722848401019082498074),(1570,131957099831405),(1572,8892402629997260775591),(1573,8966171565502290632878),(1574,767542471430880570391409246218),(1575,103916399558813),(1577,576510785250131994),(1579,119857237680263),(1582,139100906021032),(1583,837769592356388891),(1584,76472675473257231524511897),(1585,1135035763588415581),(1586,6287854004700019424889639549583388),(1590,1558304301049856011),(1591,15637840049),(1592,108203104088588605979025455),(1594,8929070911221921120299),(1597,2031745),(1599,9335151511563211907253),(1600,132504104607918),(1601,16913399937),(1605,9335147007963584495797),(1606,8043627195683594010770),(1607,12886147105),(1608,1121523315976691881),(1609,10470228001),(1610,16644243545),(1611,1117012566838542363),(1613,12987624804170586619936),(1614,1499200),(1615,1117015313335664729),(1618,1116976279062282272),(1619,10201727009),(1620,138554573144173),(1621,114857251103395483231158332),(1623,1288149352677900310),(1624,1135026965348057115),(1626,1117012018358452376),(1629,599232500034174211926862971030),(1631,1134992876594987040),(1633,127005875404967),(1634,14631256091),(1635,42041866005990771028660504276531085462),(1636,981886981938348054),(1637,76171219038350535688724649),(1639,10552519480646496944150),(1640,4722929496602325114972),(1641,114852565094406983399596061),(1643,122607359090854),(1647,1080995317913796655),(1648,1135024762164027481),(1652,193521630511121),(1655,74962366933644158732271763),(1656,73450729886136376067539078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569185,get4 s2569185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207c3c985b90e95 0x3761e081188077 0x33c208cc8eb1955 0x104a0abc89b10fe) (w 0xd2c18741898312 0x8ce06589ec83f3 0x95637887090e46 0x10bc1d2869307f1)) (q (w 0xc3e10d81488593 0x287a19ccbaf15c5 0x32540fe434b9376 0xe06017872883fb) (w 0xf941f483510f75 0x1ed415582ad03c2 0x1b2c4b28bd70c82 0xa520f0c73b0eb2))) (q (q (w 0x10740f04351861e 0xeb4349875b114a 0xd2c56f8350875b 0xaec5e781488783) (w 0x7c457287f30696 0xe0428083ad03e3 0x7c436443ad888e 0x111c2808381075a)) (q (w 0x7843ad41f18e9e 0x1f5c49741e1914a 0x28ac0688374875b 0xfa41558b570636) (w 0x2fc45eb886107ca 0x1d643a981fd116e 0xc6e387852f0762 0xc6a1bac3e510e5)))) (q (q (q (w 0x1cec20e81f1114a 0x2bc44d41f18eb6 0x10c0ae417182e2 0xb2223ecb6113ea) (w 0xe941fb84430682 0x1d3c0f882c98a3a 0xd0452b41f19386 0x22a4281842f0886)) (q (w 0x1cea24ac1f108d2 0x270c01d875b0636 0xc6e20e84950077 0x293c2218bc70965) (w 0x11a445485030702 0x84a24ac31b03e2 0x12fc23d8beb0026 0x28a448083651176))) (q (q (w 0x19e41ec83030aba 0x1ed440386290ba6 0x176c35c8b57116e 0x1c5c5c1805511d2) (w 0x1d6c39d87530ea2 0x1c3c2bb852f114a 0x12fe58686e28427 0x218429481cf0e76)) (q (w 0xbc20e82130b52 0xd141a0832d085e 0x11a4454831b0886 0x2dd44e1849503e2) (w 0x11a418d8381149e 0x5220f8c74f03e2 0x152423482311996 0x110c1cf83a91152))))) (q (q (q (q (w 0x84e0f785030966 0x332c187c30f12a1 0xe3218dc2b70a02 0x110c1a083451902) (w 0xc6c23488a9085e 0x111c0f882130702 0x110c1c78a928637 0x84c16484691152)) (q (w 0x7c60f884470636 0x12ea109c8330825 0x5bc5b482c9963a 0x5741a5431b8a12) (w 0xc6e18d815d9376 0x2f3a0f0c6c903c1 0xaec0a481e103d2 0x1ca4284841d0636))) (q (q (w 0x22a44c2892283d3 0x7a62848b1503d2 0x10bc0f4841d0075 0x7a6017844703e2) (w 0x2eb40b383c91135 0xc6e255814882cf 0x142417a816f091a 0x68c04180088697)) (q (w 0x123429f8863079a 0x5240b184ab1156 0xd2c0ae80fd0202 0x130a041c50913f2) (w 0x4063ad8753188a 0x64420186610d02 0x117414a82930186 0x150c29e88ab189e)))) (q (q (q (w 0x20e20e808306ca 0xd2e2848163183d 0xefc1e189f90292 0x20e3948b150106) (w 0x142417a816f091d 0x5242848b04871f 0xbc3948083149e 0x20e22381e903e2)) (q (w 0x1b8c09989a51365 0x1c3c1e6c73b0eaa 0xfdc1ec88a5083a 0x3e402f8412892b) (w 0x20c24a894080bf 0xa5224ac1f103d2 0x201c2ae451d8fe6 0x270c4d983eb0c56))) (q (q (w 0x31143aa86e3079a 0x147e452875b0e76 0x26c400d805f0529 0x323c22b401b8e1e) (w 0x30c201865d0cd6 0xf641fb8295114a 0xd041a3851d0036 0xd941cf85430886)) (q (w 0x7a40418729092a 0x6e20e802f088e 0x156c02fc3d90799 0xa5405885430a7e) (w 0x229423e87f31496 0x1234255826c892b 0x16a44fc83d3003e 0xbc394817105ea)))))) (q (q (q (q (q (w 0x150c4a8401f90c2 0x17c0178729003e 0x6c430870f092a 0x7a40418729114a) (w 0x107401781f1088e 0x24bc10982988037 0x22ac29f81dd031a 0x7e01787290e1e)) (q (w 0x17e1ec83f70799 0x3fc07e88a5003e 0x6c15d81490e1e 0xbc0f884470e52) (w 0x6e04181e9083a 0x15dc2978bab0a3d 0x116200fc41d0e1e 0xcb400f40ff987a))) (q (q (w 0x84e6488148803f 0x6c454801f0885 0x1d3c0f881e90106 0x7e41b81488037) (w 0xadc16c81870fe6 0x5bc164848c8107 0x1ca415b815d05ea 0x2e3404141e98a12)) (q (w 0x10bc0f487290e1e 0x111c00d802f03e2 0xb260d682968107 0xc3e16c8187061d) (w 0xc18780f90591 0x7a439482b70106 0x7c4223802f085e 0x6e00d89630036)))) (q (q (q (w 0x7f40f081371235 0x57414d81188107 0x1ca40fc841d0106 0xd04017844703e2) (w 0x11a44548443068e 0xee20e803b0036 0x30c1a882650b11 0x176c40e866b0806)) (q (w 0xec15b81f911d2 0x111c017841d0e52 0x22a4491836503e2 0xee3a7801b08d2) (w 0x20e2c68a910e95 0x2dc2ae89c3116d 0x23a42ed88070d1e 0x1d6c62287550ea2))) (q (q (w 0x15dc297841d0106 0x22a4221832d0076 0x258c0f8801b08d2 0x2f2c5eb401b8076) (w 0xd1419e88168077 0x1cec4e1803a8107 0x152410d8b5b0eb2 0x20c221839f0752)) (q (w 0xe0400d81a50a0e 0xe7c1d289008077 0xaec26a8b2e8233 0x248a0f0c2950532) (w 0x100c149836509aa 0x10740f080c301fa 0x174c5c1824281fb 0x3f438781ff0d72))))) (q (q (q (q (w 0x1c5c474881d0b56 0xe0422381191616 0xec00d8033085e 0x78643081fc81fb) (w 0x7a601d841d01fa 0x7c644b81171935 0x225c061823b1319 0xadc20e8c21052a)) (q (w 0x7e410d81f083f3 0x23a43e6881d0cde 0x3f443082b7083a 0xec1c0844703d2) (w 0xea45d640fd9616 0x15e40c441e9873e 0x10bc2238c210e1e 0x7a422183470682))) (q (q (w 0x93c110801b0066 0xee1c0803b01fa 0x1d545c181db14f5 0x14f426e81910e76) (w 0x3f64528901096e 0x6263bc81550e41 0x229420e805f01f9 0xd1401d89030e1e)) (q (w 0x110c1c08083067a 0x6c21780330232 0x3f6481853480bf 0x3f41ec8c83054d) (w 0x107402f82691206 0x6c019842f0076 0x3f64fc86b680bf 0x27440f8c39f0752)))) (q (q (q (w 0x183a0fcc0830886 0xb2637185a70122 0xc3e45287171706 0xea44fc88ab04d9) (w 0xc3c387426d873e 0x17c39481f910c2 0xbc00d803b0066 0x12cc0fa8b1e83f3)) (q (w 0xc3c0f88442861f 0x2f9c4fc8b2483e3 0x16a40f886c5077e 0xa9c1ec853483e3) (w 0xe0413481f11906 0xec20e805f03f2 0x2ddc00d8033085e 0x267a00dc74f0076))) (q (q (w 0xc0c1f2881d012e 0x22dc47488dd18a6 0x1bec0658033971e 0xec401dc74f0eb2) (w 0x36420e88250a5e 0xc4400d405f8e2e 0x26cc44c862c83e3 0x1d4424987171706)) (q (w 0x1d520fcc7590eaa 0x1c3c3ac8bb7127e 0x319416942a7962a 0x7540e886290c2e) (w 0x2e0c5eb85db0b4e 0xbc59b870f0eb2 0x17c41280f50b0e 0x572017c01b054e))))))) (q (q (q (q (q (q (w 0x7e40fe870f04ae 0x110420e802f104a 0x17c1c082bf12fe 0x49c38b82a70036) (w 0x322c0a4402f8e76 0xe3c5b484a5095a 0x7e615f815d02de 0xf020fec7c50d05)) (q (w 0x2f5c01981cf0186 0xec43a787590e2e 0xafc2d488250a5e 0x6c1c0805f005e) (w 0xbc20e81e1083a 0x7dc209402f824e 0xbe017873a8067 0xa540d18c570011))) (q (q (w 0xae41c185411712 0x202405f82d880bf 0x29d402f890107f2 0x2c5441e81191746) (w 0xe0401782b90b56 0xae456b405f8036 0x7864168ca4817f 0xd041a28b250719)) (q (w 0x4642858ba3088a 0xa9e00d85ab08d2 0xc3e44b811703c1 0xe3615c80bf0ad6) (w 0xe3201dc03b0e2d 0x17c153893f0fea 0x6c1c0802f083a 0xae447c8b8880bf)))) (q (q (q (w 0x17e2ac805e854f 0x13245c4853f1715 0x1504153438d89aa 0x1fd41fc438f8706) (w 0x156453a838f1202 0x17c0f8838d132e 0xbc1c085ab0572 0x1a9c245405f8036)) (q (w 0x331c19c80b10626 0x292c14a853f0a82 0x2fc2b5889701f2 0x24fc17885ab0572) (w 0x1122189c97f0fea 0x11a45d188970276 0xe0402f83130572 0x45c0f0801b005e))) (q (q (w 0x2e8c15c841d112e 0xbc02f831308d2 0xb0a189c3810036 0x2c6c1c6870f1746) (w 0x16ac02f87f50626 0x6c1c0802f0572 0x45c63d803a80bf 0xee297841d0762)) (q (w 0xb6444b81ef1895 0xc3a01dc2b90076 0x107401d830f9916 0x6c1c0802f0572) (w 0x52201dc02f0fea 0x7bc2348ba315be 0x17c2d4815d03f2 0xbc15c803b12fe))))) (q (q (q (q (w 0x225a0fcc01b0702 0x7e43878b8d1896 0xe0401782b90076 0xae420e830f0036) (w 0x1fd400d8381005e 0x2bac495403b805e 0x86c40441f989e2 0xc3e0d28b890392)) (q (w 0x2d4447943138b52 0xa9c1fc8c570706 0x2f615c80bd052a 0xf426d834506b9) (w 0xae44d5862301da 0x13445c5435d8ab2 0x53c222438d8a7e 0x6341ae414f932e))) (q (q (w 0xe3409f8149164e 0x2f410d8225112e 0x16a40a785590572 0x7c40fc831310c2) (w 0xe0401782b90ab2 0x2f601d805f0036 0x53e5d184d117e9 0xae45c48c21112e)) (q (w 0xc5c0c2802483f3 0x16542a283bf0792 0x26ac1b0838d075e 0xbcc01580f90276) (w 0x86c3eb8149112e 0x5cc4bf844103f2 0xec05e82b9137a 0xe04017805f0b52)))) (q (q (q (w 0xec18788610036 0xe0400d805f0b52 0xa240ba402b805e 0x2acc4cb8a4f14ea) (w 0xe0458a85ab08d2 0xbe00d802b0ac6 0xf3201dc3a504d9 0x306407f405f8bc2)) (q (w 0x2f60ec85e10256 0x3fe0a484b115f1 0x634032c0650179 0x2f60a0870f03ba) (w 0xd041a380ff18ba 0x111414d859b057a 0xe0420e803b14ea 0xbc00d802b0ac6))) (q (q (w 0xfdc4558bc4805f 0xac2b1802f0257 0xd2c05e402f8036 0xefc1e1854508d2) (w 0xd1c0a480ff1156 0xa6c2cd82bd0682 0x107401d8a75088a 0xe04017812b0ac6)) (q (w 0xbe00d802b0ac6 0x148a01dc3d900bd 0xfdc01d84ff0962 0xaf41a081491156) (w 0x46453a84450b36 0x107458d870f0ab2 0xbc0f885630702 0x1f9201dc01b0056)))))) (q (q (q (q (q (w 0x52414488ab077e 0x166c15e833d09b6 0x16a42b18a75088a 0xe7c1d280fc80bf) (w 0xe04017803b00be 0xbe00d802b0ac6 0x2e2c1a289d11211 0xac2b18381005e)) (q (w 0x12bc56b402f8036 0x158c15f89d10b0a 0x17e55081488077 0x12d401d840909a2) (w 0x27cc4bf85630882 0xac0178441087e 0x2d82015c01b0702 0x235444a89f51186))) (q (q (w 0x16ac569802f8222 0x27d40218b608077 0x9640a08064817b 0xaf40a48187031a) (w 0x2438780bd0536 0x6c20e8b1502e2 0x7a422283470682 0x19601583810076)) (q (w 0x2af444a80bd0011 0x194234850b11aa 0xe0401d85ab0442 0x11fc530403b8056) (w 0xe0c0518111028e 0xec002800719de 0x226a01dc02b0b56 0x1960b68479115e)))) (q (q (q (w 0x203c0a4859902cd 0x2b407640a38442 0x30d405183ad12a6 0xd140b88c0900ca) (w 0xba032c1e9088a 0x6c01d806508d2 0x6b2017c02b0702 0x11f45b080bd157a)) (q (w 0xe04110802f057e 0x2e92017c02b0036 0x1cec3aa81150e1a 0x55c05780668077) (w 0x20c604803f07f2 0x7a42ac8311088a 0xe04017801b1206 0x174209403f8056))) (q (q (w 0x1c3c44d81dd003a 0x11f407c80fb015e 0xfc15f8b1b13ea 0xac01783811206) (w 0x594678401d8036 0x6a40a488af1136 0xcf404184db186a 0x7a41888445068a)) (q (w 0xfe2d4801b0056 0x30240b2814f04e9 0x11f45b080af1136 0xe0400e803f057e) (w 0x93c015801b005e 0x6e0158b770056 0xeea00ecacb0eb1 0x1594455402b8cb6))))) (q (q (q (q (w 0x4543cf8b94805f 0xf9c1f5863e807f 0x73c40d870e80bb 0x1c42032c2d5174a) (w 0x18bc16b4083883a 0x3e604785ce8147 0x3ee00180070165 0x3f61c980710c6d)) (q (w 0x3fe1cd80690c6d 0x45208cc501119d 0x1a604780b900d2 0x522095c3431105) (w 0x141c57041419552 0x53e0cc88fe828f 0x55e1a9834f0c75 0x2eb20b2c5b90da1))) (q (q (w 0x87c5b1416786ca 0x39c03d832a82e3 0x20e14d808282e7 0x59a0bac5510e95) (w 0x61c29541678a9e 0xeea0ecc5a90962 0x7fc17382450ffe 0x196c50e41dd891a)) (q (w 0x35c06587e883d3 0x7e61b6840683e3 0x15bc10fc2390b41 0x7ac0fb8a9284db) (w 0xc3e0f5870e84eb 0x2772188c33d0651 0x16fc39d43139542 0xcf658b85848653)))) (q (q (q (w 0x140448789eb08d9 0x15bc0a484b11042 0xfc3964341922a 0x2fc4543403f999e) (w 0xd1e2788aea868b 0xd2e26b833b075d 0xd7629b86970d71 0x2341da83d30e99)) (q (w 0x124423a88d705ce 0xd9435c86790b0a 0x82429b853b0a9e 0x1c5c35c86970ea2) (w 0xd86194834116ee 0x2eac16981290dc5 0x168414d82bf0df6 0x16544d787b48253))) (q (q (w 0x27a40a44381883a 0x165c63a84c2871b 0x227c359438f89c2 0x22f406c84b10676) (w 0xafc2d48149082a 0xe3c2d1838d0536 0x1ca425e88e90cfe 0x277c1b2856f06c2)) (q (w 0x1cec5bb83290a9e 0x2e0c3de438f8eae 0x140c4c4870f05ce 0xe4e3ab87510b52) (w 0xe34270859716a5 0x1d3c1b6874d0726 0x1ca4474867f071e 0x277c2b6856f06c2)))))))) (q (q (q (q (q (q (q (w 0x1a5c2a7853703fe 0x1d5c1a083290d72 0x1b241c0438d96ee 0x2cdc0a48c390962) (w 0xe062ca856f0652 0x1ef4173887107a5 0x1d341c0870f1706 0xd9435c85d30ea2)) (q (w 0xd04194854f13be 0xe343ab8b770e2e 0x2a2c06c8afa8703 0xdb43a78803087a) (w 0xca42a789df0702 0xe342ca841d0eae 0x4c01c85e68703 0x2e0c26381c10f7a))) (q (q (w 0x140c4ee870f0322 0x80c1c685990702 0x153c2b785370416 0x19fc35c86970ea2) (w 0xca41b7860711d2 0xd045bb873b0e2e 0xe063ab83610e52 0xa6c1488a5b0b3d)) (q (w 0x36438782d30a06 0x12bc23b897f1706 0xe0409485850922 0x1d443ab83610e52) (w 0x23a433f86b90cf2 0x2ddc39d85db0c52 0x88a094c3290682 0x88e5bb85631756)))) (q (q (q (w 0x88c3ab845f0251 0xd043a884bd08d2 0x13c44f5824a8253 0xff2094c1290ea6) (w 0xba423a4223823e 0xf8c04983b88497 0x1d3c1ce87288523 0xa1e429828685d3)) (q (w 0xef21a0c11f11b9 0x29e447443618cb6 0xe3615b81ec8703 0xe3e5e38a530291) (w 0x5221c9c42308ad 0x1404295439b8476 0xadc14b439d894e 0x138c2d788ec874b))) (q (q (w 0xeb60df82468753 0x8a21dac0cb11b9 0xd5422c43c18102 0xf362de87ca86ab) (w 0xf9e0aa87cf0485 0x8b41f5c06b0b95 0x185c1698243048e 0x169c0f181df0c66)) (q (w 0x8b42e543fd9292 0x8dc4b08a18880f 0x1aec2cf440995ae 0x2fd454c442f857a) (w 0x110e2818bce8883 0x148c0e784910f4d 0x13c435f44458a52 0x111e5fa8aa1106e))))) (q (q (q (q (w 0xa542a6804716cd 0x103c03f83868893 0x8f44a84387873e 0x8f610d84ff15a6) (w 0x18da1cfc5031539 0x247403683910072 0x3c3318c53019a 0xc0c06488dd0f9a)) (q (w 0xc7a066c7b5116e 0xf7431f440f865e 0x20ec16c447d87b6 0x5de431817688ff) (w 0x23d2246c2a30d5d 0x2bcc20b44958aa2 0x46c3384415882a 0x129619488e88237))) (q (q (w 0x12ae3b780d70e65 0x702256c20911fd 0x133455341c183b6 0x109e2138232895f) (w 0x280a259c8a10251 0xe441bb44c7853a 0x17221bbc3bb077a 0x44c0a98283053a)) (q (w 0x169c2ec889111ae 0xbb226bc2cd0652 0x24447744db85fe 0x2fb40c587e28a3b) (w 0x168435d89dc8317 0xd7622f835c8a3f 0xee2293c40b0899 0x1ae432c88b71666)))) (q (q (q (w 0x4ae19d812a8a6b 0x150e3c681db0e95 0x19a22adcb510011 0x268c00d456f8aa2) (w 0x1a9436f45798b52 0x16364b18c7a8b13 0x7a2cdc4230765 0x14c42f9401f8306)) (q (w 0xa6c19489648a63 0x88459b890312a2 0x4ce127873b0266 0x52409982590dc5) (w 0x4ce2d58b37047a 0x1d3a2e5c3e30ff1 0x3ec08a8b7b145a 0x2ec445940fb811a))) (q (q (w 0x5c6003817100f6 0x33c22f0c22116fd 0x1784023883d0902 0x8840028171049a) (w 0x11a426a805e82e3 0x9340c185ab0902 0x137428544818442 0x8ec5be824c89ab)) (q (w 0x93611084810a8e 0x9340b88c070165 0x1c3a059c5ab0472 0xee194883d0076) (w 0x151c2cb847909a9 0x11416580dd0076 0xa6c046824f01c2 0x8842d582390266)))))) (q (q (q (q (q (w 0x2cc055828d0186 0x16ac0b88009049a 0x23940d1850a8077 0x5c401d889d0012) (w 0x4201dc5ab0266 0x22740c880fb0bfe 0x181408a80570186 0x1b8c314811f0bd2)) (q (w 0x76c0bc825905a2 0x1d5439d81490012 0xec23785090e1e 0x93c194823f0472) (w 0x93414d808d02e2 0xa42008c1330b56 0xf8c32b87f902ce 0x47c16887590c52))) (q (q (w 0x1b8c3a681db04b6 0xca43aa873b0292 0x1d6201dc70f049e 0x153c12d811f0b96) (w 0x1cec0a486e30e9a 0x2bc11c803b1566 0x93c14d8011014e 0x9342d581330442)) (q (w 0x1cec1a086e28023 0x30c046824f0652 0x2f42ad80a713ea 0x1d1a008c24d0022) (w 0xca43a1874106ba 0x1160f581ca8077 0x104a053c1eb0885 0xf7c22b40b386b2)))) (q (q (q (w 0xb841bc8a5881c3 0x47e0e78cd681f7 0x26b2099c439128d 0x93c1944167857e) (w 0x936225897482e3 0x4a2148c5630a89 0x141454f412992c6 0x8f6281823c8597)) (q (w 0x332a1a0c58d0651 0x10e450b435d8a02 0x110e2d989d487c7 0x2b92240c5bd1749) (w 0x16ec1aa44d58a12 0xe4e2d8839286ab 0xb226ec5091489 0xb7c12b402d8b6e))) (q (q (w 0x5ce003817284af 0x12ca040c0810641 0x320c655432192c6 0x142e2d78cd08967) (w 0xc22adc5b111e1 0x16f4032403185c2 0xa06140844880cb 0x1452099c40b0265)) (q (w 0x16e444c44498b7e 0x11162dc84448a2b 0x28a204c1a50811 0xca416a40a38b7e) (w 0x15dc016458d859a 0x3ee22580fa805b 0xaa22c0c5b50b01 0x16b424a42a989fe))))) (q (q (q (q (w 0x12362d9848c892b 0x1522018c35b0061 0xae414a8877070e 0xa6014802486b7) (w 0x12e02583f50181 0xc42060c33f0b45 0x108c37343118822 0x10462b285dc870f)) (q (w 0x13760a484a709b9 0x15962d481eb179d 0x148a2d6c84b0725 0x13cc1a5852918de) (w 0x1d3c47b875a8697 0x265c5048b0b0896 0x13841bd85450a9e 0x16a4171844b075e))) (q (q (w 0x45c08380dc875f 0x1b9c048871a81bb 0x292442482968a47 0x210437945af8b52) (w 0x21043b945b38f26 0x235a2dcc4230dce 0x8c03145bb8122 0x17e22dec0a907a6)) (q (w 0x5de0d185a902ee 0x16a443085bd0012 0x16e42c845bd8102 0x16462d98b0b0536) (w 0x176c35185b90b65 0x225c64745b39616 0x16442d98c9b022e 0x19ac35186ad0b7a)))) (q (q (q (w 0x28245858a5f0bb6 0x112c1bd85450a9e 0xb8449e8081132e 0x327c3d940819476) (w 0x108c09887b28b23 0x19ac64d89390b22 0x16465858c8f0bb6 0xbe40118003035d)) (q (w 0x164443080ab07a6 0x16a4040824f0442 0x24f45048a3b05c2 0xebc1bd85450a9e) (w 0x1c2a040c9970896 0x6be3ba8739019a 0x6bc57e88270141 0xf408640a18e76))) (q (q (w 0x52201ec0f301de 0x225a040c081121a 0x45c6478c93056e 0x123c5908a6a81df) (w 0x2042d48923078e 0x2c1c0a440f38442 0x10362d4840c875f 0x5242538c49090d)) (q (w 0x29b22c8c5a909ee 0x10340a482e5028e 0x103611080810b52 0x15041788a1307a5) (w 0x15e42d4897305ca 0x16ce1f687b285e3 0x153c2dcc6e30eb2 0xb7c3e183c70a8a))))))) (q (q (q (q (q (q (w 0x2c42d4882d05e2 0xb92178c2250442 0x1034178898b0b22 0x3ce10980f30102) (w 0x16a407983af10c1 0x123c0b4814881e7 0x3ce2d480f305ea 0xf1c24285ef091d)) (q (w 0x16a407981698a9a 0x5a62d4816881e7 0xbc63a784830e51 0xf1c1138cc3091d) (w 0x5a407985a90706 0x5a641685b881e7 0x121c113c18f0291 0x129c62443af8b52))) (q (q (w 0x262c17284f70292 0x58c4308168881b 0x158c1d7840d0292 0x15142a780810b52) (w 0x84c491416981e6 0x3ce04080f302d2 0x1532018c0310825 0xc20b4c383044a)) (q (w 0x1d6a018c3bf078e 0x323c394874f1792 0x1f6c59d870f193a 0x93c2d4825904b6) (w 0x45c01e80dc8427 0x112c0c3821281bb 0x147437142138292 0x22c03a80e2875f)))) (q (q (q (w 0x1b2c09286528117 0x16a403140e38e9e 0x522206c861024b 0x21aa022c5a9008a) (w 0x16c416444838b52 0x99c58542c982aa 0xb243a8448f8652 0x1c3c38b82c98eb6)) (q (w 0x84c206814910d6 0x1d6a2c8c5a901e6 0x114071cc1901c6 0x164438b82c90e1e) (w 0x1034109844b01e6 0x84e613875a808b 0x142a022cb7d0089 0x2aac43042c98846))) (q (q (w 0x1ae43d188410dc6 0x5242d48c7b0eb2 0x10360228bd10ac6 0x16a429480b30e1d) (w 0xb9401881488b23 0x13dc38785970a8a 0x2042d48b3b0b22 0xd6461d4031808a)) (q (w 0x52420985a905ca 0x2cec387859109ee 0x103402280810b52 0x103413a8148881b) (w 0x5240c3803084eb 0x9d42a78bd10b42 0x2662018c0450af2 0x2b0c3764275991e))))) (q (q (q (q (w 0x32742d3863304ea 0x2cea13ac24f02e2 0x16a413a870f030e 0x25240ed875484eb) (w 0x61c59d870f193a 0xa6c06e81710b52 0xc4225857904ea 0x964045824f0222)) (q (w 0x1d22045c1490102 0x2d643ac40dd824e 0x153c3aa81118ea2 0x20b407986b90f46) (w 0x1140458bd10ac6 0x1e8c08840318062 0x20b43aa86b90117 0x33621280cc8223))) (q (q (w 0xaa2088c54f0221 0xefc45541718696 0x1142b182910292 0x10365f8873a84eb) (w 0x10322c8c86310c1 0x168443b85b98536 0x16f601880450af2 0x3232014c1610051)) (q (w 0x112c02282a70b72 0x92153c03102d2 0x203c0048183031a 0x5a402282a7057e) (w 0x15041e383c90062 0xc241af42a78b7a 0x149429584f706b2 0x21844aa826e86bf)))) (q (q (q (w 0xc2417280630686 0x164413743098b52 0x16a42d189550512 0x13e40d485ae878f) (w 0xbe600182f905be 0x2042bc83090995 0x18c38788b304ea 0xd2401880450b52)) (q (w 0xbe43eb82f305ca 0x3cc04085a906be 0x165c018854d0896 0x2d3217cc545008a) (w 0x1a943714309971a 0xd343a887550eb2 0x6b427a82e5062e 0x1140408309052e))) (q (q (w 0x1c3c07980310896 0x9d41378897022e 0x2ce059852a84df 0x2a4574870f04de) (w 0xc445980810b52 0xf4c2a280450b2e 0xc40b4800905f2 0x17e443080b08153)) (q (w 0xbe41e980a90006 0x60c0c7818d078e 0x5a40228579030e 0xa9c459854d04ea) (w 0x1f5c01840a98062 0xf9c36e426f8a9a 0x16cc39142a78dd2 0xa9e19482a70b76)))))) (q (q (q (q (q (w 0xbe614d82b90819 0x5da184c031008a 0x9ba076c0ed18ae 0xf14014c029077e) (w 0x3b414b81a30786 0x5a405483bf1166 0xc4184844b01e6 0x3b44dd802881db)) (q (w 0xc2405483c3078a 0x7ac41740298062 0xa41fc82df09f2 0xc404085a9028e) (w 0xc242d180a904ea 0x92014c579008a 0x13e42d788fb0306 0xf1422585a9105e))) (q (q (w 0xc242d180310786 0xefc2a68579008a 0x21841fc831505be 0x2a413a80810052) (w 0x13e461285ae81db 0x7d415341478302 0xb7c18a80ed028e 0xa4430870f07f2)) (q (w 0x7fc2a783090b46 0xf0c2a685451166 0x15e405483bf078a 0x112c02280f30102) (w 0xa60a482750062 0xc63dc8653193d 0x1cea022c3af0e51 0x1cea040c75b05e2)))) (q (q (q (w 0x186252872900c2 0x1cec37182a30445 0xca438b8cc50e52 0x11438b40a98eb6) (w 0x120c0a440458e9e 0x1cfa076c1490306 0x3ce3ba872d0886 0x274a017c3ef005d)) (q (w 0x158c48b802f096a 0x18b20a3c1490af2 0x52c24982d30a2a 0x71c36386d70d9e) (w 0x1d542ea81cf03ca 0xa6c39d81778652 0x16742d084e109a2 0x794051418188ce))) (q (q (w 0x135c38b40a38e66 0xa7c664800f009e 0x28e39d83290146 0x1b5c3678b090da5) (w 0xa4c39d81770146 0xca427084d10b2e 0x28e29f854f08ce 0x1b4c16987a516b1)) (q (w 0x18b20bbc6d70d9e 0xca40f282d50116 0xa6c19481770eaa 0x153c05185a30e76) (w 0x112c2d481470302 0x119c0a481790af2 0x22e07686c90052 0x3b436486530eb5))))) (q (q (q (q (w 0x22e225808b0e9e 0x42a051c1871029 0xca43f8875b028e 0x1a943b9417783ca) (w 0x1b020c0c76b0dce 0x5dc36b86cf0d4a 0xa4233844b0302 0x1e7409641778d92)) (q (w 0x306436481770f16 0x1cbc2c4873282ef 0x2ddc39d81770e6e 0x306404582590146) (w 0x1b2401484670292 0x61451c408b81da 0x22c0f585a919ae 0x4c2045c0290292))) (q (q (w 0x323c19487b90062 0xd640c5403190c2 0xc442c85690826 0x22c38781490af2) (w 0x16a420080b28063 0xbc258808b0e1e 0x1902018c0310292 0x28e3a7875b192a)) (q (w 0x12c4059c44b191e 0xd340c5808b10c2 0x14aa076c1490062 0xc41a680ed0066) (w 0x22c38781490b52 0x1d545c183fc8063 0x1cec64783290e2e 0x112c29780a904ee)))) (q (q (q (w 0x1d6464a894a8153 0x1cec076c7510eaa 0x119c0548147191e 0x22c430870f0052) (w 0x323c07640a98062 0x22c3878861193a 0x119c01880a916ee 0x58c09240318052)) (q (w 0xa401884690292 0x1cec0ed84be8117 0x22c430870f0eaa 0x2a629f89508117) (w 0xd341ac802f0215 0x14c36581f70a56 0x1594430870f191e 0xc4234808b094e))) (q (q (w 0x52401485a90652 0x325409087b8805f 0x2a2018cc7b0dc6 0xc2045c8770572) (w 0x15941ce8861069a 0x52413381f508d2 0xe1a018c02f0052 0x112c3ad85930242)) (q (w 0x52424785db0d5a 0x19ac61440a989c2 0x2a42bd40ed8bb6 0x99c0fa844b01da) (w 0x524247802f0b52 0x45c05140a98536 0x7d422580a905b2 0x2a6017814904ce))))))))) (q (q (q (q (q (q (q (q (w 0x7d4054818f152d 0x994018802f0292 0xba018c02f0292 0x79c55440a99016) (w 0x3b601781490b52 0x2a42258c930089 0xbc1278031105a 0x42c16282c28217)) (q (w 0x93c38781470152 0x30ba076c0ed005e 0x21dc4aa82b90a7e 0xbc014857901da) (w 0x22c0f38b2281db 0xbc0a485790b52 0x112014c02901da 0x2f7c44b882d022e))) (q (q (w 0x20b4022408b849e 0x22c1628c9304ce 0x5242bc844b0052 0x2a4018802f049e) (w 0xc609086e28053 0x23a414d84eb0dbd 0x7cc13382d901de 0x2a408b8ca70242)) (q (w 0xa4247802f049e 0x99c65240458292 0xbc0548423008a 0x1d6c0a48029091e) (w 0xa6014844b0e9e 0x57408680270095 0x21c43085790576 0x9b2013c1370052)))) (q (q (q (w 0x1d6a017c0290af2 0x116014857910ce 0xa4022856b0eb5 0x1b8c09080a2808b) (w 0xa422582610b0e 0xad45514045808a 0xe44567404b8436 0xfc0898c530806)) (q (w 0xc0c3e686630bae 0xa2045c6410f6a 0x87a022c04504be 0x1d3a054c0290af2) (w 0x202045c1af0116 0x206225804501b2 0x152404083831919 0x8ec11c82310152))) (q (q (w 0x206014844b039e 0x2a63a784fb0e51 0x2a455c8b85177d 0xaf41b281c90322) (w 0x137c2d085490536 0xa42bc844b0b52 0x20443080450652 0x6bc030874e8153)) (q (w 0x135400481c90346 0x2b2406c832908d2 0x7240d2808a81db 0xca42d4852f0762) (w 0x204430804501b2 0x22e22580a91592 0x3be01483830439 0x112c2d4808b01d9))))) (q (q (q (q (w 0x2a40408861008a 0x86c050408181de 0xca401480810a8e 0x2a4564804501b2) (w 0x206014823b0896 0x230412a83ed0dc1 0x18a42eb8131156a 0xca42ed87cd116e)) (q (w 0x11406c83290796 0x22e2258ac90102 0xf2c5f881f11171 0xd941a2829b0652) (w 0x137c2d085490536 0x112c04585870ad6 0x11406c80290af2 0x44c201408b8102))) (q (q (w 0x17a432e803f0a46 0x8e41698c8d0c52 0x364194854906ca 0x159c0778081008a) (w 0x22c0178ac90052 0x28601482310896 0x209c37b82af0e71 0x2a410d8c8c8153)) (q (w 0xbc22580a10536 0xa4045856701de 0x109c1b288d88143 0x1cfc37086f90e96) (w 0xbc05085670e2a 0xa422580810116 0x15ac580402f808a 0x1d3c030875a8103)))) (q (q (q (w 0xbc04080450896 0x186014821b0af2 0xdd201ec03d020d 0x1d6462988b9012e) (w 0xc0c46e874f0e2e 0xec4045c8b70f6a 0x114194852f0426 0x15e404080c30896)) (q (w 0x18401482bb052a 0x84c20140a1805e 0x129446e881d0a46 0x2844fc836504c6) (w 0xca415d82950186 0xbc2bc808100c2 0x2862258029008a 0xa401780810425))) (q (q (w 0x3ca054c44b0af2 0x11401785790102 0x3b6050844b0052 0x3be2a4836505d1) (w 0x159c39480d70115 0x2a407783290a5e 0xec42ed862901da 0xa402280610652)) (q (w 0x1522045c0a10896 0x18601480610476 0xe0c01382390079 0x323c04380610792) (w 0xbc04581170d92 0xa42bc844b008a 0x93c12880b2804f 0x8ec11c85a104a6)))))) (q (q (q (q (q (w 0x9e2bc8029004e 0xaa014cca90a31 0xbe30a802b85ce 0x1c3a022c09f0e39) (w 0xc9c4d340618a0e 0x1fc03e87e48117 0x28642f871680fb 0xf641ef8b5f0e99)) (q (w 0x2ce16b87428153 0x1cb406580d70ded 0x158c45540ed970a 0x1bec150873a81df) (w 0x42e04f871681e7 0x317c38d410d91ba 0x6600c8474824b 0x2b020a3c23b043d))) (q (q (w 0x1d3a0aec005004e 0x58e45b86fb084a 0x5de19783370981 0x46657883430231) (w 0x3be5ef80ef117d 0x5220c0c9a10695 0x16c447a418586ba 0x6be56a871e8317)) (q (w 0x1f220e3c3df0f71 0xc1c07f41f58332 0x13c44be82a881ff 0xad4619421d89fe) (w 0x95615a8a46843f 0x7ea133c5031681 0x1459841fb8862 0x1fc03d85e084df)))) (q (q (q (w 0x1ee11088b3179a 0x25e43da85130919 0x86506802084eb 0x19ac22a850f0929) (w 0x22d438442a78bb6 0x91403683728553 0x93c11686f50b86 0x250c0da86f90ba2)) (q (w 0x1cc23083a90cbe 0x169c35c86170d2e 0x1a8c2be8b59093e 0x182c33a864f0bb6) (w 0xfa42278bbb176a 0x10a421682a907be 0x15442c385b51562 0x8b454240738e12))) (q (q (w 0x15f45ac849f093a 0x18ec27485510b6a 0x187c24a869709ce 0x154428585b50d72) (w 0xf941f485db0d46 0xaa603987090b6a 0xaa42ed82a71429 0x1c242a885b500e6)) (q (w 0xa9e5e0846280e7 0x2fba154c1990f92 0x2ea415481d303ae 0x282c44a85488553) (w 0xad601385aa855f 0xa442a383831415 0xf3a15dcbdf0ac6 0x9c4e882e50822))))) (q (q (q (q (w 0x140c58e87ea857b 0x1fca161c587073e 0x63c25c81cb02de 0x9c411889310a06) (w 0xe7c0c7824f0586 0xfb42d6416f8b0e 0xb0c0b7813e84e3 0x223c113416f92c6)) (q (w 0x9c42b786ee844f 0x1c2404883b484e3 0x12c13886f10e46 0x258c0a48b0b0476) (w 0xe3408b8491049e 0x63c113816f027a 0x12e2c383fb073e 0x144428986890cd9))) (q (q (w 0x31e21e80c6827b 0x9120b7c1d51291 0x185c04888dd04f6 0x140c52142278b4e) (w 0x12e0f7804a84e3 0x46449981c30255 0x83c42c411989e6 0x70e02483468257)) (q (w 0x1ad2107caeb0a51 0x3e402e42c38462 0xf9411787ba80bb 0x1efc2be81b50606) (w 0x18a435c87a305a6 0x5b401640f98bb6 0x70c5f642d582d6 0x259413d88d68387)))) (q (q (q (w 0xba6166832911ba 0xa5a015c02b0f99 0xc640c884190106 0x20e27188cd0986) (w 0x1804102836b0a75 0x157c34286870b82 0x6dc0bf851109de 0x29ec18080390026)) (q (w 0x1a541b7867b166a 0x117c5fb833311d2 0xbc62a883a8840b 0x182a183c5030e1d) (w 0x532184c41f0842 0x81c15443158332 0x182434082090402 0xaa62d3836f062a))) (q (q (w 0x258218bca630ead 0x12740ad42c18582 0x15f4229845107ca 0x1a8c3358551116a) (w 0x56e2d885db0d5a 0xd6a193cb6b15ad 0x60c14781490ad6 0x72415a81cb003e)) (q (w 0x13e416f82f6803f 0xa040048955004a 0xa0615c828f008e 0x185432d8b0f0775) (w 0x1b943a687171252 0x1f5c01282e7049e 0x2d4140880d03fe 0x2b5c2b187f5049e))))))) (q (q (q (q (q (q (w 0x2e8c0a4818d0306 0x60c0e281a30572 0x2e8c2818a9b0292 0x7e00f8509107a) (w 0x52412a856b15b1 0xae400f81ef03ce 0x5240f78ada803f 0x149c0a3402583ce)) (q (w 0x140c59b8141106e 0x258c18981a5064e 0x7c15c824f004a 0x1dbc2c08772803f) (w 0x259c2d5840b0ed6 0xd6c061841d0eae 0x20b443b8ad7099a 0x2fd45508231106e))) (q (q (w 0x1d3444b84470476 0x2c3c00f82b9049e 0x86c1ad402592c6 0x93c37240b58ad6) (w 0x19bc21584568283 0x91c31c8615018a 0x1ec402b86fb0932 0x31ec3a887590276)) (q (w 0x1c3c08b8b830d96 0x1d344b18b0f004a 0x14c0a0801f049e 0x1c5c371801f0e1e) (w 0x8dc56b4025849e 0x116a062c9511432 0x7744a841418b6e 0x122a0c6c50117a6)))) (q (q (q (w 0x7fc29f8245005e 0xbe4a88ad7064e 0x1104268802b0911 0xbc28282cb0626) (w 0x60c0c7818d105a 0xae12782b903e6 0x52c37187b10eb1 0xbe28284d11352)) (q (w 0xbc14b840b0a3d 0x314416890b089a 0x12440a480b50572 0x2c3c372802b0976) (w 0x7c4b180250a42 0x242a017c24f0e9a 0x167c2ac8237186e 0x4ec25d802f12aa))) (q (q (w 0xac0a480b5018a 0x1d342908b0f0dca 0xae400f8963049e 0x30c3d7402f804a) (w 0x167c20e8237052a 0x273a0c6c2b912aa 0x7c12789ab09a2 0x2c3c0c689e70a0a)) (q (w 0x52405a80c5105a 0x9415c801f12c6 0x2c3c372802b005e 0x258c0128521022e) (w 0x111c127874d003e 0x2c3c372802b0292 0x93c4b1801f0e9a 0x1c3c2098521004a))))) (q (q (q (q (w 0x29ec387402b803e 0x20b45d982d9039e 0x111c0c88187004a 0xb6400f81ad09a2) (w 0x2a8441b8043095e 0x93c44b823b17ea 0x1fd415c802b12c6 0xb7c27b820e803f)) (q (w 0xae2a68756804b 0xbe1b2845d0a66 0x17c2021c56b18fd 0x169a05ac9050682) (w 0x5743ab40c58682 0x1d0c1788744822f 0x1cc382415d8e96 0x61e5a3878080e7))) (q (q (w 0x63606b82a30505 0x1d5a0c7c37f0ead 0x119c3ab41dd8a92 0x7be297857283cf) (w 0x11b20f9c7d70ead 0x14f43ab420f8a5e 0x8c61a082d68437 0x8a211bc34105a1)) (q (w 0x14bc1c542298a5e 0xa061a0845a84ab 0x1d5a15ac34108ad 0x15a43ab42cb8ac6) (w 0xb5e1a0857e85a3 0x1d5a17bc3410af9 0x15043ab431386f6 0xcce1a085168653)))) (q (q (q (w 0x11621a1c3410b1d 0x8843ab43458682 0x89611287568443 0x1d5a169c34105a5) (w 0x14bc235434790f6 0xd2e1a088b68693 0x235a1adc9230ead 0x245c3ab435d8682)) (q (w 0xdd61a086b086d7 0x1d5a1bdc52f10c9 0xd042ed437f932e 0xe1e1a087b28707) (w 0x1ae2044c0890ead 0xd04474438b8682 0xe7e1a087cc8723 0x1d5a1b7c34106dd))) (q (q (w 0x24f43ab43a99152 0xed61a088dc875f 0x15721ddc52f1389 0x14bc4e643bf8682) (w 0xf1e4f88756878b 0x1d5a1e4c52f137d 0xd0451743cb9476 0xf4e4eb8756879f)) (q (w 0x1d5a1f3ca690ead 0x14bc11543ef94ca 0xfe61a087b88457 0x261a1feca4f0ead) (w 0xd043de44018a5e 0x102e52587568807 0x1d5a206c8190ead 0x2cbc3ab44119566)))))) (q (q (q (q (q (w 0x10ae5af8756884f 0x1ed2218cb5d0ead 0x23543ab44418682 0x11462978a18888f) (w 0x1d5a229cb9b0ead 0xd041cc445597be 0x5361a0814c8733 0x29ea22bc34117f1)) (q (w 0xd041d944598682 0x6e61a081b88767 0x2efa22dc34118a5 0xd0464d44638682) (w 0x11ae29789dc88cf 0x32ea236c34117c1 0xd0461444838a5e 0x19e1a080668913))) (q (q (w 0xf8a245c34111dd 0x11e43ab43e38a5e 0x16e1a0805a88f3 0x88a023c0470ead) (w 0x6c3ab42238682 0x93612687568037 0x1d5a05ec0bd0ead 0x85c3ab435186a2)) (q (w 0x12361a088b8842f 0x72247c3411991 0x14bc563401d8a5e 0xe2629783888933) (w 0x1d5a24ec6a90ead 0x20843ab42918522 0x12be2978a5c894f 0x12b208dc3410235)))) (q (q (q (w 0xd0428e44ad8682 0x12d61a086108963 0x1d5a25cc34117ed 0xd04066423d847a) (w 0x10262978408819b 0x14d2070c34101c1 0xd0435e44bb8682 0x132e1a0859a897f)) (q (w 0xea008c0110ead 0x14bc508403b8a5e 0x13561a08cbe89a3 0x4ca1c0c3410701) (w 0x3bc3ab41338a5e 0x1f603e875681df 0x4320b1c34102c5 0x30b43ab410d8682))) (q (q (w 0x206040875689bf 0x53a273c34117fd 0x9c3ab414f8682 0x2a60548756804f) (w 0x1d5a045c08b0ead 0xd04014416982d2 0x2ce1a080b28053 0x5ba15dc2bb0ead)) (q (w 0x87c3ab416f8682 0x13a61a08c42843f 0x9d2157c2af0ead 0xaf43ab42758682) (w 0x9be297826e857b 0xf02275c8a70ead 0x843ab43c18a5e 0x46629781188043))))) (q (q (q (q (w 0x89a03dc07b0ead 0xd0407c42278682 0x71e1a081c681f3 0xc52102c3410409) (w 0xd0415443158682 0xc9e29783268553 0x1cca021c0430ead 0x644256430d861a)) (q (w 0x102c60182968683 0x13be1c186ac8817 0xbda279c18f0655 0x13dc2b844fb8aa2) (w 0x2ef2283c5a30b42 0x1d4c28ac36f08be 0xf7c3b945178ea2 0x14761c186288a33))) (q (q (w 0x2cd228fcbdb0e11 0xd4c5ea45258926 0x1d0c63887148a4f 0x8240a7452f8e82) (w 0x14d61ec834a8a67 0xe2a29ec2df1969 0x7e229fca1b0cb2 0x170406a81f98072)) (q (w 0x4b41a582fd0612 0x198c29f8099013a 0xc8c126412d873e 0x151633d836e8a83) (w 0x1c3a28fc51f0ee5 0x54121454789d2 0xf7c2c04015848a 0x11c03c84528a93)))) (q (q (q (w 0x92a023c3e7062e 0xdb400b424b860a 0x8d403a8228802f 0x245203ac295020e) (w 0xe7a083c1eb0736 0x5743a4423586c2 0xc16277871082bb 0x11221b0c7ef0461)) (q (w 0x2bc137439b87be 0x13be293844087cf 0x1cda2a6cce10f25 0x1f7c0ee451f8a3e) (w 0x40c1d580870aea 0x13fc0c040878212 0x2e407f80ba8207 0x9840c240b9866a))) (q (q (w 0x73c14d81c281ff 0x191a084c23105a6 0x9cc1184181886a 0x10fc2d241858c66) (w 0x9c22641dd874e 0x794091836284e7 0x14ec17389e48247 0xde417243a788ea)) (q (w 0xeae07e83b886f3 0x127221ac1850e1d 0x154416443cb8796 0x1d2439f874b0e86) (w 0x4d41b083548593 0x8dc155815a826b 0x1544285851d0166 0xb3c155813c8167)))))))) (q (q (q (q (q (q (q (w 0x2cc0f1895f0316 0x1544164850b0eda 0xfa424f87ba8167 0x22d415682ab1656) (w 0x10a42168c6305e2 0x2ce16485510166 0x3760f180dd0461 0x197a09ec2cf09dd)) (q (w 0x3740a2813d02ae 0xaac06285570c66 0x1e14182850b055a 0x2ce16480b31272) (w 0x3763c9812717ad 0x51409e84210c75 0x112414e83e907ca 0x314319812705a6))) (q (q (w 0x4f20abc1df03c6 0x77c0f182b1084a 0x80c607824282b7 0x8bc5f2877f0a12) (w 0xb4c22483e502b6 0x18cc1c585d30f46 0x1e4c3ba8157018a 0x150c38781270592)) (q (w 0xb24059872501ba 0x9c48540b38a1a 0x3761e68754804f 0x3141b181bf1741) (w 0x344009897082af 0xed411a83dd006a 0x91a0adc36d0a7e 0x25ea11bc09b02b2)))) (q (q (q (w 0x6a4426421d843a 0x5061ef81408353 0xa02156c1c70eb1 0x8740b842b187c2) (w 0x9142f6811482e3 0x5245aa8adc843b 0x1d141868afc8593 0x1de03b8116859f)) (q (w 0x21f2178cbfb08b1 0x117c3c04305814a 0xd861518afc861b 0x3121abc04f06ad) (w 0x1c8438781890c1e 0xf8609387448313 0x2172214c44b09d5 0x93c44b442d8896))) (q (q (w 0x113622584f2887f 0x1022066c11d0199 0x9dc247411d8572 0x3c04c85ce8813) (w 0x1276064846288eb 0x11a275c18f082d 0x49c3a544ef82d2 0x142e2a28b3489e7)) (q (w 0x3f20c2c1850189 0xd400982fd066a 0x48448282b10696 0xee42eb83830cd6) (w 0x2561cf865b012a 0x2ec034800d01b5 0x35405c4069806a 0x45415a8281001a))))) (q (q (q (q (w 0x17942eb866f0176 0xd5a006c0910242 0xc2416e85c10c9a 0x145205cc41f0842) (w 0xffc50740bb840a 0x3f60d3899c81b7 0x8720d3c3d907f1 0x46410742058122)) (q (w 0xf0c4e88499090a 0x112c13985a9020e 0xa1c12141078946 0x3c430c87170412) (w 0x3c4314823081e3 0x466104820481e3 0x81643487e105a5 0x18da140c1530611))) (q (q (w 0xcbc01c836907d2 0x24745ed82b5068a 0xa1e21286630cde 0x7ac0a3c1470291) (w 0x112c109841d0563 0x262c28384dc85bb 0xcbe0e481910a2e 0xafc2d184e105ba)) (q (w 0x107410984250df6 0x83c1d88b810b52 0xcba16ec44b04e6 0x112c139820f0b52) (w 0xbe415885a309c2 0x18fc18e85ce8563 0x116c202800f06e2 0x198c06583b5091a)))) (q (q (q (w 0xd8c39d42f9873e 0x124429581cf0fea 0x1d4422f81770032 0xbe437d897f1316) (w 0xf9433c8681069a 0xdbc2208c9507d2 0x16a43ac834b0716 0xec45c0844b04e6)) (q (w 0xbe429a812885f3 0x112c139820f0562 0x306a158c2dd0ea6 0x62083c5a9020e) (w 0x1384248818b0aae 0xe2c33c85290a56 0xcbc0e78362865f 0xd34181868102ee))) (q (q (w 0x117c329834b06de 0x9cc2d481070ea2 0x1cec16e87530896 0x2e04158875b0096) (w 0x138422241078762 0x743298495069a 0x12c39d81070eb2 0x16a416e82b10eb6)) (q (w 0xec45c0844b04e6 0x28f4061848c8097 0x257c0dc829b06d2 0x41e1c186ad097a) (w 0x41c00e81d900bd 0x194c320834d0606 0x694286875b0426 0xd24217838e80bf)))))) (q (q (q (q (q (w 0x17c0d2884d09e2 0x2e0422582730096 0x73c078404b8762 0x6443fa81c90e76) (w 0x1c5c25884ad0dc6 0x331413985a90586 0x2e04225848b011a 0x17e02587290762)) (q (w 0x123401c837111a5 0x198c3ad821311a2 0x17c0a440f1873e 0x3c40b88349014e) (w 0x12f4245845b001e 0xec45c082730b52 0x112c0258cc50e52 0xb1c4bf850680bf))) (q (q (w 0xbe41f98128814f 0x5240538147083a 0x1d4c2258273041e 0x2e0406686fb00be) (w 0x29e02587290762 0x30ac0e483410e2d 0x18da083c5a903d6 0xc0c18e836906e2)) (q (w 0x194c32088d1091a 0x198c22d875b0426 0x3c08380a7073e 0xec45c082730916) (w 0x112c0258cc50e52 0xd8a025c05f0ea6 0x17e127873b023e 0x94c3ac8c950891)))) (q (q (q (w 0x17c0af814904a2 0x12c3aa824f0e76 0x69456b80b280bf 0x8ec11c8aa104be) (w 0x2eac0c187550292 0x91c39480910dc6 0x29e0a5871714fa 0x2cb2059c9310e75)) (q (w 0x29c13941078072 0x12c06286170896 0x61439d40a780be 0x47e05385a90fea) (w 0xe34498811d01c5 0x7340e78b0d0e76 0xed437d80c30396 0x47c37180910466))) (q (q (w 0x2e0422582730b52 0x12c1cf85d70762 0x12e053805f0e2e 0x1ca466288510959) (w 0x17c38b80a70096 0x12e22582730b52 0xf3c14f816f0289 0x1c5c2e68c9d15fa)) (q (w 0x18a402b8055011e 0x1ca41c1848b0962 0xec45c088610dc6 0x17202fc04b0e1e) (w 0x1541a583b508b6 0x1bec21280cb00ae 0x38e20e8164814f 0x1d640518c951722))))) (q (q (q (q (w 0x1b8c2258c9d16ee 0x2ca051c04b10c2 0xd740df81ff161a 0x30c0628617048e) (w 0x1c5c04880a7076a 0x2184371805f0146 0xec45c0804b0e1e 0x17e0fb839c8097)) (q (w 0x270a051c5c10611 0x12a053c04b0fea 0x190a025c0a70062 0x1cc38540a78b8a) (w 0x97c405803080e7 0x10ec2a040318062 0x63c4f783f48167 0x270a08ec04b0852))) (q (q (w 0x22b417240318062 0x1fc12a411f8096 0x51e1fb80ee8253 0x1c3a0afc04b07ad) (w 0x714387416f84e2 0xb9403f8104830b 0x294042837d07a2 0x13d41b5407f8096)) (q (w 0x4163fa83b6810b 0x41608281210dd5 0x1232090c26312c1 0x6e602583b5138e) (w 0xdd20e2c0c30975 0x28b45184095812a 0x72e025874c8393 0x736371804b1621)))) (q (q (q (w 0x3bc25384a91005 0x8d40ff802e83b3 0x38e071834a805f 0x162c57e41f78eb6) (w 0x7340fb834b070e 0x323c12787590e76 0x2520fbc717049e 0x7dc025874d039a)) (q (w 0x25632086f28097 0x4b6526812d03d1 0xeaa025c04b0dc5 0xbf40098035066a) (w 0x12fc1da834b0cb6 0x24c01ac3f9073e 0x18a049c1cd0396 0x4c59641cd82da))) (q (q (w 0x5c2fa830883d3 0xfe432d8a1d05fa 0x24a00bc39f0696 0x258c0254093991e) (w 0x1702025c6e30126 0xb0c031409398da 0x24445a1406382da 0x7de604804a82db)) (q (w 0x44c3ac83df0069 0x72c0fb8233821a 0x72c5d5804a8397 0x116c23a847c8397) (w 0x1d320fbc01702b6 0x27404942338466 0xdb41d983090132 0x1cac28c861d0f0a))))))) (q (q (q (q (w 0x24e3a683dd07be 0x72a11cc35307f1 0x26dc39c41cb9386 0x7da11dc7750e4a) (w 0xe7c331812503f2 0x7dc04f815a83ef 0x1fd4025415b8e9a 0x241438b404b8396)) (q (w 0x7de60c83f88397 0xa6c39d80d915f9 0x946040814883f3 0x52070c0e10eb1) (w 0x173c33b425f8bee 0x18a139c46504e3 0x12c49f4063811a 0x18e03183b48563))) (q (q (w 0x2cda161c04b1635 0xb7638782c78096 0x1d3217cc2a30409 0x240a013c09f004e) (w 0x12c485431d8096 0x5ec0ce84d6865f 0x12b453e809b053e 0x1c5c245820517ae)) (q (w 0x1ca466287590ea6 0xd0606286170e76 0x1ca41a2c4430eb5 0x2f0430643578e76) (w 0x122c116806b0422 0x18a108c14f09d2 0x35c031422d8a12 0xda61e6870e80c7)))) (q (q (w 0x1c3a031c75500c6 0x18c284836b81ba 0x84c13a875a80c7 0x18c3a742758eaa) (w 0xf2031c2b10e52 0xeec03f82550746 0xf6025813707a2 0x79409a804f0501)) (q (w 0xeec4bf803d0d96 0x1d6c1ec83e9011a 0x1b8c14d80f30e9a 0xe6c17c8449043a) (w 0x1c5c1048119040a 0x1ca406b87550eb2 0x13e02582b100c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,1932094273827037209),(8,122058341539954),(10,93702598165046504173453352),(11,4243210554148874018848),(12,886396504000112936418603008072),(13,121510666362994),(14,138555109056627),(15,139102583791803),(16,623996741539576004203577925746),(18,9335137999662871969968),(19,1058472913675935767),(20,111230473644551594700505136),(21,124258908258418),(22,1035949972367917177),(23,445904196563525654),(24,33),(25,132503030800431),(26,48384350355478),(29,70730646814484620961644594),(30,2576035555139021816679612796717091170876006515),(31,10552519497145680920598),(33,9335133493863415980146),(34,1035927976699158551),(35,8338914727845095194738),(36,1139543212648112304),(37,223),(38,606656211150314794087949148298),(39,5030609575897305667280274920579104),(45,1117019166324744326),(46,3283862732437419278342),(47,1085494517749325969),(48,16040943662),(50,96722588789153246367678496),(51,9150666050929243381894),(52,47525580146855570503396222092427075606),(57,9298276037809067155484),(58,544750443698991235197847158899),(59,1035946122198278258),(61,8338910223695779127410),(62,1139547605325471858),(64,1139531664151781490),(65,63145672581771598898732953907856498786),(66,9335174026811630264434),(67,23021416366234767603445686192931508802038426337394),(68,9335020892325443477618),(69,8670956121169920614514),(73,470998320750045147714119831149771800387616),(74,9297843610326659235864),(80,1540331134025130066),(81,3431504264859693957126),(83,179771359182854),(84,986362543550120025),(89,71032472544650382047158386),(90,47832447057946),(91,1657386792527913033),(92,33853354453479428011999238),(93,307043890308155370335036063782),(94,846779546564911218),(95,9335151511563211907259),(96,1139531665762771132),(98,432),(99,9335052420824390131869),(102,6107389981),(108,12886179873),(109,111832242766699426004688923),(110,131945757794336),(112,1585403414450987040),(113,1139477232084328480),(117,102265051635847),(118,119859250954267),(119,1139547609688113266),(120,623987670500229224385757790214),(121,105563585749051),(124,299612924567086856134174507040),(125,1139531116678127770),(126,8781713157805120544907),(127,9298280541963685781697),(128,13356577748428912345130),(129,1085496717980836020),(130,15704342561),(131,337795262028316678),(132,11807055750386760032288),(133,12214525975),(134,100061396860954),(136,136355885482214),(139,1035946121862733938),(141,175926223003677),(142,8744743097464490475634),(143,968390482211733654),(144,16711688345),(145,7583834129),(146,981886985562406939),(148,981901281160552563),(149,626471413245801540925246644400),(150,36574249204355436173074464),(151,8634076146574324023435),(152,1135043455740772441),(153,76472712537912401219207283),(158,34155548983360943664037937),(160,1585333595127021600),(162,222104838832168),(163,9335174018564957085810),(166,4611951761045328355370),(167,481917599077490714),(168,13208413748962376736809),(169,213858702778378),(171,391848905400508448),(173,539806541522783696297764020256),(174,623996742056138868812214173756),(175,118211594469526),(177,119857237131296),(178,9335043359741414219808),(179,1139531114798792861),(180,1017931725836279922),(182,74962256325246109491847343),(183,132502292406318),(184,9335137999664885547226),(185,8634076146022420242579),(186,9298023770806375309376),(187,1630361895557537869),(190,891425031574052344718489616454),(192,626472924366164547869290889416),(194,96768433111086),(195,9150666053128802877545),(196,8855473083362115977238),(197,68727262249052),(198,11585118278275161350194),(199,120410953375858),(202,32340684347767820887670790),(207,17531121683048928624328710),(211,14563278880),(212,9335137998015013806219),(213,71939794188730202393526410),(215,8634112154473641828406),(220,7969961764346053001242),(224,11142342363015744405542),(225,1139543212648005808),(226,67103463058880802091917334),(227,66526292607008),(228,27505460707176517778759686),(229,1288129554824822810),(230,1071983717189583023),(236,9335174024612539990130),(238,9335115470120399896733),(240,1117024659184517152),(243,129208120270962),(244,319780863518834698),(246,869298093920854161),(247,1117027411990839411),(248,7084400972809869197339),(249,842271545871089778),(250,91277847448039477437923375),(251,131951059730464),(252,12886450332),(253,14020088508102268690461),(254,2973983),(263,15705333875),(264,282282671080314557490545295386),(265,16913219677),(267,69823546729544850863652978),(269,134705409843314),(270,247725469443768342),(271,869297544567668850),(272,102816619585650),(273,292766964819116057),(274,102816350888050),(275,274752016553869337),(276,819754100241612915),(277,6863013045421294633075),(278,1040432130980839450),(280,175926222913568),(281,136353804632096),(282,47834259308566),(283,170431214968839),(284,62128313147424),(285,708177872841491424612241301536),(286,1085498914386649202),(293,13208332681419567013961),(294,990912328974811250),(295,1581239),(296,1139531663279366258),(299,999917328266371207),(303,767553653994712006260964032552),(307,9150670557824788332719),(310,139104932823221),(311,6863013050369096867955),(312,195164521971718),(313,4206335084793312657414),(314,9298239996911312920608),(322,7505041265227561212034497792335922),(323,8701453336216048560971872448167942),(328,1139547610090717298),(339,513466439257415698),(340,4612194984013112729647),(342,136345280970784),(343,614085060385566118166249226354),(344,1974503),(346,193520221224992),(349,626472923849592661209804882034),(350,75264155635162102235725938),(352,136902151217309),(353,1925295),(355,1974447),(356,1139513522344247464),(357,139104933027954),(359,8855301948774091194400),(360,139104664330354),(361,175926223011872),(362,999899734335611001),(363,206716307144792),(365,1468229558783762438),(366,1974318),(372,292766415063351318),(375,76473708738656327737770163),(376,2398310942604207112210),(379,206716307144808),(386,67103537417881881115041939),(387,16175194158),(388,213311497658440),(389,74961592138866218084008086),(390,8855491060922825105507),(391,132503030800430),(392,121509659238538),(393,118211795902578),(394,4612167936026800963631),(395,1017933926738837618),(397,136904835915956),(398,1974507),(400,1139547611097555148),(402,940906974040123966614305194044),(403,9335169525961721348211),(404,134704335839346),(405,8634076146023963771018),(407,1925351),(408,1630361895557636173),(409,1657386792527921232),(412,67103352950441142543343768),(414,75264635318068610969821394),(416,5030617003537541379598759565680672),(417,1711436585663037500),(418,1441290423586218016),(419,986406529451376754),(420,15436898419),(421,6174736416),(424,846779545558401138),(426,1585329197415661585),(427,1441290432110084128),(428,132505379938449),(429,9298276030116244635762),(430,3691397142),(431,76473450493253092195754160),(432,68723839295520),(433,4362469408),(435,9335052420824926757018),(436,95665095450656),(437,131953072807968),(439,424),(443,846853145309220564801958363154),(444,986406530055766216),(445,9335169523761758765171),(447,1139534964968824946),(448,63779392602162),(449,413),(450,1558296054712647739),(452,579423041849184339849221587059),(453,420),(456,416),(457,1585335794418778144),(460,113652751979878864227467316),(461,544997683157803040),(463,428),(466,869297543829495962),(467,61484056442545548688442607980019204146),(468,124259646742642),(470,1396146124343336982),(471,124259109585010),(473,414381199336103968),(474,2147696662),(477,69823657419017042332819571),(479,7707625170669437038695704552898632),(480,950359589014364275),(482,579423041886100378984556101747),(483,9335174018015335997554),(484,67103500542410331765948531),(485,76473745587107379774406770),(486,62126769430560),(489,8191345281052122964082),(496,131954281152545),(497,9335169526510470668403),(499,7932937721842857205875),(501,34456525915544702910005271),(503,1017933926738862194),(504,11806479223652350337056),(506,119311441690777),(508,5906235424),(510,1121520564580032626),(512,6899902034917157068915),(513,517972787932479526),(515,34456636623030742931537938),(516,119850727112726),(517,6936818041062712983666),(518,1139547610090455154),(519,1486237360491945994),(520,1099009712664731762),(521,1179695),(522,67103500542408130997485714),(531,9298276030114096889970),(532,986407080079573106),(533,986407080079450226),(534,986406529451647123),(535,1139540460647653546),(536,1099002568590942322),(538,15975952315807613435936),(543,9150454358654194024600),(544,6174670880),(547,1099002566443196530),(548,544997683224911904),(550,8634062633022300176498),(552,76473708756678421285077107),(553,986406526230118514),(554,1139547609687883890),(555,517972787932512298),(556,26391433527334),(557,50032946708506),(561,32989308600346),(563,1585403418477559840),(565,6936818044912748806259),(566,517946946456313882),(572,9334894775044410531954),(575,106115490021536),(576,11806425149670160719904),(577,569516196250901509626647462003),(580,12987642871351694524448),(581,50031738748950),(583,119859249938454),(586,563016481593196636),(590,32989308600349),(592,891425031574052344718489354278),(594,3408064),(597,1080983769819512859),(598,517946396431958042),(599,1103481976277581939),(600,409860005374984217),(601,14020660535082456154172),(602,4464634540572782411798),(603,9187577558973267247304),(604,58830449360938),(605,67103463356118930945212438),(611,15089945594790528114737),(613,562999987039330336),(616,981904029939548275),(617,15906463915),(618,138548934803488),(619,19647221532260593261690886),(620,9335137998015013798062),(621,1468222412562161670),(623,1139547609419382898),(627,508942496047562769),(628,481918149437284378),(629,8191345281056015335538),(630,61147003124512628533347499552801423432),(631,8338914727844826472562),(633,138551351017505),(637,1693422187489157224),(638,9298240006267967332527),(645,517972787999858726),(650,517973337956999210),(651,1053968764360294442),(652,1117012560395837527),(653,126456722931745),(654,321),(655,104581233963612967367802962),(656,1581110),(657,981884784526180375),(658,108203325485551235583762470),(659,4169342507561641214001),(663,7261682063566002567025611843829807),(664,114852565067372189482188851),(665,4243233054552609906714),(670,136354006147224),(675,783685163061567514),(676,66528037625943),(677,16711688216),(678,1135043459901522009),(685,68725382578205),(688,921139219441970303187357696050),(704,66528037625944),(710,1441187618913386528),(736,213856219643910),(737,13651153631026661179442),(738,216055242899462),(739,218254266155014),(740,213308745809960),(742,222652312666118),(743,224851335921670),(744,224853617901608),(745,3449143),(747,3514655),(748,3547451),(756,3383583),(765,17531343052985563827470346),(771,3481903),(772,3547439),(773,213310893555784),(777,120407060603014),(779,3547447),(780,3383611),(793,3547457),(795,3099395317538511470598),(799,224306009833544),(800,68725584363552),(809,68725584298016),(813,3514711),(814,3383643),(817,3514715),(818,37480131907821365445066780),(823,3514721),(828,3449191),(829,3481959),(831,3416427),(832,3481963),(843,3449203),(844,16175054894),(851,999917328870465671),(868,12886081569),(908,8486186851289478258711),(973,13208413754460270542886),(975,1288079525166710806),(980,193519952724033),(981,13872496542763753201752),(982,1035947773545725979),(992,544999334170386520),(994,3547423),(996,11142297321521979711530),(1002,1855549571292594208),(1006,126457864577158),(1011,9335137999664885547210),(1014,1139513522008596634),(1018,1581209),(1021,176475307655190),(1025,139103053766856),(1026,1117010367546597430),(1027,3416445),(1029,12953485465),(1030,1139516821147631770),(1045,1035930179346415643),(1050,8486484158686758821927),(1051,12550840474),(1055,1918659564040838266886),(1056,206716307144729),(1058,13208332681418425950255),(1060,1071985919098314891),(1062,1139543212648317098),(1063,111834973357709642949214290),(1068,1139544862318485724),(1069,9335052420824927125704),(1076,11585073225236054728730),(1081,34457559077345613054541842),(1082,138546586230899),(1083,1139544860908855483),(1088,74962293218737005958660296),(1091,8634112159971199967296),(1096,17833685210871661313736710),(1097,1135043461982617789),(1105,1121530462131003561),(1110,999917328870744214),(1112,999919527894032538),(1118,8634076146574324023500),(1122,1288061931168702486),(1136,16711581849),(1152,8486502191785355919560),(1153,16175161566),(1154,1288077325875019802),(1155,13208413754460270772294),(1167,614085362801592058547415859383),(1168,8670969634721743126733),(1172,170430141227058),(1179,13429788193594314154028),(1190,132503232192657),(1192,1053945679448522926),(1194,1139540462862344379),(1198,8523395679382683443335),(1200,16711688372),(1201,2040001),(1205,1139544860908806301),(1207,1666466560019808338),(1213,1139543212648267957),(1221,1085494518957662409),(1228,508942496047685664),(1237,1139516821147566234),(1241,1441214007527989280),(1242,76473450479736795956920521),(1248,9335106449725260710062),(1249,1572897),(1256,136903762043084),(1261,1139540462862344349),(1277,819738705199775883),(1278,9335174029561080512725),(1294,12618090910408166268998),(1296,8191327264457341853834),(1298,96768768688167),(1299,224854087524358),(1304,1819489987075645487),(1305,102816485294234),(1307,1139531114798727325),(1311,981904030141407378),(1322,103366643761299),(1324,9335052420824927109274),(1328,8486502191235264069766),(1331,6125438744705404038538038238920710),(1337,31131758528153741401669642),(1342,1396179110363324454),(1343,8781442908838773801098),(1344,1049460773398061206),(1346,8195009592078595304595239553302568),(1347,981890282352779328),(1348,13651113095330943262770),(1350,12483526683),(1351,1080966175620202523),(1354,11142698173774585741350),(1362,995415378779332754),(1363,76473561178222231981219978),(1366,1540348726211133462),(1367,16106790929),(1374,968374537145409671),(1375,224308023312483),(1378,8670987648018593210506),(1380,138553096110173),(1387,1139544862251368636),(1393,67103352950441142543122578),(1395,788223404620783751),(1399,13577348635934797389872),(1403,1139547610761617589),(1406,4362567712),(1409,13355929156955920621615),(1415,136353804386393),(1417,14362542169),(1418,15503966383),(1420,96768768655403),(1426,132504104632497),(1430,207175479537516550),(1435,16175055023),(1450,102816619585704),(1462,999919527893614667),(1465,1396179110363324438),(1467,2039991),(1468,1139513522210095258),(1473,126456051392551),(1475,75264524642109965081100456),(1476,1139516821147631786),(1477,1139544861982597307),(1479,66526628151328),(1483,1630433370859986986),(1484,9150620988537844391975),(1488,238050106335270),(1493,2039961),(1501,224308761436232),(1504,27179474962),(1505,4612203994514123972650),(1515,66524815949856),(1518,35738154827808),(1522,1693419988130340967),(1524,1396146124410445865),(1525,1396146124410372123),(1527,234213022099636242),(1528,532540),(1533,292762566370123794),(1534,9298276025712023109664),(1536,16643727447),(1538,563016479982411808),(1542,130853696225326),(1544,68723839074333),(1545,842267148361449518),(1547,16912711773),(1550,106114953125934),(1574,767542471430880570391409246218),(1584,76472675473257231524511897),(1590,1558304301049856011),(1592,108203104088588605979025455),(1607,12886147105),(1609,10470228001),(1611,1117012566838542363),(1614,1499200),(1620,138554573144173),(1623,1288149352677900310),(1624,1135026965348057115),(1634,14631256091),(1641,114852565094406983399596061),(1647,1080995317913796655),(1652,193521630511121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569185 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a01ec29b0079 0x7943ea404f809e 0x1cec093804e80c7 0x1fe1588754809f) (w 0x18fa08cc04b1629 0x8b41b44135898e 0x31b459641e5998a 0x25c43986630ea6)) (q (w 0xe7c091800f004e 0xf94394848b08b6 0x3741cd844907d2 0x79466287590e2e) (w 0x1d3c158804f00fe 0x13e39d81270e76 0xb9409583a114b1 0x12c1f181c30092))) (q (q (w 0x4ae161870e8093 0x97a0f2c04b0b55 0x81614f829d03c6 0xdea12ac2a317e1) (w 0x27c174425f89e2 0x73c0798bdc8503 0x1ca40798bf085f3 0xe0c314835686d3)) (q (w 0x13c1b4843d06e3 0xde445e4369824e 0x83c4c5804b07c6 0x18a41b4804f06ae) (w 0x2bf21bac32f0706 0xdee2d083798536 0xf8c45e83c50742 0x18a41ba83570096)))) (q (q (q (w 0xda4197804f0706 0xdac284816c86af 0x5b61ab832f041e 0x2fc411882090409) (w 0xe0c314871701ba 0x11bc3aa838b0ba6 0x49c1ab816d0e52 0x18a408d416d8e76)) (q (w 0x30c275411b8706 0x12c1a583b5083a 0x3cc1168546840b 0x8b61978753151a) (w 0x107423343578e52 0x114c275866b0156 0x25741ab86130706 0x12c0b6804f031e))) (q (q (w 0xd3402f86ca8157 0x204156814900a6 0xb1c387822d087a 0x5b439480ab0e9a) (w 0x9543ad4053809e 0x22029c72900a6 0x63c21e83d3025e 0x4641b5405f8096)) (q (w 0x464387405380a6 0x14e09380528103 0xb3a055c4530e99 0xf6417a844900be) (w 0xba4046842907ae 0x17e38b804b031e 0x17c3a682810e2d 0x1d640b6804f0e52))))) (q (q (q (q (w 0xdc419782b100a6 0x7141da404f824e 0x13c39d40538096 0x17e27f8170809f) (w 0xb2079c0f309d1 0x12c02d416d87ce 0x16c137848280b7 0x5c602583d507a2)) (q (w 0x1426886a70455 0x2340b8804b00b6 0x5c61cf85d7195e 0x175c01a879f0a31) (w 0xbf40514035873e 0xe7c32d8a1d00aa 0x1c3c3a783f90696 0x175c049805b04de))) (q (q (w 0x274046839f0cc6 0x13c3a680350132 0x5c4027834900be 0xd63948717009e) (w 0x136427882f904cd 0x29fa02dc04f0692 0x5241b381eb01be 0x97c42c897b0742)) (q (w 0x13c407e805b087a 0x13c1a484d909fe 0xa8424e405b8096 0xd9c06184628127) (w 0x21642d183a10536 0x24c37a843d04be 0x21340c8872900b6 0xd4027834909e2)))) (q (q (q (w 0x2a34079405b8096 0x16c39486990ea6 0x213c28a40938096 0x1d4c3a8819908be) (w 0x22f41b2838b0d2e 0x10f4163870f0096 0xf8c02d87290126 0x42201ac04f006a)) (q (w 0xd043a7405b8a3a 0x153c1bd4093847e 0x1a5c45e83650a72 0x1bea051c04b0716) (w 0x82408d80a3087a 0x16c04983e30e52 0x28943874035806a 0x1d3a049c1cf00b7))) (q (q (w 0x28e3a683df025a 0x1c5c06fc04b02d9 0x1d6406e870f0146 0x12b2051c04f006a) (w 0x73c0a58cc51632 0x1c3c3ac8bd70486 0xd4051820901ba 0x28e394838b0ba6)) (q (w 0xfa409e852709d9 0xb4c224829d07ca 0x161c3aa875117ae 0x18a401a8759097a) (w 0x13c39483830d1e 0x3d42a9866481e7 0xcd41a987510f56 0x3840e383df01d6)))))) (q (q (q (q (q (w 0x1c3c06f874d0712 0x143ac8755079a 0x19ac2c380670006 0x13c07983830d46) (w 0x12c05183fb006a 0x1d4c22f83a68147 0x11243a6808d07b2 0x1c5c104839b048a)) (q (w 0x1d643aa87510926 0x19e42e980a30e52 0xd4079838b0d2e 0x18a41a24035809e) (w 0xd4051c7290706 0x6342988384806b 0x18ac30c865d100e 0xbc206fc2a30c52))) (q (q (w 0x24dc25c40eb94e6 0x1a7c2b082790986 0xa7414f85d10d16 0x142a079c38b0d2e) (w 0xd8c079817f02f6 0x1732079c45f15fa 0xed425c800f0072 0x1584106827b04f2)) (q (w 0xa7c2e881450d3e 0x3f61c58697053a 0x4f60bb84e50665 0xa1201ac0350e75) (w 0x12541a1841d04f6 0x51602580c30aa2 0x13ac08983651559 0x2a415a841d082e)))) (q (q (q (w 0xe0c33580c3005a 0x52e025839f0cb6 0x426023810908d1 0x4243a683df01c5) (w 0x13c1c186290296 0x22c004414b806a 0x4c40548469060a 0x107421b834b06b6)) (q (w 0x12c0c784eb1162 0x5b608984ba8117 0x30c045874d0a9a 0x3240a5870b0096) (w 0xd466287290eb2 0xd9c37d408b809e 0x5b20a5c04b031e 0x3240a5874d07be))) (q (q (w 0x331406187290eb2 0x21a0a5c04b006a 0x2409b82af0082 0x114c1a380a500ce) (w 0x2a436c818f09d6 0x1604031854d0262 0x1c2c025878d0efe 0x1d641c1808b0296)) (q (w 0x13c66287290192 0xb2020c0c3006a 0x1362043c04b015e 0x2aa045c8590436) (w 0x1f72052c08d013e 0xcec48f81ab0006 0x26d4168888105ca 0x13fc278808b10b2))))) (q (q (q (q (w 0x22e025801b166e 0xa7414f806b01d5 0x664274814f00aa 0x2ae1da87510ea6) (w 0xecc0a0824b0171 0x27404c87510e9e 0xe2c1da866b0cf2 0x22c22e874d0706)) (q (w 0x1c3c28680ab00be 0xd7a045c04b166e 0x941ea82e51502 0x73c0b2829b07b2) (w 0xe0c3148bd705a6 0x75426b40258096 0x6d4281870f00aa 0x1c5c5eb82d3004a))) (q (q (w 0x6c18e846906fe 0x3c04683830c52 0x72c3a64025876a 0x22c1cf85d7004a) (w 0x1d52012c04f006a 0xfa409a408b9366 0x116c57e836307ca 0x1d543a8874f0b02)) (q (w 0x1ca43ac8025009e 0x38a012c75b0082 0x12c3ac802d0152 0x19e0258066813b) (w 0xd4027809d0eb5 0xf642c0409d804a 0x1d3408484290e66 0x1cdc3978713013e)))) (q (q (q (w 0x2a60468035009e 0x93408f832308d1 0x10f4044818f008e 0x244384874d0de2) (w 0x234391811b013e 0x241440280e28113 0xe7c2eb81090e9a 0xe0c31480a90112)) (q (w 0x9404e8041076a 0x47a055c04f006a 0x105419184cf03ba 0x11a4401885b0536) (w 0x10a4456807705a6 0x12c0c7804708a6 0x1142a4872080ef 0x2ac03b874d120a))) (q (q (w 0xd401280a90112 0x175c04683830c52 0x13c04e83b5073e 0x2cc1fa40458082) (w 0x11c21488ad08d2 0x1c2c3a686f3031e 0x1c9408d809f0122 0xed404680450e72)) (q (w 0x10401a804f013a 0x1ca2012c04b004a 0x6e2012c02506c2 0xd6211864107b2) (w 0xfc45e08a3106c5 0x1d32020c3830c52 0x31b40a94045816a 0x96012873a809f))))))) (q (q (q (q (q (q (w 0x1de27283350665 0x9639d81270049 0x22628482530399 0xac43aa81230d95) (w 0x1b8c20e803c813b 0x11b401ec08d0df6 0x122c08d84b10372 0x2a63a78729198a)) (q (w 0x2a438b82530635 0x5a055c025013a 0x1d3c39483b3089e 0x2ac00bc74d08de) (w 0xad2055c0250b06 0x23c02e85c10612 0x15c2f4866f0f3e 0x1b8c314863100aa))) (q (q (w 0x1761a989b30e52 0x1d3c044870f0eaa 0xcb4158802504ba 0x16142b683bb05ca) (w 0x22602580250156 0x27404480a90e2d 0x1d541a7805c8113 0xac408c870f0e9e)) (q (w 0x5c012808907ee 0x19cc319808a802f 0xed2044c3d90f52 0x12c42368441007a) (w 0x1ca466287170236 0x27400b8b770e9e 0x5e00b81a7004a 0x2ddc00b815b0e9d)))) (q (q (q (w 0x19200bc46f004a 0x1d6c10982a301be 0xf63a787550e52 0x632032c1e30461) (w 0x1764394875b0412 0xf438b874f018a 0x17200bc2b1002e 0x2c54077870f07ee)) (q (w 0xf6025834f0036 0x107421282510df5 0xf43a6805d8766 0x96c3a787290eaa) (w 0x6c04480ee807b 0x1d3c12d805c8113 0xf439480890e9a 0x1b8a01ec1190e1e))) (q (q (w 0x11541fb829b0446 0x35c022801b01de 0x11638b874f0e52 0x11202ec01b028d) (w 0x9d4394403d807a 0x941588017007a 0x129433f80f2802f 0x942bb87510ea6)) (q (w 0x1160568116807b 0x3ba044c45f01f9 0x3ba042c08513a2 0x2ddc012408f8796) (w 0x3c22d80f0813b 0x1ca43a7848b01ae 0x2a61a484bd00be 0xa7414f8037107d))))) (q (q (q (q (w 0x19443484ad012e 0x35c00787550e2e 0x17641c186290916 0x1ca43a780a9018a) (w 0x1d6a054c09d002e 0x17602e80ab806a 0x35c00d80850155 0x1d34085848a815b)) (q (w 0x2a43a78729015a 0xf2054c09d004a 0x35c0e5874d006a 0x1ca4286839f0bae) (w 0x224434403d8e9e 0x1d5438b875300ca 0x72c3a680350ea2 0xe0c314857701ae))) (q (q (w 0x3142ec839f0bae 0x9401e87290e9e 0xf6054809d002e 0x11a400d82bb0155) (w 0x8ea044c72901ae 0xe7c20e85d7011e 0x2243a684cb0766 0xf43a784690e52)) (q (w 0x27400b80250152 0xf61e381d8802f 0xb7c17083f3042d 0xb2c1e3833c8113) (w 0x25ba047c04b031e 0x12c48084b706ca 0x2bf411386e28153 0x10f4136814904d6)))) (q (q (q (w 0x1c5c394811b0df6 0x28c012809d002e 0x962738b2c802f 0x7b204ec3930e9d) (w 0x1e7c01f86cd0582 0xfdc04a8522807f 0x27c247409587b2 0xa9c58140a38e9a)) (q (w 0x168c58a84e10e1e 0xd437d875b058a 0x1d3c6628753019a 0x25c013801b08de) (w 0x12c24783910cfe 0x93c38b80a30e52 0x2ae048854a8147 0x52056c7290812))) (q (q (w 0xacc0a18a850a66 0x17f43ac80cd006a 0x54c2e285cd0c42 0x12b423681b3006e) (w 0x174c23782cd01ae 0x25c104838b0d2e 0x27c3a6874f0136 0x1ca405680a3091e)) (q (w 0x12c49040158a42 0x11840cb82708147 0x7418a814d0a6e 0xe2c34b82090eb6) (w 0x64c5e08a84815b 0x2fa434b84ad0a66 0x2be104838b0ba6 0x10f42d08c6103dd)))))) (q (q (q (q (q (w 0x2a3407d82c50272 0x1c3c05680af0186 0x2443a686e30232 0x11bc04f80970136) (w 0xd743948759002a 0x151a056c7290412 0x305c2d18b150536 0x184c1a5811d083a)) (q (w 0xbd439487530dc6 0x10a41eb80c307b2 0x2443a6818f08a6 0x2b40468027013e) (w 0x14a013c04b002a 0x10dc10b40af87be 0x81427588b107b2 0x2a34057874d031e))) (q (q (w 0x1d6402583b50186 0x9e00a80ad004e 0x174c39480ab16e5 0x10a2055c0270716) (w 0x2443a686e307ee 0x402056c08d013e 0x3fc0cc811503fa 0x79c45887530186)) (q (w 0xf404482bd08ba 0x1c3c127818f008e 0x2260258729162a 0x1d3402981211625) (w 0x9c05580ad0112 0x2afa00ac521002a 0x9e0cc84b90b9e 0x1b8a00ac0310029)))) (q (q (q (w 0x10f44ed40539016 0x14cc5c18bea8113 0xe2c2e985210412 0x2ae12780150ea6) (w 0x922056c2a90efd 0x5540eb81d31122 0x62406980ad03ea 0xe2c2e98753049e)) (q (w 0x241404f80c50c12 0x1c3c1cf85d700ae 0x2245cb8418815b 0x2242059c04b087a) (w 0x2a3c05ac1d703a6 0x1c040fa81550492 0x34c02b80ad0166 0x27c48288c50186))) (q (q (w 0x1d343a981990a42 0x175c38780ab008e 0x18241c585d3073e 0x11a41c8867f018a) (w 0x91a056c015049e 0xb6c18f40b982aa 0x1924321802706ee 0x171c2e280b90ca2)) (q (w 0x15c02a82070002 0x1c5c04f810f029e 0xe2c32d85d3015a 0xfec023874d073e) (w 0x1d4c00a8469049e 0x1c6a013c70f0156 0x1d4c12781250422 0x2b6013870f0156))))) (q (q (q (q (w 0x37e25582a91961 0x38e0cc80b508b1 0x3ae3c680350edd 0x26c120805501c6) (w 0x24141da814f0e9a 0x37e1cf85d701be 0x5545f580570169 0x1eb406984ab03ea)) (q (w 0x314304838b0ba6 0xe640bf889081c7 0x6d415980f50a3e 0x1164312869d06ca) (w 0x1545e0840d0056 0x26c0ff82010482 0xed40a784e9012e 0x198c06f858701c6))) (q (q (w 0x2b41c1839f0d46 0x66400a8469059a 0x9c38780ab0ea6 0x125c41f40278062) (w 0x14dc1d3806d045e 0x1a5c33c82830a76 0x23406285d90716 0x2ae134877c8057)) (q (w 0x1dfc37484e3028a 0x1a5c1c186ad002a 0xe541b940ad8716 0x117c06fc53b0a6e) (w 0x2445138655015a 0xe2c34b809f0136 0x2dcc10480cf01ae 0x2056c38b0ba6)))) (q (q (q (w 0xe541b98651046e 0x117c29d85371252 0x174c10480ad0ef2 0x35c00a838b0d2e) (w 0xefa056c0cf01a6 0x106420e8441069e 0xe0c35684c50632 0x12c27183910cfe)) (q (w 0x38c13f892881c7 0xf74057838b0ba6 0x12c061809f0976 0x1d343aa87530eb6) (w 0x11a412780ad008e 0x2b600a85210ea6 0x110413e840f0989 0x1ab43258bbb064a))) (q (q (w 0x138c1c8867f0706 0xfc3cd8c9681c7 0x26c0ac80510026 0x138c05b80e3144e) (w 0x2b43d684ab1962 0x9c3a980d701a6 0xe7c2eb83830d1e 0x54290838b0cf2)) (q (w 0x154424f82f6807f 0x1ba415285c90156 0x37c22f87790efe 0x6742e080010ca2) (w 0x11b410484ad0366 0x1a8c12783fb008e 0x1d341c586970706 0x1dac01a877e80a3)))))))) (q (q (q (q (q (q (q (w 0x2540a88bfc8157 0x8bc01585c907b2 0x6cc0ce853702a6 0x11b410484ad08be) (w 0x26c1c586970cf2 0x162015c3b50122 0x173c2ef8bbb06aa 0xdc26240598b8e)) (q (w 0x138c05b80590072 0x19fc1c1868f0cd6 0x13c30540598722 0x16041f483e510e6) (w 0x1bcc22d82690f26 0x93c01580590eea 0x241433181bb0ea6 0x26c04b839f0bae))) (q (q (w 0x2ac07583b50122 0x25c04d809100a2 0xfc48283b50e9a 0x175c013875308d2) (w 0xae00a8521073e 0x22420c833f09f1 0x54415803f887a 0x62027c04b0186)) (q (w 0x110419b850f1252 0xbec18c841d0982 0xe5452c841b082e 0x117c29d853706ca) (w 0x1a5c33c85d30412 0x12c1c8867f0716 0xcc4238807680a3 0x199c1aa83770866)))) (q (q (q (w 0x19ac5138b2d0caa 0xe7c32d83830d1e 0x34c06483910cfe 0x11ea03bc0d7019e) (w 0x5641758249005e 0xbe1c586790ba6 0x12ec01783db00ed 0x144023874d013e)) (q (w 0x12c0618587049e 0xbc01f8a8e805f 0x540dd8469009e 0x3ba017c04b0186) (w 0x19943b9833108be 0x153c27080b717ca 0xe5c1ec85a10b46 0x1b341aa8ce9083a))) (q (q (w 0x12ac07682c503da 0x32406b802f0f5a 0xe0c351868f0cd6 0x161c00a83910cfe) (w 0xfe3fa86e8805f 0x1584159828701bd 0x8bc310869b0ca2 0x67429b81530002)) (q (w 0x824256845f0366 0x24141c5869708da 0x26c04b839f0bae 0x10c0294001876a) (w 0xed4048803f0002 0x14840158587005e 0x9c3a98015059a 0x9e16180018062))))) (q (q (q (q (w 0x19e40ac80130f35 0x2e0c12440138716 0x93c5c18a7c8057 0x9c1c585d30e1e) (w 0x2d43e4402f802a 0x1d443aa803f84fe 0x34c05280570056 0x18241c585d30186)) (q (w 0xfd4371402b818a 0xf641a5841d0146 0x2443a68429031e 0xac1da8905011a) (w 0xfa015c39f0bae 0x20d4089824900ae 0x35c06987ad0956 0x18241c585d3049e))) (q (q (w 0x1b8a01fc015018a 0x1d62021c74f00ba 0x2e0c02184770926 0xe2c33c87510eaa) (w 0x24402a874d04e6 0xed448280970136 0x93c017802b007e 0x175c3878001097a)) (q (w 0x600a8027073e 0x1482013c3e90471 0x2e0c12340018002 0xae1c585d3049e) (w 0x2cdc000c0310001 0x2cc3bf402f8096 0x20d40aa882b062a 0x82406180d717d6)))) (q (q (q (w 0x174c0cc824f0a66 0x541c8867f0716 0x54089802a807f 0x33401a82b28057) (w 0x11c31081b50e9e 0x1d3402a815308b2 0xed448282010482 0xfc015814f09d2)) (q (w 0x93c166839f0bae 0x1c3c0cc801508d2 0x240c3a9802f0a42 0x1ca4018804b0002) (w 0x25c05382ec8003 0x65200ac09f0136 0x92402b820b0406 0x2e2015c38b0ba6))) (q (q (w 0x84c070402f8c2e 0x1d6443a8a88807f 0x2db425c40438ea2 0xe2c34b853b06ca) (w 0x12c1ea40478096 0x1460258418809f 0x1a9a029c04b07a1 0x12c42d405d8096)) (q (w 0x2260258a2080ef 0x298204ac04b15c5 0x12c19540a38096 0x2b6025830a814f) (w 0xd9a016c04b0059 0x12c09740b38096 0x2de0258338816b 0xe2205cc04b04ad)))))) (q (q (q (q (q (w 0x12c0b940c98096 0x460258010819b 0x82067c04b0791 0x12c04140218096) (w 0x34e02582d48107 0x22b2063c04b018d 0x12c27540d78096 0x37e0d2870e8097)) (q (w 0x1c3a070c16b0e1d 0x6ec0d640e382c2 0x3b60d1870e81d7 0x1c3a078c4010e1d) (w 0x2b1438740f395ce 0x3ee208870e81eb 0x2e1a07ecabd0e1d 0x6ec4a840ff8376))) (q (q (w 0x42e27e870e8213 0x1c3a087c1bb1381 0x34c387411388f2 0x45e205870e81a7) (w 0x216042808f0035 0x270a08cc0010e75 0x5c08c411b8002 0x602000c11b0002)) (q (w 0xc343bc401785c2 0x121c0c180fe8233 0xea07fc4a30a02 0xfaa08dc74902ea) (w 0x90c12382ab03aa 0xe0c31482d306c6 0x5a08ec0c50c2e 0x2a94077401785c6)))) (q (q (q (w 0x34c0b74121947e 0x48e13b800081a7 0x49600082b9064d 0xa52093c4af15ad) (w 0x117c02381ff06f2 0xc9a023c7510002 0x40c88047051a 0xbba023c7530e76)) (q (w 0x59c21e80b309a6 0x407282bf018e 0x4ac09280468167 0x11c05980d8808f) (w 0x11aa023c12b024a 0x4270842f06f2 0x2bbc0f180f8825f 0x124c09e812f0666))) (q (q (w 0xdbc34083830d1e 0x1d543ac875108be 0x28dc06c87530e76 0x4ac09280470002) (w 0x1df45e18792808f 0x1e1c0c384fa81f3 0x4be1c186a30f0a 0xdbc340845f0201)) (q (w 0x4c63a981018ea2 0x40409741358322 0x14940498028825f 0x19ec1c1868f0926) (w 0x1d643aa875106de 0x4d4049c7530053 0x1d42023c12b008e 0x11a09ac75b1786))))) (q (q (q (q (w 0xf04053413792c6 0x4519829901e2 0x50610a8000827b 0x20a1c2190001) (w 0x7cc00040df81be 0x3a60748000828b 0x2073c0e70001 0xa3c00040e581ca)) (q (w 0x52e1458000828f 0x20a6c2b70001 0xa5c000414f8526 0x56e14a800082b3) (w 0x20b0c2bf0001 0x48c0d041658532 0x5ae110800082cf 0x2076c0ed0001))) (q (q (w 0x894000416d8572 0x5c6144800082df 0x20b9c28d0001 0x2554000417594aa) (w 0x5ee1fe800082ef 0x2078c0f10001 0x48c0cf417f9356 0x3d607a80008303)) (q (w 0x20c1caf70001 0x20dc0004187946e 0x6365aa80008313 0x17ea0c9c4470001) (w 0x2e2c00041978246 0x6765bc80008333 0x20cfcb890001 0x2f400040bf817e)))) (q (q (q (w 0x6861a88000817b 0x20d1c46b0001 0x33400041a590ee 0x69e1d28000819b) (w 0x2084c1090001 0x4400041ab847a 0x5a60b480008023 0x20d6c96b0001)) (q (w 0x203400041b5843e 0x42e08580008377 0x203dc07b0001 0x43c000401f803e) (w 0x20e0418000821f 0x20e2ca330001 0x304c00041138226 0x1d603a8000838f))) (q (q (w 0x208bc1170001 0x31c00041cd885a 0x6a60d48000818f 0x20e9c2c90001) (w 0x48c03440018fda 0x75e091840680d3 0x1d4a08ec1230239 0x274445141238256)) (q (w 0x56c21c88030b32 0x234099405180a2 0x30c0b983b50b46 0x60c0e6822900a2) (w 0x1cec289836280a3 0x144067841d0882 0x138418c81830292 0x64422f85150972))))))) (q (q (q (q (q (q (w 0x5c09181370ea2 0x5e3aa80470256 0x48c00b81350ea9 0x31c27940178322) (w 0x146c22b8bc30632 0x5c1f0810501b2 0x5e09b812b0322 0x68c14d80250e75)) (q (w 0x12e427080390306 0x25c007845f0a2a 0x1d4409e80c3076a 0x2f7439d40258e2e) (w 0x14ea028c1b10366 0x25c035806d035e 0xdc0288180818f 0x3c3a9802500a3))) (q (q (w 0x4f406183b5018e 0xe2c34b818701b2 0xfdc05c80a8804b 0x2414048874d0dda) (w 0x9439081190012 0x1a5c06287c5076a 0x39c07480c30716 0x960c380d9027a)) (q (w 0x4d2054c0370301 0x3c012875300a2 0x4f406183b5018e 0x1c12028c38b0d2e) (w 0x1443a2878d1822 0x5c012813d01ca 0x1460958047026e 0x13cc072845f0105)))) (q (q (q (w 0xf8408280d90a36 0x4dc00b802500a2 0xdbc3568681008e 0x113200bc12b0706) (w 0x1d62012c317028e 0x1d3438b809f015e 0x5c0768025008f 0x2b5a028c12b08d2)) (q (w 0x2e6165840d02e2 0x1d4c04184730ea1 0x8d43aa875b1742 0x241406180a706ca) (w 0x1f141c186ad013e 0x1c5c1b78681018a 0x2e407680250e9a 0x5c095805108d2))) (q (q (w 0x13bc0108008804b 0x2f943ac4051831e 0xe0c041c6a30ea2 0x1d54218808f0a9e) (w 0xf6426f408f88d2 0xa4432d83650142 0x1d34023839f02f6 0x5c0958469011e)) (q (w 0x200c0608076808f 0x2d203bc0d7023e 0x63c02885750752 0x2c2028c3ef0862) (w 0x1134229800311c2 0x10ac1ec84d4811f 0x23c07280e9028a 0x13bc18b83ef00a2))))) (q (q (q (q (w 0x11c00b812b08d2 0x27c02d8248808f 0x307438b805b8c2e 0x163439d408f83fe) (w 0x1c52050c29b039e 0x23c050805b15fa 0x5640b2829b03fe 0x30c086874c80b7)) (q (w 0xe0c314874d00b6 0x11c119817b018a 0x5c0958469004a 0x117c3a840178062) (w 0x3f41b281ff0a76 0x1407680c9014e 0x961c5869700ce 0x1d4c0128173064d))) (q (q (w 0x960128752808f 0x1d4c2a68cd301f1 0x39407e807309aa 0x1ab40238025028e) (w 0x19c0c887550706 0x9600b812b0022 0x9640798b0f03ed 0x1532023c06701fa)) (q (w 0x1cc26a875303f6 0x39402381d302ba 0x53c0b280fd0536 0xe0c3568755049e) (w 0x2bf4443404780ce 0x29c14d83650a76 0xe2c34b824f02b2 0x73c118811a80b7)))) (q (q (q (w 0xe0c314818508a2 0x7fc0a0805b0296 0x19c00180e1008e 0x5c0128011049e) (w 0x270c00b8b770256 0x5e16e8017049e 0x960e3814308a1 0x56a023c3790e75)) (q (w 0x3d40928047004a 0x9600b80f10692 0x8c04484d100b9 0x49a011c005181a) (w 0x11c0ad8025000a 0x3c41a480f5024a 0x3d409289c3002e 0x9600b80f10692))) (q (q (w 0x940ac816103f1 0x5c07880f5024a 0x4e424440258692 0xd240858100808f) (w 0x6441a4810b0ea6 0x42c049405b804a 0x96012805b0692 0xed401c80971659)) (q (w 0x4c0f88355080a 0x1c5439f8741150e 0xe7c33183830cd6 0x161c14d816117e2) (w 0xe62a780828027 0x37c0b6811115ad 0x38c21a80c480b7 0x17401c8aa680bb)))))) (q (q (q (q (q (w 0x4c08b81a10e76 0xe0c02d80df01da 0x1d6401280170eaa 0x1d1201cc05b1386) (w 0x314009863305a6 0x3643ac80138536 0x56400b816102fe 0x2b240f040398072)) (q (w 0x5c416c80470fea 0x11a40da8c1d084e 0x11e06f83830cd6 0x16e0b8889301f5) (w 0x1d4c636832d0c6d 0x13c179874f05ca 0xf641f2808d012e 0xe7c331844906ba))) (q (q (w 0x1c5c3ac80270016 0x79402d815b03fe 0xd9418980470e76 0x1d540b481c70042) (w 0x11a4012803f0e9a 0xe406f83830cd6 0x782005c031002e 0x69c564814904ca)) (q (w 0x2c0e28039002e 0x8457e873a8043 0x8600581590536 0x7140d3880b1925) (w 0x2e00580211386 0x37c0c881250261 0x153c20e85a48043 0x144428982f7171e)))) (q (q (q (w 0x2f5c27083830d46 0x1cec3aa8759004b 0x5cc010812f0a2e 0x86005819101be) (w 0xe6030884901e9 0x843a981250051 0x5c00583490072 0x5d4093814e8053)) (q (w 0xe401087590026 0xa400b800b0692 0x6c40d9858c8043 0x26c01b80c70302) (w 0x1c5c097873b076a 0x1a5c01c80290042 0xd24062838b0c66 0x8600580c3002e))) (q (q (w 0x7c00d81110349 0x1312010c021002e 0x1a040128097020e 0x3c1c1806306de) (w 0x940ef80a8804b 0x1c5c0078bd7012e 0x1d4c009873b076a 0x4ac01087590eaa)) (q (w 0x4e00b800b0186 0x26c04b80590eb5 0x1d340558753076a 0x1d540098717007e) (w 0x5c09583830cd6 0x2e018800b0186 0x117c00080db0971 0xe2c34b87530df6))))) (q (q (q (q (w 0x5840ac87510322 0x4e3a780cb0df6 0x437d40218256 0x6e402984250782) (w 0x23437183f704c6 0x606287c5022a 0x4012c0910e2d 0x1f1401081150e9e)) (q (w 0x4c0e54001818a 0x3143e280010e9a 0xf640b140018256 0x48400d80ef035a) (w 0x1034165829102de 0x2c09584690002 0x27f40944001802e 0xfdc371401380a6))) (q (q (w 0x2343a680250026 0x1f1406181150396 0x6c22a4013818a 0xa4403e814b0242) (w 0x11a40008013081a 0x600580170256 0x54c00a867d02f9 0x65c24b80188027)) (q (w 0x117c0d9822f0aae 0x32a43a984b30316 0xd24085834f0ea2 0xdbc33d83830d5a) (w 0x1d5406a84230ca6 0xef200cc3b1006a 0x27c06880d503d2 0x643a681cb06da)))) (q (q (q (w 0x194c55783030262 0x196c3ad809d0e9e 0xe7c38b87c50cd6 0xd2408580c50706) (w 0xd3c65483be8033 0xe4c32984230606 0x15dc3aa874f0eb6 0x4ac1c186ad0cd6)) (q (w 0x2c00b80010032 0x44b189c28003 0x57a000c2dd0016 0x2e043804f09a2) (w 0x1cec3a68c010259 0x117c48382e70016 0x1d541b7867b049e 0x1d643a88067000a))) (q (q (w 0x93c4e187530e9e 0x1d341ef812c8017 0x63200cc74f0e76 0xc1c07e8023061e) (w 0x93c01680190006 0x2c3ac80d30d92 0x4ac000824f002e 0x2f408988928007)) (q (w 0xebc07e80450012 0xc0b5807b0326 0x400b812b08d2 0x562000c00116ee) (w 0x3c1da40038322 0x604080008013 0xf0403c80050145 0x160dd801f0452))))))))) (q (q (q (q (q (q (w 0x782005c13b08fd 0x534005400f982e 0x324c007400b8826 0x40a482650016) (w 0xd72002c961000a 0xe2c2e982430e32 0x181c5c181c08017 0x266414d800306de)) (q (w 0x80c12140038e76 0x40018754801f 0x3aa001c031000a 0x2c9411481c3000e) (w 0x160bf81bb02da 0xea003c31d0005 0x26c0ca82030aaa 0x100c05d802b018e))) (q (q (w 0x1d0c29781550936 0x19ec3a087490e2a 0x5e1c5869706de 0x2e6400cc1bf17ad) (w 0x82c5e040218002 0x100a011ca310486 0x8c3e440258176 0x174c007836f0c0e)) (q (w 0x6f41b140238716 0x2fea011c0230053 0x1df41218bd70416 0x174c010800f0046) (w 0x5c38b80010716 0xc0028587000e 0x40c19040178002 0x12840a9867c8043)))) (q (q (q (w 0x2ec0bc802b0336 0x221c0aa88450292 0x14343a087150e86 0x8e1b7867b0b0e) (w 0xa40aa80250ea5 0x8c38b85870ea2 0x1400b85770042 0x1600183490002)) (q (w 0x1cec0078c4d17ad 0x5e02a838b0ba6 0x145422c81b717dd 0x117c1058151032a) (w 0x3c02b87530086 0x1a5c2e9836f0cf6 0x1d6400081550716 0x1400387170ea2))) (q (q (w 0xc040098246800b 0x1d4c22f8c710806 0x15dc286815500aa 0xe2c2e9836f0cf6) (w 0x1400387510002 0x62401887170006 0x1618080148007 0x1f043cd82ff0029)) (q (w 0x9843aa801d0eb2 0xdbc33d875102aa 0x30c18e8055076a 0x1e38b80010006) (w 0x1d643d584db0f35 0x173c3228961003a 0x25c3a881550eaa 0x1a8c0048007120a))))) (q (q (q (q (w 0xed41b7867b0706 0xc741cf85d700aa 0x1c5c00080030186 0x1d041e68778800f) (w 0x76c0328a668027 0x1cec3aa800f0902 0x2404b801302aa 0x1c00180c3076a)) (q (w 0xdbc30383830c52 0x418e838b0ba6 0xc442d140078e2e 0x13c40d487e702e6) (w 0xd24004c4ff109a 0x12040d98166801f 0x180c3fa873b152a 0x2e0c3aa86e31782))) (q (q (w 0x181c048809700aa 0xe0c1b783b50c52 0xc0618001001e 0x1e38b8007097a) (w 0x1d4c63880050805 0xdbc33d875102aa 0x30c0038055076a 0xe38b80010006)) (q (w 0xe0c314808b0e75 0x6400b40058002 0x3fc003c73b0eb2 0x83c0018001000a) (w 0x7fc06181ba801f 0x1b8c0488245022a 0x3143e286170fea 0xc1978717001e)))) (q (q (q (w 0x4e1978002801f 0x1d541e689630e75 0x4ec03a40158002 0x104c06180f70df6) (w 0x5e14d841d0002 0x25c2e780271775 0x15c02a8017076a 0x741a180070eaa)) (q (w 0x32a424a83830d5a 0x3c00a875b0eb2 0xc15880010026 0x2cc0c340038e2e) (w 0x3e64e8002800f 0xa009c3f10391 0xf3439d401596ee 0x1d540008003049e))) (q (q (w 0x170a00cc2b1002f 0xed4020807100de 0xe02010c38b0d2e 0x84020806b00da) (w 0x5240c6819c8043 0x2402f80490066 0x5c00184ff0eb6 0x400c8349002a)) (q (w 0x6f40df80248007 0xc3a8875306c6 0xe00780190002 0x161c3ac801d0041) (w 0x400a800f0006 0x2604c80408007 0x44001c0310005 0x4601780c4801f)))))) (q (q (q (q (q (w 0x1b8c38b87510122 0x74408e40158002 0xf3403f401786c6 0x6639d8c8f0002) (w 0x27ea00ec0030079 0x86229844d019a 0x5600780190029 0xca41ae808d023d)) (q (w 0x168408484f703fe 0xc000837f0b46 0x5c3c940198536 0x5e00180011732) (w 0x7940cc84c90861 0x2340174023803e 0x8c3a882d1015a 0x314000818f0e2e))) (q (q (w 0x93c282801f010a 0x8e00a800303ca 0xf643a887ab0eb1 0x153c0cf8329016e) (w 0x6c0bb81a5099a 0x2141c186a30046 0x93c18e85050eaa 0x5400181e5003e)) (q (w 0x115400e801a8047 0x2104371401d8006 0x153c1c186a30eb2 0x5b4280801d017e) (w 0x8c00a801f03ca 0xd6429e804c803b 0x3a409f8095129a 0x84003818f0862)))) (q (q (q (w 0x7c1bf8169049e 0x6ac0b68963087e 0x1e001801503ca 0xf6400582d70e45) (w 0x43c0ff8329016e 0xe0c0d286a30a9e 0x11a44b180070036 0x93c000801d19be)) (q (w 0x5400181e5003e 0x258c00a40078046 0x178c2eb80688017 0xfb400683b50ab6) (w 0x1d6c0488383073e 0x2c00386e30eb2 0x1e00a824f0e2e 0x1a005c0110001))) (q (q (w 0xc7400240078062 0x5540eb8242801b 0xd406880408023 0x1dac602877e802b) (w 0x7604f800b0efa 0x8c2006c9c30019 0x55c3a6401f8ff6 0x8e5d580068043)) (q (w 0x1d22002c2b10009 0x240574025815e 0x2940a580768013 0x16542964027811a) (w 0x73c24883590096 0x7c25a84130186 0x45c18759043a 0x7fc218854f06fe))))) (q (q (q (w 0x342348003062e 0xc5c1bf818f004e 0x37400684690006 0x1400080230e76) (w 0x2bc005877c803f 0x1400f874d013e 0x92005c7170046 0x7e000809f02ae)) (q (w 0x1c5439180090e49 0x2c028874d003e 0x3400084690006 0xb4a004c023000a) (w 0x6c1c186290032 0x11a400080dd0006 0x34000873b0042 0x2e38b8009000a))) (q (q (w 0x1dac05580130efd 0x2006c3830c52 0x342e980030022 0x7541d680970136) (w 0x5c5eb82d303a2 0x18a439d801d0e9a 0x2c1c585d30706 0x8c00280010012)) (q (w 0x190400a88048007 0x1c5439187250e36 0x4004800b0006 0x1fd44e1800f0046) (w 0xe 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h31 h39 h48 h55 h59 h61 h79 h86 h92 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2569185 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1236,(R (R Z2297 u47 47) u61 61),Z3517⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),Z2633,Z3806⟩,⟨Z716,(R u34 Z1802 34),(R u127 Z2837 127),Z3955⟩,⟨(R u82 Z997 82),Z2103,(R (R Z3096 u28 28) u59 59),Z4158⟩⟩,⟨⟨(R u65 Z129 65),Z1274,(R u48 Z2331 48),Z3598⟩,⟨Z536,Z1503,(R Z2673 u50 50),Z3854⟩,⟨(R u48 (R u15 Z784 15) 48),(R (R Z1875 u33 33) u39 39),Z2889,Z4046⟩,⟨(R Z1048 u17 17),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),Z1355,Z2375,Z3642⟩,⟨Z613,Z1538,(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1942 98),Z2948,Z4073⟩,⟨(R (R Z1151 u31 31) u55 55),Z2200,Z3317,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z402 u71 71),(R u92 Z1433 92),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩,⟨Z652,(R u98 Z1736 98),Z2753,Z3925⟩,⟨Z949,(R (R Z2061 u103 103) u112 112),(R Z2991 u50 50),Z4119⟩,⟨Z1199,(R u48 Z2230 48),Z3422,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1248,Z2303,Z3543⟩,⟨Z498,Z1478,Z2643,Z3816⟩,⟨Z721,(R u98 Z1826 98),(R u127 Z2850 127),Z3959⟩,⟨(R u82 Z1008 82),(R Z2114 u97 97),Z3194,Z4162⟩⟩,⟨⟨Z175,(R Z1285 u81 81),(R u48 Z2341 48),Z3614⟩,⟨Z547,Z1510,Z2681,Z3866⟩,⟨Z789,(R (R Z1900 u97 97) u103 103),(R Z2909 u128 128),(R (R Z4053 u39 39) u103 103)⟩,⟨Z1069,(R u98 Z2160 98),(R u127 Z3260 127),Z1069⟩⟩,⟨⟨Z275,(R (R Z1367 u31 31) u59 59),(R Z2379 u112 112),Z3665⟩,⟨(R u15 Z621 15),(R Z1547 u86 86),Z2727,Z3903⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),Z4077⟩,⟨(R (R Z1179 u71 71) u95 95),Z2209,Z3323,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z411 1),(R u92 Z1439 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3756⟩,⟨Z664,Z1754,Z2768,Z3934⟩,⟨Z953,Z2070,Z2997,Z4123⟩,⟨Z1214,(R u48 Z2240 48),Z3460,Z1214⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1259 u17 17),Z2311,Z3572⟩,⟨(R u15 Z518 15),(R Z1494 u95 95),Z2647,Z3829⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1837 98),Z2872,Z4030⟩,⟨Z1023,(R u34 Z2119 34),(R Z3200 u61 61),Z4166⟩⟩,⟨⟨Z186,(R u92 (R u82 Z1316 82) 92),(R u48 Z2345 48),Z3618⟩,⟨(R Z559 u79 79),Z1525,Z2691,Z3875⟩,⟨(R u48 Z795 48),(R u34 Z1910 34),Z2922,Z4060⟩,⟨(R u18 Z1077 18),Z2170,(R u63 (R u48 Z3267 48) 63),(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),(R u92 Z1423 92),(R u48 Z2448 48),Z3703⟩,⟨(R u15 Z631 15),(R (R Z1628 u28 28) u31 31),Z2733,Z3913⟩,⟨Z926,(R u48 Z2026 48),Z2966,(R (R Z4108 u39 39) u103 103)⟩,⟨Z1184,(R Z2219 u123 123),Z3328,Z1184⟩⟩,⟨⟨(R u1 Z424 1),(R u92 Z1444 92),Z2597,Z3763⟩,⟨(R Z668 u79 79),Z1780,Z2781,Z3938⟩,⟨Z963,Z2083,Z3010,Z4130⟩,⟨Z1218,Z2253,Z3467,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1267,(R Z2326 u125 125),Z3589⟩,⟨(R u15 Z525 15),(R (R Z1499 u95 95) u125 125),Z2655,Z3840⟩,⟨(R u15 Z778 15),Z1852,(R Z2881 u55 55),Z4039⟩,⟨Z1038,(R u34 Z2131 34),Z3222,Z1038⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u92 (R u82 Z1325 82) 92),Z2363,Z3633⟩,⟨(R Z588 u28 28),Z1530,(R Z2697 u114 114),Z3883⟩,⟨Z815,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z4064⟩,⟨(R u18 Z1094 18),(R (R Z2193 u47 47) u59 59),(R u63 Z3271 63),(R u18 Z1094 18)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R u92 Z1428 92),(R u48 (R Z2459 u47 47) 48),Z3719⟩,⟨Z637,(R (R Z1656 u95 95) u128 128),(R Z2748 u125 125),Z3917⟩,⟨Z937,Z2053,Z2977,(R (R Z4112 u39 39) u103 103)⟩,⟨Z1190,Z2223,Z3339,Z1190⟩⟩,⟨⟨(R u65 Z446 65),Z1452,(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨Z701,(R (R Z1795 u97 97) u103 103),(R (R Z2802 u86 86) u114 114),Z3946⟩,⟨Z970,Z2091,Z3085,Z4154⟩,⟨Z1228,(R Z2275 u112 112),Z3496,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1239,(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨Z455,(R (R Z1470 u31 31) u61 61),Z2636,Z3809⟩,⟨Z718,(R u34 Z1810 34),(R u127 Z2841 127),Z3956⟩,⟨(R u92 (R u82 Z998 82) 92),Z2106,(R u92 Z3117 92),Z4159⟩⟩,⟨⟨(R u65 Z130 65),Z1277,(R u48 Z2332 48),Z3602⟩,⟨Z541,Z1504,Z2678,Z3858⟩,⟨(R u15 Z785 15),Z1886,(R Z2906 u128 128),Z4048⟩,⟨Z1063,(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128),Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2376 u112 112),Z3644⟩,⟨Z618,Z1539,(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨(R u18 Z891 18),(R u98 Z1943 98),Z2958,Z4074⟩,⟨Z1156,Z2201,Z3318,Z1156⟩⟩,⟨⟨(R Z403 u71 71),(R u92 Z1436 92),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3739⟩,⟨Z653,(R u98 Z1739 98),Z2755,(R (R Z3928 u39 39) u103 103)⟩,⟨Z950,(R (R Z2062 u103 103) u112 112),Z2992,Z4120⟩,⟨Z1200,Z2233,Z3432,Z1200⟩⟩⟩,⟨⟨⟨Z88,Z1251,Z2306,Z3559⟩,⟨(R Z509 u66 66),Z1479,(R Z2644 u123 123),Z3817⟩,⟨Z722,(R u98 Z1827 98),(R Z2855 u103 103),Z3960⟩,⟨(R u82 Z1009 82),(R Z2115 u97 97),Z3196,Z4163⟩⟩,⟨⟨Z177,(R Z1286 u81 81),(R u48 Z2342 48),Z3615⟩,⟨Z548,Z1513,Z2682,Z3868⟩,⟨(R u48 Z790 48),(R (R Z1901 u97 97) u103 103),(R Z2910 u128 128),Z4054⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2161 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z288,(R u92 Z1370 92),(R u127 Z2420 127),Z3670⟩,⟨(R u15 Z622 15),(R Z1552 u86 86),Z2729,(R (R Z3906 u39 39) u103 103)⟩,⟨Z917,Z1955,(R Z2962 u123 123),Z4078⟩,⟨(R (R Z1180 u71 71) u95 95),Z2211,Z3324,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z420 1),(R u92 Z1440 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3758⟩,⟨(R Z665 u79 79),Z1766,(R Z2776 u50 50),Z3935⟩,⟨Z960,Z2074,Z2998,Z4127⟩,⟨Z1215,(R u48 Z2241 48),Z3462,Z1215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1260 u17 17),Z2313,Z3575⟩,⟨(R u15 Z519 15),(R (R Z1495 u95 95) u125 125),Z2652,Z3830⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1839 98),Z2875,Z4034⟩,⟨Z1025,(R u34 Z2122 34),(R Z3201 u61 61),Z4167⟩⟩,⟨⟨Z194,(R u82 Z1319 82),Z2354,Z3619⟩,⟨(R Z560 u79 79),Z1526,Z2692,Z3880⟩,⟨(R u48 Z796 48),(R u34 Z1911 34),Z2932,Z4061⟩,⟨(R u18 Z1081 18),Z2174,(R u63 Z3268 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u92 Z1424 92),(R u48 Z2453 48),Z3704⟩,⟨(R u15 Z632 15),(R (R Z1629 u28 28) u31 31),Z2736,Z3914⟩,⟨Z934,(R u48 Z2028 48),Z2968,(R (R Z4109 u39 39) u103 103)⟩,⟨Z1186,(R Z2220 u123 123),Z3333,Z1186⟩⟩,⟨⟨(R u1 Z426 1),(R u92 Z1445 92),Z2610,Z3764⟩,⟨(R Z670 u79 79),Z1781,Z2782,Z3939⟩,⟨(R Z964 u81 81),(R Z2086 u33 33),(R Z3015 u114 114),Z4131⟩,⟨Z1225,Z2257,Z3488,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1268,(R Z2328 u125 125),Z3591⟩,⟨(R u15 Z529 15),Z1500,Z2656,Z3842⟩,⟨(R u15 Z780 15),Z1860,(R Z2883 u55 55),Z4040⟩,⟨Z1039,(R u34 Z2135 34),Z3223,Z1039⟩⟩,⟨⟨(R u1 Z213 1),(R u92 (R u82 Z1329 82) 92),Z2364,Z3635⟩,⟨(R Z590 u28 28),Z1532,(R Z2699 u114 114),Z3884⟩,⟨Z817,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),(R (R Z4067 u39 39) u103 103)⟩,⟨Z1129,(R (R Z2195 u47 47) u59 59),(R u63 (R u48 Z3272 48) 63),Z1129⟩⟩,⟨⟨(R u7 Z363 7),(R u92 Z1429 92),(R u48 (R Z2460 u47 47) 48),Z3722⟩,⟨Z643,(R u34 Z1719 34),(R Z2750 u125 125),Z3918⟩,⟨(R Z940 u17 17),Z2056,Z2978,(R (R Z4113 u39 39) u103 103)⟩,⟨Z1191,(R u48 Z2224 48),Z3341,Z1191⟩⟩,⟨⟨(R u65 Z447 65),Z1453,(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨Z706,Z1799,(R (R Z2804 u86 86) u114 114),(R (R Z3949 u39 39) u103 103)⟩,⟨(R u18 Z971 18),Z2093,(R Z3092 u59 59),Z4155⟩,⟨(R Z1229 u86 86),Z2276,Z3498,(R Z1229 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1245,(R (R Z2300 u47 47) u61 61),Z3536⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),(R Z2641 u123 123),Z3810⟩,⟨Z719,(R u34 Z1811 34),(R u127 Z2843 127),Z3957⟩,⟨(R u82 Z1000 82),Z2109,(R (R Z3118 u123 123) u128 128),Z4160⟩⟩,⟨⟨(R Z139 u71 71),Z1280,(R u48 Z2333 48),Z3603⟩,⟨Z542,Z1507,Z2679,Z3860⟩,⟨(R u48 (R u15 Z786 15) 48),Z1887,(R Z2907 u128 128),Z4049⟩,⟨Z1064,(R u98 Z2154 98),(R Z3228 u125 125),Z1064⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2377 u112 112),Z3651⟩,⟨(R u15 Z619 15),Z1542,(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z4075⟩,⟨(R (R Z1176 u71 71) u95 95),Z2203,Z3319,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z405,(R u92 Z1437 92),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3745⟩,⟨Z654,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2756,Z3929⟩,⟨Z951,Z2064,Z2994,Z4121⟩,⟨Z1202,(R u48 Z2235 48),Z3437,Z1202⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1254,Z2307,Z3560⟩,⟨Z512,Z1481,(R Z2645 u123 123),Z3823⟩,⟨Z723,(R u98 Z1828 98),Z2859,Z4019⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2116 u97 97),(R Z3198 u61 61),Z4164⟩⟩,⟨⟨Z184,(R u18 Z1293 18),(R u48 Z2343 48),Z3616⟩,⟨Z554,Z1515,Z2683,Z3873⟩,⟨(R u48 Z792 48),Z1905,(R Z2911 u128 128),Z4055⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2163 98),(R u63 Z3265 63),(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1393 u95 95) u123 123),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3690⟩,⟨Z628,Z1606,Z2730,Z3908⟩,⟨Z922,Z2011,(R (R Z2964 u123 123) u125 125),(R (R Z4103 u39 39) u103 103)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2214,Z3325,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z421 1),(R u92 Z1441 92),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3760⟩,⟨(R Z666 u79 79),(R (R Z1768 u33 33) u39 39),(R Z2778 u50 50),Z3936⟩,⟨Z961,Z2076,Z3003,Z4128⟩,⟨Z1216,(R u48 Z2242 48),Z3463,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1262,(R Z2323 u125 125),Z3578⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),Z2653,Z3835⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1840 98),Z2878,Z4035⟩,⟨Z1027,(R u34 Z2125 34),Z3220,Z1027⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u82 Z1322 82),Z2361,Z3620⟩,⟨(R Z561 u79 79),Z1527,Z2693,Z3881⟩,⟨(R u48 Z797 48),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z4062⟩,⟨(R u18 Z1087 18),Z2185,(R u63 Z3269 63),(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R u92 Z1425 92),(R u48 (R Z2456 u47 47) 48),Z3706⟩,⟨(R u15 Z633 15),(R Z1630 u31 31),Z2739,Z3915⟩,⟨Z935,(R u48 Z2031 48),Z2969,(R (R Z4110 u39 39) u103 103)⟩,⟨Z1187,(R Z2221 u123 123),Z3335,Z1187⟩⟩,⟨⟨(R u65 Z440 65),(R u92 Z1446 92),(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨Z671,Z1792,Z2787,Z3944⟩,⟨(R Z966 u81 81),(R Z2088 u33 33),(R Z3017 u114 114),Z4132⟩,⟨Z1226,Z2258,Z3493,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1271,Z2329,Z3595⟩,⟨(R u15 Z530 15),Z1501,Z2664,Z3848⟩,⟨(R u48 (R u15 Z781 15) 48),Z1872,(R Z2884 u55 55),Z4044⟩,⟨Z1043,(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z1043⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),Z2365,Z3639⟩,⟨(R u92 Z605 92),Z1533,Z2700,Z3885⟩,⟨Z820,(R u98 Z1936 98),Z2946,Z4068⟩,⟨(R u7 Z1132 7),(R (R Z2196 u47 47) u59 59),(R u63 Z3273 63),(R u7 Z1132 7)⟩⟩,⟨⟨(R Z400 u71 71),(R u92 Z1430 92),Z2488,Z3733⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2751 u125 125),Z3923⟩,⟨(R Z941 u17 17),(R (R Z2058 u103 103) u112 112),(R Z2989 u50 50),Z4114⟩,⟨Z1192,(R u48 Z2228 48),Z3382,Z1192⟩⟩,⟨⟨(R u65 Z449 65),Z1455,Z2623,Z3793⟩,⟨Z707,(R u34 Z1800 34),(R (R Z2805 u86 86) u114 114),Z3950⟩,⟨(R u18 Z974 18),Z2094,(R (R Z3093 u28 28) u59 59),Z4156⟩,⟨(R Z1230 u86 86),Z2285,Z3500,(R Z1230 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1247,(R (R Z2302 u47 47) u61 61),Z3540⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),(R Z2642 u123 123),Z3813⟩,⟨Z720,(R u34 Z1812 34),(R u127 Z2847 127),Z3958⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2112 u97 97),Z3177,Z4161⟩⟩,⟨⟨Z172,(R Z1282 u81 81),Z2339,Z3613⟩,⟨Z546,Z1509,Z2680,Z3861⟩,⟨(R u48 (R u15 Z787 15) 48),Z1898,Z2908,Z4050⟩,⟨Z1065,(R u98 Z2157 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1065⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2378 u112 112),Z3661⟩,⟨(R u15 Z620 15),Z1545,(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),Z4076⟩,⟨(R Z1177 u95 95),Z2207,Z3321,(R Z1177 u95 95)⟩⟩,⟨⟨Z406,(R u92 Z1438 92),Z2525,Z3749⟩,⟨Z663,Z1746,Z2767,Z3930⟩,⟨Z952,Z2065,Z2995,Z4122⟩,⟨Z1213,(R u48 Z2236 48),Z3445,Z1213⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1256 u17 17),Z2309,Z3561⟩,⟨(R u15 Z513 15),Z1490,(R Z2646 u123 123),Z3826⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z1836 98),Z2871,(R (R Z4022 u39 39) u103 103)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2117,(R Z3199 u61 61),Z4165⟩⟩,⟨⟨Z185,(R u18 Z1306 18),(R u48 Z2344 48),Z3617⟩,⟨Z558,Z1516,Z2690,Z3874⟩,⟨(R u48 Z793 48),(R u34 Z1906 34),Z2912,Z4059⟩,⟨(R (R Z1074 u81 81) u86 86),Z2166,(R u63 Z3266 63),(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),(R u92 Z1421 92),(R u48 Z2446 48),Z3697⟩,⟨(R u15 Z630 15),Z1620,Z2732,Z3912⟩,⟨Z924,(R u48 Z2025 48),Z2965,(R (R Z4104 u39 39) u103 103)⟩,⟨Z1182,(R Z2217 u123 123),Z3327,Z1182⟩⟩,⟨⟨(R u1 Z423 1),(R u92 Z1443 92),Z2594,Z3762⟩,⟨(R Z667 u79 79),(R (R Z1769 u33 33) u39 39),(R Z2779 u50 50),Z3937⟩,⟨Z962,Z2077,Z3004,Z4129⟩,⟨Z1217,Z2252,Z3465,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1265,(R Z2325 u125 125),Z3579⟩,⟨(R u15 Z524 15),(R (R Z1497 u95 95) u125 125),Z2654,Z3837⟩,⟨Z777,Z1850,(R Z2880 u55 55),(R (R Z4038 u39 39) u103 103)⟩,⟨Z1037,(R u34 Z2128 34),Z3221,Z1037⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u82 Z1323 82),Z2362,Z3632⟩,⟨(R Z563 u79 79),Z1529,(R Z2696 u114 114),Z3882⟩,⟨Z814,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z4063⟩,⟨(R u18 Z1089 18),(R (R Z2191 u47 47) u59 59),(R u63 (R u48 Z3270 48) 63),(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u92 Z1427 92),(R u48 (R Z2458 u47 47) 48),Z3716⟩,⟨(R u15 Z634 15),(R (R Z1631 u28 28) u31 31),(R Z2747 u125 125),Z3916⟩,⟨Z936,(R Z2034 u39 39),Z2971,(R (R Z4111 u39 39) u103 103)⟩,⟨Z1189,(R Z2222 u123 123),Z3337,Z1189⟩⟩,⟨⟨(R u65 Z443 65),Z1447,(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨Z681,(R (R Z1793 u97 97) u103 103),Z2793,Z3945⟩,⟨(R Z967 u81 81),(R Z2089 u33 33),Z3071,Z4153⟩,⟨Z1227,Z2259,Z3495,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1273,(R u48 Z2330 48),Z3596⟩,⟨(R u15 Z531 15),Z1502,Z2665,Z3849⟩,⟨(R u15 Z783 15),(R (R Z1874 u33 33) u39 39),Z2888,Z4045⟩,⟨(R Z1044 u17 17),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1341,Z2374,Z3641⟩,⟨(R u92 Z610 92),Z1536,Z2706,Z3886⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1937 98),Z2947,Z4069⟩,⟨(R u7 Z1135 7),Z2197,(R u63 (R u48 Z3274 48) 63),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z401 u71 71),(R u92 Z1432 92),Z2499,Z3735⟩,⟨Z651,(R u98 Z1735 98),(R Z2752 u125 125),Z3924⟩,⟨Z948,(R (R Z2059 u103 103) u112 112),(R Z2990 u50 50),Z4118⟩,⟨Z1197,(R u48 Z2229 48),Z3385,Z1197⟩⟩,⟨⟨(R u65 Z450 65),Z1464,Z2632,Z3803⟩,⟨Z713,(R u34 Z1801 34),(R u127 Z2834 127),Z3951⟩,⟨(R u18 Z983 18),Z2102,(R (R Z3094 u28 28) u59 59),Z4157⟩,⟨Z1235,Z2294,Z3505,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
